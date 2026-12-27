import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s41447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956119745) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 1135030261064368224) (lf 123705863938201) (lf 123705863938201)) (node (lf 1548349) (lf 806234503185203220) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 8191246162823429537812) (lf 15504023779) (lf 15504023779))) (node (node (lf 147337511141380) (lf 3473719) (lf 147337511141380) (lf 147337511141380)) (node (lf 8486285992611741450374) (lf 8855220867485170778140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588751483038) (lf 103366106153020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1117020816129425576) (lf 891800692518862880) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671562903) (lf 3539313) (lf 10671562903) (lf 10671562903)) (node (lf 61026049777679) (lf 8265096200508301541416) (lf 61026049777679) (lf 61026049777679)) (node (lf 745539) (lf 8781343808202534502408) (lf 745539) (lf 745539)) (node (lf 111830139851395718072385586) (lf 891816085681651772) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 499741) (lf 1080947483117223960) (lf 499741) (lf 499741)) (node (lf 103916265447589) (lf 9150548947436481200212) (lf 103916265447589) (lf 103916265447589)) (node (lf 745555) (lf 6493992582353198022670) (lf 745555) (lf 745555)) (lf 8658067517))) (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 6346391613663047041048) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311901) (lf 891797396601225242) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 8781370839695903424538) (lf 16443547813) (lf 16443547813))) (node (node (lf 97317584773263) (lf 3211591) (lf 97317584773263) (lf 97317584773263)) (node (lf 128104447402149) (lf 8855446047466539712540) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691421857) (lf 1071965574978715718) (lf 106115691421857) (lf 106115691421857)) (node (lf 1639371844128374828) (lf 7305703376888051138596) (lf 1639371844128374828) (lf 1639371844128374828))) (node (node (lf 3825410069) (lf 3408255) (lf 3825410069) (lf 3825410069)) (node (lf 131403384938639) (lf 9372062974519473537064) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756686) (lf 8560027915313891016712) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007157) (lf 1071965570347958342) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165839) (lf 1116978479159509020) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515687) (lf 9150666049822886068324) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 8781496933888400261134) (lf 1826911) (lf 1826911)) (lf 141304358985951))) (node (node (node (lf 1006706695) (lf 3326229) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 9150548914451132366872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 806241101328810020) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143297191) (lf 891797393983979546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3178845) (lf 14161191059) (lf 14161191059)) (node (lf 8560081976655523119240) (lf 8855446048566051340318) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933595545776) (lf 140754065293392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203907735727) (lf 9445624768634053771300) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 864776894858919964) (lf 1269787) (lf 1269787)) (node (lf 97318524526737) (lf 8855464070661142249516) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376054855) (lf 891787498379329544) (lf 6376054855) (lf 6376054855)) (lf 16443416757)) (node (node (lf 105014166282383) (lf 864785696119324716) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825639449) (lf 1112485874110955528) (lf 3825639449) (lf 3825639449)) (node (lf 139653010940118) (lf 5903651739295679725588) (lf 139653010940118) (lf 139653010940118)) (lf 70927023841393))) (node (node (node (lf 9740061028098481635332) (lf 3309861) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526037914533249156) (lf 8412471988117571960860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 1112492473865175088) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642281) (lf 8191093047033168429088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094042157) (lf 9297969753449839362088) (lf 4094042157) (lf 4094042157)) (node (lf 15436669062) (lf 6051198663690790535176) (lf 15436669062) (lf 15436669062)) (node (lf 8657969257) (lf 9445579739234849751088) (lf 8657969257) (lf 8657969257))) (node (node (lf 2214830107) (lf 1135006070465912884) (lf 2214830107) (lf 2214830107)) (node (lf 8855301943827363070096) (lf 8855446063959214129210) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510272537) (lf 666610815545278478) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284664)) (node (node (lf 35736342749209) (lf 1080966174814896186) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 806225706689396750) (lf 16711622809) (lf 16711622809)) (node (lf 1056865) (lf 8191093040436098662420) (lf 1056865) (lf 1056865)) (lf 70926621089857)))) (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 155655) (lf 155655)) (node (lf 106113677861009) (lf 1135039057157390448) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723839311931) (lf 81369229582356) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1044916484390387732) (lf 1876069) (lf 1876069))) (node (node (lf 1216014782356905990) (lf 3440955) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 26940786647049) (lf 7084387479601361141788) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738222010401) (lf 1071960072789655603) (lf 35738222010401) (lf 35738222010401)) (node (lf 876643) (lf 9445624766435030515744) (lf 876643) (lf 876643))) (node (node (lf 14429642899) (lf 3473779) (lf 14429642899) (lf 14429642899)) (node (lf 11879702695) (lf 8265105207707556298792) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 6936696422425988169736) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 9445624781828193304636) (lf 2007251) (lf 2007251))) (node (node (lf 103914654638229) (lf 711654512695427100) (lf 103914654638229) (lf 103914654638229)) (node (lf 134702859460773) (lf 8855446079352376918102) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389402715) (lf 8560027918612425900046) (lf 8389402715) (lf 8389402715)) (lf 141304224719037))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 6862945483724127797272) (lf 15235080355) (lf 15235080355)) (node (lf 68723570745373) (lf 84670381948954) (lf 68723570745373) (lf 68723570745373)) (node (lf 61029808365639) (lf 8191093043734633545754) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 96766755192968) (lf 3260747) (lf 96766755192968) (lf 96766755192968)) (node (lf 101716705222821) (lf 8855464061865049227292) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744801) (lf 135804584968272) (lf 141300197744801) (lf 141300197744801)) (node (lf 1957999) (lf 8781442902787499622436) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 83572547936280) (lf 88520954929301) (lf 88520954929301)) (node (lf 26941189365801) (lf 7084360466799689891884) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 7305703361494888349704) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 9445732873716808532038) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882882575) (lf 963857191340261406) (lf 52228882882575) (lf 52228882882575)) (node (lf 1466535) (lf 9372081028500401651824) (lf 1466535) (lf 1466535)) (node (lf 53332689936415) (lf 8560181040999756775438) (lf 53332689936415) (lf 53332689936415)) (lf 141304358756543))) (node (node (node (lf 4764852231) (lf 3277083) (lf 4764852231) (lf 4764852231)) (node (lf 125905424130211) (lf 8855464059666025971736) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971885) (lf 891802894159364132) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266164902) (lf 9445624763136495632410) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3293533) (lf 1220629) (lf 1220629)) (node (lf 11745468579) (lf 6862963506918730334248) (lf 11745468579) (lf 11745468579)) (node (lf 9445602263833815416992) (lf 5682236760618164142088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139654084812974) (lf 1153011673150914596) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 10404369013426366930962) (lf 1144000075715338268) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 132504104607919) (lf 9298276000423524368428) (lf 132504104607919) (lf 132504104607919)) (node (lf 118211661586583) (lf 9445624753240890982408) (lf 118211661586583) (lf 118211661586583)) (lf 974951)) (node (node (lf 105014032031887) (lf 1080958478233501740) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120705081) (lf 891787500996575240) (lf 8120705081) (lf 8120705081)) (node (lf 139652943757470) (lf 693635711844433940) (lf 139652943757470) (lf 139652943757470)) (lf 70927023808609))) (node (node (node (lf 92918464454789) (lf 3440943) (lf 92918464454789) (lf 92918464454789)) (node (lf 6912548903) (lf 9371702679952213475356) (lf 6912548903) (lf 6912548903)) (node (lf 8523341871) (lf 98418102501424) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404901) (lf 7305703374689027883040) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117108257235077) (lf 3195245) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094009381) (lf 7896044225443127574568) (lf 4094009381) (lf 4094009381)) (node (lf 7047094343) (lf 666607517010395144) (lf 7047094343) (lf 7047094343)) (node (lf 8657969201) (lf 8781541988576371720240) (lf 8657969201) (lf 8657969201))) (node (node (lf 4093878299) (lf 1135012667535679552) (lf 4093878299) (lf 4093878299)) (node (lf 417827) (lf 9150548936441364922432) (lf 417827) (lf 417827)) (node (lf 794709) (lf 6051225688587089690638) (lf 794709) (lf 794709)) (lf 8523849851)) (node (node (lf 10625612834976808796184) (lf 963875883037933632) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 94905178124558541550665754) (lf 806241099852414990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838113) (lf 6936768486617095995412) (lf 8657838113) (lf 8657838113)) (lf 141304359002353)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 8264866511433774596240) (lf 5829873772398985314328) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064438813) (lf 1071938082557026324) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 8781695095570539806740) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938927759) (lf 3350935) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339370061833) (lf 8265006121918684200988) (lf 31339370061833) (lf 31339370061833)) (node (lf 35737953509409) (lf 108863664291910) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584178221) (lf 1153009474127659040) (lf 7584178221) (lf 7584178221))) (node (node (lf 7895918115861830975622) (lf 3408249) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524477583) (lf 9298167911833444024360) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 8560009900915381501960) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1153024867290447932) (lf 2023603) (lf 2023603))) (node (node (lf 103364831715476) (lf 810733704497758236) (lf 103364831715476) (lf 103364831715476)) (node (lf 9002839869819446395028) (lf 9150666047623862812768) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402709) (lf 792711605111881742) (lf 8389402709) (lf 8389402709)) (lf 140754468896956))) (node (node (node (lf 2483200005) (lf 3162383) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969251) (lf 8264952076524132401176) (lf 55528088969251) (lf 55528088969251)) (node (lf 95509714830349899516968988) (lf 738678307805233184) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407277777123) (lf 6936768489915630878746) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 128105521160357) (lf 9298275991627431346204) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557105825) (lf 135805256138832) (lf 106115557105825) (lf 106115557105825)) (node (lf 110621361578709332567834702) (lf 8191201135623248773156) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 101715631349909) (lf 125353990062147) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446959) (lf 9297996777246626889772) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933397) (lf 8781442887394336833544) (lf 5704933397) (lf 5704933397)) (node (lf 16712114405) (lf 1044957166320730192) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572614550765582) (lf 774711504548495400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2023615) (lf 135805658841139) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 1044913185855504398) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 140203773386943))) (node (node (node (lf 13355786375) (lf 3178785) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 8412426952121298173980) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697948) (lf 90167940087844) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731273498665) (lf 1153006175592775706) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840616371656237074) (lf 3277151) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 102266259734690) (lf 9150359772062875484200) (lf 102266259734690) (lf 102266259734690)) (node (lf 1876181) (lf 6936615357632695353352) (lf 1876181) (lf 1876181)) (node (lf 7584211049) (lf 8781695104366632828964) (lf 7584211049) (lf 7584211049))) (node (node (lf 837756402579759250) (lf 954855485616971816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106114751766673) (lf 8855446057362144362542) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108003719927611542) (lf 1152996279988125704) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023639)) (node (node (lf 122608365592719) (lf 864786795630952494) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622761) (lf 135798813491208) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 7305631310497920057364) (lf 8657838175) (lf 8657838175)) (lf 70927023611969))) (node (node (node (lf 684626317392527492) (lf 3309873) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745435815) (lf 7084324429206577840156) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 1044933531652653104) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404841) (lf 8781442900588476366880) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7822122132367603810436) (lf 3162479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 9371783751342576058408) (lf 12685025453) (lf 12685025453)) (node (lf 7047012361) (lf 5903651732698609958920) (lf 7047012361) (lf 7047012361)) (node (lf 141303419363561) (lf 1071953475720052784) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 33537319477269) (lf 1117024657037197379) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466531) (lf 9371954901322555981888) (lf 1466531) (lf 1466531)) (node (lf 696345) (lf 8559982882616152113166) (lf 696345) (lf 696345)) (lf 17114833147)) (node (node (lf 88521357631633) (lf 1135012668878323776) (lf 88521357631633) (lf 88521357631633)) (node (lf 138001528627387) (lf 1112497969141694478) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490593) (lf 8560081965106489327636) (lf 141302345490593) (lf 141302345490593)) (lf 141304358904001)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 8264843990133075312664) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738221977629) (lf 806234503587856410) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108474425509) (lf 6936696432321592819738) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 95668115996815) (lf 3506497) (lf 95668115996815) (lf 95668115996815)) (node (lf 89464347826474012186542088) (lf 9371810766343270563868) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96718788228421268288176160) (lf 1112511167039520838) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584129069) (lf 8781695102167609573408) (lf 7584129069) (lf 7584129069))) (node (node (lf 18143619751945) (lf 3219847) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 8855473075661373751336) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 6936714436824497684488) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 9445777904215524180028) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121435) (lf 963856091828633628) (lf 34636831121435) (lf 34636831121435)) (node (lf 516135) (lf 9372063005305799114848) (lf 516135) (lf 516135)) (node (lf 1567305452923551772) (lf 9445525677347623534606) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 115457138711704186634747966))) (node (node (node (lf 11074183301) (lf 3326223) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 8855392002071987912728) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665309) (lf 98417028759584) (lf 103916399665309) (lf 103916399665309)) (node (lf 128108608413863) (lf 8781442897289941483546) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 3162451) (lf 1812127763) (lf 1812127763)) (node (lf 128104984289417) (lf 6641602572536254922782) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 135805658841168) (lf 141300197695665) (lf 141300197695665)) (node (lf 110621361578709332299202606) (lf 891802891542118436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 828750302635278484) (lf 1080947480969371672) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 91882494649641645491191848) (lf 9371810775139363586092) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916693) (lf 8191201120230085984264) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 1153049056546455632) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282395) (lf 1008898685172187176) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653869361316282518) (lf 1112473779482869768) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424395685918) (lf 8781650056275731136526) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445881518900173848766))) (node (node (node (lf 13355901063) (lf 3391779) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 6641584557038233780252) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592315) (lf 1071946878650048548) (lf 4362592315) (lf 4362592315)) (node (lf 7584161893) (lf 9445777885523826507802) (lf 7584161893) (lf 7584161893))) (node (node (lf 86321931657363) (lf 3309923) (lf 86321931657363) (lf 86321931657363)) (node (lf 12483674274) (lf 6862999535715749363752) (lf 12483674274) (lf 12483674274)) (node (lf 98531217821735768159698950) (lf 8559928836122088685576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913489) (lf 846773492338098224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102265185853586) (lf 864785690951942188) (lf 102265185853586) (lf 102265185853586)) (node (lf 8855301943827497320616) (lf 9297996781644673400884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120885333) (lf 9445777875628221857800) (lf 8120885333) (lf 8120885333)) (lf 141303956283625)) (node (node (lf 8191210140627843104910) (lf 1008905282241953844) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526425) (lf 1071931485487259656) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 6493992585651732906004) (lf 6510338081) (lf 6510338081)) (lf 70926889525345))) (node (node (node (lf 756688309946753156) (lf 3424565) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 15503515811) (lf 9297933718055750565916) (lf 15503515811) (lf 15503515811)) (node (lf 17114325179) (lf 1153057306105086000) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803241) (lf 8191201133424225517600) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1433647) (lf 9150449844055423057960) (lf 1433647) (lf 1433647)) (node (lf 860169) (lf 7305604282303086018568) (lf 860169) (lf 860169)) (node (lf 140753663541480) (lf 9445732861622180626480) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 4093911069) (lf 837753103238774808) (lf 4093911069) (lf 4093911069)) (node (lf 31339638464533) (lf 9298276011418640646208) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967193) (lf 7305631307199385174030) (lf 8120967193) (lf 8120967193)) (lf 2072701)) (node (node (lf 106113677910161) (lf 1144031962760986710) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325083) (lf 135799216144398) (lf 12819325083) (lf 12819325083)) (node (lf 140752589668512) (lf 846758099175309332) (lf 140752589668512) (lf 140752589668512)) (lf 141304224686273))))) (node (node (node (node (node (lf 155653) (lf 141303419248833) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 1144037460319125600) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222026805) (lf 806241100255068180) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 8781541973183208931348) (lf 15369789603) (lf 15369789603))) (node (node (lf 1171471) (lf 3522871) (lf 1171471) (lf 1171471)) (node (lf 1384489) (lf 6862999529118679597084) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 103362079621180) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465768) (lf 8191246169420499304480) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10268893319) (lf 3359091) (lf 10268893319) (lf 10268893319)) (node (lf 61027123585039) (lf 8486457129393218813992) (lf 61027123585039) (lf 61027123585039)) (node (lf 876611) (lf 9445426594857286320136) (lf 876611) (lf 876611)) (node (lf 2023669) (lf 8191246184813662093372) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397525) (lf 1116976280136253464) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916265447573) (lf 8855446078252865290324) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007707) (lf 7305649321597894688782) (lf 1007707) (lf 1007707)) (lf 1024117))) (node (node (node (lf 89070240841860) (lf 3227913) (lf 89070240841860) (lf 89070240841860)) (node (lf 1351843) (lf 8264852997332330070040) (lf 1351843) (lf 1351843)) (node (lf 33538661785629) (lf 1112497969947000858) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099005867797004452) (lf 6493992588950267789338) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 97317584773257) (lf 3375433) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318121824393) (lf 9150593952646429409308) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744829) (lf 122052099571763) (lf 141300197744829) (lf 141300197744829)) (node (lf 1639378441600843820) (lf 792723699739787300) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 2214797321) (lf 3441023) (lf 2214797321) (lf 2214797321)) (node (lf 131404458745999) (lf 9372080988917983051816) (lf 131404458745999) (lf 131404458745999)) (node (lf 102157552558725185994768402) (lf 8781388844198808289288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131109) (lf 1153030364848586822) (lf 8121131109) (lf 8121131109))) (node (node (lf 17044242358287) (lf 1134992877669023772) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515671) (lf 9150666050922397696102) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 9445579720543152078862) (lf 69825498701911) (lf 69825498701911)) (lf 141304358985919))) (node (node (node (lf 4764803079) (lf 3424537) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044227608580) (lf 8855446045267516456984) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557073053) (lf 846775147242684452) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266394310) (lf 8191246166121964421146) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3195229) (lf 10403111059) (lf 10403111059)) (node (lf 8560118005452542083208) (lf 9150593953745941037086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602264933595545760) (lf 1071984262045827123) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203773452463) (lf 999889283538616356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673631771) (lf 1008892084880957468) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849709) (lf 8855473077860397006892) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839052823) (lf 8191246156226359771144) (lf 5839052823) (lf 5839052823)) (lf 2023543)) (node (node (lf 122606352326799) (lf 963864887921655852) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120639541) (lf 846775145363636232) (lf 8120639541) (lf 8120639541)) (node (lf 123160269340830) (lf 6493947549655459119124) (lf 123160269340830) (lf 123160269340830)) (lf 70927023841377))) (node (node (node (lf 84122371432583) (lf 3375401) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 8855193845887406506012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341791) (lf 891811144321777712) (lf 4228341791) (lf 4228341791)) (node (lf 7584161833) (lf 8560027928508030550048) (lf 7584161833) (lf 7584161833))) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 9371756729744811786280) (lf 4094042157) (lf 4094042157)) (node (lf 126458200121478) (lf 6493920521460625080328) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584161873) (lf 891809488611885104) (lf 7584161873) (lf 7584161873))) (node (node (lf 1946378261) (lf 864793387533336634) (lf 1946378261) (lf 1946378261)) (node (lf 1466419) (lf 9298276008120105762874) (lf 1466419) (lf 1466419)) (node (lf 991319) (lf 8559955861018387841038) (lf 991319) (lf 991319)) (lf 1121531563521933496)) (node (node (lf 53330676293663) (lf 1116994971833925690) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405299277976) (lf 1112473779885522958) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 794657) (lf 8560027921910960783380) (lf 794657) (lf 794657)) (lf 70926620958785)))) (node (node (node (node (lf 286727) (lf 9482770506746634698944) (lf 286727) (lf 286727)) (node (lf 123705863905425) (lf 1135043455203901560) (lf 123705863905425) (lf 123705863905425)) (node (lf 33539064504365) (lf 98416223453204) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258211) (lf 1071938082557263892) (lf 7047258211) (lf 7047258211))) (node (node (lf 1216014783430647814) (lf 3522875) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 57727649128485) (lf 8264979100320919928860) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738221944865) (lf 1071960077420576828) (lf 35738221944865) (lf 35738221944865)) (node (lf 1007723) (lf 999887084515360800) (lf 1007723) (lf 1007723))) (node (node (lf 10671546503) (lf 3539315) (lf 10671546503) (lf 10671546503)) (node (lf 12819243183) (lf 9150548923247225389096) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 7305631303900850290696) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 999902477678149692) (lf 2007219) (lf 2007219))) (node (node (lf 87971467575444) (lf 756690508969213980) (lf 87971467575444) (lf 87971467575444)) (node (lf 6936804533563976614036) (lf 9150593984532266614870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510305309) (lf 8781388847497343172622) (lf 6510305309) (lf 6510305309)) (lf 140754468946164))) (node (node (node (lf 2483101701) (lf 3260685) (lf 2483101701) (lf 2483101701)) (node (lf 1859747) (lf 7084306412609045069848) (lf 1859747) (lf 1859747)) (node (lf 95507501207548606221221916) (lf 135800021450778) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 108203214782563847118798886) (lf 8560027925209495666714) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96767761850510) (lf 3293515) (lf 96767761850510) (lf 96767761850510)) (node (lf 97318121808009) (lf 9150666010240467468316) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 127550328799283) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856897071) (lf 9445525689442251440164) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84122774184073) (lf 85771571191836) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416622125) (lf 8855247897879028072492) (lf 35737416622125) (lf 35737416622125)) (node (lf 117661972979858) (lf 792708306576998408) (lf 117661972979858) (lf 117661972979858)) (node (lf 8389566517) (lf 8781695123058330501190) (lf 8389566517) (lf 8389566517))) (node (node (lf 52231030431759) (lf 1008893187614048286) (lf 52231030431759) (lf 52231030431759)) (node (lf 1466519) (lf 9372081032898448162936) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 8781541969884674048014) (lf 69825498701855) (lf 69825498701855)) (lf 140204578824415))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9597689991) (lf 9597689991)) (node (lf 125905692565667) (lf 9298239960631389061144) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905906333) (lf 1112497970618089508) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870067985174806694) (lf 999883785980477466) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801155093) (lf 3342685) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550791341) (lf 7084324435803647606824) (lf 12550791341) (lf 12550791341)) (node (lf 581699) (lf 5903597689503081414664) (lf 581699) (lf 581699)) (node (lf 1144046262788341934) (lf 8560289139485441769508) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 102815008792731) (lf 1080950779504255006) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766697) (lf 9372062976718496792620) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 999873890375827464) (lf 122609976533143) (lf 122609976533143)) (lf 2040055)) (node (node (lf 122606218076303) (lf 1116987275252531244) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639529) (lf 74772159815688) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 8781343814799604269076) (lf 1843297) (lf 1843297)) (lf 70927023808577))) (node (node (node (lf 92919001325701) (lf 3522863) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436131) (lf 6420241642551826022428) (lf 3154436131) (lf 3154436131)) (node (lf 8523341855) (lf 96765009854512) (lf 8523341855) (lf 8523341855)) (node (lf 136904835916005) (lf 792721500716531744) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117110136316053) (lf 3260781) (lf 117110136316053) (lf 117110136316053)) (node (lf 368677) (lf 8264979106917989695528) (lf 368677) (lf 368677)) (node (lf 5436399625) (lf 8191020976244990836744) (lf 5436399625) (lf 5436399625)) (node (lf 7583965233) (lf 9445624775231123537968) (lf 7583965233) (lf 7583965233))) (node (node (lf 237595) (lf 963886874261880899) (lf 237595) (lf 237595)) (node (lf 417811) (lf 8855446067257749012544) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 6493947546356924235790) (lf 8120967253) (lf 8120967253)) (lf 8389615675)) (node (node (lf 10625756950164884652056) (lf 1008911879311720512) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11585104750433446281242) (lf 846775145766289422) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8657838161) (lf 7305703368091958116372) (lf 8657838161) (lf 8657838161)) (lf 141304359002337)))) (node (node (node (node (lf 548899) (lf 3195139) (lf 548899) (lf 548899)) (node (lf 8265006124671624773784) (lf 6346382606463792283672) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570860077) (lf 1071955127537877012) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 9445804903823055896596) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908614) (lf 3375425) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 57728186064937) (lf 8855301932278463594524) (lf 57728186064937) (lf 57728186064937)) (node (lf 70922862469153) (lf 108859637760070) (lf 70922862469153) (lf 70922862469153)) (node (lf 8389484645) (lf 8560289137286418513952) (lf 8389484645) (lf 8389484645))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 131404458762415) (lf 8486529186987256873000) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 8781370829800298774536) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 8560289152679581302844) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 837755302262030364) (lf 1302559) (lf 1302559)) (node (lf 9002857884217955877012) (lf 9298240000213807661152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402653) (lf 8191147080333092323342) (lf 8389402653) (lf 8389402653)) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3211535) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 8265006119719660945432) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 891811143248035872) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608643271) (lf 7305703371390492999706) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1543675923) (lf 3260753) (lf 1543675923) (lf 1543675923)) (node (lf 128104447385737) (lf 9372062967922403770396) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728433) (lf 130849266335795) (lf 141300197728433) (lf 141300197728433)) (node (lf 110621361578709332567834670) (lf 8560136017098110894116) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101715094446217) (lf 131951059927107) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 8855301941074556616748) (lf 35737416605737) (lf 35737416605737)) (node (lf 958549) (lf 9445525674049088651272) (lf 958549) (lf 958549)) (node (lf 16712114389) (lf 1071978764487606352) (lf 16712114389) (lf 16712114389))) (node (node (lf 86441664369572064459407374) (lf 783718703803252776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1368215) (lf 806222407751811080) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 1071934784022380558) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099734106334))) (node (node (node (lf 10134610055) (lf 3211553) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 8855148809891132719132) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 135800692539428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7584161895) (lf 8560289133987883630618) (lf 7584161895) (lf 7584161895))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11678351522) (lf 9297933724652820332584) (lf 11678351522) (lf 11678351522)) (node (lf 15302557828) (lf 7305550239107557474312) (lf 15302557828) (lf 15302557828)) (node (lf 8657969263) (lf 9445777891021384646692) (lf 8657969263) (lf 8657969263))) (node (node (lf 86871888846994) (lf 1116985074618228776) (lf 86871888846994) (lf 86871888846994)) (node (lf 132503030833297) (lf 9150593962542034059310) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 8560289124092278980616) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2039929)) (node (node (lf 7010483411371519295630) (lf 1008901983707070510) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622745) (lf 999897532694511624) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 720657309608706068) (lf 6510338081) (lf 6510338081)) (lf 70926889590897))) (node (node (node (lf 756683911430455428) (lf 3326257) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342766215) (lf 8264916049926136627228) (lf 11342766215) (lf 11342766215)) (node (lf 17114341567) (lf 1071953475719815216) (lf 17114341567) (lf 17114341567)) (node (lf 136904835915945) (lf 9445525687243228184608) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230220957885309074) (lf 3211631) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12684992677) (lf 7822284270745919422504) (lf 12684992677) (lf 12684992677)) (node (lf 860241) (lf 6051225685288554807304) (lf 860241) (lf 860241)) (node (lf 132507192074417) (lf 1153018270220681264) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214830101) (lf 702645114417414168) (lf 2214830101) (lf 2214830101)) (node (lf 1466515) (lf 9150666030031676768320) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 9445426598155821203470) (lf 8120868889) (lf 8120868889)) (lf 16980598971)) (node (node (lf 106113677910173) (lf 1144019868133081152) (lf 106113677910173) (lf 106113677910173)) (node (lf 12685107355) (lf 78070694699022) (lf 12685107355) (lf 12685107355)) (node (lf 17181712606) (lf 8781442893991406600212) (lf 17181712606) (lf 17181712606)) (lf 141304224751857)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 8855139800492854706200) (lf 1335331) (lf 1335331)) (node (lf 68723839311925) (lf 806241100657721370) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789605) (lf 7305631313796454940698) (lf 15369789605) (lf 15369789605))) (node (node (lf 95668115988614) (lf 3522881) (lf 95668115988614) (lf 95668115988614)) (node (lf 89464347826477860678582280) (lf 8855392004271011168284) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268019740704) (lf 1044943977214443590) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8389533741) (lf 9445777888822361391136) (lf 8389533741) (lf 8389533741))) (node (node (lf 2214797333) (lf 3416479) (lf 2214797333) (lf 2214797333)) (node (lf 12819226767) (lf 9150620980841263448104) (lf 12819226767) (lf 12819226767)) (node (lf 7449731087) (lf 7305649318299359805448) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 9445804925813288452156) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165851) (lf 1008892088102420508) (lf 52229017165851) (lf 52229017165851)) (node (lf 93696104730989123072213014) (lf 9372081019704308629600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489042972) (lf 7305757407988951777294) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 115457138711704186634616894))) (node (node (node (lf 1220741) (lf 3178773) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 9150539907251877609496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399599773) (lf 87968916832288) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407143526599) (lf 9445525683944693301274) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570256915) (lf 3277139) (lf 5570256915) (lf 5570256915)) (node (lf 128105521160329) (lf 9297933719155262193694) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197695649) (lf 140746078945331) (lf 141300197695649) (lf 141300197695649)) (node (lf 110621361574202983892762670) (lf 8191246171619522560036) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 828746454143238280) (lf 711654507528044572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11216124826914795126824) (lf 8855401020266358947884) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416725) (lf 8560136001704948105224) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 1153052355081388112) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326811) (lf 1080956279210246184) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515577) (lf 806232303356608520) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 9445732842930482954254) (lf 140202833862871) (lf 140202833862871)) (lf 9408965512754617893054))) (node (node (node (lf 13356032135) (lf 3457315) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 6862945485923151052828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 1071955128611618852) (lf 4362592303) (lf 4362592303)) (node (lf 8121032805) (lf 6936714450018637217824) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516071190675) (lf 3424613) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417261) (lf 7084360464600666636328) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 8781289765007005958152) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856913457) (lf 8191201142220318539824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 1008900880973979692) (lf 1286173) (lf 1286173)) (node (lf 8855234388183685070992) (lf 9298023803242437673012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839167513) (lf 9445804897225986129928) (lf 5839167513) (lf 5839167513)) (lf 141303956185273)) (node (node (lf 8191210140627843072142) (lf 1080962876280012852) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711688377) (lf 1071955126732570632) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 6936714443421567451156) (lf 70925010329681) (lf 70925010329681)) (lf 70926889525313))) (node (node (node (lf 17985404932) (lf 3359031) (lf 17985404932) (lf 17985404932)) (node (lf 11745419399) (lf 9371720694350722990108) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 891816085010481203) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664621465828) (lf 8560136014899087638560) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2080579607) (lf 3375473) (lf 2080579607) (lf 2080579607)) (node (lf 26941189316623) (lf 9298023796645367906344) (lf 26941189316623) (lf 26941189316623)) (node (lf 1477237857751449608) (lf 693629114774667272) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 132507124957360) (lf 8781695110963702595632) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 4093878293) (lf 864774701003046936) (lf 4093878293) (lf 4093878293)) (node (lf 33538661720085) (lf 9372062987713613070400) (lf 33538661720085) (lf 33538661720085)) (node (lf 991257) (lf 720654011073822734) (lf 991257) (lf 991257)) (lf 1024123)) (node (node (lf 123705863954577) (lf 1026943870007279712) (lf 123705863954577) (lf 123705863954577)) (node (lf 16845889723) (lf 1044933529370951694) (lf 16845889723) (lf 16845889723)) (node (lf 17181712544) (lf 8781496937186935144468) (lf 17181712544) (lf 17181712544)) (lf 141304224555201))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171700960) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 1080989264559079524) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738222026797) (lf 846775146168942612) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 9445624759837960749076) (lf 15504007331) (lf 15504007331))) (node (node (lf 25840603750407) (lf 3359035) (lf 25840603750407) (lf 25840603750407)) (node (lf 26940786663461) (lf 7084360458003596869660) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356162593) (lf 135802303152188) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117024664621449384) (lf 8560181050895361425440) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14429659287) (lf 3391859) (lf 14429659287) (lf 14429659287)) (node (lf 11142328850567662002214) (lf 9150539916047970631720) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 876635) (lf 6051252706886319079432) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 8560181066288524214332) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638235) (lf 1134990678645768216) (lf 103914654638235) (lf 103914654638235)) (node (lf 101716973625493) (lf 9150593983432754987092) (lf 101716973625493) (lf 101716973625493)) (node (lf 745499) (lf 738668409583337486) (lf 745499) (lf 745499)) (lf 1024061))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 6346436649659320827928) (lf 15235063971) (lf 15235063971)) (node (lf 68723570810925) (lf 84667764465690) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 7305649328194964455450) (lf 1892455) (lf 1892455))) (node (node (lf 792721505079378056) (lf 3162443) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 128104984289447) (lf 9298167905236374257692) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691323553) (lf 122057803939920) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441198141484) (lf 8191147092427720228900) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 3825410057) (lf 3506559) (lf 3825410057) (lf 3825410057)) (node (lf 8781505959783715618958) (lf 8855220876281263800364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 9445471630853560107016) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 8560289158177139441734) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870927) (lf 1144000076923781148) (lf 34636696870927) (lf 34636696870927)) (node (lf 2023609) (lf 9298276037806919712880) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 891790796914212878) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887647))) (node (node (node (lf 1543626759) (lf 3162395) (lf 1543626759) (lf 1543626759)) (node (lf 95119098552483) (lf 9150593950447406153752) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472877) (lf 891802890870874148) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870068535266394278) (lf 8560181047596826542106) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161240211) (lf 3244381) (lf 14161240211) (lf 14161240211)) (node (lf 8560118009301034123400) (lf 9298275992726942973982) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595480224) (lf 1071984266676387944) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139654084813030) (lf 1044925280483409956) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 10404368998033204142098) (lf 1035913683047833628) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97318524493969) (lf 9150666019036560490540) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641470535) (lf 8560181037701221892104) (lf 52232641470535) (lf 52232641470535)) (lf 991351)) (node (node (lf 122608365609119) (lf 1008900884195442732) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362543145) (lf 891787497708085256) (lf 4362543145) (lf 4362543145)) (node (lf 139653010940062) (lf 6936669407425293664276) (lf 139653010940062) (lf 139653010940062)) (lf 70927023841345))) (node (node (node (lf 92918464454791) (lf 3424553) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526040113757855876) (lf 9150341751067296202780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 1112497971423395888) (lf 8523341883) (lf 8523341883)) (node (lf 8121032745) (lf 8781388857392947822624) (lf 8121032745) (lf 8121032745))) (node (node (lf 117108525703317) (lf 3309929) (lf 117108525703317) (lf 117108525703317)) (node (lf 401453) (lf 7084387486198430908456) (lf 401453) (lf 401453)) (node (lf 126458200121478) (lf 6936642379230459625480) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584161841) (lf 8191246178216592326704) (lf 7584161841) (lf 7584161841))) (node (node (lf 33537051025429) (lf 1026926274868174912) (lf 33537051025429) (lf 33537051025429)) (node (lf 434227) (lf 8265105220901695832128) (lf 434227) (lf 434227)) (node (lf 712729) (lf 8781316789903305113614) (lf 712729) (lf 712729)) (lf 1153058410315186360)) (node (node (lf 53330676293661) (lf 1144016569598197818) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531963) (lf 806232303759261710) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 8781388850795878055956) (lf 8657838161) (lf 8657838161)) (lf 70926084087873)))) (node (node (node (node (lf 548871) (lf 9482770504547611443392) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 1144050654458658936) (lf 123708011454609) (lf 123708011454609)) (node (lf 33539064504349) (lf 81371847065620) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778806309) (lf 1153002877057892372) (lf 6778806309) (lf 6778806309))) (node (node (lf 1216014783430770703) (lf 3277117) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31338833158153) (lf 9150422815860589019164) (lf 31338833158153) (lf 31338833158153)) (node (lf 70922862567473) (lf 1153024870713393212) (lf 70922862567473) (lf 70922862567473)) (node (lf 7584178277) (lf 1044923081460154400) (lf 7584178277) (lf 7584178277))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 11879702671) (lf 8855446054063609479208) (lf 11879702671) (lf 11879702671)) (node (lf 7449747535) (lf 720650712538939400) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 1044938474622943292) (lf 2056439) (lf 2056439))) (node (node (lf 103364831715482) (lf 774704907478728732) (lf 103364831715482) (lf 103364831715482)) (node (lf 9002857885867424759972) (lf 9150666042126304673878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389353557) (lf 6936768483318561112078) (lf 8389353557) (lf 8389353557)) (lf 140754468946108))) (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 1351717) (lf 8855211858086892765208) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899919622172) (lf 1071941381091909658) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 108203214755541699262988326) (lf 8781388854094412939290) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 792721505079378056) (lf 3342667) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 128104984289445) (lf 9298239962830412316700) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115557171361) (lf 127555362160720) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574767) (lf 7305757420083579682852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88520954929289) (lf 94567664214060) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622121) (lf 9297969755648862617644) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 8191147077034557440008) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 9445777909713082318918) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572614550798358) (lf 1116979578671136798) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564839) (lf 98418102820912) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 9445624756539425865742) (lf 69825364451359) (lf 69825364451359)) (lf 140204578824383))) (node (node (node (lf 10134560903) (lf 3440927) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436579) (lf 6346391615862070296604) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 90165322604580) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1908841) (lf 1044919782925271066) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550774947) (lf 8264916056523206393896) (lf 12550774947) (lf 12550774947)) (node (lf 680003) (lf 6051171642093026263048) (lf 680003) (lf 680003)) (node (lf 139654017630382) (lf 8781650068370359042084) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 102814874558611) (lf 810740296400142376) (lf 102814874558611) (lf 102814874558611)) (node (lf 97318390276241) (lf 9372080991117006307372) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568553951430) (lf 1044909887320621064) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089207)) (node (node (lf 122608365592731) (lf 1135001673762045996) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639513) (lf 98415418146824) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 6051252713483388846100) (lf 794719) (lf 794719)) (lf 70927023743073))) (node (node (node (lf 92919001391241) (lf 3178801) (lf 92919001391241) (lf 92919001391241)) (node (lf 6912598055) (lf 6641602571436743295004) (lf 6912598055) (lf 6912598055)) (node (lf 12953575611) (lf 135801497845808) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659625) (lf 8191147090228696973344) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117110136348821) (lf 3309933) (lf 117110136348821) (lf 117110136348821)) (node (lf 499757) (lf 9150422822457658785832) (lf 499757) (lf 499757)) (node (lf 860231) (lf 8559955857719852957704) (lf 860231) (lf 860231)) (node (lf 70926083956785) (lf 999895880608383024) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 4093878299) (lf 1080987063388209219) (lf 4093878299) (lf 4093878299)) (node (lf 1482931) (lf 9150593972437638709312) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 7305604285601620901902) (lf 6510256153) (lf 6510256153)) (lf 8523833435)) (node (node (lf 10625756967207516225564) (lf 1080969473349779520) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819341499) (lf 891811142040076302) (lf 12819341499) (lf 12819341499)) (node (lf 6510223393) (lf 792714903646765076) (lf 6510223393) (lf 6510223393)) (lf 141304358969585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 7084252369413516525592) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860061) (lf 1153019920830693396) (lf 68723570860061) (lf 68723570860061)) (node (lf 13134604255219359170596) (lf 6051252716781923729434) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 86871083442310) (lf 3408193) (lf 86871083442310) (lf 86871083442310)) (node (lf 57727649128457) (lf 9150449837458353291292) (lf 57727649128457) (lf 57727649128457)) (node (lf 96718788228421268288241712) (lf 135802974240838) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8389484589) (lf 8781650066171335786528) (lf 8389484589) (lf 8389484589))) (node (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (node (lf 131403519221903) (lf 8855464068462118993960) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 9445453616455050592264) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 8781650081564498575420) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454295) (lf 864776900026302492) (lf 18144022454295) (lf 18144022454295)) (node (lf 516153) (lf 9372026976508780085344) (lf 516153) (lf 516153)) (node (lf 8389304349) (lf 8560081961807954444302) (lf 8389304349) (lf 8389304349)) (lf 70927023726687))) (node (node (node (lf 11074084997) (lf 3260687) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 7896161310237346398232) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 1112497970349654048) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407277777095) (lf 792718202181648410) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3293521) (lf 1812111379) (lf 1812111379)) (node (lf 101716705222793) (lf 9372080982320913285148) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728417) (lf 130853897093200) (lf 141300197728417) (lf 141300197728417)) (node (lf 110620845065368920025317422) (lf 8781496945983028166692) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715631349897) (lf 810731500307120152) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446953) (lf 9150449846254446313516) (lf 62126769446953) (lf 62126769446953)) (node (lf 696341) (lf 7305757404690416893960) (lf 696341) (lf 696341)) (node (lf 16712114357) (lf 1153043558988234832) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615255) (lf 864783497096069160) (lf 88521357615255) (lf 88521357615255)) (node (lf 2023591) (lf 806225706286743560) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664186910) (lf 1152999578523009038) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 9445881521099734106302))) (node (node (node (lf 11208351879) (lf 3277089) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 9150296715071022415900) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 1044933530847346724) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121032807) (lf 8781650062872800903194) (lf 8121032807) (lf 8121032807))) (node (node (lf 83418980840616371454885892) (lf 3342687) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12483674284) (lf 9371720700947792756776) (lf 12483674284) (lf 12483674284)) (node (lf 1630279) (lf 639585919246123016) (lf 1630279) (lf 1630279)) (node (lf 7584211025) (lf 9445804912619148918820) (lf 7584211025) (lf 7584211025))) (node (node (lf 102265185861787) (lf 1134999473396146216) (lf 102265185861787) (lf 102265185861787)) (node (lf 106114751733905) (lf 9298167915131978907694) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510272597) (lf 8781650052977196253192) (lf 6510272597) (lf 6510272597)) (lf 8658034793)) (node (node (lf 8191075032088930599054) (lf 1080959577745129518) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711622837) (lf 1044933528968298504) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 8560009907512451268628) (lf 6510338129) (lf 6510338129)) (lf 70926889590881))) (node (node (node (lf 756688309476966532) (lf 3375413) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15503532199) (lf 8855211860285916020764) (lf 15503532199) (lf 15503532199)) (node (lf 12819325103) (lf 1071955129416925232) (lf 12819325103) (lf 12819325103)) (node (lf 132506789388457) (lf 7305757417884556427296) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915728511141) (lf 7896071247040891846696) (lf 103915728511141) (lf 103915728511141)) (node (lf 663561) (lf 6493947543058389352456) (lf 663561) (lf 663561)) (node (lf 141303419363505) (lf 8560289146082511536176) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 4093911069) (lf 756688309945958424) (lf 4093911069) (lf 4093911069)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 991329) (lf 6493974567954688507918) (lf 991329) (lf 991329)) (lf 17114816699)) (node (node (lf 88521357598865) (lf 1008923973939626070) (lf 88521357598865) (lf 88521357598865)) (node (lf 16845873339) (lf 98415820800014) (lf 16845873339) (lf 16845873339)) (node (lf 15101313184) (lf 9445525680646158417940) (lf 15101313184) (lf 15101313184)) (lf 141304224751841)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 9297861658262689251352) (lf 6644080675) (lf 6644080675)) (node (lf 35738221912093) (lf 846775146571595802) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 720660608143589402) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992841) (lf 3547567) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318121824421) (lf 8265105201110486532124) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228420168508112928) (lf 1112516664597741638) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8389435437) (lf 9445804910420125663264) (lf 8389435437) (lf 8389435437))) (node (node (lf 31337759285257) (lf 3359103) (lf 31337759285257) (lf 31337759285257)) (node (lf 16040583343) (lf 9150666016837537234984) (lf 16040583343) (lf 16040583343)) (node (lf 7583965263) (lf 738665111048454152) (lf 7583965263) (lf 7583965263)) (node (lf 1728691) (lf 999907975236288582) (lf 1728691) (lf 1728691))) (node (node (lf 18144022421519) (lf 1026906486611935260) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515699) (lf 8855473108646722584676) (lf 1515699) (lf 1515699)) (node (lf 1567320846086340636) (lf 846754800640425998) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 115457138711701987074490430))) (node (node (node (lf 1351813) (lf 3227925) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044227608610) (lf 8265105198911463276568) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100906021037) (lf 135800424103968) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407143526567) (lf 7305757414586021543962) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10134659219) (lf 3342675) (lf 10134659219) (lf 10134659219)) (node (lf 6789194545579406164104) (lf 9371720695450234617886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197630113) (lf 140749501890640) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203907735783) (lf 8560181053094384680996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 828750302635278472) (lf 774704902311346204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11216124835161333678124) (lf 8855446056262632734764) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134154714497172) (lf 8781496930589865377800) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443547861) (lf 8781695136252470034526) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357582479) (lf 810742500590780460) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543157) (lf 806234502379896840) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 8781695092272004923406) (lf 123710025162911) (lf 123710025162911)) (lf 2105473))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 7084306414808068325404) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 1112519960850972708) (lf 4362592287) (lf 4362592287)) (node (lf 7047258153) (lf 7305649331493499338784) (lf 7047258153) (lf 7047258153))) (node (node (lf 117108257235091) (lf 3457381) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 8264952085320225423400) (lf 3288703013) (lf 3288703013)) (node (lf 15436792007) (lf 5682263782215928414216) (lf 15436792007) (lf 15436792007)) (node (lf 70926084202577) (lf 8560136023695180660784) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 18143888236565) (lf 1080958476085649452) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855301943827497320592) (lf 8855446060660679245876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794711) (lf 6051198666989325418510) (lf 794711) (lf 794711)) (lf 1153058410315284712)) (node (node (lf 8191210140077751713934) (lf 1144013271063314484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416524441) (lf 1112519958971924488) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 7305649324896429572116) (lf 53332689952801) (lf 53332689952801)) (lf 70926889394241))) (node (node (node (lf 17985536004) (lf 3408183) (lf 17985536004) (lf 17985536004)) (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 1112497972228702268) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052579048063144) (lf 8781496943784004911136) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2080563219) (lf 3441009) (lf 2080563219) (lf 2080563219)) (node (lf 34637904994319) (lf 9371810772940340330536) (lf 34637904994319) (lf 34637904994319)) (node (lf 745551) (lf 8191047997842755108872) (lf 745551) (lf 745551)) (node (lf 140753663541424) (lf 9445777897618454413360) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 237589) (lf 954846693550620696) (lf 237589) (lf 237589)) (node (lf 93091568025198314593337380) (lf 9372081002112122585152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900407449786155032) (lf 8560009904213916385294) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1056893)) (node (node (lf 88521223381137) (lf 1080987065535823968) (lf 88521223381137) (lf 88521223381137)) (node (lf 16845856923) (lf 1071955127135223822) (lf 16845856923) (lf 16845856923)) (node (lf 6913040483) (lf 9445579723841686962196) (lf 6913040483) (lf 6913040483)) (lf 141303956250849))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171700928) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 1117024658647875696) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026781) (lf 1112497969544347668) (lf 35738222026781) (lf 35738222026781)) (node (lf 126459139874978) (lf 999880487445594132) (lf 126459139874978) (lf 126459139874978))) (node (node (lf 1215997190170861574) (lf 3391803) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 22542605918217) (lf 9297969746852769595420) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862583857) (lf 1044938479656304700) (lf 70922862583857) (lf 70922862583857)) (node (lf 909419) (lf 8781541979780278698016) (lf 909419) (lf 909419))) (node (node (lf 10671546515) (lf 3424627) (lf 10671546515) (lf 10671546515)) (node (lf 91277957943850287122137102) (lf 9371900844932887904296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1486246157188972610) (lf 6493974564656153624584) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2007267) (lf 8781541995173441486908) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186389) (lf 1143997877900525592) (lf 103914386186389) (lf 103914386186389)) (node (lf 103915996881045) (lf 9150666041026793046100) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087579) (lf 8191093037137563779086) (lf 6376087579) (lf 6376087579)) (lf 141304224768189))) (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 68723570810909) (lf 98416626106394) (lf 68723570810909) (lf 68723570810909)) (node (lf 61029942616135) (lf 738675006653104154) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 87970662170760) (lf 3195211) (lf 87970662170760) (lf 87970662170760)) (node (lf 128104447402121) (lf 9371954881531346681884) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744817) (lf 122053777408080) (lf 141300197744817) (lf 141300197744817)) (node (lf 1639378441600794668) (lf 8560081973902582349860) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 84626873552489231146975240) (lf 3539327) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 6936768480020026228744) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 8781650087062056714310) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915343) (lf 756691608480841758) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564851) (lf 9372063014101892137072) (lf 1564851) (lf 1564851)) (node (lf 69825498701903) (lf 8191246159524894654478) (lf 69825498701903) (lf 69825498701903)) (lf 141304358887615))) (node (node (node (lf 2617368583) (lf 3195163) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063587) (lf 9298167903037351002136) (lf 99517145063587) (lf 99517145063587)) (node (lf 103915996946589) (lf 891811143516471332) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076843046387410583718) (lf 8781541976481743814682) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7748434236364146507923) (lf 3277149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560118009301034107016) (lf 6641602578033813061672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933327044768) (lf 5460875831733246869512) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131957436235950) (lf 1071946878650286116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10404369013426501156891) (lf 1080949679992627228) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106114751783057) (lf 9298239971626505338924) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976631495) (lf 8781541966586139164680) (lf 122609976631495) (lf 122609976631495)) (lf 1040503)) (node (node (lf 87421577519247) (lf 1026915282704957484) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362543129) (lf 891811141637423112) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621446814) (lf 7305604288900155785236) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023808625))) (node (node (node (lf 92919001325703) (lf 3359023) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154452519) (lf 9297915703657241051164) (lf 3154452519) (lf 3154452519)) (node (lf 4228243487) (lf 96762392371248) (lf 4228243487) (lf 4228243487)) (node (lf 108807751488355205487820840) (lf 6936768493214165762080) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 99516071190661) (lf 3178861) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094009381) (lf 7822257249148155150376) (lf 4094009381) (lf 4094009381)) (node (lf 663623) (lf 7305577260705321746440) (lf 663623) (lf 663623)) (node (lf 8657969233) (lf 8560181059691454447664) (lf 8657969233) (lf 8657969233))) (node (node (lf 1946378261) (lf 1080969471201927232) (lf 1946378261) (lf 1946378261)) (node (lf 483379) (lf 8855401031261475225664) (lf 483379) (lf 483379)) (node (lf 8120885273) (lf 9445399576558056931342) (lf 8120885273) (lf 8120885273)) (lf 2056315)) (node (node (lf 53330676293657) (lf 954868683783176256) (lf 53330676293657) (lf 53330676293657)) (node (lf 11585104751533025091634) (lf 806234502782550030) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510223393) (lf 9445471637450629873684) (lf 6510223393) (lf 6510223393)) (lf 141304359002361)))) (node (node (node (node (lf 286739) (lf 9482761497348356702400) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 1144052853481914492) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860085) (lf 135799618797588) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 8781650059574266019860) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961593105864873598982) (lf 3309885) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 57727112224777) (lf 9297996768450533867548) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862567457) (lf 108857020432435) (lf 70922862567457) (lf 70922862567457)) (node (lf 8389533803) (lf 1071944679627030560) (lf 8389533803) (lf 8389533803))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 16040468655) (lf 9150593959243499175976) (lf 16040468655) (lf 16040468655)) (node (lf 5436465167) (lf 8191075019440519381000) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 1071960072789819452) (lf 2023635) (lf 2023635))) (node (node (lf 103364630364308) (lf 783712106733486108) (lf 103364630364308) (lf 103364630364308)) (node (lf 9002857885867424759956) (lf 9298194964217533874272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389353501) (lf 7305703364793423233038) (lf 8389353501) (lf 8389353501)) (lf 139105000128700))) (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 8264925054926368129048) (lf 29139809902627) (lf 29139809902627)) (node (lf 95509714816837451367415836) (lf 738678303241830432) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 108203214782563297027211302) (lf 9445471640749164757018) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96767761850504) (lf 3178833) (lf 96767761850504) (lf 96767761850504)) (node (lf 101716168319113) (lf 9372026939125384740892) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728441) (lf 127551335628880) (lf 141300197728441) (lf 141300197728441)) (node (lf 69826438291535) (lf 846766895268331556) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88520954912905) (lf 105562780491840) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 7084387488397454164012) (lf 62125695688745) (lf 62125695688745)) (node (lf 696403) (lf 8560081958509419560968) (lf 696403) (lf 696403)) (node (lf 16980582645) (lf 9445804931310846591046) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550798350) (lf 1144001176435408926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564823) (lf 16576544819) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 999877188910710798) (lf 69825364418591) (lf 69825364418591)) (lf 140204578693311))) (node (node (node (lf 11208302727) (lf 3490079) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 7822131141761518780444) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 98417297195044) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7047274597) (lf 1071941381092147226) (lf 7047274597) (lf 7047274597))) (node (node (lf 83418980732527781374738436) (lf 3211615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550791331) (lf 8855211866882985787432) (lf 12550791331) (lf 12550791331)) (node (lf 811075) (lf 6493893499862860808200) (lf 811075) (lf 811075)) (node (lf 1974385) (lf 9445732855025110859812) (lf 1974385) (lf 1974385))) (node (node (lf 102815008776339) (lf 864783491928686632) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030833321) (lf 8265006131814288850990) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951382) (lf 1071931485487497224) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023655)) (node (node (lf 122606218043535) (lf 1144008873016803372) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526453) (lf 74774777298952) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 6936696429023057936404) (lf 6510338129) (lf 6510338129)) (lf 70927023743041))) (node (node (node (lf 6198790635083801870468) (lf 3211569) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766243) (lf 6862963500321660567580) (lf 11342766243) (lf 11342766243)) (node (lf 12953575599) (lf 999897535378866224) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803303) (lf 8560081971703559094304) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 9297996775047603634216) (lf 11879686309) (lf 11879686309)) (node (lf 581641) (lf 8781316786604770230280) (lf 581641) (lf 581641)) (node (lf 111225898279995991730552880) (lf 1044931877553176624) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2214830101) (lf 1117015860944044099) (lf 2214830101) (lf 2214830101)) (node (lf 1532083) (lf 9298167925027583557696) (lf 1532083) (lf 1532083)) (node (lf 991317) (lf 693632413309550606) (lf 991317) (lf 991317)) (lf 8523833403)) (node (node (lf 10625756967207516209176) (lf 1116998270368809024) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 105016045559963) (lf 891790799531458574) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838113) (lf 8191147083631627206676) (lf 8657838113) (lf 8657838113)) (lf 141304358904033)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 7822122132363240767512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977645) (lf 738675004706947098) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241507) (lf 6493974574551758274586) (lf 15638241507) (lf 15638241507))) (node (node (lf 95667176464518) (lf 3440961) (lf 95667176464518) (lf 95667176464518)) (node (lf 89464347826477860678582308) (lf 9298023790048298139676) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96718788228421268288241696) (lf 999907980940656710) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389533797) (lf 9445732852826087604256) (lf 8389533797) (lf 8389533797))) (node (node (lf 1677910025) (lf 3187075) (lf 1677910025) (lf 1677910025)) (node (lf 11745419407) (lf 9150611973642008690728) (lf 11745419407) (lf 11745419407)) (node (lf 7449862223) (lf 6493992579054663139336) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 8781695117560772362300) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 954848892573876252) (lf 18144022454287) (lf 18144022454287)) (node (lf 466983) (lf 9298276029010826690656) (lf 466983) (lf 466983)) (node (lf 1567320846489043028) (lf 8781442890692871716878) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 115457138711704186634747998))) (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 8265096191712208519192) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665325) (lf 87966299349024) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777063) (lf 8191147086930162090010) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5570207763) (lf 3342673) (lf 5570207763) (lf 5570207763)) (node (lf 128105521225897) (lf 9297915704756752678942) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115288670369) (lf 130849870561360) (lf 106115288670369) (lf 106115288670369)) (node (lf 110621361578709332567638062) (lf 9445579732637779984420) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 720660063086346376) (lf 1008889885857701912) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11215908654132681343016) (lf 9298023798844391161900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7852433429) (lf 846751502105542664) (lf 7852433429) (lf 7852433429)) (node (lf 16980549861) (lf 1071984262045827152) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615247) (lf 963862688898400296) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023575) (lf 806229004821676040) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 8560289127390813863950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881521099733975230))) (node (node (node (lf 13355835527) (lf 3326241) (lf 13355835527) (lf 13355835527)) (node (lf 125905424130181) (lf 6420223628153316507676) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 1112516662316040228) (lf 1564735) (lf 1564735)) (node (lf 7047274537) (lf 8781695098869074690074) (lf 7047274537) (lf 7047274537))) (node (node (lf 83418980840616371656237060) (lf 3514795) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12483657890) (lf 8264925063722461151272) (lf 12483657890) (lf 12483657890)) (node (lf 6912925767) (lf 8190993954647226564616) (lf 6912925767) (lf 6912925767)) (node (lf 7584210993) (lf 7305757426680649449520) (lf 7584210993) (lf 7584210993))) (node (node (lf 102265051635858) (lf 810742495423397932) (lf 102265051635858) (lf 102265051635858)) (node (lf 7084346957107568115856) (lf 7084387492795500675124) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 712789) (lf 8781695088973470040072) (lf 712789) (lf 712789)) (lf 113643749955258445950943288)) (node (node (lf 8191210140627843104918) (lf 837768496401563700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526441) (lf 1112516660436992008) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 8781370836397368541204) (lf 8657838175) (lf 8657838175)) (lf 70926889590849))) (node (node (node (lf 756688309946753158) (lf 3391797) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11745419427) (lf 9150359765465805717532) (lf 11745419427) (lf 11745419427)) (node (lf 12819325087) (lf 1153019922709741616) (lf 12819325087) (lf 12819325087)) (node (lf 136904835899561) (lf 846764696245076000) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103365905588388) (lf 8265006128515753967656) (lf 103365905588388) (lf 103365905588388)) (node (lf 7047094281) (lf 6936669400828223897608) (lf 7047094281) (lf 7047094281)) (node (lf 141303419314353) (lf 8781650074967428808752) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 270365) (lf 774702708455473176) (lf 270365) (lf 270365)) (node (lf 33538930286629) (lf 9372026958916594040896) (lf 33538930286629) (lf 33538930286629)) (node (lf 794649) (lf 6936696425724523053070) (lf 794649) (lf 794649)) (lf 139654890217658)) (node (node (lf 123705863954585) (lf 1080981567977685078) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001394393243) (lf 78073312182286) (lf 138001394393243) (lf 138001394393243)) (node (lf 140752589668512) (lf 7305757411287486660628) (lf 140752589668512) (lf 140752589668512)) (lf 141304224686305)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 10699552943005363372067) (lf 6198817661073102192664) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 68723839311917) (lf 891811142845382682) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241445) (lf 8560009910810986151962) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015049) (lf 3162439) (lf 97316511015049) (lf 97316511015049)) (node (lf 92919941079177) (lf 8855401011470265925660) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421873) (lf 1071965570347876403) (lf 106115691421873) (lf 106115691421873)) (node (lf 1639378441600843876) (lf 6936768495413189017636) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 1677893641) (lf 3383707) (lf 1677893641) (lf 1677893641)) (node (lf 16040452239) (lf 9298275998224501112872) (lf 16040452239) (lf 16040452239)) (node (lf 7584096337) (lf 8191093033839028895752) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056518695862450) (lf 1044943972181082182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121423) (lf 1080949682140479516) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564857) (lf 9150621013826612281444) (lf 1564857) (lf 1564857)) (node (lf 1567320846488993820) (lf 8560136005003482988558) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 141304358985967))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 8855401009271242670104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021021) (lf 1071944679626792992) (lf 139100906021021) (lf 139100906021021)) (node (lf 127008828350631) (lf 846761397710192666) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403094675) (lf 3227993) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123428) (lf 8855401012569777553438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7121298999747529801888) (lf 140746079264848) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192058031) (lf 8781541981979301953572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828750302635262088) (lf 810733699330375708) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11216124835161333661736) (lf 9298167914032467279916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 9445579717244617195528) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 9445804944504986124382) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326807) (lf 837764098355052588) (lf 122606352326807) (lf 122606352326807)) (node (lf 3825639465) (lf 806241099449761800) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 9445777878926756741134) (lf 140202699579551) (lf 140202699579551)) (lf 70927023841401))) (node (node (node (lf 2751668233) (lf 3227941) (lf 2751668233) (lf 2751668233)) (node (lf 8412490009117514285188) (lf 8264898035527627112476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 846775148047990832) (lf 8523358271) (lf 8523358271)) (node (lf 8121098345) (lf 738678305187987488) (lf 8121098345) (lf 8121098345))) (node (node (lf 117108525670547) (lf 3408231) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703013) (lf 9150395800859894513704) (lf 3288703013) (lf 3288703013)) (node (lf 14362927238) (lf 5903624711100845686792) (lf 14362927238) (lf 14362927238)) (node (lf 62129856716849) (lf 8781496952580097933360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830107) (lf 1116987273641484332) (lf 2214830107) (lf 2214830107)) (node (lf 8855301943827497287824) (lf 9298023806540972556346) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120967255) (lf 7305577264003856629774) (lf 8120967255) (lf 8120967255)) (lf 9445854497302812360888)) (node (node (lf 1318945) (lf 1008908580776837178) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 1153019920025387016) (lf 16711622825) (lf 16711622825)) (node (lf 794705) (lf 738671708118220820) (lf 794705) (lf 794705)) (lf 70926621089889))) (node (node (node (lf 17985536028) (lf 3424567) (lf 17985536028) (lf 17985536028)) (node (lf 15503515783) (lf 7822203199355556839452) (lf 15503515783) (lf 15503515783)) (node (lf 17114325151) (lf 103359462211635) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110461608) (lf 9445579730438756728864) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 61026184060943) (lf 7896161319033439420456) (lf 61026184060943) (lf 61026184060943)) (node (lf 876623) (lf 8559982879317617229832) (lf 876623) (lf 876623)) (node (lf 140753663492272) (lf 9445804919216218685488) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 4093878293) (lf 1008889889079164952) (lf 4093878293) (lf 4093878293)) (node (lf 93091568025198314593337364) (lf 8265105231896812109908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778331) (lf 8781370833098833657870) (lf 778331) (lf 778331)) (lf 8658067517)) (node (node (lf 106113677893785) (lf 1117015862554853472) (lf 106113677893785) (lf 106113677893785)) (node (lf 9224227824150620029082) (lf 1153019920428040206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106993846205060452603936802) (lf 891794095449096212) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141303956250817))))))
set_option maxRecDepth 524288 in
private def p41447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6425f508f8ba2166a260c3d70981423609983b8a11713f47f850898a6a1672843c28b0c2208fa841c52d0b3941a647a888ca0cb187c1305061912220ba721c4ff0a1e143483990651c86366c35188ed11a620b4287850b1b4e41a46bc81bb1ada3fbe0b4807e9c8741940c9850b09fa3fbc0e181b71e0641848418e42a0930c7c16c801f012d3fbe83281930a1e1434839850b09fe41247818e7503961a8c71e84fd02be3fba824d0490a163a0c830906991d623d44639068a10b1bc483ec79f0d91215647a8854a093412424590650326143c286907302ea01fc83e8826a0c70f94822c2d9208a0b52824d065032613f48319049210705a47f750819232230a83fc6f10d9141f648c88530bda07b283cc16d0bbe166a834c4fd20f14196287850d20e641a428584ff20ea3c0c78490650d4623ac47a88c720fa39d42f885c4a0fb13f42f3859b02b605840b98e3d11ca37da81fc5f1207d41ee18f8098a0f3179c83750778132026c02580aea0eb13fc25d5073a0e60b8c6cd507385b60b8c78382df1d5a41c618f8fc0a0df05e42cd506989fe143c83484bb1b3541a627f86a311d2246443784f520d241ac25d8d34a0d7012c04e8094a0d341ac0259069013541b6013905ca0d70c9c057809920d30be419e848d092639d2833c17500fd419678487a51e0d418627f90611e05418e27f8e7520c30b8c351505f804e01f282ec4ff205d416e3a8874d0b9141663a8874d0b81415e1118022a0ab0ea438d8644a0a71bcc3635051855e01d2827c0a1209b0c5404b504b8386407a824c1c30396386a823c15f202602d47f6484991ea2122822c22305ed410e37a86c8a083088c16c503f8f4a171281ec03700e940ee3c387890e3d40e61458f9ca06f3fec24b50358de240ce31a86c4a0630bcc111825e9fdf239c476891711a621144168feea05f408c03e502d8b3a40ae30490298a5a134a813c2f506ad12ee3c282ed03021a8c7ab807e895312a425d83b8a04b0dcc1b88022a0473d5c3515021851208ea7cdc027052a3e6a80fc31f0135407618f809690e3234c438501b836e054a80cc5df0bc2173479a50179ea2138280ac2bb026601d2809c02d02de01ea808c07300e20f7409c500f837a07041dc500d805a402e0408f570d41402646988eca00f00f4269500587ba04f2801c1090a9d3f363a684791f991ede3a687b69fb70db407183d3071d20c60c4853c903f20c448b881e83bb0e8c1cf81dc915b22b428348b7905e224445b4823921a208a48ecfdb1239400648c88e89f9f3f3c1bf4f8187c23e027ffc0e502710fa61b383e89ffb0e8c1cf81d29ff7224c7fcc91f12393fde7e784948ebf1d2c1ef875e9feb161c0d381449fe70ebc2634ff1816a05127f7c07b000605127f6c1451fd73d6c4124fe98a4a154243cc91510f1221648f8884903321e41f3881911113f9e0b58cf09fcb09d43234fe383b20dfa7f0c74b0cee1d7a7efc471098d3f7623e86c69edf0a5c1cd8f6f10c50dfe1b2837e9fb7247c4874fd99ee20dfa7ebc89712272454489439386da0e4a488c36d079e0e3a0ecc877122107560ea83af03b13f560f58fd3904e371648c8852913705ac6e2481b9036226a421c9151085238e47f88e292071d2c39a83d50ebd207640e89030e013f4630086469f9f225443bc91b10ed3f363ba87b690f7207443d839a90cb225c48a88649b8305dc6e04fcb8ee21c7a7e4c63707713f1e08883b89f8b0dbc3a687750e3d0e361b6838c87230db41c84fc38ed60f9e1b383e69f83088c169483f84420a023c8c8f5107d0e2e1b6838a8f1b1e44382878c9f7f297456d840d15c93ef61e483c315b53eee3a881050a4a153a7dcc74b0e6228ea7dbc7370f1e3ed638986229f5b1d2c7d64fb38e721e3a7d8c45b09363ebe1cd8f6f11252bfe3a58afe89931d3c13c86050c8904fe38287150a7904de09f83a3026d1316264839f09893eb61ef87330ec53eae5b88b950fc22e627d4cb73174a1f145d34fa78376239605f8152897312e425383b8902f205c4724869860e0e6c434891510fd1d963a583df0ec93e961eb83dd042d3e8e1ee8b0b820a04f2163c2750c910b0616083a1058d28ee1ef8762946f28dc51d8a410aaa2912584c3e10ec92bfe1f087628ad715ac5858b0f0aaa2c122b5c56b16121564580456b8abe15ac57f4a37946a28f42ac8a36946b157c2b58a349f4309f430086449f3f1cc43ae4f9d805e0b747cdc07d1f330cec7cbc827123221ba7cac095012e01cc038810d08f60f747a84f93861e1b1a7c8c59b1f1f20ac7c6c8f5118d3e2e09780ee90c3234c4304f8987de06e40a84f8780923e1617f808a9f0709bc15f4f55805e3d5403e4f818e5e1d827bfc30d012d3df600f801b057201ca7bdc07300e23de61ee82be9eef246c482489f922e227a7bac6d70d413dce1be8f71873621d47b7c91f10f53db615580729ed7007c7b4c63509c13d9e08c81ea9ecb01240454f63856601ca7b0c8251ebf245c4184f5d825a0ee27adc91710893d66423891910653d5e47688d310593d5611f885f9052243442f4f538c221a827a8c74f04ea0ee27a7c4790eea0ffa12bc24904ae008a7a6c05109c13d2e1ec81ff02713d2613e864a9e8f09d43224f4583fa06427a1c1050a9d3d0615b82a5077109461de84030929091612282510045) (ReplayFast.packedGroup 6 0x187438f507b85de41d61868fc0a0931e5435b422f845e03327bbc6110d4d3d3e25e86f705720d7c03b8073026a0c2c5104ddb8d0e0be435a4abd896e288255dc03904bd28860268a2095731294189835e949b189433f4a21809e0ee2476c6870d6d223611185a8905f00b40178dda904f13b47864079857201de03b801700f116a618782d28b4f1e142cd451d8246178c0f740438086147430586cf1e02144c78786e91e2214448938f0a84cb0e6c3808f7710f9010e305888d0dd6010c88e85110dd23cd2021c60b111a1bac7d286cf20ea010c13285111922169c0db90488b4f182c44686eb1f4a010c83d4265a0f606dc367911a80871e1483a860b111a1bac7d282e30d9e0c9c021851119221b9478f8265012207c40db81f91e9e390487790aa84cb13fc288809d1a82009c03e882d11a623b43528609105e2244465888f192a324427e90a70302166c2ce85a70b52099487782f7063e0fe41f2809b085e005c02a805306ea4314410c2b10771099655d8a4d157a07f40c1879f144237fc3c780cb0e762ae2021d075013a1e14305888d0dd63e9478e8d4b008613fc171809d1a96009c03e882d11a623b43528609104e2464410882f1122232c447832709fa06042cd859d22560a0c19a8289086210b4761837507ca43bc12ec2650036097288fc0550642025a855c16914e20cc453550a7992242aa83ac60b111a1bac3c29075214d446e65290499e9e4122872c7370f1d41d62888e8b02f20b8c27e907521c9429e375878505c613f478e8e810ba605e42cd88c7a266231a839c1c707713d3e7a790bc9f4b429c28885131e652236305907303863e9488e8509111a0264289831f22413e964469073038602540298055013244b418f85f10c161b3c88d8513196a32e43728f370b8a17c425482170f521e841dc90af1f4a0f843c787070e6e3d2433e50738c1641cc88e888d0f0a142488f848b064e13143c689f0a0e7182c367912720e5448e0c6898ca0e744b430590732235438e15d83b8a0e7144c3c282e31d1e05e427e907521c5220e1cd889d11052236305832720e60274891878d223a1424289818122421e14171912f226243bc1f2842d111a44ce47a882b00fd44c653c8203166d44be284878509fa0cd42468d5100fe009c021882f104e224448c88cb1042166c2ce912b8ada0182891d073013a182c367912d2256449c891509b9016426c406512b8d9e44aa896c60b0d9e1424895d127223541ce30586cf064e41cc88e85090a26447c890848b05c605e426288d70396063453890ef222a42f2839c60b0d9e41cc893c7a52179211e48c8846a0e7449c8394dc58772015418b809a9187371446151298d0a1a0c300864aa24f144c28482e31d1e05e43c2832709fe13f405790e3105a20bc4698891006e23b44659125a05a1a92839c51d0f0a182c74081790106446c354907309fa01fc83ac82f1122232c83a451d8a3a182a891c51309de353a890c6e91e75447e3748e90a23b1ba43758f22a2371b5c3758f20a23317842cd51118396444270cc17702d6386288bc919104d44561b78f4ea22715b42ce511182a6443e00e8094a21b1e14351510b804e0a5403e8f97067d44267cb833ca20f0c6c1dc51058f4e0c8c36450f788e243dc0ed43ff86de11dc1ff50ab863e42aa881c28b047d440638986470d9943fe4f989eb0f9227ba87ec5e90b3543ee1b783fea1f30c7c16950f7874612fa2a8c7510aa143d6245833ca0eb178c2cd4e4382d605f471f88e51bf1182e72190750c16142428a8d9d0a223c2c0e1906b108943ce11182d691c3245447050f18a6a382a439c89110e543ae292871e908b13bc69b460b9c86142483a8e7702ee390c284907505ca144c7878c7f0a223c2c28a8d9d19060c9c27f84fd00fe20b441288d3122e23b442286a30d421c9c8758193039638fc0a2814701760f943b5818d0efa3c443d290ef14f629d43cb86f112423c3448d860b120943be17b831f208124164828700a0ff1e9483f50ed803e097a859c31f216543ae19388d7863e41da427c8d7109d43a62778d4aa1cf0be40c99076a1cb144428490671d15438e289850920ce3a3a870c6090d4142ae04d86c9003e42aa86fc52d0bc6166286ec1012021436e0cd90d98bb2435e09181eaa1ab1664869d081116143462798f04a173072c47248e991d224644584e43a172390c3be8f091e02142c781850f0a1a41cc27f84fd21a2172c2f88e7502ee01fc416882f11a6224447688cb0d421664304852d0a6a134c01d8df6a1a342e4780850d0a163c0c721877d1e12143c6cd8f0720e60c9c85b84ff09fa39d42f3817700fe20b441788d3112223b446586a10b321824296900709a60bdc01d819114e5433e0898216a19b0ebc25f50cb905621540f750c98236033a863c90d107943161118260a187211448b8850a183007c16850bf87c20ee285ec31f0d91215e4488856a17713d46a14fe98ea23fa285cc7851c8542de0e1903ea16b122c0f650b385b242c600f809aa15f12a41dc875b101d42b605880d4a1573d3c16c50a9867a07b417c81930135429e8528f210a2e3c72852c50d0a163c9a721ce4320ea3c02851c22b05b142863d885c4a13f00d409a82af00f142763d286c8a1371cbc3c7509984460b4284bc22304b54256831842ca1272bbc2018ae0a123)) (q (ReplayFast.packedGroup 6 0x17c4788877d22d314d42cf4fdb8b0a02d40a4462982b60804102862922ce44c4040802f1fb544c61758fdb9d5e0aac03b462982b6172c7878687105a209441590091eb63e3431486a30efa3c442f88f0b0afe21f42cc80110a6a3fd46fc81831c7d18a6412820504020bac75786291e023f6c028909f806a45b27edc2eb1d5e0b6c4128f5f040a081c69b804101160be41ab82ad09f23c32314c2eb1d5e0b6c10282071e1e1a1c265887d0b0a15fc71f8f0b030617c484f88450df20aac1b042119e1e18a47808fdb22d208446408c8505b60bac75782232262459c0b5817d1c7e37e405f803902a2008c1fc805900b60ee48a684b7042545a67878687105a2094414900911ee208c8b486a10d4618243bc877d1e2212f410a82130146044c69b802700820184141865d1e1a1bdc33f880b0c4a1e4c358516985d63abc11182db226234dc0208f5f22d13f6e78786291e02056c8b59167014601447ed8081004a00b40178df91d5e45c6097916d855601ba8b5c15b1e1e18a478086871902321441688251052402447b8823218e45ac35086a30e4e1df43bd8f11097a45b40518051042e044c096812f026a37e40168535019e004443e857f1e1617143c987a90d6e1ac415183b905f218941138280a2db3d7c0ad8c7f190634dc8aa80270082022c180830322de38fc0c1916ca2df3d6c2c2887d099e004426681490e02222c1f3516d82b631fc6418df90a6a047c06b8061019e08dc1df837d01fa3dc28b5c8251ebe0b6c1758fdb1d5e34dc02091698116459617c8fc08c5318a48b291690423417c69b80a30422085409784bd1bf23c443c6817d0efa1784552516985b60bac75782232262390c8b35131814600d41558211042a097c12d812f22614596314804909961a1c4168825201223dc44f887d0b0a15fc71f8f0b02a6459405f86271bf23c340be909f0d461df42c48f110dee2a82314cc81190a056c314916701463f6c0408025005a00bc6fc8eaf025e0aac8b44fdb8146320464282db05d63abc01a82ab0446096c12f873f1fb645a610b806f157b129455e51679a6e2b06013807a8c53056c02484cb064e1a1c0ef8c7f190620b4412900911ee227c43e85850b0616042bf8e3f1e16060c6fc91650c52189c786909f201a1a8c393877d0b121c04788881b097a1bdc5b58ac108ba126284fc2eb1d5e0ab442280a3006a427c89c51658d6213643c9853f0b8d458e18f8f0ea2c30f4c1dc515f8c6a1b1a8aec193038a06e47858e3f22b7161c46e5159820204d423d915786120ee28aacd3722a7010404451518146083c55e806ea29f0b9482f488d85b60bac4468eaea29b04a409883b8a2970be4822514981420c5404c51478082022a8a2c057203944b6787906b1a6e0c7c04d910180ae13bc78050a580ae026a836c0bf01e1415631b8280a02b01f4000808aa00720947af882d11ee1a1c17f8a35011602342d6800d10f93fb617f8f649f4b069c7fa8f958012022251ac68705fe1ada48fc2db06c1246e02b8f68923301dc151c2a3056a0ee248bc0570129245636782db05d60b947578ed9044616a478786d30da23c4478684bd055a0d641b082f9061a028c6ce807b1a6e243602088251ebe022a485c05122592426282868702923c3c483c3e5216524160508099012a0c5402b8f0f0a263c0247fc30d013523d60258f9491e31c3488048dd805a3fb246dc2e520d9236601990148eaf15e451a462d8e9218b2317c7490c5d18ae3a4862a8e8b1d143ab479b8e8e1e6a3cec7470f391e5e3a387968f331d1c3cc44d9899613621f5c36707d50df61b2837c84a3116412848d39f4a227628490a491172274445486b913a21aa455c9151155216e48a885a9123245446d48419122210241cc8911071220648c8880802b246400a485d9232217210fc8ff043d233647f88dc917f246c48248139236204a443c91b110d219e48f88668bff234c2ff488f91a6223a453c8f5114d20564868814917b243445f48a5922e229243ec91710f9204648b88109177245c47848b9922e2332380c90b0e0122ae48387009153242438045ff91b217fa291c8bd0a45229e45d8522914b22e429145079152141a440c8a70a0d21fe455850690fb2294283439b91020e6a42dc87f0735216643e839a843f216c10f481390b2087a00ac8130029205640a80149023204400a4f658a2a3d927c0c74b1f013f963a78fe49fc314a48014fd187be3f827dec74f1fa10f2e1e58fbc96131d2c5844f9f8e963e7a51dc74b14753e863a78fa0858f1d3c16347b38e9a1eca3ddc74d0f751ed63a687b48ec71d2c3b1475d8e961d723dcc74d0f71031e1b980c68ec31d2c3b0438f86da0e3a323c74f0c8d3d263a78f488c971d3c32546438e9e190a7a3c74f1e8d19163a786448c931d3c3244f438ea23d0a2a6c7510a99153e3a8854e8aa71d442a947118e2241527dcc6771f71450e050830d036e02628a0c0a1227f015c7bf48d191ea23427f6c163016a3fb4040513d81463db602880351ed944ee1778fc0a273320416d822304be096c39f838ea26f0ee4098838501dd44d6177825ea26718cc38f51318e7e2442897c2ad04bd44b601a9056a2570ad415181b9224306d41dc511d8146014488dc12f006601c241ec90d107a033a855c311077123de46988f6a0eb0b6c83a50a78c2e) (q (ReplayFast.packedGroup 6 0x20b480480850b9602dc0a6c6a3023b14142cd40b7810a172c1038ed905ca20ac7c6882511723d7c416887120c206ac354808303be31fc641877d0ef61e0c78885451c8617c417e88170b323c2c6fc852f016e1a2445f89210f32155c2d84085840e3b64172882b1f1a20a441188251eb63d7c4168871201206ac0ef8c7f190602140a686a30a0a166c2ce852d0a061ef42a282f9208a0f941498033025e047471f8523830641b2149ced905ca020c69b80a9004e01041498f0d0de228244cf8773030643ec88a846d2135140e2f08f10829b02141038ed905ca20947ad8f5f105a21c40d581df18fe320c3be8f110a8a390c17c9045029a0de60c188e4829b0f9471f811d828e069c31440b79db20b9463f8c83115a45bc2658e3f1e02060c05f893d12560bdc48580a8810b081c76c82e510563e3441690091bf202143518505211102166fc802d040e3b641728829104620947ad8f5f105a218443890610356077c63f8c830efa1dec3c18f111c86047428186890d260de42a282f9208a0f947ed8e3f029a0ff41fc903f1e16021475782f714ea0b4c378821b22063c32042c2fd05f60be401b8c81190a148c00e80b10186031405b808514a2087e30d86210e3d02de1168c8118fe320c6428089102a06a4409821f10b222a41dd80b707723c0414f8641107d1516046808b06760cf4023804508ba0f147d78496829b00b401b81ab1c86081c76c82e5104a3d7c416886120c241141fc814d207e3c2c2918eaf05ee0b4c10d801f047e0a0c1458f0d0de227240fe903c8a47320463f8c83190a088c48580231e0200fc5108f65016e02241dd82fb05fa1c040d4888286f31df47888ed905ca020c69b80a906f2010414982f71e1a1bc44e440b78a62151405b852286f33b640418d37015201041498f0d0de2187c5024293a2160a5424190cf00c104760d5877d1e22390c3c1877b1bf200b41038ed905ca20a441188251ebe20b480490610d5231fc64186a1115a132c267800d099a022404588bf11520be417d82fd1242237c466862f22de1e648228e3f023a251c4a286bd129104762658f01001a133c6fc8ed918fe320c0a6903f1e1606a442c83bb023a08b41bc82f70716255a08eceaf0c2a242c1498d37023a0182103c1ab1222081a394c53b01e1199e398866b0c02188a103c88d12960c3c34586890a0a0c9c4158f8d03be31fc64182070cce172c2cc859b0e521df478884bd0dea2a045298a9308ce1264297881b0e01199e333902d22f9199e446894b061e14144158f8d1bf2205c3339119014645e478582150b36174425e8f10840f22344a5830f22763abc017850510563e344128f5b105a21848bf81831c7e40b42e58205040e166c3be86931e221bd42f8835f1e160a0c7fa800f047d40b6446894b061e14144158f8d105a40248c3803322f240b43535187911a20ac7c688251ebe20b48049155034e3c2c8c186a70b3a182429691858076134a8c1c7790efa3c4425e86f523031e94405517f911a252c187850510563e346fc88170cce4464785917922f717342cd51798146320464287790efa3c4425e86f51016085c1af87a722eb04b4151466790563e34446894b0a0a37e440b8d370cce446478548178b9645da333c30f22763abc282888d10563e344168817201213bc78086670b361a9c2e886111e223c3437a915e8ccf0c3c89d8eaf0ef21df43498f11097a1bd440786c70ea6189431a8f0d051e199a88cc82b1f1a40fc788877d2231259e31284d892970c9c416900920c2077c63f8c830d421a8c393877d0ef63c4425e86f51c8622b426784cd1296259c380845d10361262721c57f0c5340fc78541ab9e1e1a1c0d581930c52390c76c82e505fe01f403f808d000e20cc80088810b1f163c3514e438c52064c3438c81190a390c0b5817d1c7e37e40dd81b9036a02fc785857f22da417c69b80a3025e24628b6c15b190232141758eaf0072088c89b8023007e016c0448f011066132c4405137807244da721c6290d0e459c051915911ce390c35080810c120094016802f1bf23abc09782ab00de007c89a51598326400c8a88e3e8c53064c3438c7f190620943148f5f1db245548a88e3f02d6400a8a8c0a3190232140dd81b9036a3c2c151857f10fa132c7809139806e44c60288072a0073d6c2c2916d0289390e05186871902321416d82eb1d5e00d4155822304be182434f877d1e2212f4898915906ad06ae7878c7f190606ac76c82e50c5224ee03f891182b6390a314c2ff05ca1a1c41688252006402443888f71ebe1a8c19d833d146a1ad4045808d0efa1dec134845d078a1e6c022821190b6248a0d5cf0f042218a40d58e43190232148b380a312220204012802d005e37e4757812f055624ea488c0a3190232141758eaf006a0aac488812f1277083c252915092230bac757822305b600d412f825b0e7e44e44888135041d06ae193868703be31fc641882d104a40248ba86a10d461c9c3be877b1e2212f42f88f0b0afe21f426784cd0e02206c721893b128206ac24c5175905a23dc343917505f21adc721882b1f1a172c3438c7f190645e46fc917b22fb239471f517b90563e34412858522e616642cd876b08ca1ca48b751798b9645ac785857f22ef14d42cc517585d63abc16d8fc0a2e73d6c2c2814922db004443e516b8b96) (ReplayFast.packedGroup 6 0x3e3441690091b3a1acc042829111523c044a0886b0d4a24c429689110b3924c6304892f1e1a18448038eae925f3da400b84d290d72094359882b1f1a36744548f01128221f40038013105a218404282910d2e24bc4358d36925f014401b8f691e1a1b9476c80a300e60a0c155823f1d5d21ae0428697104a1acc4158f8d1b3a250443e8f5f052201748a3915508ce21ac76c80a90dca24b44988f0d0c3e0bda435cc8318fe1334267877b0f061c0440d886b0efa3c4435481df064e12f424c892f12b20d344a78a4d84ce0c124a0c5851c8638fc78883790efa37e40be85e122d122a6359882510563e3444f882d2012021414886cf0996012443e85850afe390c71f8f0b1e221df437086e90d4a3c3476c860906f237e40be916b09de170c69b853f0572293426c46b3810a3c3c36b8ed91152021478786d71db21b4478682910d66417c1038d371bf2245605182b90d7704bc03b46b3922220b48048d9d010a3c3c36b8ed90da63c4425e86d11e1a1a1c14886cf122a1acc3528609128234dc02882b911b63c0417c86ba9283005c4158f8d0d9e13bc780894112c740a42ce494180b2016c00e85850afe38fc78590630be217142e187e709b619ea359c829117a209436b8ed90da63c4425e86d11e1a1a1c3678c7f19061de43bd87830d66250469b805101463c042658a5310f9250671f801d104a3d7c8308ed91e2212f436781df190231fc6418c85228e13bc1818f0100b6016483188ad099e1334380888b10360fac24c8963128224bc1fc8205215d418e6408c850afe056478583f90be242ba48ac82d2012021478786d71db21b4c78884bd0da23c3434382910d9e320464289150d4a18248318d3701460ae446d82f90d763c0403b84e1026a04b431c830b07711aee412882d11ee132c43e857f1e1617c42e28793149a1aea831c82b1f1a1b3c2778f0120c6167429684d3007614d46fc5063990232142bf8f0b0be217142e1854b0f523d0427086850c721f9c85749159b3a021478786d71db21b4c3688f0d0d0e1a5c3bd8783122a34dc816c0a315030ae401b807294a71de42bf85890b1a3c2c2f885c3101e085c29f89658ea6044c2be49158ef220947af90611db23c4425e86cf03be31fc6419147060613bc7808915115a133c26687011036138424c8941125e2594102866b101d24563bc8c81190a15fc78585f10b8a170c40787a10a8e1d6438f863309c1236e05182b906bd1ace4129003034a45ba148c6cf05b60bac17280b71d5e3b6478786d30da23c4478684bd055a0d840518d37004e244448a4085810a367441f829109fa1acc0e181b71e1638fc28b851102d63c3c780805700fe06dc71f8193104a3d6c0a3831f209e418a359c291010a36744828ed90c16015c04d9163052202146ce89051db241ac69b88db0efa3c4428b8f0b0be2182c02b809b05f220fc82f882d09fe23dc2e287930d66294631284e092af125c4438894852302146ce883f0522064c0e181b71e1638fc2bf816b1296209403f483f85ca20fc76c494b82d63d6c80181470d0e0f94787831f05b2411400f904e852302146ce88a91db20b94148820720be37e469b89498096027488d4291810a3674148912c928b1bc488283b90eb60ac434249278d9a171c448c6250c2b14fc26c4291905a40246ce88a91db20b940ef86870d461a843be878320d634dc14882f9124e026a148c82d11ee21c435b86b51f360cec19e85fd05220a2422f8497112e224430a49279b3a41ac8808d3691bf160445548a9814222a2466c0a1004a009c0178d371d5e012c8b848a9861a0262446c05705f2026a41fc2eb20ea3aba042c08509fa13fc28d85150a323c3c7808f0b016e20fc4468193037638fc0b5807f104a3d7c7ad8147028a0f94004914b010d223628d8f0f016e24ec27f851b1e1e146478580b7105a4024351877d110740fc788483f816e06ac35188ef20c2081c82f8df9223a34da0d5c77d230617c47884085990232140d580b7010a02ec103905f1bf234dc019807d00fe00bc0ad816b1d5e38fc0dc81b5017e44dc02788178442008a349d05f1a6e028c1038df9025e00cc0c98c81190a02040008003005e3abc155806f003a042c02786931c7e06e40c191368d2716140a28849106a023c314c2f9227502ee0c98c81190a20b4412882b10c23d7c7ad8f8d22aa18a46fc8033025e02ec046808905f200fc82283e50d2638fc0b588138b0a051a349c183017e0ff407880ef00461d04115862f8a721c7a05dc1931ebe455409780331902321405180bb02b605ac71f81bb037206d4151806f14420c3c25b85450be6086205dc1931ebe4554051812f00663d6c05b8c81190a456428286890d160c3c89d8eaf005e02ec71f81b9036a060c05f82a301e215142968f110efa167205dc30f18fe320c0a3814507ca003c00480bb05b2023c00f846100de0f9c14182b9111208fc786860f115518a60c988251ebe45544158f8d1eb620b443080b702fa00b43148ed9011a022417c800b007e0124780904507ca3f6c71f814f12163abc7b490871e1918a605b915d02fa064c6408c850146456428288dd1c7e0c3c0dd81b51e160a8c2a28f110efa423a2a2c4bd0dea0d7a042c1ab016e021449d42939116249a103c17d005a020205bc2e5111a3b62042c911040e3b64172882b1f1a)))) (q (q (ReplayFast.packedGroup 6 0x459c78581a1239a1aea8b3cc81190a137c27081590a9609e41fc83b8856b00cc099807100ea0ad40554c83810a39dc0bb807b1056215441490c70bc637e408d81eb0326474263fc82b1f1a21544128f5b108a021473b85e302ee38fc0c68585032e411c0a2859903d637e4058852d022600cc0784845810a39dc2f1817704d63c040418d37014e459c013804102462094414882b23923d7c41188551f1a3c2c030851d03d613e422e819d1e1a211404584fd0a36166c787877d1c863c42422c483078a0a0c0428e770bc631fc64182f904ce0cb443d8ed911260d7c24a86f70efa1e342fd8a0084d7021473b8177108a09ac0168df9005e3abc28a8049000624c471f91dd017e020c0ab91db104d477605f8037190232141fc83fd0446008c5108133055e0e1486280f50a72087a498c585032e24c40a2426b810a39dc0bb88450bc6012428a91b500f613b471f882510523d7c8638f650112064c0ce819f23a202fc47281591e1a021473b817700f620ac7c68083190232148ed83f904d614b407280ed0b3e1df478891dd009a013c51082bb0eb601dc1f184b90155477601b903d00e20ae4055426b810a39dc0bb8eaf07f20bac01b8f0d017e01ec41688610106320463f8c83190a134c304861d23ba09ac14dc133144109ae02e80f506ea0e34120824307760aec135887b00ee218c05583270535477605f8c81190a008c46c838d07f203d409582270771476e01b861f0566401c07280ed23b247028e8c0851cee05dc0c891d11bf1476600f8260a3af21ec431829aa3ab1b2433486cca3a71e942fd51d182a602c4864c5352191473e2b491cd8ae207aa8e5c193011147260d085d9238f46dc8e2c1eb10aa20d28e1d1c1044204cc8df51c1806a01c403a82ab015546fe09583b8a37b016c1dc51b78a3246da8ddc197211602228dcc0b5019d46de0d08088a36b012428a819702be46ce0448f6100f544d61119134a3631e4441551af85ba01f28d6c58502d605228d5c22b0c0d45f639a917c80f3028c03c51a987ae0afa8d3c30905a5469605f91a381de091c01151a18ee60ffa8cfc5270a7946760e1906aa3370274025901ca3330f441c65197844e008a8cac0bf1215464e07780f10e820e328c8c0b502c63fd28c7c2f90c4a1b1a8c6d0611159462e18f82d8a3132204467518787fa055a8c1c519228d207e05b881f00c1457628c915ca2ff08943198606a2fb0f543b05179818214aa8b8c02104bd03e605f905681e703e400c80f29577088c55d516f836e026a8b6c16b22d714b435d51698142452418a911f038206f48078f41096e0d7a8b1c1b706f145760d38088a2b33d847b24a53806e294a8aac2a300dd4546419911700fd452e4128080a25b203c40691198ee21eea885c09703e2026a881c4790eea1eea471c6010c890e6e471839aa2030b4c17c833aa19f14942a740b78a3602da844c0b1029141d62c28148a0db15fc2cc4f5d826a3d7235dc57f0d75418e830807aa06b11d487d4925909e24943cd4fd98bc2167a721c7a52069294e0288070929702d40b38144928b0ee44a0c1070216008a49dcf5f011124c642488350111247e141833a92231df437486a6920b007403848cd8c6a1372441c3c7092e03ec7d7486b85f2022a41fc73d0c451aee2e685988d67014401146938efa1ba435142919f76137a0d5c0cf0aee166205dca2100dd02de0208f84810b021405d82910d263c3c05b8d9d03863c2c2888f0100ae413c76c86e51ed23c3205bc6931e1e02dc0c984ff09fa1b3c28a85191e023c2c0dd8e3f02d601fc41281ab1ebe3d6c76c81450dd21b940048f111e1a021c3d2863505f21b2a349c5170a363c2c0e18d9c852302ec04282911e1e02dc49d808501760a4478786931b3a452476c86e50086246c786469385223c3c27f84fd0a2a14647808f0b0d263b6448881aa8d271ba444141ab90563e344169009016e06ac352859d0a5a24c2148c6d70a363b644828d9c819705ac03f40bb852202dc05d82071bf2032c04286cf1902321482f807f1a6e056c0b58033025e38fc0dc81b5017e1a4c76c86e51e1a01f40178eaf056644dc02780748d2704bc01982a3014601bc51084b7061e0d7a05dc2910196064c41280bb0d650a4606580851e1e1b5c76c8291104a1a4c6ce883f036e081c71f8df902d6233404046939e1e0a4441280850dae3b643698f11097a1b4478686870196064c3678c81190a1a4c0b5817d1c7e37e40dd81b9036a02fc7858f410afe45b482f8d3701461aea349d1670d26028c15c891e8523021436b8ed90d0e032c0c98f5f05224554359cd9d038606dc7858e3f0afe252a148d15922a205ac71f40cb810a320464286b30196452476c86e90dca3c44786831f0136007c029805505a60bdc30f89448197021414880cb1275140e05184bd041d032e6ce86b3010a20b44128829105621847af88231f1a21ac488868f0d1a1414367859b0b3a032c69b85cd1e16250478685031db21ba478887a50d921b1417c86351eca3c02281c30f01460ae42a2850292831b3c37086e51e223b64454c7a50e5b0c3c3644467897a028c10b40cb85221b3c63f8c8300ba009c020914722aa0be423386c90d8e13bc78086351e1a1b843728f111db21e9489d8f0b1d5e06a41478243047e01841e0872d04d6032c7ec486b9056) (q (ReplayFast.packedGroup 6 0x26c26f87930b73064c29f85b8a40301ec03f80070d361a549008520916720ac459807f0d361482348c8c111963e3483088b300f601fc29080070d2221f293cc2e50dae1a8a93bc0b524de49d62bb80cea4e706dc0dd8d890a323b2a938cf95028949be0be924324db3e3c2cc526ba1663b42934c19320d60de46c481a71c5549160ad817302f205846f192451d65499e02884dea4cb15fc28588809f4f38ac7d38e62a4c7028c10c526185b60bb49248eb2a1cf057c873524da22e3d7c926807a8217042c0808070a4bf01c403982711ef1497683088f8a4b70f741615023a046020292cc1bb0b85495e01b88f4929716144a552558a6a1aea25bc12f0066129425884b72326288405e9154a4a722dc29052518266493e1c180eea497056c05f924b02ad45560519154a49b0004044524b87e60604759524987e6055c923c02105ad49169208e2aa48700b40be807a8687490c923924506860c544cf86d51da1490e9219244a48f491c75382e51319491e1869245812e012c02b8d2109d63af2921cea70dd60c7c37d899ea48302fc1f9815690cb1afc13e864484ef008c81282770771126e432849aa47f0f8409e523d88d21e6291dc017003e098a91cc3230382026291bc0511ed148d67dc8fad09a528ee406880b0e5e28ea8fec02f0c2247f22a4c7190766152432552338ede0fa2918c057012d48be3b48798a45b117c24b522b88ba125a914c7710f6d423e2bf908ea25f00f4111861f225d489e01782eb00f94896000807aa44718447aa52218f4a1b2a90fc47f0f75487643e88e70d4539de73b88e4a2d31bcc8b4521b8d8e486617c8f64a42f014c25c52158e8a3f5c24a462f8a7618ba909c027242305dc03d520f82d616142cc520d83063e9a905c74b0cf9482640a8828a40f1aec2bf8d9ca40b047c0675203897a0d82900c87d115d47fe01391fd8d423d5c03e51fb8b0a22028fcc1c3229147de19d808d10db3d7c4365051826641428fac639077147ce7af90e2a3e3007403a51ef907222b28f6c2af053e09148f5c0bd0771478608980f4a2cf0f4407a487fa01221fa871c0490a2a0222561c57b158502160918084a1bb178c0f54faf8b663e1629f84de9e1f0bfc04648f580a2138447a84de9e1b146c7c24f0b8efa17a42cf4f0187861d1276cc48306bd39de23b81569c7f3ebc24a4df98a4a14f26cecf8d0a0d34de83691b7190320e4465426ba1ba01c207cc19722a5021602091c88087021473b817701f200bc1358d9d0086438c76c807b1056215441688f71a6e37e4019804b09c2189471f80bf0046086c7808f0d1ed223646408f0f22ce026c34386d71e160be428b86b49c7f09ac6ce8d370096010c27080f9005e021473b90e31db201ec4158f8d05ba37e4019822d1c7e06342c285e30b320bdc29684d30ade180453b866b0e62188a021c0851cee05dc02150878a8216ca021c0f9005e01ec41588551a6e37e4019826b1b3a012c02180bf0046086c7808f0d1902026c16781589e0303e401790e31db201ec416886112130b74843404381f200bc0428e7721c63b6403d882b1f1a20947ad882d10c20b7469b8df900663c04265826b1b3a38fc0c685850bc6166429684d30c12010c861887d028a064c48451c3832623928d1d0610101465608685529eeb1a1c7ba50e384d6367469b8c8580964782640c26b1b3a34dc0258c81190a071c0e491c3213f3e8408980749f430a9c8714eaf8e6e188a07ccd371d5e03e46fc919504d636747578d37010a39dc6408c851c7e057c6fc909f1db23e8441590e785ca01fa7d0c0851cee37e469b90e70bc604ac09981131c7e16141358d9d009603e42708c8519023abc0af88551f1a07ac2cc81930a5a026c13e90070772187c1918fa0a1cf38fc2c28085031a39dc6428c8104d6367469b8eaf1bf2427c76c815f006a012c03a828305663c348d180b105ca1b9403f882d104a21c47ad833b21ce0512855c51710f9427e025809f2156427a413c095104e025a8f4c3d3071d479e42088ca81f303e475751e386420c8c1dc509f8096027c84f5107862e441a8e8c55b03d5437e0e781d1077142ae04a8097026604ac413c47b215503e669b803504d63674025882701f237e66fc802d23a1209e0428e7702ee38fc8f1858500fe20ac7c690df1e02209c80351e58a521542836c5d320d9478e1358d9d05ca41ec76c51d1810a39dc0bb807b10563e3442a8829218e178c6fc8535023616640f585850326474471f48278c3e209a8f0c09f1efd476e00480ce9a6f09ac6ce80851cee34dc013812302ee178c03d882b10aa13bc0f58f010326015c8ed505780ae415a8efd06100f9477606085470a55476e48b809b061a02ba8e1c0851cee064c0e581eb0ba63c2a861c0b1001e03dc1ba82409117044c0f5424d849a008a380c88b0e0141ce1cf81d69907066c2c38144845f08bc408484580a601541dc42b5839241ca135c0851cee05dc0418c81190a09ac78085e3108a014415a800100060094016802f1bf23abc8e0811323923c2c63f8e3f017e47740118159039a470a63fc585032e051486181ea856b09ac780884500a2021473b85e302ee020c03d882b10aa3e3463f8c83006602fc011821b056a476c0c981eb0226470403880751d5e02ac14182eb05723d543088f0ca3b7021473b85e302ee) (ReplayFast.packedGroup 6 0x14fc04d84e505f2189435c52bb813607ec04b52b98b9e4ade2858520a56b00dc269462d8f0a1a1c81145fd84d217f43164445888a1e32829c31520a54ace28686d50a414ac61f982d4a55f248c3cd52ad8b0a05840a252ab82f2174c954c57f0b4d3ebe2bf88b91ebe174c8db81a1007e3eba953c22307e60b5a952c2e500f94a8e27f82eb0d414a86172905c9acb3594705529f812a085c029805509514a76086854ea52f05dc936c59b20c7418c46551df818a14aa707d26d010135966b28df305ca477a6e5c1c3122d35968ef8d6505d637926b2c2db0a12380c2878d6500ae142c70784fd2282088c1868dd7012e026c168809f0326072c1f292971b96009c0af807b1fd6051a8efc50f1aca14247018c1309ea33bc01b88f5013e37cc37584f519de143c6b2850b1c1e46746eb85ed253a13cc8ef8e10a53b00dc27e84d30a5a4a6e0bb9299a4da01fa8efc4ff0c12187c3508de511de00bc8ef529799d214346774e0f9c0e143470752958ed21e5a8deca4103b5130602c91bc86ab0d5426052938042006c07a52918446098a947c05709bd130e1ec84c2a51b0ebc1cf813c846b08d411b8430a517005c8ec528980420982037d1d900dd4a1e0d39152a5030b9c040527f8e721e2a074c4e10aa1037607480dd004547ae37586e71dc12cc628f89c488231074211841116ad29be5378b2f14da100c5384b2f94de101c2068b28829302d401691eb02912c9e1b68b3124fe2cb420a8a6c94df29bc5938419165d49fe598840f081a29e2598c36f06da2cc4593842714dd49ee93d8b37165a100c598527ba4f62cbc2078b28a4f7102420d8b26a4e74454364526b820603fc01152698a1e022a930c319063a0ee2925c6170c6246aa7d2cf5b1ebe14647d24ef589e63bd2924c109004549162a784e4a403088c01a8260a3d7212441580809f4f1d3c3a686cc97170bb41758e9e8abf27144e1855f1395290623d847705b128f67d38b8b147a15d45204b8b8af615dc5c54fa78aba158c2b28a449eb30cb41338fb09e03143c0464ed38e4a3c0247ec91311f92c6e329865f0cc62c6a75ec05120793a9e2878d8e9cc713b42798c909bc7378c27684f31929378e64e84e7196136262738ee6970b01642704b81807203ba5bfc0bd01dd28de27684f309f235023abcf591fe915b651b87570ada15842ad8b848adb2e042b68b8a8eaf15cc3ab856716fd348601c80f301e20db48f54b179a4236243318659162d36266908b1d0cba2e82690c65f0cca196c58a4c55944201d2348c82500f90d0e62a8ec524960d0c73185e70d22378c458852109fa13fc28785091b123af427a8d21006e23d404f8ea705ca3b4603f8ecb905a20ac7c685991d674024715c52d2509378e76283431cc6179c9259117210249ac92446919d8a0d0c73185e72496480476586cf0dce1b54375927f1da50d0e76285df0d220d0c6f19243222e22c476284fd0afe16142908ecb1c561b9c36a81bb1da640fc76846918686378c25bc53524dd0d0e92586911d8a3e9c7158585068649147598189096e20ac7c692610b361df476984b5042604bc93d52638d0e143443e52618bbe3b12922c3431f4e38ac2c2924b1d8a0bb43c2807f10563e342cd85e50b9e3b4c765903f1da2315e34386d509750d0e7d38e2b0b0a492c762819318ae0d0c0c48eb305da1e1403f882510563d7c7ad90031f1a0514343859b00123b442f285cf01123b4c76590b71b110d0e7628c571f4e38ac1a184b698af143c2858d8903863b2a25bd24b0d22315c62a807b00fe009c1728d211d4e04bc25b92628687064c2c2924b1d8a209488b8f5f1eb622c40a28009011236240e183431d9602842e78ea7217f1bac2904fa7a4961a44762818324c2239403f81bb24e6209441591171d963e34458857f0b9e166c290894312771a3c43e48d1808224ec41246918d2223440ad817d248a05ac7d38de291a31a442e58ec518ae31544688e6324d21de43be87851da63acc93588b12502148436786d50dd6139c27a8ed11d4e3af469087a50966014401b86c50d92201c26f8641062648d42a590bf20794a06940807f10563e34416900924d21a443be8ed30b963b1427e84ff0a1e14342cc8d891da214b429a87a51bc600ec94286cf0dd61b2418a8ea6a50b1a84941c60909a54a064688e6324d249ac458877d1da61a442e58ec505ca1a6c75385210a1e14346c48ed124fb0c54821c7a5208549ae3c28eb31d8a445c423924300f601fc6f18003000e1a5493e8e2b0b0a05140a488810326065c1f2850d24d6362293ec18724c149a62e592691162445c8409249a48601fc2cd8de305b60bb42c28eb31c56061c92452698d22172c76292691da649f436786d50dd649fe76888a91d4d49f67628c550a4213f427f850f0a1213d42cd8d891d7a34844648037201223d4351809f05ca3a9a934c8d10f7a17ea468c6910b963b142f88ed30dce1df446888b10a4213d42878d21233a3622468d117210201fc2cd82db05da16147598e2b1167061492446918b963b14765850b0afe17d492586910b32166c92a88b31bc6234427a85571a4249a42d9524b82fa05ac6f1924b1c5549ee27a8d20a40315fc762850b0d22166c9008825222e22c4290868f10fa132c75e800d0dd63a9c36a8ed10d9e3d7c45988d1236e362418a80570d92))) (q (ReplayFast.packedGroup 6 0x34a49fc5e50a410056069801505da322200ac50f002a20cc05d917518e6034c78d8bd9008202240c9802706d624fc0ad8189030e408461f493f870e0dac1b48365176201ec49f9208976305ac4728c2c802b034c8ba8c7301762ec41b5836306d2445c9218c1100763e045ec8041004e2b04909801502b605ac0c08c3f099630b46448c9f017e3c241758c59261f0e1c40b914d17013e069218c111e360bac62c4f1b80760aac1768c8919870e1c84b40d3a2ea31cc05d836501a6445c103807d20be01fc608802f17b2316498c8181187e322405183871379147e30f900681a722c40698c1109e6330c8ba8c7306d613d42738bd9193e00ec9878051057201d428f8113025e30fc98c8177105a31fc4478c2d1f12490464440d389e6330c8ba8c7301760dac1b48365005a081c7c0882d1052327c43090c7225e31641208f1b0c120a0c27a8bd900a24ad481e852d0226034a8bac6eb22ea4c3e287930ca2eb0b9428780bb116222bc88b8f5f235e40548b28c58a04324c461640bb81762f6427a8cb2817740846398bb106c60bbc62c917502b606040bb817d02d6322461f8c11185a028c258812f006602fc10792511e1206d415180baa2eb408463982db005e0204416888f05b63e241788c88a0430b6c8ba8bd9204220b482f5021804e0b6c430888f204231641798f89191140861b48365204145d619382db01060dac1b4836522ea32241798c59005e46bc7c0882d1052327c43090c700a2090411d8609050600dc81e84d300e6044c29680ab01a604bc608517585b645d4416930ea2eb0b6c4478f8986ce0d940c08785085d3e0602484cb06d60da49964f1b86d20d94017823a9e331fd47c04f118dca1a82784c1851f11246648c807122ea01ca48cc04f009a3d7448c4eb783763ada770c2f107da0c2c1684eb7830a054a73fc3ed05a9027e04f8f109bfb174c6d1c57f24dd34fe46590612485323601782eb0101185631286150b8529461f08760813f4d3c69f8e7f09e63c6404f80a309ce3c240288a80813f3b842798f19191a20947af882d11ee027c6d1850f269e34fc8f584e71e1248dc5284c8da6be39fc9a78d3f191a3b8403c812f1bfa4dac1034c8da69e34fc8d78eb7056632349a78d3f235e3adc01a8e7f00a201d409792431bf939fe73f809f1b464d3c69f85ed09ce13cc7848f19246e3c6c95988b1115e445c7af93631dc24c649b5c2db05d644bc75b536985ca23d204fc09f191b139c78448f5a6ce4bf204fd34f1a7e13cc78c92371e36027c7708c8d006e23d404e82e51cfe17b4959936791624d9688b9318813f4d3c69f8c8d013e4d9478c84e924ae3c229b2d34f1a7e027c0258a80a6c7143417f82e52029422e0ae908aa6c317b49784f87820a137a528cf1b0d0e0bfc7868f870d6a00fc5288f08a6bf13cc78c535d8a320be48a34abb855a2aea06dc0db00454d6e02091b6a6b315fc2cd51b982ba46e23aec7330eb94c0601593009f271bcc7c95357899615fc288887ca6ab15fc2ce535382d64a629a8c5191f5d4d3e27a804291ab068428c85d30afe23529a6c51901114d2e292854ca15715fc85553498d0e1b44350534785ba02028e3c1a1238d4d1647890fa852711943b783e705261e620ecd33d03b23b4a954c5cf24c623049545343817e054240bc05b102d4c9e187913a9c33060470c51e98e8203ac8f4521588ca4c9a330c3c50cc21c943f09214a6831cac1bf533f8cf21d9299ec72506f94cee39d838ca67322141f453378e5e1d7299ac7c526671da43cd5331827e49fa8aac1bf038a4552468c50f11a22b02997c92110ee0df235bc51b0d6d217e42f8240a65b482403e52bf8a4222c445791171ebe40527f5c585257e3fac03f532b8ede1e6a994c3d10e7e09541c853278ede16ac3cd53238e6a4c9a42dd3230289126e022804710b50a5e1e2849b052d0e3e1ea838ea64f0f543b1532587aa1cd41c65069a0d220aa991c4fd01114c86411806084d711ec0388073021609ac099827107713e5e19f8f9700fd4c7e3998afea63b1ea40e285c491ab23542d9531b87ba0ee2843c57f210d4c660bb807ea62f00d41c082af04b54c561fc8154a6270cec1e2833ca6230b84987c18100fd4c362ef8520a35f00bc8d7530b85b641c2984c3b9220e0fb4168530785120b7419f530587e60542920c18724814c0e02b802285630e04158825aa603048c03052ff816e0bfc43652dfa5be0b62943c519250d21b6436833aa5fb179c29052fb80c20cb4043508987ca422297cc48b0a393d9e0b98f66a5af123496b52f787ba0af297ac057122e137c0c9853f0b650e2e1e9838aa5e7015c08684dea5e3046c0f55051806a414235cc057116a1ae447b85050d611ade35b808aa5df0fe416852ed8a7e1392975c11303dd434e869859aa5d315044fa52e7808a067404450ed802e43b235bc83711ee1ada972c01f09921382971c03522694b86300864291ab235441c8088a5bf3f3436652dd8b0a065c0a3486988b621a296dc15900420b4296cc2ff1f333e6403f52d78f0210b296ac58511b94b4e0dc820ea5a3030c0da8152a59f0f441c552cd82f242d2965c38704b54b261798fc0a58f061c85c52c5831212d422a52c3853e088412d52c1817a04ac07a52bf82d6051295ed25324851ae645a88af11ee22e42db85b10326) (q (ReplayFast.packedGroup 6 0x1dfc504548f8afe34e289bc0bf226d5066a0c80baa91b0bbc16b548b8da61a1ca454c9f85e21bcc64f548b8efe05ec8115489870a1302a43c609206150063699400a90b05ec040533d85ea4cf2a41c74b0e9a2032a40c1bb28ff06141f98154a8f751ec10c547d82d63932a39c30f28e551ee0808214a7530bd49d4546f8ef21e4c405546d8dee18d4a378b8528da3d02a3cc6870daa1a8aa3bc6870daa1a82a37c6f728dd51d630486a48c5b0604316547385e20d72910c635244151c68558daea8df18d47b48683170a016c3ad83b928db0c4c3d386caa8d70bbc1ac54698c6a3e4aa2bc2db193d4ff60bb90fd8efa43f23a4d45703364ff23a3c7470e921ac29dbc387276d519e1599030a87f50fc2a7438d8a9a1c2429293e5258206241c653d58c4a1a02762cec5246e3ae28e8c19327a90cce2ec83328aab15548e8546582be07aa9acc5d326b1518e9488042a8c312d40c28212a8bf02bc8a2540f817a503aa2ec17d0efa408aa2dc6d70dca3cdaa2cc2250045192613e8648a8af057c641493b9276166aa29c2eb28a551062869440a8ab22241f35453a6163a82a28d1050771513e25a8216a89b19c437d544b86de0dc416c4f63806a3d8aa24c38301e54e4e28b9392a88f047c0b380cea88b0a8413054438386026aa20c6870d6950a68a69428a87f1494078543d8326245aa1dc53f032645d2a1cc38501e550de2a885c8a86b1d443a685c6a8670b8c3c286a6a863005c80e542f9f423d7403b542d863e1b1aa15c1c3063e4292a14cfd101e1509e3c2816d0b35509688a9044a8470614069542188aa0b2c228541f817a008aa0ec6872155506e2468e9091871e14461541980422e02a0bc6870a2621f2a0ac6870a262202483c193120d4efe08d93bea8270b8c3c2921ca82311cc3dc540f817e075aa06c0bd2611502e18f90bd270e026a585cfd101ee03c41e98b0aa8131124079540783b22d12a02c5cf1a1d500e1f2842ca8031a1c351491f85f2247c9ed414d82f205329ffd0850e3d4ff60f580b123c14fee3c78806a7f31d343a793f7863e1b329fac7930d994f7609993dca7e7161c8c493b8a7e3161493153efa0121a9a954c57f25514fb60618022a7d70db41b88260a7d3000c95653e7908e4ab29f2c033025602f407853e38096407a9f0c3ad03ad4f7e157829f07712b5e0c38156866715049dc432b86660cac56b53dd870a2e0287ac2e321e94f6e11193da88ef04ac05e8110820f041c23b53db85e602ea9ecc2f320e13bee37186d51df54f5e37186e71df947d646c91f509c14f5688390a4a77700d415793ba911b064c44653d38042096a948c2f325214f4619190a4a79f0b8c886510f8396443c0ac53cd9fa2008a7f8c15d1fe14f1e2c293c6a7970be491848c383de230c2cf521d8d0e1b5c90e53c9801e03529e3c1610b314f1619193c383a2026a82ac22720a94ef611193bc9043161497e9263115d0a861508820a783030c0ac53bf82e207ba9dec3f305e60b429ddc38504b54ee60cd85870b654ede05f818717014ed61f98452a7670fcc0eb447188e212fa9d8c193214911de23b814f03ad42d60bc85d32556230c85a53af8bd2123c0f64dc1809600d4812425982fa05ac6e0424d84b209328b8c01922e14eb60c8937303194eae2c2816b0b354ea61c3818909621152413c055104d4e9e3a7875100ae13929d2c1b702a9373e0c0817d1b9d4e8e0c08e7ca74316142bf8cfca73f14342848d46a73b14242858d429a2b179468a539b8b9e179474b53998e9e13929cbc17720d94e5628593938b0e21f29c8c5850afe392a9c7c587271b066c0a3538b86e60dbc0ab538982d638529c3c1930f2616da834c52d253110ae040906908554e160c391c2a70702fc0c38039070e03da81ac2d7206a0b4a95bc5dd256d4e0688b937aa6ff00840a8537d831206dc069537b91624ae2948c039070e4a429bcd25300f54dde0e18098a6eb0e0412e5373817e05629b8c73f07194dbe3a8810d0771482e3a7920aa6db06248a6820ea6d70d6c1ae83d705854d8e25c8358a093145c824535f820204e299ec38704b946ee45b92fc98e7028c639491981462462316c2ed0c593d661e28f58a34b05748dd493182c224c280ac039234931fe0b08c7e8cc30cd43304feb8a1e4052597c16b1fd510462088b2e8293058c0a451fd85d647f251ac6d714693e261768f8883b30f0c0ec52dd82c24b7298ec5f126393fbe1768fee97170b945c55251806649422ffc4cf0bfd229626688a4914f133445352c180664b0299ac3c326794b0e01a92c2a657117c99a465188ca4caa2fec6510bf94a9e17992a6a25f0bbc897532d820a48fa919c46524654c3e0dd903e9fb7059c7ed4fe1820a3fa27e8c7511fc1283e3988fd087131c7c1c4826293e728344f987d7141d4c1605184b106c14b4e36b86b4a5974b940115209856601da8bac57f0b6540860c981589fbb00e49874f818326034a78dc2db0b51327e187835c991300cc05f911b025e060c051807501de0f448d282be98e700cc88d812f0306246455e92d298b30c3c9584c3f806604bc291436786d60d9c83a4c119fba1b1200ac01519652f66300866d1e8d2ec68a6924e81a702fc98240bb80724b2a00ac0d301760d9c5d88c59002a3044921817d104a3d6c7ed8c2d05da4a9c6444bb185d6) (ReplayFast.packedGroup 6 0x352c28b8c85251e14fc9f3924119f53fbe021956b190a430467d87850bc64eac46590611fdd55ae6428d4b2ac70bb40ba86872556230446590ab20c2001c0404345868a4b9405d434580ae4e9c14e82a90689557647388c10d4240ac2cc53939eb64e4c0088c82a7cf174c0cd93f3277200449f388ce95af02fc1fb8ad6aa6f05e4a9b4345a1be0d12965c17725960baca5652cb9c4e161487e50c18396530a845c80f10161d6c3d483b891ff14b49c1484f85da52ca1c0d1bb242507660ec83810daa14343438c8502ee213c47a84bb25fa0bac67288b1115e338488b830d277a01ec66e888d800e4fc2427d013222e22c4a8f481d800e01ea29bc05709c21894947853f0daa143445a88af11ee22e4a20888d0b650e0627a81d983b20e047048c8509f233a21c0c1d92a8a1aa464283811a823534016816f00ae404ca8988291a3a431c01e8531823614d406780b125950e060ec86872a8a00a4aae8c93191e3c7c0b786d1202647f44128eb9007a18b402182f50a623c7429b88ff202620a44118c91192a00a408c801f007e015402980610506096c1c093088a6f3d6c84595628a63404c4158f8d10aa20a48638823104a05bc01481190d0e4e5c2e990ab26b214c429b81ef099e0034008877b103a01840668875078a0df20ecd545190a19344278ce91a8200b40b79013251e20a4415853f218e22f47c6811b0a6a178c2cc80d70afa167c28087850efa43040ec484faa8a213c6ff9569804e048c0bb807b0bc6559e415889990aa22640f5556583d645d445c88509133064ca61484f80520464193808302de404c414882b218e21547c6955d2aca16842f185350a3a07ac2cc859f01ae033c22e858508361df41de80b3036706cc24a884f11315596aa2901310563e340b792551e39422e0c981cb21163902ab1c1930396400c720556183264372aafc5d31e69557602b816f202620ac42a81190bc607ac0c988fea1b3064c86c55559f1e167aaa2cc8529ba13bc2738d0ca9bb13bca6e84e709aa3214aa28c852aaa0bac55d8d1caaab1a1c642817709965554304861f1a3a00bc040882d104a4024a0b93570d4a16146a5878519f64b1c0215555990a05dc01d84cb09a614b42f1955d0086555c68e802f010220949209555282d55763c288c70b3d2aee16d861f1575556e16392e10992097aaacc0c101ed3b661418ed8aaaf0ab430f933c86c33d0425c8360aaab161467d54dd89ce53742778c851a9a135451b55538396026aa6ed12f29b955460e585c2aa9f179c95e554d8ef2167aa5bc2f5296d537664294dd09ce13bc68e554b87e6113a1a2c09b068a0252a6ec4ef09ce5372aa4c2f1297d551e1f28158aa8b28dc6a654dd990a343467484cb05d653744129417218332146748d0d05d65374416888f104a1a1c0b790ab0b0a352c67d81cb2a8a0c3417883f32182026aaa2c04303221e141bd815507ca10baaa1c1cb26e555062c2816121f954fe8d188eeaa7b0a0c34155078efe541aa4dc77d29354ac617892b0aa770fcc0c8553982fe54de3c2859e89131cec1c9421189120842a6ec02d29b954d62798f2aaa67139ca98c4ed1e6d54be0be82072a5b3e3c92a552b806e4092a94c1692501549e27684e71e61549627684e71d194a0601792809fe3064c7f8525da4ba1ad2a89c6112a25548e018817106f60332a90c1050aa5547e2f692b2aa3b0dec120485f82f60dec42f8080aa3723a4a3b5519806a534a1c5c38b00ed545e0bb9388a9270c34a4954bb836e52ea922c71d0e22491244dc1811135545608081d6aa270bac34386d120192cc659889c882c7058c0b7815f1b8d058e70d81631ba1544617882d2aa1f106c53c550da4a601f2a85c189070e11327f3c1771fcd54264cf89950f9e2692a83c48f085945c69779170aa0b111c07a550386164bbaa80c0b11d6d4bbe154829d07714ab618592ee9f2b065c7ca92aca9ff007c77054fd84362042a7dc3b3074204e2a7cc3f3089953de1f98158a9eb05ac7d254f3831212c410c54f1833635baa77cbed17e21c7aa76c50d1b7153ae3c0859ea9d302fca73c18301dd0c164338304a9cb182497154e38342438a14dc03300e60a6c03b54e18972130aa6fc6cf06bd53760b78080a9b7061c47254d9809e0ae4a6b82f10b523b841b09129144212cc3858760a9af1d3c3a58682a9ab12cc1b054d386da0dc412d54d183960252a5bc4b3296d533e185849f06ad507e1118ee127b60a74111803927b60aa41dc84c1283d533618782d8a99742e468050b1a16216a2a64c6f72981531e7e9807aa98b0bd405d54c3861a4292a5cd4b90b5153062598358a97f1bdc259835ca1ff1e4c87f87cb0fa227faa5ec357097a1be246dc4bd0dee236a9fdc7030e1a1d349fd54bb830a083aa5cc31505b242f4178877507fd52de15686f706c144de0c19136a96b1de422754b38efe5002813c4b1204d52c6050830d26ed4636343918ca95f18d44668b850d8a30442a787150f6d52b63be9400a9570c3c1788358a9530bc42d453efa7de20b2a53c01f003601c2a52d3271a31528e7c6859c89c7014427154a18e2a1e2a8d5c63323554b8e15592e297af2f5c5ea83b8a93f13042a584e4a93b2a4c3eb8aaaa9371a1c369869ea9331d343655419870e5062a4bc021003603daa4ac5050b2d524e1788356a923))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc4f855858efa40baac1c09708f602528ecc03523b201d2ac0c76f07cd55fe0b5807aaaf714a408480c6a69b01049a655798e661d824d9c9bb136a0cc44d94c87aaf613ccabf95770a1e0ea41d3839d07562f5c0208c87104a3d7cabc808aa56f14b48034c87804e079403e8ac105da056c95b8c86aaff55dc0f280a31eda55f67318c9b89ce326aabdd57709e62feaabcc2f906e20dbc17782d0aaef00f41569064aaeb015c2705573908e0512a73c03329cd55be1b78373036e060c0a854e786da0dcc09794e6aadb143c8a34f8b80663e2a60fc36f06e6307aa8fc37106da00e413054ef807e21aa981c37106e64c0a95bc36f06da12c417a844c868b0dbc1b983449b472ff40454c33840e01fc600815b1f15307e0dd815897770dbc1b981b7068b06140a842878b9e368a0f2c1e520160d14172839d07560db41b98bbb1162445c03f820720be01f40ad8bb5004a0a1a5ddc345064e02bc17286eb03ca2eec02b923109c2409417c8625004a01f4416887111ee0ceca209367007a30625ddc345064e02bca7782e50dd607941b78bbb1866311c5e392b709ee325c64d910f0c3e307c803815f0bce16148344bbb868a1bac28484eb0a42179c5dd54ef89ce53bc0f28345064e547c05792312799547e80581e4a9df079480583450dd60be47ce8289235e445c458822d03ca2eec18f951f18314d9e1b8836f23154d962738bec83cb07945fec2f928952f969b2883283cb0d1483382db0dd607945f2850f261a2fae45888af222e3d7c7f541e58bda4d9c1a2906705b61bac0f28521256614245fe8bed17d64d944374beba0ce0b6c87a833b17d60bcc5f3903905122fec91b8bb2a6cf419c16d936683cb143c0f28feb011a20b488b887111620cf40f1852083cb20cc41b8f5f222e21c4457807f067a079429053938f762012035c06b00ce008a9b0c3a9074e0e741d58c9b09d6402c5eb4975824625d2965c41915b1419e1b8836f05ad30665ed828918b52266282859c868b0d1444c92cb18321c6c38e870b0e2e419c29b84e729dd419e60c84f5176530662878c1902be4d84273939320ce01eca8cc001000624c29c9c2db272614dc1758c46a49b22c492688aea6c330640af807f20ce143c0cb88251ebe55b2833cc19032e057c412850f1ebe022401f882b10aa23441b8837300464d8401d8bb49833139c60c4c1d8daa553a60ccc192ade3064287938b02b6307441291171ebe22c48338bc72a3200fc28783a9074e0e741d585e725fa4acc3718bdb1ed22f5aab8c36f06e60562a8cc36f06e65462833c36f06e640844684c1d82b6404c560807f176a061c1768bc2983355c44128c192716056c03d807f004a00bc16d86b32726311a60cd22718324e4c17a82db20ce3072ab6d56d011155c67af850f06de0dccab68089032614dc0ac8c1eaa3b00c4a8e556f89ea2eda440d0810a1e179c0b0858525fa2204347859aaadb00fca95556b915e4acaa66c37106de53328f9d1f3104955a60c99372aa33408404452cbaa324b2aab1c2ef2725546601b84e70d6630caa6ec2f905b141961b8836d20c94e4e155951891330d1444c8c85259713d45dd4899868a32141b883732596015c011803b09ea2ed40b79013105617b408d8898a59713d49659392a7cf16fc36552cb86e20dbc96553cd89ea2f1a9c9cc8517b653745e352cb862a0b62359c37106e61aca94ec37106e600cc359500b809654aa7f7c3bd04a3100c7e78250903b2a5c2078a888a6f0144a954345868a0e0627a8bbe868b54ac02884e718c50a1e09e80ee83b355140ec8287068a0e0436a850d0d0e321427a817709764bf469a88b1115e4b1c88b8cf9111a01ea1c0c345050e551436a8687190a0e046a192b71162445c0bb881d24c90e0636a850d07010d167f78537050e07643548c8509ea547c45888af222e489c8608fe700f601fc00382ed27e2015c01d9025190a33cc1a28cf69fdf14dc0ec86a900762aee02b928f25ca4f3229bc28703b2321429b90c109ea547c7f388b1115e445c98c922700f62aec0038e3fa7e233ca29bcc851c7e547c45891172632489c55d8d1f0bba15fc29b4e3f80ae1384312928f00761b5464285df256622c445a911711ee2b04a20815b05f22c2c8528539253923fe0069262850f55146428fef050e28dc78f428791fe55147f78c851a82009c6478c9303b20c9c8058043258e39040af807b105a20a44159009104621547c695571d724b2c091851d0bc607ac0c98199032a0c3404d803f00c20f141438e3ea01732146a080270d0e05d4176807b105a20ac8048f8d00761e1435286090bc6251e814953691ff55147f78c851a8207643438f1d128e3c7c36891fd1d72558c021921302ee209441593931f1a390447f906c928f00ecaa28f1d0d52234c6428d41004e1a1c80580432aae3ae4175921302ee15fc2e99299105a2094415887d0a5a402443093931f1a004ca568e410b363c8c05f81870dee03dc4a383750d2e0902805d5631e393fbe0ec86870d523214ab48bcd1fde4f9c9638cfb02be178cab58d4d0da20d1468e802f05d61844805434585ea0d12ab5cc85258e33ec9d38bcd0b0a00ec02b9557251e138468e854b0c7200bc1758081105a20ac8048f8d295a4eac2cc8d510ef214b437b84b32116134c2dd866b100d4f9e7f78687190a) (q (ReplayFast.packedGroup 6 0x1a1c0718ef92bba37d477986fd0bbe1b5428684e31ce617ec4b684bb1042027c9638e3a89c7038c77c919d2bb1108e77e8ef311a2108c2718eaa8847038c77c95dd1bea177c9068e3b0b0a05ac01d861f09a614b494c84f508460acc69948d19dfa3bcc04195dd1bea00ec73980ab02ee179c2718eab0c3e134c2fd899b09ea03945298d3289c7489c88b88b1165a5762071d5dd1bea23440ad816b030238ec04f8f811de6563c6cc89df222e22c495c882511723d7caee8df511a205ac71d80bf0302027c0ad80e31ce6173c285857f2bc23bac044934d011a45d42db803f1a6614fc3568033025e49442718eff00ea18d46fc49df98ee038c73995dd1bea23440b58e3b017e31e4af08eeb0302027c7848fdd244e3aaa468d58f1b32038c73995e11dd623444ef88b1115e445c7d290151c75277e4688ef301c639cc2e7857f2bc23bacaee8df52572277c71d901510563e342cc852d187e576280ad5dd1bea01ec03f8ac1005e34cc7558051025e405421149dfab1e366477985cf0afe3e9441288c100fe1a6c2cd48d1ab1e36640718e732bba37d40c48183013e38ec7d2882502970bb403f40e3ab1e366477985cf2bc23bac2d095dd1bea077c0d085f72bce38ec055817711a226ac4cd8d33030e052c0198051013e13144ef807113d6100c07189d8abcf06840ef85a10282075405589aaabcb058486d558fab1e34cc77985cf0a16578477595dd1bea4a3c4a4853f1ce6579445888af222e420445c922725564e5c9dc8eab013e14b49c18e3aab1f578477580572bba37d401395e51162445cac78ac1244e01f471d81811d5602fc04f842304ae4a42af2cef30b9e578477592b925664f5c48d8efeabc714640bb8faeaa2b4a34a8a556ba4c655aaaf0c4e71de5577e442948cabbb3bccaee9243222e139c4588b2d1dd55776aec8ef2a9ef064ca7b4efd9dfa3bcaaedc78d1401546ea8d92b2abb313d46994efd89e63bf20d9c45d0365575e16c802102b12cb62ef84f325663bf491b8efe96530c8c04d442981ba01d2211c2ed27b6027a20ec01f1f9a0b6220cc419083a10a42118b5a883b106459b84271651106620e842108322cb247ec8fd0ddd56961e8933aa23309c4ad24fcf86da0f441dc4b5788fa446224ec4631f85126624e8395093110961de8fcf2459104e212841316ad3f8e3928fe31da53f5e24a8fa99fae3b4a5acc405083e105c5ac4ba98f823ea45d48b76abab1bac36a8edeaba70e841d9813caba3015c9189443015d571e0288074ab470a2414a83428f831e4c3e055818f96568a537c3c714dd42c618f90b0a99f0bc4a67545b8dd6516a77dc6eb1df5415618c9054a7af1bac9eb539b8bce4e6a51ac51b146939de05f8e76a0cb00f4832548d88ca560292bd00b24ad4796111948c88ef013423b41098212479261cc1e5187108be018822e9fbb06247ee50178982405a35cc5170d71430e00190c2aa3320cc88b91aea8ef0a2401391af1eaa20a40059320a3b720a441190c723b60182a20c5e3253145de2ef9176a82f00dc30f82b309a609748f4903c9f5f3ebc46a882524494b4e0db80a1122d47d67b09212a37718444e34f158a323d7c43e800d236d3c4e36a94409e0701448fa4edb8d0e145c9694eb38996505a758c16b0a36065c80188252a3248420e6c1cd07f24dca73cceb31059316618f81cb2b11257678a80432b8e3c4c62c95c91e060144021895d1db6143454095cf01463ac473c91bb244d3c4e36a804292bb010c2738c591e062574ae78f1292bb0b943438c591e06014402186df064e14343548eb105ee46bc017882d222e41848179009116251dc9598609256a138426f8fbb0b1240f4456944d12b9573e02882b30c3e40f4ae6c291256943260b990c8ab3722c4acd88ae9e2b3c54789cf132b9713cc0214f159e2a316491b8f032b93139c02155c789e63c4aae2c0c1043d485e826911f242d570e45890be98b3316402155c18e32188aadfc493013d49e63439278ab7b1b6c17f9038ab771c64383853cab0b0bac36986872b093c3e28d8f0eab73137469ccb85219d091e0288023207a091c8cc4c5989ea34e25c3c2f118b128e651c857b170d241600c8904a1e70bcc87955b7825e06241074f9182fa3e4410355b583024a02ad9c02f00f956c636886270d0e144c35a55af82fa3e62ad6c6c108fa1ed2ad5c01f003601caad4c17d2a2545668ac91aeab4f2ea47d487c7975256a23e0c7c11f522ea4ad347c18f8e1f3c3e08b78ab531f6c5d54ba98fc21f2c5d455a78f8e1efc5ba4ba98fae2ea2ad2c47b26dd568e3df87c916dd56861d5871d0a9d21b6436808aaa5b490c0be952c9a6f4e5c0bb8d37119600048309210ab3f1b3436387a50dfd56769d68154ab37211c7af8f94ab333d7c786559780a213845ec8072ab2b1a1c36b93ceab27072c2e251818be24602ac8c2e5263220b441590091f1a1a4c28293fcab1f05ac560558d8dbe1434290558b804e0202ac4c04b0135181613c86050c8d561e0cb90e2a45701fc416882b20123e3408e86a49f0700cc48c4df9830602fc80a8f8300450e361c6855295131ccc6fc4a6f83c248aa208ca6f08222a24541840515092a2620b840b15111f36ac387cd16da1f3c5cc47cd8f9a1f945bd55878fc21f7c3e38b7084c700e41c3826282070404081809493e3) (ReplayFast.packedGroup 6 0x3b4c5338fe3121e057499c440d944e010c3de836f06da2b2c56d8ae515f62be422587e907863b4c52e8afd1fc6243c0b3876f08ca4ce20ffcbe703fe1034513c7ff0fe62bea206cbe707021bec0ff84010c9a1c5c38581f30f1e2bea0f9c4010f7a0e9c1ce836f06da1fc43fc8803097e2c8c5778ae1163e2c442068ed314ce243c0f98ff9242a2ada0ffc401074e0e746fc87ff100612fc1b7836d14522b6456e8adf082a29642bc81ff144d28a6207842715d62bb452d81ff0af228a26fcc36f06da2b6c2078ae497f70dbc1b6909317db0dbc1b6840908362b625f3c3810df92f5601f9024906f402c5fa438187024d9c5ea883717ea2fec274853717d920de36783811bf22f541b98be7195a2ff483388371922242c81c8c4e906f1b3c1b8836d009214547b2886d106620dc141828b222e40044388c4f067a00d4179826100fe010c30484210d4d2f9e1c08bd506e20dbc5f382d90d7e3d3464d4be797aa0dc41b782d90d7e3d347314bd59bf20e043678bd5195a2ff47cd8bcc97ab0e049b38df906e20dbc2798bd517f6453c0208be7104937e61c08df9299a31a463884f7177d38ee27b91fd177937e61c094cd18d231c429b84e918c537a601e93ea97ff20c47ff43818d9e1bcc5ff86f10701368e287886c97cf3d7c6c64381a6ce0e046348cbd179a2fd482f8041105a20948048f5f1b4613fc349438197ce0e026c6d4dd24d12f9e1b8836f05b20be45f38bb317be143c5f5893e97cf417c416882510e23d7c19d8283051255b48328be689d7318c2758bbe97ff2ffc693c2b320c9318647490be97ff1bcc3788037246e0dc41b782d926ce0be45d18c33104a3d7c5ff8be918bf3d946314bff904a3d7c1b8837317fe2fb4934803f004530ce0f2836d06e6489c6194bff8a12209488b8f5f11623d9485f85e517fd2e8e6348c91189e45645fa4ba182fa338a58ec04f00e5247648e8e6c8cbf2c74551865f15412c7658e8ab10fb22aaa58ec7df16392c6e23987b695372a6c550859115591c3e387853c853f00d414f49c7805a271a13dd197044e09ec1684aa98faa1f0c5a5429f853e2c6a530c16b02ee387a4f1c03521da01ca413c3b5104d26b60bb8dd2828726844f18143135927e613c827f0045271e0be92432362035a049c04b012526be3fd84c493531f543e18ab28cc729843318aa88cb3196432e8a628cb7272c32d89c6923b174c2e78e6a8b5f247432845ab8302040a2d1c5af0b5626bc2d189a88b5716942d589f8956b1f2455a4b9f95462a943df8aa6963b1f54556465f8fa6197a58dc22104bd226e0be889a96330a8c14d45af940627d42d789aa8ccb1d2c3a688048cbf2ac43ef8aa48ca7194c58d86550cca2c62329cb1b1746195c58e464f8c9e194c5ce865f173d194e32a86531741193e32786590cb62e8a598c65d0c9e2c62589c6630cb2194c5894ac185da1e14915431180aa0c4404940e78d8e440a06dc0e701b509be139826e848f00a429a944682073be40218103048e13cc2738edd1dae00dc02892372262513427041038206572c76e41038086317c0818e671582091c17b8b8b166227242f891ea98bf091c1598035226238ea598c2f717162cc2560cac112ba040c7338247223654b46f44ac180a2572476b4103808637e46c685e7048e3bf45608d270096040c7b188b11d3e445c9134ac182ee3bf46fc8d8d0bce2b0427591171dae22c448d8ede8207091c6308c5f006e040c76fd2b31dbd3bf676e8efd09ee349a77ecdf91b1a091c92b84e91dad37e66fc82471f0e01dc5298ed71f6a0acc77e4fb589d23b727c3cfb5048e3e1c01d8efd1ec6187c1599007003e47a41304efd8a1e3a7c913911709ce22c476b8efd25f93e1e71d8f8700a237e27c3cdf903be091c01b8eff94a601cc1ee8f87027138c602884df0a9607347814247808638ec8478ef9202a22c488b92431bd204bc02188af1ebe3bfc6c68ebd048e01ec03f90cb000200bc16d852d24d23a7c95a82f904920b4a123d08f1df240544589117248637a4097803702b605ac7188c3f017e14ec12380eea19740544589117211e490c6f480430bbe3bfc6c6850f210249342cc81930b0a0de4718508f9dfe02aa80aceff1b1a3be4021850f0bbe148427984e71dba3bf476b4eff80863bfc71d4fc1a6ae3ebe34793589dff3be404e8e670096318462f928f1dfe25742a58faf1162445c9089319248600bc16d8de91d3e41448838fc09f5f3be4021804b1f5e143476f8f691f6b13cc76e4eff9df2010c04e8e670a163bfc2bf8ef90086142c04e8e6702ee22c445791172102484498c9359000e1a5443e4faf9df2010c04e8e671dff4bf477e86e31db93bf691b95d49df34d3c6934ef38b0a444c9d54eeb8bc21df49d54eab8efa423a739c1cb214938ee2738ed69bf313d46934df58a323eba6cccf61236d34ce90981772195220628781971262022400888331ebe22bc44041038096447c03880732b06040c98d4c79a9fa0b6263bc30f05a92cb612795a4933b2684596899d0e46196c3a24b2d934213442b7899684df09bc01149dfa32a3f440ac48fd8f52234623d85c4848700ac030423d8486001411e47258e0a3ed2271c8fd0e8909461e4872504a1136e7e8802309b6043c2a94423837e07149ef40e381c6578477540e39dfa108c6cc891b1dfe))) (q (ReplayFast.packedGroup 6 0x78c0f9815d20ca306427a86870a1a07943678bbd006246bc817882d222e1de447b88b12566172c1a295750c4a19bc3588f130f260be440490a503f248c21a2c4e7178d09460f9815d068a09445e64345868a20da1f5c0492b310d161c08cb503e61bec01b82ff010641943598ba283c707cc0ae838103c632d46058251179a00cc37d900b20ca0d148988ebd025e02aa1a2cbf505fe2e8a128c295051232b48328c4e83c707cc0ae83810d9e1bf437d81e503c6304c3438251097630141a2877928f240bc47388ef2012001c83088b524c601fc2c592b284a3056c03f81ffa22e22c412841e383ca07fc0f1815b0312322c2ef807f116e56320f1c1ff03ca41941b181e318310d8e1b683731f15078e0f2836303c60d121b1cc4305122f0a1a2c36f06da12d422842518bbe4aca0ffc7850802079438b837104a206040c1807f105a402481a86a705ee1824a8f41f387021b3c63a8c6903ca1a1c37e86fb03e607fc601910d11ce09440c18c1b111a18b2128c4010e2e1c2c3c78415164d07fe1c08c690dfa07cc63a878528f223bc830820683e731a40f28103096a07cc0ad81850312306c601858507d6081a0f9cc7518d20dbc1b6845103c71de4a3c88e711de402483088b500fa01fc95980070b16498a0aec3810d9e0dbc1b68be70f7a057463a8c6903ca078c08184b503e611443bc87f328f2239c4778f5f20c231a40f28207180607fc0b58c1b1776539c1a2920d17d22efc0c9934d18dd07fe1b7836d14ca296452d825114b907ce081868703ca077c5d6836302b606140c48c1b18061614103900d005a0524412902327e21c9c3b584cf099a253c45f88950931078e1c086fb0c9a2f9c38b870b08021e3c3c281f282bb2f9c1c086cf02ba1bec32681e303fe1004203822d05ee103a0f9cbfb144e07cc57d440f86de0db45648ac70806103c5658a2703e5101e203906518b5101e0ad8687080d105683282f6880f01fc416900910e21a8c5f6833e83ff2ff40ff43eb90563e348bb43cb8bbe4af21cad4b5205d0ce6759882483ff3e740ff9065188507fe7ce81e503124194ad78c0083c719341c086cf06e20dbc0ff81e30d0e322c87982d918b60be47ce41ff86de0db42038fbf0ffe07cc0ff840f082a29620ffc36f06da2b642138a5a83c70dbc0f181ff15ca296c3fc880315de164c57541ff83c619343de86cf03fe0f2c2d785790b220e54230846308ca0ce44379001108e1a8c1f58af90fe22c821f5c76b1fc6252c1f545af8f7a1b3c3bc87f90fd21fcc351894f15fa2be447392331da64e542d7459183c607fc1e585911f862bea2c8c7f1291a3f0c59143cb8c9a1ef444489131da615e457c87f9079515e63ff87fd0bbe2bda1e5caf914ca2c7c4018593161d07fe1b68adb14b21fe44018ae10b262b720f1c1e503be1ef41b7836d0906078c56c845903fe2b843b583e7110e248444a849707962b7c3f687fd15c62b742ea932a83ff11643de87f70fd21fcc56e8ae315be0f2424b88931ff2175432841e3890619340f281df0f7a1b3c1de81e308b2125c44b8893122622147fc8ed303fe1de43f487f30d46254c59088e724664e5432841ff87020dbc1b68451191614347e1895514ce2c7c90e87fd0b162c420f1c64d03ca077c1b78a5b03c62bbc1b781e50756164c2ca8aeb15ce1ff42f890cf15da158c57441e3877a1ef43f487f30edd05765f387bd07021b3c1b7836d196a1bec343864d02ba120c0f181ff03be15e4203804308a21fa43f986a311ce16441de86af0edf2bc45768fa924591abe1de8459092e225c44989131ff23b4c4a98b21215619422c8c36f06da253456c8adf15c642ac1e4922d1ff61942203c36f06da164420392ca8b230dbc1b68a590806296a2bcc7170e1615e4021878f17f515e60ad818918161036016902283ff057461c848b0086124424183810df6193465a8be70f7a1b3c1b7836d081a11443fb87f30bc62b745878a5f02e63f8a0f1c15d09060e0465a8be70d9e0dbc1b6877917da010c22881e303fe10360ad8c39073a0eac96c8bf520162f3409e80af12e907fe385871d1062062460585352a5e2c042f88ca483c705741c086fb081a1c5c1d3838117ce172c241877910121eec1b7836d17da010c228870b073a1c741d581ff0af220c409c81e30b7e28f22bccbed0086120c1b7836d0ef211440ff8c0b0b9620240ad83730ad616fc0ac8c27016a16440168207160a20a42bc883c83c70e741d58c390272079c0f18a1e881b120c1b7836d0ef22fb40218451070232d45f387ed0cde103435781ff831207fa357c687181616242c8820712a22c0c58388250d5e21f2206c48306de0db43bc8bed00861144385871d106207fe2f18c3882bb0e0437d864d17ce1c2c1ce871d07560dbc1b681ff008605743bc840d0ffe1ff42288af70ad215dc5798bff14551036326815d00861ef4385871d06de0db42068adb15ca2be41e18ed31fc6243c06495df15fa1fbc57b85910a7a2bca206c7bd06da12d43f88803187210345638add0886164c52c440d86de10345688b0f0886164c532440d87863b4c7f1890f1ff210345648aeb0886164c52d440d82e61dbc2218ad5081a2b323b7ca5f14d210362e984652665057602187bd06de0db4513840d096a1fc43fc8c3916462bbc5708ad3163e1dbc23284430786) (q (ReplayFast.packedGroup 6 0xdf21ccc39707321cac20d87c5265e48ba29bc73314a109be01b826f20790e3e39a838e87231cd41ea8390821f043c92440e98a4a03a227bc11300ed13a628686dd127d126e15c913088bf03c407a83870319109e213804f009a50ba213c07100e60a9c7ae4415897a46021cac6870a3622b21a7c2ad04b9021e232808706930d241a781e50a6e2454abe434f872a0d246428037005e1054613816b0b0a53343598cb519220bac1a7441597ea00dc1b794e70d6630e46489211104a3d7cab490e2869300dc3598349082a398c65644158692302c01680372aee0ae462782eb084e01dc20a811300860dec0bd80811052431c06680d7001e14b4941885e884f0d24abb8c4f05d60ae46058c8517ea00dc1ce83ab06de0dcc05195b3187204e44128ebd00ea3d7c7ad8c91007e438c8d2849a882b05741ce8371150214dca6c434982ba0e741b881e50a6e028c7318c9b205a0ae4a6c8c850a6e321c1a494cd082a117c213449ba042309a1b6c58524dd021e232808706e20dbc18682d8869f3acc8a5408788ca13a4043849b06da2f345fa8cad2aee307c652802706de0dcc1a7807d104a3d7c810934c86db321c27b858b09ea0db22d6c57f0b9e49b21b6c07b10563e3460f836f06da2f4c2bf85cf1d5649b45ef87790f0a12f45e1818508a1162e1b7837302b605440c984f517662ef4287922702fa20945da8f5f00762f54044449b88ca13a4043858b093613d40b58bb6893711942d684b106de0db42d78779093516be64384f509ee01ec4158f8d176e177c9d545ad990e13dc27a8bb7178616143c285df24d916461018b748b17021c5e68bf5184e009cabf882d2012209465695770e2e1c2c1a7858b0f1e16b425e8cbd295a16422d6c0430f0a05ac2c2836d299a32d428d868722e621f44b0840312d1162e013957f10563e340b5858506de0db41b984b10b12302c01d818908a203dc3bc90828b13009cabf84eb9052091e86381d3816a091a043c1e5014e2f345fa8cad03a613ac61c81e5184e065c0ad8041004e05749098585236a20944158c911ebe3e947c6808701f2329417c851b27fa32d49108cbc89d707945fa8bcd008230e40ae83a7075655c40c981db242620947af808721c6022417c8c910a3632d4466863527cd13a623284eb09d1074e0f28bf518720e9c1d5938b184e074c0af8197131113de013802f177913a627b8c8709d113de1ce870b0c9a1d8ca6683a90c9a0e74161815d0e22194a275c64d08ca057438d83a909ee0c5427580a12462191c36344eb862a07942768c9109d648c227bc46509ee07943268711196a55142c444f788ca1934050858b09ee2f342788c908b23533465a44eb81420794274c4f91799119623284eb18820dcc4858c6918c616442748c708b2313ac6938c4089d711948058be9006e00bc83382db06e20dbc03e88251ebe0b6435982f918bd11965df84f518d10e063e095a716f905760ae82db20cd0d3e1758c4e86930bac1768c4282bb05741a48c85069e0e042c893cc8703139c1a7c15d06920d3c232815d06920e042758c4f0dee0d3c36785af0b5a010a2d7cc85179a00ac31645ad89620bc438b870b06de0db43c5844e8b2305741a783490b2244fa1c0c349069e05741c08591814211960ec8c3887030d241c0846503ca162c9b08381069211940f2858b02ba0d2464284f789d213dc5e3458b8756015c6e5924488cb0d241c08711195a11942c4d575192111960ae8349190a13c45e6434988ca16240ae8349072b558c6274349869e057434386cf06e20dbc1b6802f0b16010c17882d106920e522c5c02f069e1a1c0ae86cf23fa162c817458988ca0d3c0ae86cf17ea2f3428d802709d6313c2c482f10d0e40bc8fe80430b1732b43bf86f7197916261b8836f05a20be42bcc90d20bd13ae0ae836f23c91196232815d09d615e4abb84f5177915e62758465069e1a1c0ae86cf190e38ec1a144eb88ca0d3c34386cf07520e9c1ce83ab045a38ec27584f517ad13ae1a784652b66445c45892b30d9e00bc343902f02ba0e0438b870b074e0e7437b87b50ec213ac27a8bde89d71f543e18aa906a6283224dc2f1089d11961a7815d084e14dc22fd365005e00dc1b8836f00fa20947af9025007e3632213c037190e30cc4168825222e4024458947925661acc2c48eb3188d0d3e0ae83810e361c2c65a81e508be2f6c80580a3084e321c15c834f18b6331431191ba88bf0e0427a8cb4884f0e0465a815d082b0794051803700e6139c0288ca0868b174c8ba41e385fe146c436415d8702057420a834503c51056338871083c7078c6348381196a057414186cf17ea103e17f851b10da0cec000886f222e01f21a2c1e32aea324480584ef1799078e0ae828307021b3c1d4839d03ca51341a282bd081e078caba803d082a2f6c5da8bc70d0e55bc2658bb727e216140b585df2ab91056367837106de13ac16c82f9067621bc88b905e881f0ea40ae839d07021bec33a8345057a401c38e80c90e1614f2203c44b043105761c0815d068b402c0f1c3a9074e078a128c50d0d0e239c45d874711de21cc7af82ff146a3c34046833d2626117c47f85ad09361db495741f38a1a1a1c3a38f5f05fe28d4786808d067a4c4c3b4845f11fe16b424d92ae82bb0e041d483a702ba078e192944a82bb0e0412886fb0dfa) (ReplayFast.packedGroup 6 0x7fa5d9c04f0501289e513880e975b20949134ba387e606145ced37f05b12e6e27c84f51ddd10de16c843705a5217e1de885e973305d40a54a6d82ee29b246ac541009223525b8c3a321992d36992818907212d2e7fe935e9673061c0ea4b3787da3e8259acfa10d092b1e1988ac6964f0f4434149579df6516c777445988b2255c3b5485f88364d023e7c3a307660b12135c26b012d135e26b8f1e8ed71dac22c840907cd1d663ac871e883f00c442f43ab87562c9a0f0c15f03c1105637a84148827107c20947c78f9e1f1a199c51106652c860168b208c3318648bf474982be1d22598d48321152cb62e9956490431b54410485f85ce217a595c02d28b92c9e1d1949e9647535c89447c78d9e1f1a0ecc1df03b12c86176948a962b1d2c9fd4b0789965052582c179275d2c0ea738c729603069c0ff4ae3841617ea553c72f0ee21e2a54cc2830d012a3e04b81f90135162e1de858a94db06848d9485b82ee3f0240ec5851d650e4e3a083928f6b0ef47eb47378bce2a6231fd59b25f91706007823a83c3003c0058f5b1ebe216a093c2a326c503ee07d81e1024d14a6028804d0aa111f61d18ff288f32074201841b151d07f61758342826b04bc09a820103ee2c0401093152af607f42e4437394da543c5384135804204d40e285c503fb11e423e4135a0b20dcc00e812f026a00dc7ae89190b822a9c0fe81f50412170c084957b0a521384320863902aa18fc37d87751f8a1ed439b84d3263e1ce4407473795c61cdc4074aa7a0b20dcc00e812f025a04d401b8073084e405c9ef810924b2031c38487190a4e188c26945c1a0b20dcc09a85c50b8207d4553810896030dcc00e812d026a00dc10580731ea22c042e48f4d02112c060968373026a00dc00e820b00e63d442f8812f0e9a16ec7ae8919084e4f7c138959f16021ed439284d29603170c2e485f1027e1ed223ec47d05b12bf60bd928095f716140b3917694570c3c5154af9830a2bce0dd815490b7065c42d4af195523ef43624aef82fa49b2576cd3f0b392bae9918fad01e9195e5988b150cae2e7213fc05104fe191a574c3132085103e36b82e5081d2b9e18e82d905a60fb417b4ae59b32404a571c731214e1d8a570d0012102179456fc77d08df5254349434788de0d1c104909095bb120c36783351365094636b825128f12b6e11182f3262d2b663b9878e95ab177c7354ad382ee373a568c04d27d92b3607d845d10f52b2e1de82370b1504ee1ee926b00d604ea564c44916590d2e1eb834b097d2b1e22d8494879f0f3c22084be908b211404d4ab787ae01d2559c3db0ec111c67fe847095531b1413e86c8954f0144039810b202d2a8e30280229533143cacd8520878b116c13383c523ad2996375877d0bca299254ac5e929d529a630f9290921f122c0ba8f968f7f1efc4874a518bca31844884a2b85b2544488a934484c733ec1318fe68b27177c52d426397722edc528859319ea098c37386d51a063404a368a2a84c7060467b859319ea29440be8cdd2aae33cc0ad826314d2340c2f2802f14b633248a08a2a94d3060467b859319ea29440be8cdd2aae33cc017815b04c61bdc2ef82f1167a17c467e938100f9296e287950c8b2729440ad817d19ba060467b82630dd6296c3de859319e60e1c326929105e64f6c33a8677280e2caa2c9c18119ee056c0be8cdd14a2296c25a86eb235e445c45892b919fa29a43bc85932b1a3404378918094d31bac8d79117116200bc950930c94b71bac68185e50efa296c679802f14cb4a8450f4a5b8dd6098c94882f327b619d41c38b47167a2724105820d01e6542c3b9927e84c72ee45db82db05ca0bac67a8cf325221fbc10f853904c529661c382f3258929462798cfe8faf2e445c987d716d528ae2738cf89453494c8d74a278d7a202250fd2a5116e42fa506c0a3057200dca67891892eb0acc4b4c61f206125867af868710fa003478649558dc23dda4a9c7510e9e13724a8c77924f1253e952894d9ec23c324a2c2dd28ed24fe5cc8b9b0fae2dc23dfc93f166e1efc59a493f8f961f145a4490f969a2ce43eb8b4a921b541407848bb88da11bc16c489587863f8a446c6f30572028c55c84268e3b1a1c38e483d85ca3dd447388ef1ebe4184786800125491eee14487ba893f0c7cae843f1813a495a131c3870076525c07b82630176030405e821f25de127c1f8844c871300f410f8388906f435485f47ffaae620ca3f8d3db017a4f7a3f7c3f521e51fb62c287e98bc249b2388c711152a2a643e48a908e231c4455987d115451c463e587e3154d07fe38881ff05ca385a3b7d58303ad1c463888e1c8e6b088c26d464180b6190427047118e221dba210c57f0d7610842cb47118e22386c2738e1c8e231cd491b8e2103fe385c70e850d0e2201fc88b85df2b851eee36b92fe8e6b1cd467841ff9c3a13cc0ff476f89e6387a3b6d26b02711da625988068e6b13d470e472785d6417a38ec6d123f907fe70e81ff09ea33c20ffce1f0e3a38848978e1503fe489a38ed23709ce386a388c2591c320b9437584f51fce1c744589117235e1c449c4471d89e629842ef84e72b1a386c91b8e208e2322d4438822327b60bcc141910084d709ac04a470b8f0a49b2357c0c322e119464c5899f066a26521b2c36508ba3dc42c545af88f625122c5c72b0836)))) (q (q (ReplayFast.packedGroup 6 0x60c8c9517f838a42828bbc4ef1a5545c624985e903d945a62778cd4a2cb55fc90881fea2b713b477751578092139c8db95871c9510862e68420a2a313bc6a65149a81e2a8a854c177263220b4415887110aa124c85451318a5a44a60bb94408393071c0e4829f056a4f7c9ba5123817e008a589c4e709da36c232bcb130cad444e8918042a20f441c8898d4ca24730d4a0d8e6aa227441c695828b1a39441ead18eef051e3a8a881c39d07520b14a695101875a3ef46084e118dc61b5470850d5a7b23652869c7ef0711433e0c08ce4a19b02fc1938087007a0bd41c3906f28b2186c91d50cb85da0b94081509382d6098a847d16304c5278e30f89e2a04f0aac813508b84463b8456d93bd15a2455a841c327010e4ab451088109f5b2e644158f8d05da179c7d64b81870e06245c05079a7b60bcc141916510d92f8e1b1812f070e4a449db87ef01e6186c317894917c5385629f8a891c29409e0519026a0df2b5c3179382a0cb04bc9db47f1870e00e411182f321e62b6c96492c307da49842d78a210fe249ac0878110a09b088c3f792912b8a008a478c7ab11e1183e3c1860f0d3d041e642804b006a088c9f193d920e2008c08390ee8c931614a13425fa05a007c12f807887ef06141fb81548c8752f41ad40938c92556c321809305e61c4c85181b707fd411e00c9288a06b14cc29788bea02b348c6428d8a9fff550c16795889ffb06dc8354ffb9476480a7f9c0a11fe52ca623f8b288fff1ffc8714ff3a292413c91c911f036e007c5154165816a059406a4fe38be627f27e3cf5d1f8d3f5e9ab8fc1904a4c627dfd25114413ed60c990029f5b05dc3c2953716d248aa7d4c18904250ade15282b717fd3e5e9fc9168860b0c1447d4f8b843a0902446c6f3064e021c15c803729ae22327c3c18918813dde198842c9ee349949bd445988121162315c62b09b13d4e2f3817726f13bf63c28899097514f63a0853c9df300dc483c09d084e0c6c0e080928b0f161c0a4890722b53b7e41288b928153b76141833525d601d276bc01f05ee43e2769d2b523be429a63cc585029202d41f28c789d9f3b3c04f94811c5d2b86412911715c138569ea84d895c33d7c43588a19142233c70a492780923d7c44f808b124e438a528c5e5217e22c45288ae116d318245b44e1589b216c43128e149d3f15fc2e790d325713a263d090a69d0f0ff46cc4e858bce22a2741c6f724051d5e02487569ceb4c9c66d4d21a8723482733c7b1038a1722731d2d1226d39762c2878520f12d3e3c29495279d0ca61948b4e9c3b187c95a82b3006a012c70e4e1f806a187c70f4e3b806a088c56d93bd15a2441a710c3f3221d387e15992b51c3b01d470dd03123d2431270bc17925f138563c986ca9bf319cc6088fa09ba3122c9df4c35986a038c24781029b9f0be49584dcb85e20fcc96d4d99a1c63d940c982f92bad363605890c8829b1e142f392fd11624204800814c84d7012c1354d79801e547269fc57f23de538a693c78520dd340e00c91f0998b064c9f14ca186f6034254ac179152931069f283b90266512261ac48b2b7d22a627988a897cf1b9c2f58a5a9153139c6208e850bbe328474386f317ce1b9c7448c351ba254b44548e82986b139c74285df09ea342c6208be70dce3a246508e870de60ae461a81e5198a397430f8c1f2aae33c664d834121da505a662c4e71d0a177c27a8d0b18822f9c3738e8919423a1c15c922710563e3418790431d0615fc2d38c631ce9326e95a867f0a7214ec31893fe97cf139c6208ca11d0e326c27a8d0b190a35e452d802f17cd32862738c41256622c48979117244e397264dc2eb264e3972620c4f309ce31046bc850f015639a427a8d0b1d0a307c72e802f0bbe287a645c2f92139310627984f509ce342c74280371cd21bac02582e50bbe310427e84ff0a16182c25b8e831ba2321e96381ff02d63b42620c4f509ce342c01b86eb143e4af40178dd11882397263acb8703fd30661758c1898e70bd4a6a4c71a3a61722637c2f5298131863738c6098d3062c5ef4489934612244c84313862622ec1af425f857200dc30f825f256a098417a91e898c70bc4a644c618bca4de262fc3f505a91a063a7874b0d01249e0c982f9124d316e5ea86c698872f54a164c41856601d430f92b504460372619c191133d307e01b861f05663d8c90492b52b564a2c07583d30ed923a645792b889d352b447484e887174b3c1c54c1b9c32448a60cc6e31ea51d5e3ab915c98271bd44544c0b80123c325f6c61105162fb2602c57f0b9e166a601c3150132413400f8a4105b2014c3798f410e5a52e41af87750396485c58d4c018e9e52625ffd0df1089169e0c085a697f7064c0e5894b03fd2fb6353823d08360cfa5f4c58503fd2f9e8978e5c97bf029c4c64bd7830a0fcc9d24b5784be097411287410e3d204605f803b00451b0e3618b5686d7060c9a14093813a024a1b4c36906d62042224c44926752f5613a866d1f792f4e86393c8978f069c28c816b23651cf639e90ea978716148234bbf8bea27f25ded2bd09fa49ba5b4c52d25692d962e68f1c9417282c5b6855d16d1282e2ba856316c9035e3e287cb1415034606b800301a124c602485151262000c8da425587a209549b8466b8cd63ef25ddcb171f7a194a5dbc15f22a2561a5dac17702d6) (q (ReplayFast.packedGroup 6 0x3c748ab83f31b31075e48d8f1d1d160b9498c882b10aa05dc874804b006e246c7458ca9194a492c85e831f27c644143cf86c703263f2c269866d00ea54840808ed303ad3f2e6548ca50c5e381c2f192f09f574b9426d476f81523f2a049c0930edd189e41c839481271a1c7768f310dca1c747618093053f12ec4ae40939dda00f40498daf081e20f4141948681273bb41728f310dca0a7c0498d4b09e23e6c78e82f900ae45bc8858e4b05e63fca049c03d0d523cc437283f11e3a189c179809316850a7e77682e50dca0a7c6a580af09e23e6c9e58f1c853f0b947459319105a40249a4860902ee00f43728ca9194a012c179822315b64a4414f8a750046062c061930896834fbc952476f8ede3bb479886e51f56257417191bf1d863edc30882f7168146fe01e895d0dca060489b8d4b229e20b441590091f1a46b6a19902b1df944de0c082e300fe20b441590091f1a50cc5b48efc9a4f1b9498c84bb105614147c685e31a4d3eae7d58eed1e621b9417282f321e64a9c21f8e4b1fe705ac53a476f9e663bb479886e51e6a1dbc7f9913712ba1e140c08aad040a282289bceed12ba1e1479886e503022e4c17184bb00fe1414867c82b1f1a411e2b4859c9fe725743c28eed0dca3a2c2fa85e317251dbe7768f310ede3bb48238ff2a15f04bc5c04ff39dda3cc437282e51fe641260578fca9fe73bb41728f310dca041c7f9504785ca43cc9538a5907ca392c9c881491c0d3fce0558fcb85e627227d5ceed0f2b3cc43b7cec30dbb184414586e5005e0b7c9528f5520722094007821b05f23d6c16c83e507e646b472546b99d7e28a477445dbaa5a375a2dcd2f30edd139602b87950a16176c45786dd0d7222e417c8625214a16e42724f19815627f25d3c4fd24d91b7602b86dd0bb6145c3ca88b5115e1ae447b88b90c4a41242728505259d2dde017924896bf19545a24add81520b0488389ba8f9b15c451c47c78f9a1f1c56e87e30fa22e9a56ec7c70f9a2ddc3e48b72881726444c9840b131905560c2815493ab26cc4ea8add16bd27564f6832d13a93a060c4812f283139a60be90ce977719345dd4bfb83862fea601d3f91805371e0bb93a297531ef49cd4a4f8e9a293a4f1c2b313c5209e8a08ff28e7b1d4439e40fb878e03ea1d4c3a9104d2dfe2848b7e83e71b5c0f946658cca42ba22fc03908bd0f1619683c4921f0b844874365877a0d92410c50d10412b361e38acc84df013c13748278766209a5cfd52f1bfd2e5e5bf8f1d0a323692100c205040201da5afc32f13a12d6e0b5817d1b8d083e1078f1904292bde0c08b58876b0c74365432b874a0ed4162432986560ca457b4b5982d638f2157c2af144247b229ed04701c214f255ac8a91d012a461c783d5025e31522aacee31b1e15547344287850e3b8a542d2ed0b6129f653e939b0ba217a47454a83960253c46bd47df80a228b43208f5d00e91f663ec87de94fb4e6caaf8e9094af14fc6fa491d8bce24724f9d2a7031527c600c93d28cc719049a046598cb2198a4f7d57b00451f962e582128fbf1f7c3f28b788faf11ec9e847d38fa60cc41978a5c8fa7295c19a8a7c88f31f5c23c8b970fc22dba23cc7db0fb21f4c5b6440988f22a0c54384091509035e4f980d713e227ba4d4cb9f13522ad4558493f807202fc40b91368f8b24fcac08b970f8a2db2516c7512731159e5168b450ace2cea545c1810085088601c93eb04c2008411080ef27ba46fa23dc47f08f61b2252ac181013d293e39c8fca94231e942f8880c8f8f1f347d58b910f962daa202ca8b14e6101454847c19422293c2b98a5488272d6493d841316b6102c5af43818f820e045d487c70fa62dea912c8b1115e445c7af922524d1423694992c121192d662418b5924f54d069b784c109bd34562f38d14a67713cc69d53398bd6038a999c5e728094cbe27c8342a63706dc80f4a6788fe48a24dfc7bd0be5100e4df84031381297e53387dd14bd4c5e77784f91a552ec60c48bb0a62b0c7c97c52ff85f24aea97cc057246245bc057504f80ae413a582c781160a123c0c9954708594bbe66f92411a114bae2dd85f6a5b700ec67652d98b7e1392968c5050b614b3e29f85b0a5970c7c364938720ed4b166a1930f1a914abe5c38d34a5430a0c0305289808229b2854c02d1bb91dbe3b780948ddb179c37690a8a3d748dc8f5527f8b0a44a28e6d1cd278d49c61bd85350236271a20fc02f0a6a107a1a2c82b1f1a215441288b902ee068428c8345272d49be4298851108e3d7c9384f858a1617747c293b8a4cb00248d9524985ba296a922c033224548ee9089351104948b676e8336a44313cc6d4463fa69628f22aac50f0c7e38ca1a2c5550689042e019810b08ed485e2878d5c8b830dec0bd85c0a3e30b9c8f852159f76480e75e82bf0746153a143cee5050e37aa8f8c2dd020547be2798f24a3d7294c89c86411ef12f4e279834296ff142c2878da6825300e41c3818902522dfa57ed20d1add14be299852f1155107e1bd8afd083e2f4c4144ff5a41a16146b7416d82da3fd2707c58502d6383a2e0c5c101a945ee2bf917a9143150445051e9805e00b46ef47578eae3e94001914aa2d3139c8b44b0183422c028efc02d290945de27391769de705ac77951d7821e154a8e9d24b0c5d46ee9068e34a3633e8414d5197817e) (ReplayFast.packedGroup 6 0x1d44a90934b0aa63f4426983a3075e0134304838d18aa008c141821b1eaa54b46ef41f787ce00dc04983f1013a012c0389521013a00dc025807112920fc42e684030a822e240fb906a95272a4c4fb43e7806e0f9c30f82b3256a1a1470e80ab1ec64824ad5928b07c203ac3b64a938ac6281a451c3f313bd13ee3d1880c88c3145c8c643e78126173417285f5167a0bdc200803700ba19344fe8a930156135491b928f2aea13ec26d88a3110a0b341648b61214a2d4423095df07ce2e543b3921e952717d42e689fd015600dc5498b9f8afe2ad475c82e5080605dc2ec91af22522cf45508825105614b422381871eb621543a48e409527012c2fa87cd806e17342a08b892a424d2c03a8a4309a619dc3e6440385ca2e7a049c0931526100c77a4ca7a8663bf430492b687ff41c49ec90bd063e407c877879f22de0ffa549ca930806329c0494a9381262a4c2018d1e9a73014469c4d1f89ce13cc68f4d878a1e1bac5bb9039235e328c2e582f9104a002c10d82d305b23d7c04482f70876064c21982129a3f3c940288d1f1a73242c7e884de9a3f0fc46db86eb19320d0a549c0931526100c653c4f309ea354a549c09308062a4a441c883194b00dc55d4ca385ca0a2c9114a938bfa13cc01b805109be138426d8fd10dd63a4c2f682e515260d0c2fa8b3d048a092c75e8b6b9f764ad2549c2e50bda00dc3758a29235e13f427f882d201244c494245fd89ce47ba201c5fd0126100c5b58d931526139c77292372b9e3bdc75286d5192f0bac017859296d7139c77283f1152523e67e8943e8cdb18d469c88cc8bfb17f404988f9192e1bac336883905ca2dac31a8f69119a2e144a9803f2b4252bc8af82f924c2368c3ad953c992f246c94795750e6a325c5b54735807a1cd264bc50d0bbe1bac5148a1f004e347a5b5c4f51aa917f604985fd11f3024c2018c9716d520e6207828305fe0b9441e86090cfe189478988f311f2445c41c8fea992f0fc4ae79237192e143c3758ca31d9a0b942ef82ff257d328e2ef86eb16ed094645a8251115d32662ef8b76992f1bac6dc8d870a1a31a62ef8a2896d7024c20186eb09ce325c7948c9905ca3be45bf8da70bbe139c64c8c9716ee148495e8ebb17d6380430f82b305f20bfc64d8f26969f139c772493b9af2548a44ec5f50bbe27f2201c093080624ec6c984e71dca39b4287889d0daa3bdc91b8a9389ea34b249dce6d09ce3b9402b8f691dee143436a889d91ea553c86582eb1bde29a475244038126100c1728e970dd622746dd850f11e92276201809309ce3ca43758e9705ca015c7b48f3f0a1a23d2128c25110e223dc0f9466d89ea335a2fec4e72175100e04986eb1106024c2fe80af0dd60794201889d274e015c9479575122e560c31c810d26de1d6c49d866d0c3e0a84342493b845a0b7c4e482f7095e17d4896489d8dd622749b488a88807246ca1884028bfb024c01b8403246e573c33686eb0bfa220e2fa85df1e3119b63758ecd1cc214349b445fd812600dc201928f2b9e48dc37582df2aea17d42ef84db167a0b2416682f7214a2d84200810d0a9e1c54292921f09a62e54304951b0525100e37588a91d0a0b940bb931911ea0e6e41684fd09fe4024715929884d30b9436b868705fe146c41e840f1e1a28d47f68f0f26261ad413485fd008a11ac1cd429fa08e19220ebd1e70b39024e0498eed1e6a075c2018f330dae1a1c14f86871dda1b5c172866d1a96453c0138825205e3d7c3bc80b71b5e220c761803d09de3c7446fd28f0e6a55d2441cca505123e7417c84ef1e3a015caba8639214a4aec0de81c10cc919b601b86871dda1b5c6548ca51df236bc41e851b05fe103c3048283206219fc761862524ba46ba201ceed01263cd4201866d1a96453c01388291046220c2778f1c910736bc0208ca9194a18d44668f690c8230443628b85003a005c260879f0eb6492c33d86830e7a0a0c7e783dd00c203d408f8e068cdb3bb404984031b5e0b9491b8f1d0a2a0124336895d0f0a060403f882d104a20ac804888f1ebe227c7c68f6505f21b1c822862507ca1364216855d0aae0cc45a7466d806e19b44ba8ec28cdb3cd425a84010092145426581df05ca328c653802f235e20944158f5f1f1a3d9487182f905f60bf40c98ba31c9605ac63c8e07031204bc109866d2722172c49d466d9526220c50d44039236466c8748f1c83af3bb417280931d164c644128f5f03ae100c6d780ab016e3fb42078d4b1e3a0a0c89c44039dda3a2c1729319105a4024aca80431eea182436b84031d86412428ec03d28cd100e7768e8b05ca4c64416900924f21e0c3bd959500863dd430486870dae1aa4438906102ee328c653860d0806352c0578289260e2724499899f067610ec17c89e124621dac469888911be22b2201ce8b006e134c29685f50806178c59e44039d1605dc6518ca70bea178c8948aa10b02110c21d88ab16d62d84444876a83af3bb474582e5263220ac42a817701263cd4799866d12ba122c0eb80ab0806307c28e8d4a880702ac7768e8b12ba122c0bb82e5263220b44478785085a0f942188ec305ee0dec60d84031c0e02fc87b815883af075c776466d9e663bb474582e5263220947af817701263cd40eb8daf0cda352c6cc8ec30c3e0bcc94892a718d13666020882910460a24980466da46e))) (q (ReplayFast.packedGroup 6 0x499c2e685190a7e45d40c981a711ca393a0edc6d7246e3a3c8d7882503b64d446d941dba35e20ac42a85d9005e014401b928f2aea136c10d857f02ee49b476e86971ea9042e01b810b00ea01dc681801f009a2b9c2a98a210eb628f410081fb02a5042e15382bb021649842548fa10f4e1202085c037009a06d456880c302224d2c4ef84d3059e316a07fc3b501fe042c097812d01260b9407681db05ca466c2018843009211dc0279054876b024c07682e501fe076c8cd83b5021604b409791e9254a209444f8f5f08420b942af84028217024c07682e501fe076c8cd83b50842042c01b8075009a013c01f8d0308ee0f5475c8da5005e2f1c2d18e4087ab01d400f854107aa2b9c62a43d580ea00fc68183d5104a01fc0ad818124a2010a1eac5111ebe227c26c86250d061d6c1ea8db529d2457472845a3a496060c61f91870c5d11de172919b0842148c1da91e908064a9428888251ebe227c2a0884309b2022c3128331065e1a0c33f8af50c3a12a455944219802314c5fc8c9505f245621dacbf5189e32445fe91588217024c17280ff0a4603b40ed842102163e841da92b51bf2304451e86310be618bc18e9084876b19dc5ea8a3d0be61e9c1da410b857600dc0858477017a07c40fc81fb01e2464c29c8a3d0ce61b1c362894105920b3c9258a4f08a5108607f809301da0b940ed91e9254a209421084028abf14447d088430a8201247b284d905f2189436587a72a5e3832240c1b908f70fe42404421913e3d7c8cd88430a3215040248f65231e13620edc6d711a63c8479d852303b604bc4fb41db8a821b5c763802f196a32e401b80711b66012495288251ebe3d940ed8331065e01d457a804f009a12a20edcec7005e00dc0388db3254a209445c8cb519720a0c51f857f0b9a2f1c2d98e4f03260aec23b9197166e0daa038c04b013a01c207fc09301da2a4c5b080ff29ae548401b85f503b602ac03995ab007e013423d833515ce157c627802f0841157e14d873288f726dc4dc85a5237a269a0edc09301da2a4c5b080ff29ae5484805804b03b6168c2af833508f61cce2fa813907b20f8450545a3a9ae19fc95a86850c6e1ccc1f094510ec1157e549809301da03fc5b0804b03b6402ca6b855f08f723648f190770d8e11ec7e4455f81262d8402581db0bea548409c83e109a215aa0edc101203d03fe5b0806700da548401b85f5203a409407f83b703b503fe172952100da019c2fa901d0576157c07f81391f42304423d86310b461eb431740ff825603fc0808abf278254ec0a94abf9506062c12c89888abf01b415d82a7006e134c33b8bd50d8e30441dc926b0592157a549c0ed01262d9c5b08037015601c4026855300ee0aeca5385f5171a14b45498a3d0e962afa5c6c03709a619dc51e4b67a0162d8401b804b00e201d42fa8b67269628f43a586730e6637e43638091022211dc8cf4b67806e012c03a8c4309a52d8636b8ec710b646ba5a8c00f1ea92afe5738a2083b70ec43a681db0b452a4e5fa8d371871216e4158f8d104a3a3c42d8f2094df3a3c6fe8e0a88432fd461c851914d90f9e9cb8e8e83ef04349f140ed87ce07dc30f92b5056600dc70d861f256a573c9a582b30d0a00dc8ec8d0308422e040768a8b153e159450d4421a0620e3a0fbc42103ee25c62128ebd0c263eec9334613806e134c3338f4c884b014433984e083ef10849338421246e0b941f38037012607dc0978fbb23d2134c30492a5105a40247ba89f683ef3f4429f842100a248dc0fb82e507ce077c01b80932b8e0a0c49c8a3f019215fc2e684610a32103c763802f235e008c41688251056086c438886111723e347aa823b067e16c42d38613084911866c28db308c246ba49cc9390af625c251fc843081e27dea978e0a908754bc6b0442181260f9c1728523084204bc42189f70a82100a421c3e7084204bc049820b00c61f34201442181260f9c1728523084214ae4c0856513ed108604983e705ca148c02e8421192203ee2a080fa8843024c1f381f708420b943a5852300ba03ec2a08eb91b4a2e5c5b2857f080646bc412882b12c23e3479085a72496010c0c4852b0a5a18bc35d8ad716c114ae01b84d301e219dc68140fb967628fc17b857708022e240fd820d040a2afc5b38a9f14de225c421817d01f5148ead08b50884300dc21085232a422a4a291c071009a154c549442181261084ad08c910a8214ac031952a88430b941f38093084204bc105820900da47a434292a50c1220b480486a70ef2203ca968e0c8843024c1f382e516a2108429185f3147910861728b510afe14b42108d03147a1734295820503f64a642a0815316c305ac72044218a5a0b945a8857f0506108451e85cd03f64a6423b818102d6010c2958541192a39047d080bf1e11108617291e9254a20b441588711f1a0cec19f82f9147a108435d952d03f6010c0b58b608f471504295ca3f0af62e32291c09307ce0b945a8803709a6148ca6b868300ea340c4fc804d0a562c8c25490a70f3e201c4068787040a010c17b818114e9148e01b84d301260f9c1728b5103ee0a0c15382bb0ada08140fd820d2a5a2e54291847701e645e49b887a318562fe464a875782d61d5a3d1c6170772429c81d87a3100d2e568f484031bbe35842b38f9d00922f1c17b82f916c32e8c6e44b51806e) (q (ReplayFast.packedGroup 6 0x17e438c854d0c06188c07383d104aa0afc138843681cf0b9407380f30ace112c7db46238c120b9499480e70ef247a45a045f981da1c941728037048a024c41f86231d5e1c2439f87310a9a039c2fc812f0c56199e3298631aa5e3822315d2e103b6440457882090416203c3db45f9806e168c681865301ea1082073c2e501262f542d980e70acd16ce14181b905ca04bc033806d24be14ae3638a3e81cf0bdc51e85f3096a201c07382050a55039e228942101cd06e6025809d24be025a0aac1b907de05522d1c27f1fca40f22cacf231b6a1d5c72844818582441c58643d5946e0f521c7c4ef1e3d0ce62768ab4849b13b46d2424b834242d2122c0ed01260ce412280af04961b94a2d8e8d1a9a453c4128f5f26b645146d8424b8b9a0e3a122c0ed0672014401b809305ca0914372945b195a32c4746864109be08ec0bb85d326323d3429f852d105637d426988551b62182476e87d708423f4426d821b211a3d541268342848b0b9419c80ed0126092c2fa85cd00a227f459e80ab251e32947dd85251fa2190475e82452429092e172833900a200dc04984d31e9a137c2fa84db0b9a2e0c59e824b0cce15bc5c843e7806e134c89c89c92b2e094c8f543d5a2a23c7a19cc09301da0ce451b82e51e3e0f9c26583d487cf3a346a68db117ca4d6a1eac2e50a220f9c2788d0d07aa174c98c857f0d0e20946a788b925950f9e0578f391d1a16546a681770ba615fc013926d0f0a0804021433981da024c2fa83e7067202ac2e689fd0dca3a3478f88d51b610f9e9a585cd0afe14b42fa82e507ce1b945c4823b0a822ad21f3d1291d190ce62fa803701da024c19c85cd07ce041c172945b12da16542768ab509023c822cacf371d1a120634390ab1f810f9e04983e7009642f418f93e31652452436343e785ca17342bf85f528b6234c59e8b8312da0bdc5cf95310d0e42ac90e88250b2a01fa19cc5f500960ce408383e6884354b470443e785ca1734a2d848112da54bc34390ab1f82374a19cc40323d217342bf83e7254a0ce424043e78a2215fc8f48edf254909ce10d8ca283b73ef45ea8b1c81ff27cc0c840ed81da024c0ed827301fd0e3e0578bbe84e718644a9861f200e19b429682e5071e0f9c8a788250b4a02a413985a30841169694787352ae90f9e1728bcd1a9e1b5c343857f2a5e173425d929919d2010c0b5906f19f50e3e17280af071e453c412882b04e63e341f3438f9a1a08ee2bf912881ff03fc0ed80ed01260e3c8a7882505ca08ec0548273084200ec2d188cd0c823da433686350ea256847e88059295e457c6089261229a1d6c59380f48b47453c4158f8d104a3d7c6d9857f0b9a4a1c9a685a71c9e064ca1180428843453c4128f5f13ee457c17c9183108508ee8a7882b1f1a209445c882d11ee2184804802705ca4a3caba891b0a7e3f4431284211d8e15fca9785cd0512382c2d3803b0086136c0c4821b047e08ec304837509a6157e7dd80ee8843015c36b85170d0e49e476d86b10ef20be43c990a525f22a3c95d81932722202c80c85b2871f03fc0ed80ed012634748d7882b1f1a209445c882d11ee2f345e882e50afe54bc2e68ce90b4e00ec0218189071e02a41398d4f119a19047b5866d15ce50a21c7d28f2aea246c29f86251a9e3b6c28b82f9276245d207fc1db01da024c05780ff1d2217e46a88ec90bb2048c144897f1372574c97b40ff815e0b942fa838f01fe00ec21088cd1ed219b431a87512b423f4402c915f24c21d6c3418fa322cd10868a7882504e620ac7c68ec71d1e1764091817726b227f434b894481ff453c4128f5f0bea04dc2108481123619b4497860901fe4d748af4481a1e229ba210c6d713fa15dc4c0438f815e347468691af0bb215fca9781772252209441589c5133633a42968f5b10aa0bdc223818700761d2467d42738dae1a1c49990aa83b7024c07681db071e09cc8a7882b1f1a0b9430f84ef16ca15fca9785a728c637fa139c61f0c9a35041728bcd17a200f42bf952f0b9a10846748825118201fc2d3816b008633ec1c380bf20de4edc784822528b245341398260871f076c0768093071e120401d82e509de3ae45b2914f0afe20b441588611f1a169c02181890abe18248c2852d0d7605ac9208e408abf0a2411e894506ea044ca7480f322da3902240c64d1a8234748d78825084322e444f8f5f0a8214442bf85cd26ae3acc2d885b30d161a246a7879308d61e6485e892319aa23840248f6505f618aa1c7c0ed01260e3c2778402871f0b94a978ce883b703b404980af0842076c30f85f50bb227f44fd86990d1a1a5c2bf838f07ab3f5c6a0438f804e4a5a0edc09301da108405782e50ba617d44e289fd05ee076c1c783d5248211de0ea8a8313550f5609b83d5023625fa210cd0d083b13bc55a43d599d213bc6ff43b594fa27f21c7c38f203a42f418f841c871f080476b901c8403407418f9105003e014c83b93b305b103fe66a8d7b1b0a358408c894481db03fc30f92b50a5a03b436b809304020ed430f82b30d0a37a49058037240240c48be838f15220c7464d43b585ca15fc2e6952f2532382c0c094628403573c0ed8c1f020e02aa0edc2e50dae216c98c8e8e81ff03b436b809305ca03fc91b8ec7005e076c9528825105622e47c6923707e236cc2bf85cd2a5e169c70580430312) (ReplayFast.packedGroup 6 0x42f22d9c387009600d411182f315b6008c961940c8b470b941034595a7be1f7a2b3c561153d157e15995c68a9b1b94148452b8afe173c285915f0c6a0be436292690f2600fc54245258f1a282226bc4dd170a23e2240c80f08e6201221bc52d121910863138fec882712d40c4840303f6508a201c80d225a11fc10943e7804e4a22148c2e317d90926381870e836b001c7b8404f8126013c0da824905ca1bac28585cf257a23d495c8a291b9a22c488b807f2622545c9208e5a8493013c0da8093049222a437582e50a1623d2124c2e5009e06d412486eb00a2100c05591c105220f9a201c249009e06d4ae786eb020e220a0dac093009e06d4124438fab2e2daa13bca430af62e420dac6eb0a160b94273838f0806175451490bf143e22c401691171bba01fc0ad84e71896311c01b931102d63ab471283f3187e2b5c05f836b0a7614e438f8f0924a206d48518a2104ed100e2ea82e50a1642fc458911700fe056c50f8007005a1bac20183630002139c01b857f262205acab5822308262bdc63e8f07017e2b4492293dd24c228841fc82d8882741e45f14403a22e139c5ad9311254e37da1c7c0370dd6142c02883f11a721acc2ea8a29143e00b40ed9237071e142c85f88b1143e001c37582e5222e01fc514857f262205acab58eb51c5a317461f924515ae08ac317438f9aba20e46f24249809e092437580af11390926027809304920e3a1ffd28f287642921c7c38f09ea0b9427386eb0a16175451490bf143e346c003857f2ad6348c48d915f199a0be45f5438f8dd6142c13fc5d514522f4a124c249009e024c13f84e70c3e1bac28584f50baa4ae450f88b1005a445c6739311252234d213fc61f0b4a401c05486eb12a6142c17289c909ea175485f88b12b72445c31c807f02b60bcc8498e69271639dc7314249809e092427384f5146e3512124c04f012609242e5850b217e22c488b82e500fe417c988816b04c64a9c99d4249807a013c04986eb0b9e27f446f80a8848b203c361880c8373149493340ed8c124ad2073d0d9122d013e04980ed048a013c12481b90dca3ce43728d4d071e1b946a6945b0dca453c4128f5f004e039c13f8db100822f1c9a68e4d03260de2073c6e501cd09fe02b83fe83730924027824501da024c0dc827f00860b8c157c785030201fc4158f8d22f509fe15784f904fd0abe5e88bcd05ca0abc02b952f071a33a207bcfd10abe03da1c6c03d20990b1e11192a713dd09fe6a682e5229e15fc416882b10e23e342778f1f0c6217342d3804303120abc48f827e855f0b943b7427f80ae4be495d8e4d02d62a82127c181194d0926027824501da024c12486e5049e3ce2129c017203d093e3728d4d229e20ac7c688251ebe0d0c16f9107058215fc1ea86310b9a169c02184b50312093ca2d86e5063e4be4a3e87d2849f02a46d8935d136509260dc80ed009e441c160824501260b9456782f715ba015c1728249049e2b7402b8f9b05f24aec2e68480849f2b741609107159e54bc2e68ce9090200ec0c492bb14c60b240b5912319f50926883834315ba173402b8f9d25fe12020dcc0ed07aa013e12280ed0126013c0dc86e528b60b946588cad0c6215fc2e687f1008603ee0c080fa8373516c12480510c8206e426f42498dca0d0c01782df1e3e1504288945b0dca15fc2e682491c9a3ff46d892a500922b82124c16b0102209441593571f1a1a3c9d542098aa60e8c1c6404f81da013c0eecd3903b7014401b84df1e9a3f444fc81b98372149403292b483733d0c90140fb918e169a032c7092b81013e01b824501da024c027806503724ad49a58e1b23b24c8c07d41b9812603b4122804f00ca06e4310861b006e2bfc09782e50c62194c5dd81db03ba09f41048acf164a0cb459941dda5c23ef413f8aa322022bc413e82f320823f143ba80c521f506e630d8609006e01d42d1801f23ae188c991825b05b60bcc0218a8b00fe20b4033d0092865019601b923500ca54840978067256a56ec7f2864f01cf3824036c2e52a5d019e91a825317aa0b945a18b451676195426b4065806e48d40388067256a4d2c2ca824d0c9e0b943a78fe5058e1c6cadd806d01c2093ca2c80650cb501b628c85b30506159ca7482af086e1e9c0d386c905f247da033d23504a609245ea91d70b2a0b945af8b42809f00dc12280ed01260b9407392b500ce013c097931f162e1082027d34b00ba024c03b80751a06013c03686470e321c1c38995bb01f64c8c3b183db29d203bc1cf841281f72c5c2ca406d8126195c07d8f1e80cf03b4122803703720b94049828303ba04bc033806d1ef2497c13a852a83bb03b401b92350126039c95a934b048a06e429682e50afe16543278fe504ea56ec15f83d107ae159ca7482f7086e07740c4860281cf0b9412280ed012617e4383860101ce100c57f812f0ccd100e07680e70bf21c642a686010e0e091404980771a06188c991876307b60e7c30087070e321c9401b84032b7653a4077841390623ecc02182f721f6104a311c6530b2b1e8c78f4403806e01c4126860905ca100c61f80f501e216545a682050312080c7db880e88070b9420191e9107a4a944128f5f243627da126c24d1b6116ce3d18f2281cf17e430080ed006e091404985b309a2039a301c7e526a510de3d18e4081cf00dc12280ed246a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1674a2d85050d4a3d343048639166a1f9c33245dd904a3d7c41688f710e21ada210d19d0a261774210862b82fa05ac57e8d608bbb12d42f8842102d65204727864f1c8110862f8919d29020b9403f84b50c5617742108193025e3ea235bcf21191e324c134451385ca467402183311b6636942db84cb0a26081ca098ff51ac10cc6021878503020b9403f882d104a16dc4478f5f1e423d9417c868306624252341c18100fe20ac7c684bb1dfa14142b480fa8b2b00d42ca431d80e21e942f88683246e0c7425a8a11230228ec3c48aff1d790c76038930f0d0648dc02887a50be214ac18e80372a56137c3ef85c522320f5c51d4683a61e17c482c82e50d0612d48c087790d6e1a64720858502d601fc4158f8d1de6167429685351bfe04bc0c4940914251ade172930f233a35bc0b5858517ea12d48c087790f4a17c482c909d15520c7435b859d1196418410384771ac21fc46c246b797ea14b429a8f871ac11a66172930f0f4a17c428a867702fa05ac6138dc90fe2249c5d68e268d070b94987804315161e1434c8e4100fe1614341469980864c3c54582e5233a19dc6b7868d8b0a1e1403f8683a19e03ea33bc0e70ccf064c81f465b8db6255a327c2ff0d0e1b5c0248fed0d6e20cc3c9900112a2202a210c4210ac6490c315c82d11ee402441292790ef2202c3c98a351b4a20746b7456385ca158a210cdc91c1637fc6b08585099610822eecf2101ce36ca2dbc82d201256522b1c207104a3d7c0168f211b66393c26580490ac516960718f231b6a394417284cb005a081c02488251ebe158e90c8c788a5749cc82244d789e6362223bc02f268d0e3e28794ec855f36cc72794f51e6508462409392841736440d38e3481cf47cc03f408da2b63b8a023c5190ba615fc955804711821a1c78a4047834215fc95581791182232c7af88b91e2a215c8db92e7011a16dc34581ed008e48f423482108127139c750407180e2024c073804f041602bc32782af071e227436a86e309ea104e698891b1a5d0e3e44e86d50dc613d46678d2f1a6205dc52b88cc855f13d4683420b80e2039c049850b055e013c2ea820b071e17d420984d72b9e48dc4b884770daa3aa42bf817705d6489c017823b104a16b42b7868f12de21f223bc093009e0abc0738071041611dc1c744d7810632940ed84770dc6435223bc5f5036a104e2ea857f09e639bc91b8e7108071b54311438f9152139c01b85d50bea06d436a8ee9071e4f64750438f89ce15fc25b8deb02ee142c1759227047620942ab88b92772196c719420b806e1754055820b066644e444e85f5246a1b8c4ff8d951cde158caf1420b89ce17544548d8f034217d42bf84b702ee26ac6f58b39133506d60bb85dd0a1623d49bc8e9f0d2a06d2038c20b00e2039c04982af009e0e3c27a85cf09e634bc48d85a51a62345c95988b7244d0e3e2e7857f010e02a41c784f5096e338a1c7c4f5007606245e08ccf09e634bc1c786d51a6218d432084d7182245321c7c5cf0afe4ae449988af2ad63d7c45c852b1a61082e03880e7009e193a038c09301ce0abc02780e3041601c40ee833394a6014401b9237071e137a038c037010e0a1c097807104dd082e0438333050e0774ae7923712e2082c36a952d1be5082e2e7857f0a16100c95c92bd041622bc6f9893924c5100e285857f0b9e4af43118df2850f139c14385351bd50cce04e84b5025e062413783332b9e48dc4b8840303f6104c28585cf08ee05ac3158d811b2e00bc36a93788c5705aca7a81a7118245ac3e044779ad6388c71c82eb005e18aa209c12f08250cce028803703b60e1c07b84de84df139c6328d8f0b9e042c719816b29ea209445788c100fe4ae4100c69b2755042e0c4812f20ca02fc1048f0924a209bc51091211f8d039e0858093009e038c1578333015e34ac735857f02ee484c412882b1ebe21549ad8d9101ce3acc1008ef086670ccc73581770ba617d4a96899b1bda061c71a84770336495c4d58ee3232a4ba2199c0ab009639ac2bf85d30bea0ccc33395cf246e3a8c4b88ef105d6489c28b86870476209443e856f12dd199e73580ab009617d41998ca5020e076a199d52d1bda174c0bb80371dc6132c28885410cce3bbc32d8e3503360ccc9f98b2d119e1f3434790811de5196e0c380bf153a548432d466789da3b8a32dd34b01e119561758b51165d042e02782af0126042c695802718da021ca968ded03124c5c32a8d9100822f1c71a80bf1e1213bc7718fdd1d461c9c4128f5f269a195e0c981528cab54b46f68189007615fc636808709de3b8c02b85a5123655d426f8ea31de218e407b84db05d6489c28b868707062094807887d214a23941648e350ca705ac49e410b809e0abc0718093096a15fc08583f100a236442e684b71bda04bc0c4911b1d7a0774ae79237084a3a8c201922703f62094a7a947f1c69042e2bf84b51dc6173425b85411bda04bc0c4810b1b220274adb94bb232a38d40b5899882173b8c2e6857f096e37b409784ed1dde042c30f82b3070e4762085cee3009217342bf84b71bda04bc63680871d46489c0178825178e3acc71a810b1de10abe02782af0125193e27384f51a51039e0738ee2855f432c15781028c8f1b44316462b8daa296a313c57f0b9e03ea311c96d2ad5180e43888f71ebe09a22fcc31f284a) (ReplayFast.packedGroup 6 0x20da134c1a30dd601dc038919d04d20f2c13b8d66879701c40d1807704d20d8c98e805109be152c5168f4d0dd646741e582fd04ee13cc6b143cb84ee2f821b1c4e70dd646746af82778a6a177c5de426984d2143c17286eb04ee177c95e90bf1c260bfc5f5427781ea027c13b805109be151c7a68a2d0a1e1bac31d85df257a2ddc60a8de704460bcc869427785ca139c3758e05005a164a134c27704d10bf631c8fa11eba3af213bc50f0dd60f2c07a8051145a17c428782e50dd6177c5bb90bf167a54ac5f5837d05fe37ec1798de484d317c428782e509ce1bac07a83cb1bee177c5bb8b3d05e637720f9cf5f09ce07cc24b8c2104d2391a0f9c2e509ce3c1c63d81f324f101de0d1807100ee038c13b812f0be212d40c48213038a06fc0c9948308ca48348ce85bf09ce11946c78e330a1e161431585df05d6100c75087f11dd109de03b80710346038c90685ab025e139c081878508ca432c03f882d105640247c6947904ee014451682fd1cba38e213bce5d1c6501de0d1807100ee09dc0c48363241a04bc32580511e9a3af451684df04ea152c25686eb03124834097919d05ca193c2b28d728c9f0b94375818906c61004906812f0b42143c32782130b96287c85f8a29000222c488b80cb20f23b3a256c4ad09420ee2327c50f0326108c3158c691c5d192e37584e71c920b942b24277825e17c40c484b5042607140df819329060d8c906919d04ee16fe0288ebd1e06137c2df8a3a84ef1bac27382e50c9609dc6b6464b89ce143c31585df14522cf41798e248c5705ac597800324c915962c2816b0bbe286c1b6c571253109de0b585df154101de09781a304ee027c3c68a5500ee1bac3c28aad040a177c5c9427783461bac03885f1241a04bc01980f50aca014475e836d1c3e48d42ef827686db0b9437585f105ee0db22b2c6eb09ce2d6471e860b0bbe161441b8571148503d6375913680ef1e1417186eb00664c440c084bb1392282441585051f1a1674296890500ee2b2407a43c1a0c20e521b6c5df16790c7626f92e513dd0a9e3198758852305ac7134265a18e49d20d1c0710522068c0d2c17d02d646ec6f641a380e20a44071831d233a3644778851b0d0e17c46338c6b054e01441b684b50aca37b429a849709be38d429f80b50b0a00b428d868724862094414882b1ebe400c43e88a5218e3e340d281a3099e003406a80cf0b3a022c1e0872b0ef60c04132456598da1194097920d031238d410981932006209475e922708463a8a1b6cef10d0e31b4232804321961e141b68ded005a477c323882d1dde402493386a51e9a152c3048639263a0ee43ad8b3486db0144778868718da119426f854b09761b444ab931d1e050a9e8ce8d911de2146c34385f11dc6132c15384b506da37b40168535092e38d42c280b510fa20ec46081aa892f17c475b81bb026a51821b6d19d1b22483471a858506d90a9e8ce8d911dc60124778851b0d0e010c8658785006e0a7c71a920d1bda00b48ef8647105a20947779009113e1a9430484d324b256ec70a8a89054e192c33d429f8f0a132c2c2887d11820a7a18ecc6d08ca0c741bec5f105fa19048bf8f5c863b4c3c71a85850be246746c88ee3063a12d48c0877906da37b429a8aec86db1454024812f0312084c0c987ff000646ca18ed30f1c6a010c865868c85fb48dc3d280510be23af426f86411476152c254429180e20c74148817d1c1a48340b58e50852301c48ce831d1b6a0b9465d8cbf00fe20b4412887111ee3d7c1348f3b05220df402892371e721b9401b8f4d0c761084706853505fa05540e290a11ca2172c1b642fd80a2137c2a58641246e3ce43728401233a36d41728cbd197632fc66081df0fbe3d741dc82830eca4f7c1dd833b067e28e4764883f05f60bf424b91fd0c22520444985051492394456688dc884304bc0c4807514361d942bd8aaa86fb0a44038831d197646746da82e500fe20b443888251ebe32fc47b82691e76227c65e8cc11e46012428a8f6529020be436386c909da18943d585a51e721364706924b0aca155c09781890c5e285a148c31d197601c48ce8db505ca01fc4168871104a3d7c65f88f704d23cec4158f8d10c24024021837d246e3ce43728291049e3b221bec0431b6a0b9403f882d104a3d7c4478f231eca0be482283e50d061e147bb431d863a01c4210919d0cca36cc327862b06f9159e0dd818504290df602184b50dae46745f98bf705ca17c42d081df00fe20b44128829105640247ad90c724f23dd43bc87830ef6202c40786c31ade16142b38d61005a14d405a894b1fb612dc06a80cf08c60f042b081150362229c4268879115618341be4567825e06241098a1b154216fc2b346c3a41a061492c8a891535199632780430cca05f40b594811b92393c019812f081e0a0cae346658c9e010c25a82e50be201fc416900911ee5204332927928de28d2332c2e500fe20a4863864f008612d42f88e4f0b0a1994705802d0a6a49da35bc4252469199665a8051145a0b9409781890426064c0df81c5165e3c0c058800f1e6e2e046518ec68c9f0b940c0878500fe20b441590091f1a56543278e4f0b0a167429685351c1604bc7a692b517b23af2327c2e5030201fc41690092b2a32d44158f8d0f0a014451685f10376483492c931d0b8a382c2a585351dfa)) (q (ReplayFast.packedGroup 6 0x3d603786fb00de1bfc04680f5020605747a686bd08463d3435e810302ba0afa046c0f5020602341f8806f0d9e177c17e43f19de21a1c03786cf09750f46071833189ce0fc4750408d81ea01bc04686f10662038a17ec2fd02050cc62f0810300de1b3c17e408d81ea135c07a808c85fb432c39840f581ea0cc4096c03700de057437d86fd0a263af40968f4d0e9e19a417e84d324ce4c747dd433181ea01bc0ae92370dfe3d3435e86bf0e0e0f4419887bd00a228b426f8641246e1aa40ef91eb03b60b9417b85a10be24c3c2a585c51136063c25481f514f629ac5388a1308d21e741e3903687a30f44028812f207a1094320923719123d340ed91a90be2171451391a120891c1e15f842386623d340288a2d09be190491b803703b60bdc2f8930f0a9617140c7931d09521f7c7e784250822468451342bf857e0f4669c8051025e40f451685f10846171215fc051025e40f42128641246e322488d8f4d03b60bdc8d482bf0be2171451383d103e24684208464b83020b843834595884a2022289c6711e990cc669c825180a2137c2a5931d0b2903d6037864b0dfa0cc438787bd0d9e182c27382e501ea3c1c63d825126190cc619880430c9636ccaca88e71b4a132c343851328e10cc632583308e1f03d4395464b8e1e1ca403786f10d9e182c17280f50c951cc625d850501f51cae2738d9a8ad316742b4859a8e531c3c27380f521a11c6e3c2882d105640247c68899279d1c3e02182e500de00dc36781810e0f01fc416882b20123e340c091ac8d8711542d1464b94a2027a2d2c5a51c1914262848ea6871f142c1c7459580a228b42ca40cd86f605ec0664603a48e461a2f5cc49188a360c22a8ebe8b5711548d7457b8a1e4ae42bf8961115d155e172807d08ab20b4301882486fb0b84884807e84d347a48d7807b02fa377a049d1af052101de2ab84d880df01dc3be80770f7a024c1be857b0dce28243c6806f00a244e488d85ea80df01dc3de8037012614dc1be806f04d215ec37384e7140e1d54773437d80ee1df42bd826900ee1ef499c86e701260df421084e70f7a4ce4373845486fb01dc3de878d0b560df22bdc0770f7a024c29b8269006e3bbc3be85e10dc21d54325857b00de2e94201c4030f19192e0b5817d030238d46f69065008515ee1be933717220814555426980ee1df4134442180a200dc69c890b0d66520451684df071a55ea134c077012609a432586e900ee1ef421042698c9601dc3de80930dd215ec13445eb80a24cc495a862104ae137c3c58fd12af61dcc57c457b880615ea134c26909ce192c03b87bd01261ba42f5845585e6100c5c9837d0be60814106948108aa0e1c5ad464b80ee1ba43de878d141201dc37487bd0f1a09a4049864b0af7242c69c813514963af4212857b1749192e27387bd0f1a1ba42f5860b17260df429085f3041a22c45ba9117091a2d642d1920d1bed10862018a0884d301dc3be842104d201dc04987bd08061ba4504406f961245f43b28f9f00dd1086210826980ee024c3de8269080601dc134864b012514de159861f0a3e1a148be853723b1192e3be82f30dd20b945a342698dd21ef43c680430efe123454582688b270b944e4442180ee1ba432544038fde100c381878a8807088c17990670fde1e2c384870707110fc601782eb0dce139c913911717ce22c46c792b9233a3b92049c593084201dc3de933901260fc437380370d8636043be850f17a6148495e9237116237647549081025e13a477590cb0806388a361c6e70cf71df401782eb244e4174929464f85d600bc9138a5b222e4dec6c940938b2610840498593084201dc3de93390dce0bac0178a5b00ee1ef499c84e71b1e02748ce8fe28b27108403b85930cf61b4c370864f1de119ee03b84211d460bac36180770bc21df401782eb006e1ef4913902f105614147c68f911dd619ea2c9c4211dc6164c751467b9c6a37b409784028b2701dc2f0877d05d6489c41688251056445c8048f5f1f1a52b47758ef11c6a3ff46c885150092022c17c85931dda0694906859f0a6a37b22c9c57f114110862c983f100ee1c3c37482e50e4a00dc3de877d0e36294433d812f0806143c6b4816b0841164e03b870f0dd20b9439284e7006e1ef413b877d1bba19ec09784030b263892392c02f14c91c6e1728719242e2942387c70f00ee0b9438cc6e90cca081c296882d256a402430489108e1f0b9403b870f025e1c62387c2e500ee1c3c38ccddf0d6f178436f4425806e1ada210cebd00a2062401b8a1b084215ec2128aaa8e1f01dc37482e50d861ef43be80370806178436f8e270522164236fc77d0dd200bc8d7902f105a20ac28290091f1a165c5b489108d871ef4021877f0cf70bdc33d468da4c24b2233dc78d168d19960be877d040e2cac41585052945193e91b8eee8c971ef4021878d292116fe2f08b2b0a0a12da2c9c16b0b23231c77544038312483405f8ad7203217cc394878b17250df65568205172509a62c88aac83470bfc36f91af1f3a20941418f5f00ea00fc786407784d201dc0d1807101c615942328051145a0df426f854b1e9a4c7417e92e51df609dc01b84651be637c438e84031bb115962738deb0aca3ba436a82768acb139c016930f02fa38cc03d882b1f1a2bea201c02327be04d468143cb89ce177c29a8b5b0b0a) (q (ReplayFast.packedGroup 6 0x3d40d286fd092e17c425a812d021646740d18509025e0624109819309ce363c7508e3305d618aa0d2c10b034a068a0edc4e7257a37aa0d2c06f01ea1bc4071812d0661068e0858093233a03d4096808d006e01bc3678ea31dc6364401782eb09960694040882d105641848048f8d02ba1df407186f1092e3bc471a85850729057635386a30c1214144b1410b81ea023401b89750216139c07a808d01264674096806f0d9e0b940ae86fd092e068c5ad807f0bd632641b141a3892e17c425a84e705ca4674200812f0312084c0c98291235e445c45881a31b56177cac641a3a35e20b447b8871201220943de80370a1e18ac0d18c2d03e5057607a812d02160b94049919d00de1b3c37884e702ba360c3928dac82bb139c2878a510bbe28a4760410b8126467407a808d006e05744ba80f5025a0b940378eb902161bc435b8f2282bb03d4046803712ea03d4049919d011a01bc172815d03b6057407a8093233a04b4046806f04d220947af8fed03ba1bf470584970ac507760ae826910563e34416900905ca024c03780f50de2467407a812d011a00dc03786cf03ba1824269852d29021694332831883bb2444a4085a482bb03d4049919d00de48340ae8d851ade05ac2c28477104a20ac7598f8d1b663bac3788db482bb024c0ee808d031204bc07a803700de057437e8251096a17c410981bf038a3e8462a8d0324a1077603780f50de202340c4812f05ca00dc10481dd0cea340c26880f08413330435b8c5283bb03d401b84d30a7201bc049851500920234172815d0d9e0774141867110da0be436687ab23a507760c4812f006e40f4681852924a2399c62a41db83b635843788497040e36cc6b7881d1049024e07a808d006e25d412680f5025a01bc367803704920824469809303ba0a1a126c0f5025a023403786cf006e092410488d3012607740ae824c83bb139c137812f03ba175413b8e0084df09bc27385df1452360a137c4e704de3c9c0d18eba84df139c2ea857b0d71024e03780f50412092409680931dc63a8c7788eed0d0e00bc17593570d21092601b815d013a012c124409381ea0b94104812d0216024c13f8269104a0fac137427f908636ba137c9f71e65042e75c8da50bba46ba049c0f5011a01bc104812d02ba132c0498daf0afe1182049c2e504a2042c1378825012601fa137cf5f1fda0aba128c7431972314c5d785aa841303d48cd812d04a22dfc046806f0de217cc01b83d10d9e0824137425180de03d437885f3233604b4326808d006e09447518eed05d6148ca978ded025e062413f4251a0320b9415f81db04a209a417e882b1f1a4e4425b8e0d06333bac6e442bf8be600dc104c12f0312082413fca3d267e45f468180ee84df077427385e50b9e3ca2128cec51e3a3c8c2e886de83b7358438c8db481eb01bc37d808d03b6108407a424d84de2d3a07ac06f0dfe093407a82510aca0934128828701e909360ed808d0842466c037808d0dfe03d40ed825109ce00dc0ae86cf25924a9c17c86c104fe17c412683631846301c28783ca84ff139c172922117d64ae48f7425183b6023403786ff025e06241c380f30a7642bc0848adb14b21d8c3fb8a3c83b7023403786ff03b6094426b80f483b7014451681da84a3466c07a808d00de1bfc25a86cf04a217c4987827f06c6143c2ef81dc84ff04bc0c4821303260b9413f829189ce360c712850f0c5509fe2738c6909fe143c8fe8da884a32dfc2fe85d503ba04bc5bf827f09ce3aec6d38d871e4907762738a29257a37720edcf4d0c761af402884df096a00dc0ae81db0be2151c2e2903b22fe198c51383df0fbd03d603786fb233601bc37d829100de1bfc07a8ee302ba0afc12880f503ba3b8a15fc0f505223b8c7a6806f0d7a3bbc6c886ff0d9e3a8c0ed82eb0be24c3c2e291fd1c6a064c27f862a852301bc37d829101ea0234037815d25924a9c87986bf07ca3d3464a8e410fe20b942c281491bfd0a4604682910f2a01bc37f87a50be203d425a803702ba0c6462982bf1d710c6604682910f2a0c6403786ff0f4a4c3c2f8828b084635bc30885c503261952211c31900de1bfc81f819300de1b3c21184ff23f9108e8d788251ebe02240058ca2863301bc37f87a50be203d404684b5006e057478f8cb1057f014426f8f4d0a8e18ec8bf903b0b2a1f7a148c0f500de023436785a103b63c7c6d28eb9005e40e465182f90016086c5e382d907e6390207ad15b00de03d437d424da5922b6c11183190b5e1a3408785c681eb466c046806f0dfe03d415f824d254e0a442118d6f1ac20b942c2866711b9108e17286770d3205f460742919c0e392c172939102920f94879424d89aa1e54126930f0be20a4434c819328690afe07a82e5057d0bf613488251ebe438c7b2819305f22e8a07ac4d5011a01bc37f84b502ba04bc0c480f50846144c2f8821303260bf4857810914b21fcc51e42fd85ca0bf41488d851ade1844145865485230b9433b90e32a320a4217ecdb10a2a0bf2289cf3119521b743f88ec28847125c832879481eb03d428882e509da36c472683f1834e18aa17ecdb10c56393207ac08d00de057427685a109aa32c4085408d811a012c04e803700de057407a8249929201cc33a84d30492241a07ac06f01ea1bea15fc4ed0c6103d68cd808d811a03d4096d2370259) (ReplayFast.packedGroup 6 0x413c3548b8704261414a4785d50975084e9998213057e17ac0da895c84270afc68441f389ea052c8a081f30426177c2bd85df04b21652109c0870296084c8a085b91a263f9c1a093a7061a530c178941f03a2348c01781dd0522355c6ad82b729910d06689814b1aaa06d43718d572aae348c0178341244d16e68a085df1fce16562ca85850a5116560ec81fe8af73404677834f8b0a12da109c5df0426340469e8585057d084e2ef830d227616e20f9c4f5029607cc1b1814a83e707cc10942a7839636340a94213a182171c69e41f3a182450436a81d91a12343c0c0862d000e4aa20a5c087069e052c15380a703e60bf410986e31a2233642f381770a1e2e1c67f85851102065c000862b055f1a6c93642138426332c66c81dd0c61084e2878b87061e4c9ca5482f1044e4dac37a8d150a421694458802f210233cc68295411a4907ce053814b17ba336c689817704261b3c37186e71aae356ca5b8d23244e20944158f5f1f1a0ab46aa84b305e2165418581f2855b3ebc12442138a1e2f74aa78f530e6e33bc0178212854f021c1a7814b055e0a9c17e85dd05fa1b8c3738d59055a304c6a942ad8dc6143c2e78b870c5233fa153c14b17ba336c28786e30dce355c6ad857b055a0a9c2f88d231a02177c175858502d618ac94c84b7032614b42118cee8af7143c6aa85cf0af63404314c1a729ea080631588c1040115ee6aa952d248233ba157c087069e0abc17e86290af518c673a8ccc8c530bf464b932717a5186695c88b1115e445ca7a9227170e180e9938cf2855f052c66d850f055e35542ef82770a4233bc458920d222e42042d28d01000e17f69d580cb0d2a47ea157c50f17ba173c95c92bd116222bc677911729ea489c109cd01219a348a0a6c189055d052e0a580a7029a17ac37186e704260bf42ea8c131ab1084e0c082ed00fe20ac7c687851a26355c2f3922b2a6e1824296851f09a6348c01d8191042633ba0a6c14d19a234f4684850f1ea600bca52414d829a12ec17684ff11ea189c3988d0f182634520a6ccdb1a26143c176814c8bbb1b8c66c414b829617ac2ee85fd05fa060417686e30dce01fc6ac882b261e177c7c6864919fd17f65ee86e30dce177c6ab8d5b057e0a9c2c28d008bd734f437182fd1a7517762e382fd0bab0bb437186271aa5052e0a58cd105da1a0a0a5c50f0bbe14844589117029634f491394a48297143c2ef85211162445c0a545c79aaa0bb4313414b8302052a2d7c009011515ee2798cd8869f021c1a74523805e0baca9f8c18869f148c2bd834f0daa177c7f3850d0b5e4de42908001000e22bc7af85c727e233222e3c62924d10d3e2ef834f055a4904200850d0daa4af42ea8ce0869f177c36a850d0a424af44578f5f24820d3c6768cdf0e3a3d4c2e393bd000221aa2eac02f1ea64af497745b98daa16ba2bdc57b0a46520436a85b90bbe14342d28521257a001c45793f119b916e636a85df0a1a14842d788b1275242043bc93ab1772507a2d7c50d0b4a1484003802f1c7e22ba2bdc5230b5e4ccc2bd924127423f9c294457ba66615ec2868d0f183a33aa2bdc57f0bba337c36a81b4889b061425882f107e61084226873b0af50d3e2868cc7069e33622d7c5230b72177c2ea93a10b5e33ac2eec17d0a51175617888b28b8f14341a1834f19c116e62ef9241274216bc67e816b0a5116be36a85ab8a1a173c95c85a5115e001c93145a58a4222c488b957f04c64de22cac2f106ae0d743388b8509c253fc7a0457b8c061e2a2b2c1971785148e29186d518ae09dc67245238a46143436a8c5719a234240bb8f5325fa00bc91286291a31148e2918c57212633dc2c285638bbe14a636a850d2ad6001c9bc45238daa1a1c286920d0306315c4ae8cd11ee24ae400688af1ebe470c044451d9f6a530a289c057122e16e40c381c721724a3c01d8b0b0a72153a284cad31865122611582d288c314e48ee44238076134c8ee8e890b890a9e0dd82a6884306149da43eba29a4a7a1dac52d0b3d0d3e36c92bc8683209445c81770bce1684285857f036a0ed42d6834f0bea1a6c347834112b621f21e8c2ed0e610f2e9938342876b173c285882511720ffa1b1c30d25610d3e28585cf0afe4bd218ccf97104d0ab630c861f055a1a0428f82f52aae0d3c876813f09be1d0487542a78be21bdc92c931d0b8a152c2a38f410f42429c34282a70cfd0bf618c82fc86c30d0c79682eb17cd0cc60b5926c85fb254c17e42afa29a0aba18cc6f3119a18d44a9854b0a8e1b1460887ab1e82429c33f40c587ee031410f82f502aa1abc75b426985d609a217ec6f328da52ba15fc2ed01f50abe31780f0852317943be8ba718c10a1e3c29537205648aa13fd3c723ce46e2137cdb7182636fa134c34328d2362a128c6870b0a1434959956b116222bc26784cd210245cc2cd824d9f861e0c3bd8700849315fc78a4213845a0dec0bf848884131bcc31a92d90d9507ce17c830924d200fc26f854b06c107769139117116220b480486e30c224a8c97e4059a2464ab402c893e834b1b5431641a387e602fc0c3934324a20ad2096c76b03d9042e37f85f7076903d636b959505fe23bc43990f48127012c0e58fff248902360e5959d05965622037c0f500de187c28e808c80df068c085809301ea04b403781a50dfa1594049808d00de)))) (q (q (ReplayFast.packedGroup 6 0x331c01d920d212609f21aed42b004909f607d84ff09fa011c17286eb1da1098e07d8025008e13d419380af04c645142ea4263808e1bac13b80fb0a1e13fc27e804705ca13d437582631996331c98c9129007639e2131c047064e02bc07d84ff09fa009417284f50dd6015c48d95d129a20be47f38f9900fe4a64416852d20121a84942865d25b503ee2ef826301f6011c27a8a1f05ca42fc458911700fe1bac514827d02b622bc7af80010e620d745f5808905f2064c5d188e51cd10d7666692a719a109f602382e51162445c03f84f52125098e27a804705ca42fc458911700fe3f9c0238a1f005a0b9427a86eb11ea1cc497740fb8bbe011c27384f501f60b943758a1f217e00b44588ce7222e23d403f80cb211e22a207dc5df01f6011c17290bf1162445c03f802509ea05a68498057263503ee0238683004901f60b5817d0bba098a012c5df004a011c17284f50dd618a44589117200201fc0b484f5008e1bac31482e51162445c03e80072ad6336c5f582f90c624b2407d8d3c804b011c17284f506da0094286850b1aaa09f4103807f1aca056c0b594ca84fb13d49cf8047064e14342858d552ba2070c5ed8bdd09fe0b94375882d201213cc94795751aae152c2a3827d0c6609dc3498d6506ba356a012c04705ca1bac85f88b1222e400403f802502d314142c74025808e0b9485f88b1222e01fc50f802d004a001c3758a2909ce13d4ab58bdd1a8e2f6c6918cef00ae088c1c6912302d234f21b6c04705ca1bac1b684fd0a0a42fc45891172002163c03f436d808e13d4375832706da144c286850b0c1634f46898d552ba205d424582f906f9144e02384f5143e42fc00388b12ad6445c69e8b991a250db602384e709ea0db42d0850b143e001c016956b19de144c6a3436d808e0c9c057836d09ea011c34a8a1f0a1a4e7c6aa85e51a011a5627a8007005a55ac6778d55258e34021b6c047064e02bc17284f50d2a14349cf8d13122e057c8738193105621541b681ea8d2b011c27a8a1f217e001c458956b222e439c689469187e60b621b3c50d0d0e0d9c12881992005052e0a580708d070c9ca2f42c7807a0e34163467b8de201c233bc03f0485193e31a86f10b7201c2318c04719b62ddc6914629808e1484ac6850f19b5144e0238327015e144a30cc259031625ca301c2f92ba117f619395a3058226ea211c4af0eb62cc42dd880686bb0d7421145eb803a00fc8e581528bcb072c48b45dda41a339a2eac50f0a16335a2e3ca41145505a60b482628b731e9437886c48b5b14342858ef68b5702849bb4209862a015c10490a48b4b02b409b89788b2b0bb48ef40f9832e471407c457b87664f822b1d1352a0644ea291c7a11015127e17582ed1d59104e17582ed1d690ade90591330cfd011e27a8047056e158c29186a909ce34a420986e30af6127c696457b99ea161428585cf057e1694081802f27b2345a2b1c52319ea05ac66784e71a52158c2ca850f19ea177c2d28521000e22c488b90810bf9158e69681a51f4a23a2291c52309ce4c546944523999e143c2738d290a46158c683857b0b2b1b3c37386e301c634bc3d290328af7179c1e8857b0205158e291920d261e2e8467180e3005a0a42291cd2d034a173c1e8864f0a46040a15bc04709ea34c415b8d310daa158c62b81030b2a34b4963827719c516562b18d3118ae040c36a85cf0afe06d42948d0726fa2e822b1cd310a1a1b5462b81030ac615ec15bc2b719e915eea4092411a0e553c671456398ae040c36a8d2d0b9e15fc2d5864f0a474a9c68b431980ae48c4852910b037a07d418c44a9896a40ec22944238be212a42118b31149e17121aec6330dfa17c4211862f0f421712085c6fb00e21ef40854319807623e2109c2cf102108062f38ad483bb177c9bc41a79ebe22e404585b105f24fd20d2c6cf0dce01c20a5c9bf13f9011e27a814b09ce011c04381a5063222a47428177034e34d49578cf904024e749938c1303ba346c33d8d488403069c9578cf91a6a05dc10081dd8dce352425986cf062a4c9c17894ab213a346c85882831a8600bc0c986550d2e16b20d3c2ed0af506960238d47034e33e40ee816b008e069436a86870962028418682f106ba084c9648d1a842700bc1758523204635143be86f71a91069669a907b1a3600bc0d241a786c6069a0eec1d91151069e6a38d35030207640d288a9000e00b49548ce7241a350a023c1dd008e139c66981a70bca173c2ca8d48834f33e42c2850f057e34d40d38d4304021b9c6098d48840333e40b59379005e4c9c68d41a78a1e069ca7a82010c31011e27381dd008e179474285cf2589011e0ee8cd304261b9c6a485631152011c2cacc131a8515ee98c882b1f1a05dc3c29537245614b429a8609230a339a023cbc9178a011c957456384261b9c6a4930f1a8615fc15f92ae84270f4495741dd83ba084c2738cf9056f16140b585628427139c6a341f3805e468a0eed39f03e622a42738d4718ae1b5469a954f03b907ce0f984e71a8e315ca408d3483e7139c6a38d430b9e15fc62b85291a6a05f40eed24119cd052e27a81f30426052c48d904f056e3f9c2ef8057062a026c0c981dd0b0a0d0442981eb09e615c494c82eb0795077667f81dd0c050d0688b884727d2484215bc4f31a21084e0a5808700ae0c5404d81cb1236) (q (ReplayFast.packedGroup 6 0xbc43098f55048219844af435d9b7225747ca82f11caa0d641f9830b06124f048b0844e84fb0bd41004169804a001413e95cf02d10aee16d82018556014401b8223212e49ac1e9820084fb009407d8005071e032c13e8c570daa009402882b9207a011c30482bb05d6398472d85cf0afe4af42948dcd2482545a15dc5df2a3509f662b86d502ee06d42f3954f00fa14a44ae82eb0b0a37849208e2884a313248d388e282d30094065c051006e3d347d584de808f0144ae64005800a009402884df0a8e152c7a681e501f6011c51680cb015609447388fad22721b3c3738efb2baa0aec212901701c618cc251903b0f52201a065c0cb000a009402884df0a8e152c29f8f4d03ca03ec51681691afe39942879227005e0bac2ef88291056296c5f388bd1f1a1b3c3718e9d1d322a0431c82b9097240f4129811303fe096c315816b15f6064c6eb825d1e0505a60658005004a0794028805d0bce05a41758413202a09f436786e70dc63b541a184b30572094c81e8e2d022622040048c7e84fb143c2f381770a42553c39b924d1bca4e1471641698196001401280fb00a200dc98c807d104a20a43718f5f1eb6431c0b48dbd25ca0d0c2878f95004600bc72b80b1017e43247084169a63220ac42a8829117a01f437186e70d9e179c0bb80cb000a009402884df0a8e152c29f81e5008e28b401b8a81057240f408981eb03de064c241845d02d20724781825b04b9072622e957b031604e401183bb07c21a14304922b0f061e1424a88971126244c4428745093a29dc1668a8c82d3120c028903d0226137c29f8a2d1c62094c76a8e1324e214d44e387b50af9032e002802500a2137c2a58f4d01f6011c01b91c1019602ac73891392b2e40447b18177289a4ad40728efb133d032e002802500a2137c29f80fb1eda072416d835305ea371c03f8829117a05a427985df01963a620b4c0fb03920b6c00282f51b8e01fc41488bd004a01f437181691f5a3c5a0b4c5e701f6187c0b4425d8d0a1824853922b0f5e1de42e2880715c5096e3a986130a5a15f203ed319222e22c42f3852109fa13fc03e425380a240f451684df0a8e152c71881390eb61a1485383fd0f421ddc40687870b7a5672128c0ab04a505a601292b500a2137c2a3853f1e9a00dc1558f6d039214f41a9802301961322002c6d50a1a1a1c0128f4d0c4a03ec0b484bb000a097412d82eb1cb630c461785df04ee4acc6e688b511ee1ad435884692482545c12881fe84bb0bbc0e4425b804a3d3431285df0daa1a1c25d850d256622c445a911711ee489c03f86b51cb6373ca8b40058daa1a1c25d81690a1a009402884df0a963d3431285a101f6079451681770bce4bf47a988f50a5222c445a8005005e0b6c2c285830b02420447b81c90e8e1ad435882f908d2097495a852d05a63c2c2cf84c90f361a743c1825b124217fc60b88be84bb014426f85470a963d345168bd9207a0b4c16a8227099219a4853835907ea0feca70425b85a6089c16a92b107f2027c37b81268393009402884df0a963d340f28037055647040e486010c3e4b94322825b0742080606d81388393014426f8547145a00dc95a8b5704ba03ac09f41698daa009402884df0a963d340f280fb145a00dc0558a532272565c8088133289a405c95a80e51cee2ed44cf40fb808e00940288a2d190a55d43128169034a16b407d81c91dee06d473841c9804a321448e85211162445c91380710f7a17dc45a88f72002079434384e5109e1ad43118e6d1d4a040c17c85852632526c8528e3705b618240e44169804a32140f2804700a228b40b484fd09fe143473885ed096e0afc6f9810304020bac1c68ea88403009464285ed096e37cc947854b00a228b403e8efb04c63c0a0b4c04702d21b5434380252aea189464281e500a228b410092b3116222d4457911711ee1ad417c95892aa6064c95e9227176a01fc80190cb1b860e347114169804a32140f2928f008e01445168e711f5a040c13e82eb02d23aa213ec025190a3eb4081928f0a8e152caba8051145a23d436786e71df6038c31c86332076098c21183b8819700dc159861f0a3e157c342852d12c9011e01283270dd6032c02380ab02170ccc085404781960c9c012805101f601c4023850d0a163a5417286ec808f032c19380fb00e21ef42fb8ba90dd642fc458911705ca28a403f8b3d09d2011c1798dc681f70094aba928f00a21beca26866916d640f2065c2e5064e1bac12980ab01f6032a131c1d10636429207dc5df01f5094e012803703ca014426f854b1e9a28b452991392b2e40440998425289a4ad450280c91ea2281c06e80eb01ca115c0e687230456276c4cf862f078638640c0876707ea0dfc40c89e081970b94065416992160e3471d957a8197177c0128f4d0c4a1bac02890bf116222d488b88f7040e009447a80cb03fe024caa98ddb1bad03ee28684ff09fa1bac01280370c9601f473e84b7190e359203ec025006e4c640bb8eca808f23d473240258bbe13d427380fb0a1e05a4669939d004a011c0e1807d04a609f2023c4f5008e139c07d850f02d2334c9ce84fd05ca0c9c0578d0b263205dc412827d1eb6005c01d94d1012a339c7f88cf882d3177c07d850b004a011c27a86eb04c60d742ea827719d600ec0b4827c86bb098c07d850f008e13d4375835d04ee) (ReplayFast.packedGroup 6 0x22a40288a2d03ca020c0ee800109be470408280ab22724f7c86592370a1e00dc80885df048a22c488b81fd00fd0916012806f217e08062798e6e83fb056c73b8e1883bb0004012809f00de02ac8f541c5806e0a8a0dac0a3096256dc0c4812f038a0aec8aa41ad8dea12c420a8a1104021e2457f4163832e519204fc09f004a0d246428001006e4c9c5c394a9037e007c2798163246e137c51683430a7e24640178a6100f6209445c81ad1ae235f47c2829104dd06b6012923714c24c9c1a1802f00f620947ad8f5f05d6143c5f381ad1f2a37d472c8c131ca506b60ff8e9b1f4a09120b1c4f3013e009464281b5035a139c0b18da8836b13cc000809f170e4c9c28784e7035a22a40b183431c8a0bac0cb862a82c722a427380012952089c00f81bf170e4c9c012834905721bcca6b903d295617b4089848309560ee40958163036a531c0f741ad89ce13cc000809f037e00941a48037111a327448c409f89e600940008269246e321401b932703fa027c6cf81ad03021e14416882b20123e340ae8c050dce09ba04fc4f3004a00041349237264e0d0c01781fd17ce07741568e7b013e48ec1b342ad83ba13cc012800104d248dc9938343005e07f45f38fad0c4e3a6c122cc131d2507762798025000209a491b9327068600bc0fe8be7061e014451684df069200dc0518919223607745299139094a0e2c3678245055e1cb409d87a7013d07760008269004a48dc993830f0a1e014451684df069200dc05189192236294c89c838b094a0914157813b113620bc0ee426989ce0094642800109e609a46cd8da9111a3eb4454426989e6139c0009327093e00941b08f051d5a09a4446802f104a20ac4548be71f1a05dc03e809f055a0d9e609895c86c3000499380251f5a189c454888d06863c940178c1306c1080610084b1082a17c4203435d8c5e310421c908c857700747df4111861e3e9c08842a3923206fe17883ed18ed044625880a305e20c3ca548c7706ae008400f8605044e0fb415186cd1eba06fc08885bb042d04ee3c2813a855f44ac1fc95d68277063c44d957b08122a5c543813b059a105c53c42459f6e1e34609804684031bd425e87a50be23fea0dac02f2151001608984668003139c0da8005004a0004642806f11523ba40edc6eb05ca01f20dac005004a000464286d5036a143403788a9219623d20dac4e7000a000436a850d004a321403788a91ea6001c47a81b5004a01bc45482e51042490471941b5804a01bc45488f51d0a0b940ed41ad9b3e56d41a1410b86162462006c18529f1000600280011152009403784e7001a36ac2738025035a3afc12f82ab1e561b8c2ef827707a2380c0858f06835b143c2738025005e489c1758be7104a3cbc7af9535205a53bc46d400d804a001400088a900de00342ef84e718ae366c36a850d004a4acc95e88b11abe445c9138d830556042e17a8e80801b177c00640458616236a006c6d50d0e14342738005000222a4012806f256622c445a88af200223dc085824505b60abc100800d25c6182434f878518fa4af40da400d804a0aac7af86d50d0e1434813930505f21be447692691e021ef4006804511fe11ac7b881ad0b062492100c2db222e139c10088b3093d0abe95988af1162445c9f880072afd091695988b111520094a8d860925c64004a3c87850ef2445c343850d09ce0094051826905e2091449691fb040109a69138eac848b12c417884208403489c712410ba56622bc7af88b120021b54286802501460d2481682b9007e245404582f911b6042c274949b05b618241ab86811579042e27392bd1c090006000800509ce042c7748dab0dd6143c9b4410b83be000436a850d09ce001408588f505ca432c95385548217179c95988b1222e1b5428684e711ea489c1728ea08003000400284e71b56001427380250a1e3eb478382010d9e1b8c3738f2b1e5e0ae40858ebf244e00bc412882905e23d7c7ad90c729823e5417c8e4724d2490400490c91c05042e30f851f021619fa100c1770a1e139c2f385210e6e4af49268e47270a380a000c6d50001042eaab8c6f2b763d22000c0050a1a179c01284e70a4222c44579117108e00045f78bf11f5a489c95e81771b360d9c6c18d5f219a35b2000c50d0bce14844578f5f09ce1cdc95e88f51ea60004017808b05f244ec08541b5844600dc15590971c7a37dc1c29082821738946ee9241093d03ee1dc86690c3a185c25c8481048a13ec1ac84490c5e429c3c7844b2ab1004e7a19266800b00140128051145a00dc037902d0692028c48c911b22720eb47a688e31e8e56ec95a400581f6001400981a50156042c012416985de0802009c02501f600141c781e500a228b40b480132b9e06d474a8e990b9e15fc37182bf257a39f4a0f8dd6836b004c01280512382573c15d8268802707940098d7f1d2a39942e7857f244e0afc4128e7d29ea07fc92085da8027004c13482eb1d9a0d0c37181b484d305dc98c807d104a20ac3718f8d1e7a0ab46de40138bce05dc01280510c9a0ae481e811300260bac1348ecd238e15fc0da8001055d004e0128051057240f408980470c120e3c7d685e702ee28b402e931900fa48ac41688251056418436787790d1e21847af8f5b10aa3e340f581ef0326120c22e835d0afe068483688ad1b4240542968013000e))) (q (ReplayFast.packedGroup 6 0xbc4175952f040e20b44128829105640247af8823218e3e34a5681ab099e010408f914722a6018417c81930506372ca6484e6899f1774a4084e4835714d42c280b50355133629a817d0086085c173837b105a20a4a97888f218e04d40b280d5023e139405885dd0f0a06ecaa3842e877f01e4126c4b101460ae450682f10e061c343a5874d1d061e2c17587bf0c3901e629a82171052431c03c8134808b0c9c326851b0c5219740be8535008a0e34020811f00f6271c41288291ebe208c863914700c2033c1808303077e02cc7b7404581460ae41ac8037084e533c0218b21008a0e3a065c6870a6a146c0e985851076431c420839522e6400c46284cf099a118c126859c80f3044c03c400b819601bc00583430c4612ac39584a681970c9c04380ca842f1b9c940804281971cdc06584f90c4614d408f92432a5a271c41484a306f6431c02181d32902144a065c6a9042e032c38e84a68197028c0654217842e108cad4845c842f13b431184a70a6a028c175952f040e128c41688251052402475990c7295a161424e8513097a17c4a4081bb042e044c09a4737868613e41c683590dbe1aa4323804309da112401b80511232055418e41358dce328402140cba272294c97280cb026a01aa39ac9030eba03ca395c11f0e5503366bc80cc8aeb266c2ba89a080171b8c00540cd805e033219cc339093d1cce276845c8e5b0bb4040472b80560104144881e8e53048c08d85ae8e4b13bc22e4723834213a238cc19709ad1c3e27684208e0f13b422447018b5e1be627c86228ddf208c14182428ddb49ac09e410585d204120b8c1df0086122c0b8898f13a22dc47a546eb89de1eec224420ba2ee1082000c00104150f5600083d48dcf000454546e38002441a36fc00123d11b7600091128db700049c846d980022d9236ac0011359138e00084e28d97000476246bf800230a235ec00118491ae60008cb68d6f00045e546b580022f32358c0011e6d1abe0008cae8d4700045e8469d800230aa021c00100851a6e0008c928d330004648469580023a3a347c00119791a0e0008cb48d0300045fb467f800232ca330c001191d19760008c4c8c63000461b462980023142313c0011875188e0008e088c3b00046604617800232e2302c001187918060008bf88bff000437745ed80023bc22f3c00118d917960008f348bbf000474545dd8002352a2edc001181917560008e068b9f000470545af800233a22d6c0011c19163e0008c0e8b0700046e9457d800230222afc0011bd915560008f328a8b00046a7453d80023cea294c0011dd914860008e6a8a270004726450f80023a42286c0011b91142e0008d6e89f7000472744f58002389a279c001184d13a60008e4a89cf000472844e5800233ea26bc0011c8112be0008e348957000477744a780023532251c0011e61127e0008e8c893b000479c4495800232aa240c001196111a60008f2088cf000478e445d800237fa22bc0011a8111260008eb88847000478f442180023b8a20bc0011929104e0008f22881300046a84407800234321fcc0011a550f860008bce87870004761439b80023a8a1c7c0011d910e360008d1c86ff000472f436d8002377a1b3c0011d8d0d860008c4e86b3000462943498002358216bc0011b650aee0008d7a855f00046d742ad800236c2151c0011b090a460008bf484ef00045f94275800236920f1c00119a906960008db4806300046c8400b89f200046958d1d05be00046958ce91a3a0bfc36d803103c60cec00581a510dd09a6000806f1cd5080616b90890045036e11180db212d07f6089816283bb089c0ee41e5894e0c2c1ac4073807e01ca0eec63906120a020edc30f0a89069642e89088223138413a8f7a820b046c49d409f8a6a54e203ec4b1064e021c64f8110804b151c81d84af1012201c2de82688003009404f806f0002041403e8107004a0694000810500fa014426f92370372077203ec025013e01bc0f281a500a2000426f854b145a190408293c50772151c0fe809f004a01bc0d2807d0dd609dc01b864b03b60b942ef8001020a48dc2798e7b1baa0d0c96391af145229841cd407d804a0694000809f00de079402884df0a9628b43208105278a0ee42a381fd020a027c01281a5000248dc03e86cf224e4f5a03ec025034a000491b809f040201f41758bd284030094037820083fb41440fe426990ca42920fec90b18b2031a0eec1f70a9d06e603281b92569041613481db04d21bac01281a500a228b404f806f03ca077400080ab2272137c8e0810507ba07f401b864b0d1a35da137c52f124509a601281a500a2000426f81dd013e01bc0f291c1020a02ac89c83dd145a48dc0fe8d951aea1b8c03e868d21950696012809f00de22a40ed809f09ce009403788a903fa00046c7945300fa1b3c0d286e7224e038a122c1cb18e255420fec025013e01bc04180ab04d2294c89c83dd00a2000426f810503ca28b40ee81fd0d1a0912134c1fd03b6009404f806f010602ac1348c1f09ad09a60fe84e7013e09a428780011d4200bc17592271ea62f9c41288290d9e06940718f5f1eb6431c7ca8e33248242746f582f90b5e4322134c1fd048b027c01281db1f5a040a0fec1fd0106009404f806f115207740288a2d0002137c0f280ab238244e408283dd0d1907f6012809f00de) (q (ReplayFast.packedGroup 6 0x42e11182ef0a36010c176857905f20b4a005c5a104460bbc343803d045a146c35483e10d461adc25384570b5e00b429a817d0c8e010ca4084cf0216002c1d98817053a0c2406389f105a2149c21c8a7e8017161405a87ef0a6a04848f2800b07ca3f6c8b988491076230428380cf0b3215844b541218fde088c17795bb071219142a384dc821702d429a86d10d0e146c17c830106060b441f2917311ce20ec30780cf01aa048408a8f72818b028c7b68417018903f6000912f09aa0c9c043800107aa13b424080c58d520aac051803d05de042c321408f8d0e1b44176910c808b031475b400b807a152c2a3821f0ac50006000837f0c4e18c4017808f0002002c1bf871d093e146c34382eb008a101c0538727105a20948048f5f295a451c28782f90dee0224aa4804281131c9c4158f8d1052208c416888f20120bac01781810f0a18743528ed9046901161bf82eb0d0e011455a9227105a4024a56850f0dee0dfc019922710563e3441690090572571c095805111b20bac61c86051e9a18e41dc81e505e2010c0c087850d4a182426980470a5a38c45f4859c808b0bac193802f0c62189c28d8049244e20b44129009111e3d7c44f8eb3295a3d94044858505f20c040c981ff11ca4dcc6e5815b07ca010c31687850d5610b421784d906ee150c7d840018016011410b82310001034e849898c800301bc0178233051a0d8407e802f00de08cc020851b010e179c1758727035220b4412804320123d7c0c494ad0112038c0c981ab0a52034c0004361805e01bc119836105ba1baa1b0c02f00de08cc14bc4ef08410a36371840f095508ce1fc83e10d6e155a118c06f2b7a13e41fc4217808a002c11882170466490414682f1008206242588327010e00bc28d82eb0e4e20b4412882920c240247af8823295a451c04482f90602064c1b083950b0a1a7414b436188020c9c49e895902d6126428986bd0d7e139c44994c9159a4a8214bc5850db6144c0d584e6851b44741b082eb03120bc49209093127908ce88e8327010e00bc02182e72b6a20b441590091f1a08cc0d4c1810a36010401791b303260de4ada882b1f1a06040d483bf0d3906a60c0851b008200bc8d981932b6a20947af914710563e344148823105a223c80482e70d0e3e243c294ad077e187435284e70a261afc11a81ab1eb206a42744233830200ec34387850d4a1824269852d26aa16742ee8501241a0a5a10bd11d042e13e401782eb0c224d244779061010249048494231864e021c118823303120a34211891508ae0bac393906105e2490426b858502d624f41ca428d851a132c2778361805e0bac920829789ca424c2c283c101010a360c484b10076146c09780a3122a56dc10c84810326172c0da84a30afe421c58388ce84670c9c0438231005e146c021818105ce56d44168825105220ac804888f1ebe208c7c682330cc2108c34d891508ae01048a391b30d0e1e14a5683bf0c3a1a9411a84d71eb248340d484668467010cada8825030208cc27784cb0a361a1c14f90ab09ca48342ee42338086060448a84cb0a361a1c14f90ab0a264834251423189f200ec28d84ed08ae105c10b8189036a119c2bf868705d6184436886a111ce0bc4920887d0ca6135a10bc02f0c8e010a0d5c4610be217143d08165a14e055e01d91ab0c5e134a022c00b0c521974022806f07360e340138556808b01141c681570086009c28d868724820bc427a816b2afe20947af9173228e0f9417c82d482af0c9c28d8027030201ec4128f5f228e0c0c180882b1f1a20a4411882d111e402402091b303261e1417683bf0c8e52b430e84f5052e060ca019342808b0d841ac851b006604bc0518045096206d4a7995b70786172c0c9857f0d0e294c22484cb2312421a022c0430302028c09783590a361a1c5298449053e2c0c27a400b80160dfc3138631005e0114047c5570a41011628d800b06fe00242c18535005e0bc40228407014e04dc020811f2486271c4bb882904664c82022c00b06fe146c0048045093e0ae42c182f102fa00bc61c82eb2a5e081c2ef882d104a20a441590091ebe431c7c694ad0356143c0ff86f70966532412982f91eca2ad2022d5a90b0500262c1853502fa00bc31886270086085c0c882e706f620b4412882910c2223c7af90c70b8204d40b280d5022a07fc058800902ae054c1f28193085e10ac04787811eb1002e005806f008a0db42af85af01fb546405b404580de1b7c0be8535248654b441288291ebe431c02280fd046254b49218829218e14d40be806f099e09362c29276846302dc0e98529290212ba07ec043026a0dec08f80d518160fe2022c39b016e0e32005c6df0016146c1938087008a0db412685af00821a1c1758727105a2094414882b20c240247af88231f1a52b48a391530b5a0be41808193097a03f41788dcb29921434141858502d645cc030861d072a049422c895881fb16b437b84bd05f20db4393882b1f1a20a4411882d111e402417580410bb615f419386df0dce010c3c286a50c120efc286861d050608dc118828d046a0d7c2178fb107ca06a408b80fd0baa20545798f450d0a4c9449a461d808201842b885770b3d0efe3c286490b0a411a126c24d0086085c173882d2012028c2c794ad0b5a00dc7a74045864e021c36f800b008a0efc266817d0a36) (ReplayFast.packedGroup 6 0x1a1c0098077225e129c3688eb109760e242724077a25e001c09392e30c12088c177827d0bc605dc15586a90d0e030c75880770a2620b441290091ebe526c082849c824f0aac0b48ebc820b088c17792ad006a2b442408327010e0aac211955b1eca0be49de8bb30086049c07dc6cf07a1030e3438223064e021c1558035000e1b4425d804327b62b6c770876d1d7a0e4456893bd061213b420b83b8817705d47ea872c80ef404c03f862305da02ec021405b85e2552a009c013071a09f40179211104a3d7c28d8f5b1f2a13944158f8d10aa20a486385e302ee0bac21c85af00761162009c037092a030c0d082b9064e021c13e80070d0e489c175882d104a4024009807700a228b402d8ebd11b204ac7a683b9020a17d44b880470c1203ec35086d30391041615c8ebd02260144516913904fa489c4158855105222f41758687064e021c718846124ce14fc0bb85e3053a3ac40f581ef04b6139c0c984830dee097203bd22710563e3417582b900ee00dc13e9241008606042f1828680ef09f43439227104a3d7c758882b1f1a227c28d84d70bc60a740248f6509ce0be46318043097601dca9b401384fa0684913882d201220941758687006e0ae400386a9026a17d40828ebd12e2011c00986090e2a1a8435286cf0da61de410881c984921792082c00704fa0ed49138829218e20b443088250d0e1aa41bc829d0492179423385d50bc6046c08283f30a6a0dda09ac00704fa0ed40d0922710563e3442a8829218e00dc01782b9064e021c1bd80511d7a499c2a5813907b2072421c829d0b5a1bdc1294105808604d481581048393044c003827d076a489c415885505d61a1c19385e3053a3ac40f581ef09ce1bdc0e4437b800e09f41da82b906f60de21dac16f0da90dee913882b1f1a20947af82eb064e021c1bd858f08ba178c0738f6503260be46e5804303225674a9b815307fa14b40848ed286f7489c4158f8d10aa20a4863802f08710de613e8687244e20947af8eb11052431c26b850d053a14d47b2811b09ce04d417c8c62834309f42f1817705720c9c043851b006e1a1c75884f509aa0de41e181a106f6092422488511116571a1bcc687006e0d6471881cd2482112402183d105da1e1436786d324560e3c3048379076a134a26ac1770dbe0db4264d211093320a441590c710aa3e3421c44958186129c1a1803704fa00bc90888251ebe146c7ad8f950a2620ac7c688551052431c2f1817705d610e43118459a4820a1c02144398bc6046c04f90c903d610be02180b129ed10ae1788042883f108c5db8512872309f4276831d88ba159426b40c3818609f418e864d0d52107c02892e510220d4e343871d069b3ac427a431d8e3a1c1a128cf4717b20d32061c64d0d52107c01b80c3063a014427081a904a219141a6d5bb09a50c7613e831d02de1cca18ec4ed0721030e01b864d000e1aa41788ad309da0e4402892e50322008c270831d018640441a68353207a1964a7d88e2883f1c741c643918892544c22e427d84fa001c0418001225e0eca13ec0830002001c203912f000e09f42c186870106000415586a9093e1b442768ab509763d3402184c9298909f60418001000e0e4420f8007005a020c000864709da010c13e8ab4883f001c041800105563af455a84ed0721106627c8512878313bc26b43b389f2127a1c8d12f093d0aa609b803904460e4415486ec875747148a940f982c203e21d4c7850bc6146c4bf8981130a1fac3fa898713061ab42b7808b190254da1c8c03905de088c84b9123255a52221c4d2a700850dee2658d3e80ef1aac03b4379817e00cc46488c120123d7c35290e30c12064c269868502a61d6c0728c54847305cc34386d304710dde17886f718c612cc17c83091eca2c8c41983912102553422742398efa3c2c46488c52012431ca56869f047203421b9d0630d750dc62ea81d309d1013e36786e9009d05fe0bf82d086c31e1429a817f013e16742e585850b8a06ec272430386da074c27a400783be020c00340258e9e00920d3c519034d0c0602e85fc85a300a4902429d805e561206dc03901b50a3620c8372846b144484342339b8238ea118cdc10b65085e0be841e83bb2c2439a405b80b60772027c327009d07969b38c028353089c8d3412187420ea2085c3af0755032e0bc8b04818b0dc4846400ba196417a003c001000e01bc062851b0016032c07ec2ff05ca15e2065c06f018a009c01e861f0196003404386870bce187c013804100de146c9488043030212ec8d986cf0da6064c07180710356082a006c00d0abd032e01380410a6a047c92189c71052088c1ba882325420982005c00b173503161fc8233005a1a1c41e86d70b5e023e30484bb2522010a006c57d0bb6155a005c0b71066445c8a74007800244bc07e8327010e00040628327010e146c005800d000e009c065808f0085032e32384a300b315fc2e682be800f088c177803d0d46115c02c8006801b0bbc00684f90c4654b4251400d8d0e146c25385af0bba1b44016853502fa15fc92a862d118223140218f5b10fa431c25891910022035427283750019002e19380870a36002c90680070216023e27c8481283e108a003c6870d46129c22b84e5283e16140218647011e001c43f400b864e021c005810b0802520437c84f902fa125435780cb0a25))))) (q (q (q (ReplayFast.packedGroup 6 0x7c03b80b790563e34a5480a5808601360ba85e3009901de0008367244e178c0bb882b10aa3e340f58163032613eca6d8043009b2b045b49536801b0ae427b803309360ae45408f7d007e013400686f30626535c58c400d8c2e11a414d81771262472427d81cd0aa9001e0068077001a001c00080a50a8a4c9c1fc40a58002010489785ed0abe05bc8098ae501490036003800d011e1ca409b8083014e02dc2d784a7071a404c30882eb105a20a44bb8861218e033421540b78dbe1ca409b8083014e0104997872705d62094414882b12ee3d7c7ad90c710aa13e4311816f234a25cc0428512801b001c36f8729026e020c0538087001a157c1fc839b02de1c9c4b988291056431c42a8f8d0872062a006c6df0e5204dc04180a7000200342a285af071a0bf40b782eb244e115c8da897312ee20a441584e5218e2154042c085219100363948083014e04dc05b800c8027004c234400d89de003205bc0411252000417e85cf06ce05bc80982eb12e62094414882b12ee3d7c7ad8823218e21548d2824309f608bc042c0b10bc606440f5843b2041001e00380b700ef023c0008077010903d6370840880ef00049938076816f000489785ed07f2010409185e302ee484c8e380a5841620ac294851f1f1a390c2968f0b01c502169938544800f020c0538007010a023e5cd83f8810b0214253838d0c220bac0008545061e020c05385e302ee48ac560877d008610245c3904303410216042830f024601042f1817702ca484c8e384f91056128c42a904302c61274289848f2562010a042c00100ef13e43584007810e000400385ed07f20e6c09184ef0e4e1084412882b0c6a3d7c42a935b0bc605dc0b2852902c607ac2dc84af0326536c61a40078002001c0068515009224c400984ef09ca0e345c380bf005e0bac913804314da20b441585dd111e215460980cb0811004e2778544801b0004234845708920c3c379804102460594909848310521bbc1af400782ee178c00082fd0c2e15140919213010a20ac2aa885508c2058c0f584fb032601da000c0070026003400085830a42189c31886c280030034052808300021a1c36b808f107902960068013000e1482006c0a5001901cea7d8325075e0e7c09c400d8026003412980b7006e1aa40418007015601cc37d81110a12072407a822315b61db44c0811b04b71ccc31141c9806e3d34128913880e7094c009800d016e00dc2f181c90086001c04180ab04b6004c0418007015601ca12dc2f313c501ce36f840f129e0a0c03942538026157c0b7802d00f620ac7c688551052431c00986871d62087e21c84ae83930bfc17080fb263200fc4a640fb82ee122c170837d263220b4415887110aa48b207ac0f508460d0c7f681771ec211da07ad5bd0e0d030601d92a705e64f6c94887ef22061f3c195861b043e401431780c108bd02960528013001a02dc041800701561aa407d80fd0df6044407a8177133e0634179859282231aa432d40f5a54e03d402140fd8c3e147c1598f63241203ac94540fb8bc6004c00680b70076020c00380ab05fe1aa407d81c900a244e407e8110839305dc0e48833106a2154124d081222e178c10881972399084623b84f483933fb438c8f0e8343020c2fa81d51356065c391413588020b8417b8c1a81fb00ec02883332272294c35988d9145a04ac80b959709a6055c07280eb07f61ebc3bb80fd00861e1c2fd88d113a503f6200817905ee102a07dc0f501f3490402140c38076014419986b3145a38c205bc6b707c20b9422a9318814b178c009800d000e029404183f901561a1c75884af254e010c1e886d1183e12aa052c5e300261194006800701060fe42f3839b01561a1c38e9227053a3ac425588251056038c25782491f1a14a471881cd2482108414d804300923e841e8953702561b3c2b883a881130fcc4bc400d8026001c28d800d01fa1482006c089000e01740098083014a0ed4091813712e6062c01384c90019022627c812300ba004c28d81770bc6484c1f380f9075620940c98f5f016e11942f3820b095614a407d84ae80ef02249b940138186004c0d0851b026a09f2009c327010e13e428d827d0342001c0418077014e004c1778123004e01042408177242646cc1ea882503260aa47af8977228e0bb417c8dcb00850686897801282cb048c2f18d32826b13e409185130bc603e207dc0bf02b21184044c3fd02c9004e0d080fb000e020c03b80a70d0e0c9c043827d0026048c01380410a3604d417c81c9008605d4176872d236620b441490610326065c2779009104652cc03082830422097412d82530892104c37b808884b7009c020851b2366064c1768083014e1a1c12d425d89ce1bdc04484f484b700ec05f88e502b2039416684d30dda18241ec94df23fd094e343892912e60e540c693ad07fa254c0ab860909a21a942c6897c842325dc1ad8357251a1bdc26141c985e2001c0418077014e1a1c13e94bf248217ec2f189c505d60d3207dc1a10a36004c13e81c905f2001c0418077014e1a1c1089241008613e41a185e301f60222108c68706a63ac428941c98af20bac99741a1800e020c03b80a704fa004c091851b026e009c02083b5026a46cc4b982f90326062c6e5819082d30bc462f4135a3ea451a03bc05d00ee004a093c07f020b3d5c9a440c384fa) (q (ReplayFast.packedGroup 6 0x1c193808301560b945db813900c611a40898a530a8904d60008089000e4904072c25d0b9d0366879836f0fe102260728043000e03640bc85e309160c9c04180ad0f0a02240c6899b132a268c3fd85fa81130394003832701060364056804309160b842f1878504c2092c0bc8089026a5644398816508121b9422b84a70bba039c1439568826b0c9c2f1804305c2122cac8873102ca1024372864f094d0396003808901b2178c1938083015a08940d0803b04ae04d4072824909de139209ac5e3064e04d40cb959100c610241c6864f094e1b8c0424257800e022406c8327018329a40604135864e1394ac884f909ce193c28940d981120b3406c8e190086001c1938083015606341708135055203f44c481971a4e144a06cc007059a0c9c04180ab0112178c0d08177007603648f580e504920844ac8882509ce3d7c7b282f9213a1bc427682e5083d092628a8177032e1614ac3926f049220ca072c5e30802000426b82e52b224c6409c81970b0a104c4128113165e44a43d28f5b016214b496e890d0526273a06cc327010602ac2f181a102ee000406c82f320ce1fc434e827d082d03667a680512272294c230874f0c76109426f82ff01b2039412b900685ff0e1c11685a1080226444cd89a1253a17ec2dd93350f7a40ec4d2887513463fe494a42cd8112001c11285e300860b842458327010602ac3c2826105ee010c12582e1017e03f448582cd2b224c641e888250d9e1b947af8423093a322c7b242cd89461b941e84261938227144d789cc844b4904044406b817e00ec8378387276e186c112806b04c10ae64bd89e90ab6279a154c32700863864238848b13290a1e37882cb213909f61728bb684a30a2412140898112001c193808301560b9412883b52b224c642d688250f4a3d7c44f827d08ba0784327870084fb0b9428a804901ce3d940c982f90b9222443664251800e022417285d5068a4c62044c0070236022409b8327010602b412885e312fe17ec3d289870f7a14d40b9897303160904021800105260fcc2d2408984a2001c08d83270002020c05581e10bc605cc29a8241008609f44bf89730bf6062c3de87a5130e0a4c044427d8bc614d40b98327010602ac12e818b1696265c4cd8fe118e109760b9802d0932168a129c5f50bc625fa128c007064e020c05585e302ee00b492184990341090624588c2845f17bc23c410d9fa200dc2a78f43021a3af45758ac3144502de15586f3016d087e021878d05d2123c59f835116dd07f615580370de6147c30f85370d0a1e94544875b15d217249af8c5483c300dc0288efe82df4c9c1c641638946054e27c85dc822313bc23440cd816210da042c6110ca9018e0af8123004e531c0b1404d9faa01fa006c08705f9001e003822d001a018c026855e80c705dc2f1811b202614d44e3882b10aa3e340f781eb013e3c2c2cf83bd0b16067c7fb404d80024c9c2e74007801a1b7c0038001010601342f680ab0abe47ac0b79013084220a441591b5218e21547c6821e809b001c0068063010a013418e893100ef0334289404d8dbe48444158f8d104a3d6c0c581770bc601347a69351008601dc18782f118ee0f9496e84f509d20bac82185fb14e501de01b825100ed021615c864d0dbe01742f181772422062c412882910563d7c86388551f1a01dc91b86f3063a132c28a804912623d941b492e70a1a1afc27a811b0a6a432417581ef0b3e003c1e28f550d2e298a03bc0010221018e0438007001a01dc36f8001242202140a9806303932e1c02141538002031635884ed08d1021636f921110563e3441490c702ee00dc028804d00862e1c29885ce80ef0ae436f8001242220ac7c6804d008601dc5c3921110563e3442a8829218e20947af81770002173c234811b0a6a43248718f651e1602c40c982f90a7a054c04294c880ef1b7c908882b1f1a215441490c702ee0bf421c85ce801b003400380c5010601dc05581c9095e178c49881390842044c52941c9895602fc485870e80ef4c9c03b4139832e0d04429816280ef0aac0008077022313ec0cb80010bc624c41a0846910a607f475e40778002185c8668076818b00340038001010603142f680ab095647ac38740cd89da135a062c0cd010e05dc062922700fe0d6416d82ed0b5231dc021822704560fd41f6835c818b033404388251eb620b4430830f00c6010ca54924105e206fc0b4821b044e08ac63b83e525ba144c27a869d005e0bac308862f04820dd406240cd80021ac41b38611244e20ac42a882d10c2209417580c90002178c0bb922b15821df43c18043019a040e92084fa819b05dc7ad802f032e4b740f081ed1fde090205bd557183e187c6788536801b001c041800d014b0acc07e861f01564cf403bc04302ea0bb403f806390563e34026400d800e000400685ed073648dc0179227084246d44158515009205dc2578f8d236601340c994db020500360038033010e000415c800d00c6044cae38075003e01dc08882b90066044cae3807500ee007c05b407780020d9c23492270a2a24c4412882b09f63d7c7c685eb009a061c02140638c9a01dc0668063014a489c3658931263213d417680f8814b0334099812b010e01dc4158f8d05721bcca6b9055077206fc05240cd80ee0ae40198075003e0334088cf1b2631033601982b900ea) (ReplayFast.packedGroup 6 0x12403781630152129c17286e5011e1394849807f105220ac8638f8d1dd610243d280a50cce01bc25381630dca0b9431584ff0976034c02140a59dd610242f88585005a14d405a88dd06c2033c0c980430226513a047d20d261e16bc2df84088093001c02380491826023c09484e521261644204408f814644f44a98327010e00dc88e913914a601440e2891909be010c3c6838b094a04ea024d20d261e012425381290b5e102429a80a4809306ec82d8327010e00dc48c830f094a1ec423d4047808e023c024817102a501260248047011e0a5c8a788251ebe4d340c984ef250e1464172857905f2001c26b8ba300861b642bf82be80931464023816d05ca023c003808300de02a422b80490a82065c1c691af104a227c26c86250271065e22b8541007a088c8eb89c305e60164021416d800e058e03783f882a7001c03785dc829701bc1ea408f808e001c037808f0cda24bc304814b0a521774172914f105a4024488864f0bc9052e336892f0c12233428f8f69007e14fc31a800700de14640a582e50272453c2bc882505f222e48af86cd0d9e1bc43c991ff20324b4209cc38d0afe173409c91ae82970fe41cd857f0b9a1c9c09cc1a71049023e003804700de058c003804700de023c02381390dfe01c42eb8083000e01bc05486e9029504e63de8519000e011c037808300e202a4367952d0afe173415f804302720b940698041004e453c2bc8bc7104a0be47af934d03262e8c20c40d385ca129c2d7818901a60e3437182c12072328c4c582f904361a4484940d3a54e0bcc0694139800e01bc0474047800e0c9c043804705fa223409c846709de177209cc327010e0bf42bf85cd027201040138bc7057e010c5c383c0827317342bf8007111a0c9c04382fd08ae0124897838d005e03f40218b87178e139203bd4730085011e03b80472a4e119a023c4a3000e011c0a940778afe173403b8041004e2f1c15f8043170e106203bc5cd000e065c1ea80a3033a17cc09c807704b604bca79804305da4c9c0b6407782fa49544608f5b232201da09cc5f3000e04e40978183187e077431f413984b604e4a97419d8dea001c25e85cd01460674a97819f04b60684a39816d8afe010c37385a71182232c7ad906101024a04001816d09e9068605186f5097a0c9c04382ab18e62ae458a8f82833f001c0ce952f04b6378c09781830a06028c19380872256076a0cec0a30dea12f4a2b4197800e011c0948519032e0fc427241978b9a15fc15f81c8808f028c023417189de119a09cc2ed039104d627c84a282530bac0b7410d89fa451a07ed5b51f1e169a073c77d1fb103663be85e108dd002601c81290011022e0c4924e8013088c17982b10d19001e000800700121a52044cf8d0ad1002600380890012022c203804101b2039c29082e5229e20b4414882b2012208c7c680fd06fe0a242778243156a15c42bb8e4315be143a07ec007080e14848a7882b1f1a20a4411882d111e0b94013803b0c0a30e4060861f0446010c0c08785077e18740ff8283039a20448628375070a10c42608335065a182c2bc40e781b2022c003840718720bf420e40d9800e022c1d98406811700240448083000e181461c808b0156148406c923701fa2ad41bf91af104a20ac7af8f8d1eca0be407381ff1dd641fc28740e7a4963a1c0e692410c5e46c414d92b504aa4b0206cc0070116020c05580d923d60ce206cc0070012022c290849f0dca00ec3028c390fe202de32580428117002404480070c0a30e40459237016e2ad41bf85150092489c4128f5f113e438c0c98c131f2617ec30a408b80120224003849f264e304c1bf850f05d618443be86e10d4e23ac4778f8d20c23bacada80f903fd002604180071872160c01685350012101c09b80a7008213e408f84ef12fa490c24f8ab52b7604fc41488cd0c6a208c39e8a8915320182004c0070b0614d40be802d01060364055852103c2490c1728ab5104a20a4073851500923d7c863819301160be4a928c1f06fe0024086824d03fd04361f995d681b3001c2c1817d0112181461c80d905fa07f455a837f0a2a0bac0048c13170e0bc428785fb0316178453940d9800e160c29a8089093e4c9c609837f0a1e0bac052c6e10cc9022600385df0b9a14642bf952d0b0602242038041004e0afc5e3804303fe061c5c3852105ca453c2bc882505f23d7c1f9934d03262e72044c0070106177ca9685830afe17342fa8605011202ac15f804301b247ac1bf8ab5005e01242a08bc713ea228c0ff4089800e177ca9685830afe17343028c3901120bf405b8ab506fe012401782bf178e31d40214089800e177ca9685830afe17342fa849f09da2ad402884df057e010c5c38b01021a4c9c0dc404780a23db452984df008e01947a140638526264a00ac1770099001e04480070002020c00a848300c6010c03985cf0f0a0b8c2f18327015605941e882610a8a516c05282f680e705e42f1811b0a6a090200ac0630086000404485e3000e0b8c2458327010602ac00a816507a227042a2945b01fa0bda00ac00700c6010c2458327010602ac000808905c6270417b8223045a05d403f882b10aa1ae400a85cf023607a44bd819f033a04dc039805d006a05c43b682fb07760f7443d89b513aa218c37d864d0531018e0008089026a13ec00080890bc6))) (q (ReplayFast.packedGroup 6 0x67c021818100de0b940ce85af0d0e1e1436b840c834f02c482b419f808606040d3846502c6179c01390cb0102191c316882509561b3c369819e834f010c34386d70975068630f90c482bb057403786df03420d9c26685ce83431b9c36f8b8b008601bc040882d201256541cd84cd0abd0576021806f171600ec0d086170d0615142f68367229e06043c2882d1056402443888611f1a153427786b108d2057402786e9038606ac29e41a180de06841c683f90dae00bc31641a18302009c040882d104a40240ce84650bce191c316884f09561b3c0cfc0e300e2070c90684af0b0a3acc0d58420833b060401385b70101065e0e181aa82f7015c03781b725f2084c1b5417584620bcc119903103160acc37d8a7482df0e0c227416d85e231da0aac99f089628220a9c2e5028704a41fc4139970e4a9c1f9852106fe047613982d882230584286410d82ea541a03cc07907f1031617282eb1d4101e620395910811016604184208083304c20440098efa104a002c2e50009001e24587850859001637486648003001400480070002151401380590bda453c4158f8d00f2010c02085cf03020efc27d920d0aaa013c2e680a48083453c4158f8d1052208c4128f5f105a4024000800909f21ac40138041023e05ec030828906ce147c296824f0f0a0cbc086859c80f3000400485450bda453c4158f8d1052208c4128f5f09f21ac40138041000e01e42e78a6906ce0a2403085710aee03142aa920d241e13ea062c0070312009c020800900022f1c9a68f8109f501e68a788291046000400484f90d62009c020811f00c20a0c1448367007a25a202cc001001200142a28027000e01e42e780c500860604396882b1f1a0efc27d920d00b21552062c0010012009c3418617000e12c40628555241a13ecabf882b1f1a3bac29e85f109f21ac437b81030222042e37b803b08c2429c269853b0c5e4c7415b863302163d02081c7870a4503160138041001200045e3810280f3000400480050a8a009c003811f02fa54b427c8535248615543588829218e074c06784fb01623adc266912f06cd00160048007000201bc00285cf122a447406240058002002408e8367005e0bac003806f040e2094414882b1eb6431c7c6800509f604e40218079042e184435840058a6a05f40378585016a3bac4a58599019e14f40c985cb000904e603784b12a5e15540518567092e172c29e877d011104760048001000e01bc89e846904be54ca07ac4ef082d039e29a81d703a5020e36786e900e101f63de867a80932234037404785ca424c3be85e100fe20b441590091f1a0474349400d8f02010a004c047000e020c024800d00de02a403e800901ce03d409c914f10563e340a183c11dd6002a0a1d14f10563e344148823004e001c37884ef09ae05ac1df8043096a06248c086510ef20a0c30e4139800e01bc10540f58296039e003806f261e082c00586e90bc202de1e88138801713bc2094009808e0124006800700de020c054807d004e3da431a8f6b0c82254c00585b901ce03d48a7882b1f1a02dc0b58eeb077e1a3c0048042816f3da400b86411ed613cc27386e9001202da07ac4af01ea038a069c16b0efa1fa2004c00915ce034a073c143229e20a441590c71f1a054c28684e702fa14d4073415383a63bac2d641438abe1624257400b9ed2005c00e81bb261e3adc0ac80432196002c3c686e7105a20ac8048f8d0f0a27340ae82cb0d9e457a03ec00700de058c172807d08ae023c272909300fe20944158f5f1f1a3d9477582f920fe1022047c2e5261e023c374840880fb0b9435a86a3119a3da431a86410a96005c2dc84090dd21df42f0808f0c9602242729093008616bc256807c8273520402140d3802e00745d884c080fb06244ca899b134616ec2de86cd134a4db410787cb08ea050a006c049008e001c193800d01a604e40a9815510563e3427784d70b0a05ac7758413082a1de403e4155804e1c9c03d957f0dce555c27a4153864e00340a5c4ef027711742c484d68273001c906930f0272010c17687850e4a13bc04485e1082504e6a40800681a7001c4468129182610243be85e1011216bc90684e521263bac89788cb03e60e32044c17d0a6a55541034049808e020c024805d011202a406986ff09f212ac24e86e90efa2824201830081a7009c02080070be24c3c27c84ab0a26453c0b58825105220ac7af8823218e3e340e983bf0c46010c25a8189043208544ca811303264bea04fc7092941022602480270112034c04f849d0a2603d60b5877d0fd9034e0448047000e483404f849d0c46490c3be85e102fa14d4aaa409f89f20122022c1bb064e021c02240899826011a03ed04727550126003804902960124023800700fa129c094808909ca304c20486e10efa3bac46490090d4e18440b74089a61e03d4047407d808e304c04f807d0086022424e85130bc2161407e83ca8113011c609809f00fa010c3738785264e022437085e1014a00bc38340a58f0a0bb43969023105614147c685a68113139c1c785852a520224415407d800e028c03e409f800e011c609920d014a010c37382ed264e1b7c396882d105640247c680d3093a188c2f0809e81a7001c906878501a616b44aa836c81a7027c2f084ed082502960dd905b006e0c9c04381551231012602380070106) (q (ReplayFast.packedGroup 6 0x12c2ed857d0b1e08cc0bb82e500fe1b7c26a882d2046402443888f70f061dec35086090c1a134c2969299047613f42c085d5117e554c49082f9033d03b606a800f024e02d42f180ed0b9e0d3c27d40ed801e035409380b50dae1a1c0c581110bc603b429a811b005a0b9410389c7009a408c415837503261de442a958903de120ca1040ed8dae1a1c01b81110b1e143417290e701da20b41b6900921c205d205ac04b0d2a160c34386d70a6a02d4172817d005a4034040952f104a20a42ef8f5b218e2fecaa982f91f32181411983f306fe056411b90ac816b160c0ff80b502ce14d4172802d0102383c1328828822305cc088412781aa003c09b81270e5202bc0ae8e210295049e007813701aa160c203811f015e0b940be952d12ee25cc08a85de801f03540bd900b02ae049c30b804b080208c41b3800f02fe13ea007c17705ca01fc4158f8d105a402433f86b90bc600cc02593ab0ef6003c09686890c1a1a82096c17700fe20ac7c685e3278e4eac2c28855104a3d6c81a852f1112065417c809b032604b4409419580fe20947ad882d10e23e6419e9313050a12143b58859032a051a007c17705ca01fc4158f8d0bc64eac3bd93c710aa20947ad86971dba3d5432a800f043a066483a852f28a9049e0bd80d502ae49040bb8197252208c4304861f09020b9409341978dae1a1c0bb85e30066402c02581970d7a1afc34e84f504220b7c017871d105a40bc289900910e223dc3c1877b1eea182430692b50a5a0dcc89484e909fa160445f8921033e0be404d819303a2073c84f804c833f1b5c19e932b11d9065e805858501da0d6417290e7253220942968eb302561122076c2df0b0a439c94c882d0a5a40240768f74825700cc0258f4d09a62f6403a8113025604cc8e8804c82af05ec80580d50d2a1814025815703fe05fe0d182272489055e302823106fe00bc17286d70d0e00cc2c2816b0102408c41688250ef21df48048eb30a1e3dd455a86090c22127c26981570a5a0fd41b987770f42177a0bdc0d502f6030492080af02ee05fc2a28123032d05fe0bb80af0bc605fc0cb838d09ca0b9423b8585009a20940c98eb3122e115a0cbc5e3242620a4415882310aa13bc0f58193122e0254224803f04a105fe2f18123071a1394172802f0ae2383a0bdc6950dae101c05782e5229e20b48048f750c1205ec948837e82f70a247ce84ef05f248c455a40cf8a4205dc2f183f9015e048c909882b10aa13bc067415d815e18620a5c0af04a5045621d910f03150356021818101aa0454290855f0bc61e148658088822b010c17281150bc6122c03f882d1056402442a93bf2b2a173a08ac6950b0614d42ca86d70e35035602180d50a42432c01d810f8bc601fc560882b0c123e344a340d585ca010c03f882d1056402442a810f0bc6385c9668193022a00cc02585e301aa562208ad5950a89043eaca869481f7157c01685e3202654b425b88290a52161486382a7095d03de057813712e61ca4203811f0b0503c610d924481ab0be407d40cf884250f40f5404f821e01bc0ef804f01e20fe42a285af05ca54bc2ee81c3099e0b941038829218e20947ad882d10e254bc343817d0dae403401690230a6a161405a814912963acc06780d508c6115c08a90a503620be4426833b067a21e456540f181e24a9c07b814a8277161428640f781e200f498193a700ae0b1c26f40f181e20e6c2af82eb0a6a05f4a9782070a5220a486381d305a2540425740f1804e03c41b385cf229e0a2408f853502fa476a078c06f17ae13bc09d80f109ea143436b82892a5a3e7430184e881e3009cabf8825105222e4863830305121b5c7ce82f92ba205741b8404f80de062402780ef870e00ec3f7929127b60bcc30f86210c36440c195871f0c5e5562027c06f009e0e341fc854526fa00bc17286d70d0e1ad435181892126139423b90230b0a20b441287790efa3acc804840908ae3dd425a86090c22129c0ab83f508a61ddc3d0817e809f03bc1b384ef08d2013c0bd84fa809f17b4144914f09de11a44158f8d05ca1a0c30b806f02d63bac29e804f0386574417c81ab05ca516c7cd86b0809f015c0278f9909be0be418c40ef804e03c41cd82eb0e3a417c14e84ab104a038c077937d095d03be2f384650b0a3acc21080ef032e05fa078d37d007603c41e080272afe20ac7c68829104620b4804816b09de0b9422486d71eea0a247ce860905f2134c29686bb241e119c2bb8677288503c6013806f251e067c07784f50dae0a247ce82f92ba20c62077d28f00764c0c9d38057031201bc2c2816b2afe20944158f5b1f1a03c4ae882630a960c5c1dc914d070603bc010820081e34a3caba803b26064e9c0c48abb01ee136c18c8fd10c7218cc1c182cf0636403c6e2914d0a9203c4254852d2032483a0cfd28f00764c0c9d3818900de0b6c82f882d201205fcae882630a960c5c16583b9095a0e0c4a8845082ff4a3caba803b09b60b2418c415d8a2e17341ff410f82ba010c037810f0a8a17b48a7803d1052431c0cf85cf0a6a13bc0bf81a708d1067e0ce916309f506768a7882b1f1a06041df410f808606040cf819d08ca058c2f3855f004e047c29a8595164200f486587850c8e20a4071952f011212ac86385290b96187c0e980d1095e0dd4aa8931d0446431408782a0833b) (ReplayFast.packedGroup 6 0x20ac7c6954109ca072c920821f013103560c5825901ed0346244871e807b00f40d040b3a7b6010a038d2270719016e37d8070808b0c2c73f402d8026003c148860105ae01441a48535005a03540598037008a0aec2f1811b04fe142c02d908b0545016e01685350bc6046c13f850b02fa08e417581a5040e022425988290ef2431c068837500b5011605980d5001e01441a480130c020b5c072857f0b0a0abc285804501da0a8a072c0a3006e039415190271eda097c17c8275055a56c458388f281cb05f4a8982eb055a081c24d88251d6609d2059c0d50802003c0288349005a14d4009832703c6047c07282bb014e04dc2f1921302ca09fca9689c712fe20a441583bd0bf6431c42a87bd21923d9c05981b281cb003c0f180d500a20d240be85350026180416b868701ca142c07682a3008a0abc28b9255240e231400890c705a103b6175952f29020aba072c1e30b120d2206ac00f00a20d2400982d70086035415d85e30f0a0bb404440d580860d2401682910c021e14176864716420224a9782ad034a172c157806b014600dc46d88fd084d01ae1a4802d099a44bc151405180a203e4007806b00760bb415d8177021d0146007806b057605dc2f1803b00260b5c285805101aa03b415680e505460aac17a8cc281cb00bc07240ed8d0e161415d81772aae0a8c01782eb1c1e0204296882d104a4ad48048eb30c1252b435282751e9a499c0d287790c2619a4259880f0ed216ec2fa40d5801e01ac28585850576178c15f804280a3161415d81770bc6029c0f180270246484c0b2926d1056120c3bc88551f1a13bcaf281eb278e09d415781930a5a03b43be81a500a211840f1802700760a44300955701aa1bdc15184d305d6429c3d08777100e172421d932d12ed03b60f1802701ea010a035c013001e03b403581e281db003c076920d055e15fc2e6802701f2040e0c0870a81db003c00982d701da01ae48a911d00d503b6285816b0b0a00ec148860103c6009c06180430962062407682ad2aae0354151852d05d6383c04085cb0b9a178441282af034a3acc37b82750206042a076c02705221804278827501ca507c15140e585d61844082808081ab00ec06180430d0e05acaab82a305d602044168825201221847ad84d30c121a94861877920ea0f94178845281871a1c0b585850f0a0bb4396882d105640247c6912480d72c4c13a405189f20ab2009c00f00620b5c02880130dae1a1c25d80f88027003c16b8051002609d403582bb0062142c2c28eb3104a439a035c06f22d10146007803105ae0d2429a817d005a014415d85e30236490c13f88291056142c8638855219207ac6e8842e80a30d240be8535006201bc0f192432a5a20b441482af2012431c0e982d10a1602c475b95950085004e00780310076004c05582bb00d6142c06a81e300a2491406192e481ab02fc0bb85e30246484c0b2882b0916215402181eb030e195a035c58500d6078cacb82e522624ad2035c5e30246484c4158f8d09f24f1c156852d09a6147c30489450545004e007803105ae01bc0f180a90026142c90682af0b9a15fc15f80f88027009c01d82910c0205acabf882d104a402427c82ad0dae0b94343959524f21df47ba8043034a18240c484b509a624ac4cf852d2156383c15785cb0aba4c7410c947b0aea2664098866f098203a2007c00f0026039403580d509de076423440e5801e321407681110bc605dc095872901c904460078c85002603b409b8695080e160c0be811f0d0e0444a6181cb0bea177c2e6857f24aa145c49b8d9c8223321420381ff09d60442076c1270bc605dc076812b990a07642a2412780261a54093812b030203e2095d0c1190a101c01385df0b9a15fc38580f8824f00ec5da81ff0b0a04444168825105640247c68eeb0a1e049c0958043298611847ad858500764e9c193808703260744409814507ca02c4259830d05e2428c13d8bff207605ba095c6870f0a0bb48924127822220940ff8bb50d0e177c28b851c82233214203802722c903d63968f8f0c9103b609180e5aace484a06acc850a8a551422b406b8d2a551455a404f8bc6435a009c013009e0d8ca588c8500d616bc2ee907b2a5e0bac1c6406b819e1b6c8a0872500d6119c1b8883b1d661552035d25509de231412384d6809f004c02792d32962010c642806b0b5e1774176952e80d7321483d802700860bb403585d5099a0f0a067c17d02d61432035c4ef2a5e1172009c0a1064e021c642806b0962004c96981b706d60fbc188936d01ea1a8a009c06b228232140099141190a033c849816b0781033e18685ab0db6450464280cf08ae3acc83d8825191a0e32067c0a10962524c186809909de06f40e09141064e021c64284171e820f52035d163009f1b9ca5886db0086321483d9141019e013c2ee806b0719033e2aa836700d7173407e404f91a6013c27484670d0e0a7a027c6db0b9a13bc07e8448801f013c007806b0abe148405ac5e30a6a046c016827f095e05cc264406b8bda035405a84af258e17d49638529030e14842f186870bce1194067817700d6250c1cd90ab05d600bc8a540b58a42178c067858502c2179c23285ed04620e6c1759227253220942968eb302561082007c04f01da03540078127016a0394027800f01aa049c05a80ed04ba1b5c34380370bc6)))) (q (q (ReplayFast.packedGroup 6 0x178c003804b005e48444158f8d10aa20b44308177006e134c30493e303260c7c01681eb022601d41418097272e4f1c05982dd259a08fc11e804304360dd401182d921f2053c21d80f3018d02ce0038c850a52072c2574097800e05dc0179211105621549f18193239d020601b84d30c12001c9f1819300f23214037837f06860e6c0bb82e500fe20b4415900910aa3c4428291cf225101e60168007201600dc642806f09a6182404b837f073605dc172807f105a20ac8048855010201e204bc007201600dc642804b005e025c2f3826902ee4844415885501460c7c9f191d503262ca40478fa101c601d42f0888a814700040038c850025025e0008007190a46bc16e882d1056402442a8013010318240038c8500de012c18f93e327f247540c9847f1f4201d4089808f01022444287408f8f4a01f2040c17721b901e61cd8f7506cd01de0038c851f422f54acf402d8002001c01680770002001c0168079006e321403785f503ee15b404b8001000e00b41db83af0746402c01b8c5500f304049f14077839e4f8a022c6e10dd212aa003c001008a01bc01882bb015600b42f181770d520b94ac89319034a20ac42a8f8d000e011c2858585278e4eac25b852d0ef600dc1a480770b421e9403c8081131a26943cb89231226023c2418491133a1ff432880979f72134a047c1ef132a044c22080f281030004022806f01560aec2f18177005a1aa401882e52b22001c98c882b1f1a011c28593ab0b0a12dc3bd80770b4206943d28079069200dc9e3852d10aa02040f781130ae6294c0478443121a042415c408f938220044e5408180020114018806f057600b4ac881a50156011c03b87a50b42178c2858585096e0d24172931910563e349d5877b278e001c41688610d521a0413b8081139e1e5c4908877206a217c4de8387054600bc3068f8a81030004022803100de0aec0169591034a02ac02380770f4a16842f182e5263220ac7c6850b2756161425b800708021aa421d84470102217c4eb829313b902062428875110a3fe494a8fc313c901e64cd89c51406111c221879713b227ac490887710bd01de000850b0576178c15785f503aa066c4d5404780020aec2f18007000200c4920825d0691001e00082bb00620b9498c882b1f1a2154416888f02ee010c96680070c92064c1f2959d0a1501160228047105a020403f4047800201e4151804529ca011a022c00100f20a8c300829105da010c56d8045000201e41518223006a0a44176804315b618047708a21055649ac03a4047800201e41518077008e0d24040900d264e0b5c368912f0559011e000807905460aac02382ed0165011e000900900f20a8c03b804705564b8c177830b0c124264350846d0d9e51aa03bc0010d0e01da023c00100f20a8c155804703be1804148822305de4eec51080db238102060bb8046808b0bc40d48045077101e6000802f05d6011c0bb8081105a20ac8048f8d00f2010c3c292ab055e023c16b8c13034a2a5487e852d0a0a51d495a408f80021aa40164079800200b400082eb005e011c0bb808110563e344128f5b170e01242859541034901260008b8702da304c28586db07ca4e34157404780020aec02382a3227a09d40248b1280ef4c9c16b40498002011c151825f0575011e00082bb008e00040d286010522012417580770692081c4169009295a071416b4077800200dc0518601052204bca7981b50be50126021800100ee0ab4024802c80ef0ba43be86110dc21a9c47790612b69011e00082bb008e01dc02182e900020d24016952f18260aba03bc001008e0d241758001014600b4446952f035a0aba023c001097a028c02385cb0be200b415786f500ee15fc07e4047800204bc01984bd01461a0413b94f30432010c0ad81830a1600bc1738a53018609d40168c13008e0aba001c5e30db605dc2cc88c111963d6c8309165000600bc27a8c830785013e909882b10aa013a020c001005900ee01d85af008254b42ee4071803e462a01dc001005a054c00081e3008200b403880571ed2129c2ee85cd0afe01e40c9803b080e17d40bb945f009a01fc94c855b104a20ac45c88551f1a16d40f6859b1d561e4c241877908121bd4405403b8002078c01d81b709ca424c8a2819303f607c40fa82bf165e4a6453980cd008501e600085dd0afe1a8c0f186b5122e42949e882f9062a0c8415f83f9010602bc0219039031245341c693b71a42424c83440718bba115c00081e300f2209446085cd0afe169c02193d900e1011e023808080f30c7c28885410b9a15fc44f88b9046a16c40c9879301361b3401f8966808f14442a085cd0afe209441588b926ae3e3411a85b10d121a2c35d8eab0b3611ac137922e808300040168047000216bc0f1808f081201e407685af0082023e29a877d0bc200140a1808880f300040f1927d063e02649bb81cb01a9011e00086a303c61ad401d804700f20394047927d0002101c2f181e3223e4b1c272858521261a8c35a83f905ca44a4296831f0132025c0c990df003a01341c191e081cb00040f180e501db42dc05740e5800249f40f14079807601e4021408fa23e070c2f8923907d501e600081e3063e304c84e83f90d9e192a023c40901ca0fe403c808f008d039600081e3063e10242f0877d23f204a499384070bf60e340bb802f0102) (q (ReplayFast.packedGroup 6 0x30c01a80b30afe019c01385d10206010c3de844c805300bc0618035016617442bf877d00ce00a4577402f805e17a4020877d00ce05dcac8802724da00c42c28b87019900be2f480670086123c046802f018d02461749327012d023602181790bd2019c909802705da03d4416882b019a223c42a80bf0195022e0bb804e80f313bc01d404d89f200ea008d5910ba6066c873823b06822cbc0268825119e3d6c008938f0526156c2da4077818206240774075a1f210f48c5406b830217343854067800e019a01ac023006a01d4054803500d603342c280410046019c6098065004e034a035c0350082008c9069481261e01942f080b70dd21b84035803080eb00d4020802300ea00c460980650efa178403b80cd241a2e1c05b86e100d701ac051407780824c9c187802300ce01e402194a909620bc4a3980210036089c1ab86f324b60b0c045816b00ed01e62c28041264e03f404b4075806a008c03a85cb0be201943be86e9016e01e40664075806a01d4032877d0bc2023406694812bb5023603280858bc21df4011807880ef01dc06340798b0a019c013833080eb00d4020802300ce4c3c3d280cd00ea067402140778b0a039a03ac7bd0082008c03384b500ea031c0e987911056453a03ac4010d52008c0338189042a453c0b58193104a26947ad8293102501ce277807880df01bc5b683cd146501be1e383c9148900d602081c3207e0c7c9bb904b006a070c029805500ae005c00e91f900de406c10285c3063e3fa428f84d31f7a567a037d04b003e43e401a82f3063e070c859805300ae47e429591150dfe147c7f485c8806b467401d90b700690186067802724da022409d405b8e5e1e2a01fc6ff008a52745564035a85647e401184ef0416104c0628449229e009c3748289105a20a44158f9d2012208c7c682f9288600fc030857101b100560558015014d00ce98c8f8f26b100be08c8d32804701bc00acc85000d0046008941c800700ec0018041000e005401180130a5a00bc172823b18b21752017c1df076a490c415885502365584012d3e3000d005601180130a5a005428685e30b0a0b9494d4015800e046c17285e3198a0052011c007190a02d42af40038076001c0258033204a004c01a804300060b6c29c853b00820c7c16a83f527f20342001c5e3008200ec00380130a5a00d40218003258e00949ec8022804b1a742c2929a8047000c01d801303be001c29c804b0066409464280350086008c31787ab04d600bc1d0813311b201d491a805b01221b3447886c9251e009437f405b87461724a1b85c501d200942fd402f800e0c7c0098007009600cc812862f0f564f1464290770d9a2ffc33186371fca09e421440238076001c0258033204a000c9e2822b004602f49f1802f21be478c31e8f4d0c0e01dc140402f806a010c01d8007009600cc812801303be14ec00192c70e2608ac01180e127c6064c05880dd0a7214b446c831f2316034421e8433005e42743678b2f253613d4289850523f900be0038c85002617ec37f875d08f20f8c1c7849d09ce0a0c04240038076004c0ef8007009600cc812852d006a010c0178003030e02fc9228ad724a2016c9fc82b5045218ba02dc04b248a026c1679342805f00ec01a802f000d00d601a803a806f4e9c20b4035806e00d402d8007190a0e6c009852d05c208ec1e1809324fe13d202dc03500a300cc003804b0446008c05e801301be0384812804127f24f8c52093df09a2088201ac007009600d480e8040806b0bb420081df000e064464280fb006e014498c882b1f1a00d4003804b1c3e004c2968007190a077c0838a9500b500d60bc9319105a21c4245840103be064401b8051011a00d4003807314e10236003804b0026010409f93c50446023487d918a80e7012c642807300ea0d1c9e1909080e70a0c1eb833701e612fa028c36d000e3214039839a806f00ec07581df006e17d40038c85045a10040bc805105ee06442f18a7281d700dc0ef80070082402c009852d190a08b4200853b0a720bdc9fc831f05aa03441fe8002806f01040ef81010bf61e940038105006e1fdc85e4037845a001c642840105ee014402581df006e004c07c853b0126063414680eb233201d2082c7a5100642f2080c041000e012c9e281df006e32142008101097e424455b410183be001c0208c85002608b420081050f1a1ce47d9879f15b204fcac98e1900a20bdc0c6840514e20404208410583be001c642801301f2024c20081df1c3208b402882f7031a0a345388a73020303ac0f38a1281f3001c6428013045a10041c9819100a20bdc14640f7861a048489f8f7f03ca026400f85c681e70be49e14051880247c2000c00100a1003e000800e80d7000403540ed800221a2072c0010d01038e000860081b700040d740d580020c1a066c0010a15031e00083488187000415d40b380020aba051c0010559025e00082a2810300041484079800209d2033c00103c5019600081a480630004018402fa7b2010a009c0372506001c0518013006e3214037804b020e4f648388223063e4f8c62c80431c320b6c01181930a5602c4367807f165e20b403384ae805b05f436a40138002001c6428013000e4f8c0c9831f00f200dc642806f010200b4134849f0516021437281ff0c9604e4021402d810201e401b84d300ca) (ReplayFast.packedGroup 6 0x28e85e8006814342cc003409f801602ba04dc09b000d015602a800680a7014c003409d80161bfa04cc00b0abd025e00586fc812b002c294409380161482048c00b095d0236191800681170c7c003408780161312042c00b098d020e00584aa8103002c210407380160b12037c00b0579012e025800680d7002c160406780160e6a032c09d000d018e04c800680b7025400340578396001a026c1b7000d012602b8006808f4fdc003402fa616001a015c00b07420eb42634011a1f2001a007c7c5001e1f543e487e316f9003e00787d10fba2eaa007cb790f862dea005c007001e002c01a8c85007645040b8400b800e00bc0058ab50082246c015849e80170104005802f0022001c0078467062a321401d802702be01ec4158f8d2a82410c2094011800e321418a891b0091002e00381d9190a00ec017800f001613a427d84d704121062007c007190a00ec2778047009a003c0088ab4808f011c020404d800e45040208007190a246c007803b076600460038c850076009c008400f800e1684642803b004e002c01784d700ae01340ff81d90bb2048c27d83151236026c28981930af6003ca8a80bb00864c9c17884f505860bac1478a24809b001c005802f2282135a023c0070142011a017c02f000d011e00580f6805f321403c400f874641ca005c007228600bc007800b14f9003e003804d0086003c0178c850076011c0ec805b093a14f415f84f1062a15fc2098e730bc9016e003804d0086321401d802f001e011c2478181004e0bb4396882d1056223c42a810d03da0f940c9959c808f0604287849f0dc2009c05240338b5a3aac2ea400f800e0c9c043800f1f2e0102018c4790fb200c43ee87d516e500c63ec8b750fc62e92007c00b000e003c00380310de642f40178fcd00660d4463b403383ca001a018c007005e29f42fb864d064e021c64280410d520c543798c01006200cc8be805b008e48fc0314047800e00bc02083150de600cc02d8c850bee29f41938087180200c48be80470d5200ec09181170c62189c287877d16aa2dbc076826704da2c443398b8e80c7290c5178a331462018c523405b80b61dc4364406388b6106c3ed8062808f00ec1dd8125027a28cc1de8a308067001c193808700821bcc18a8c01006200bc53e85f70c9a321401d80470a1e17942bf812300ca00cc1dd813d00dd01960038327010e1bcc18a8c01006219346428b91148604dc09e83d301922d7415f8894808f11e43e3809f24521dc42a7928d0f161ce42b64033800e010418a86a9005e29f42fb8c8500760c9c28785e50bfe15fc09188fb10ce00cc27187830a66165c4659061242500ce0038c85064e29145b68b53200a116c5268b0e805f001c19380870f7a002c01980410bea1aa418a86f5180200c4023804d20fa019c326806b0972426c3d38f41005e0eec3ad8065101e154c7d9878f0ad61c840398b6d16a62e4422d8267060a17fa039c4e3171215645c1406b800e0a9402a905480cf001c642803300820c54024c00700760f5427c90a503260122032d0850c6a1d6c33e90e5101d018e2ff88fb1202219c40d80d5072e2b1a026cb8700810126045849e808f178c2e685de807b4a3c0034033a286001a018c00707460ebc0e38844805f001c15a88448057001c642804c805300d40c58007006a443ca9d91108043001c00580350396235a005c0070042015c64283d5000e00840298057006a003c122855103960c5404c8fe900aa007c00b8c8500761bcc26991d520a6410c975866b013e0b4c1a8841d045e002a010c0072aa60c5402040158bf2001a008c15f00f63f4c86d4007806600bc03380210186484c4128f5b02ee0054015802900ca010435480e500221e94003822d254e0bcc87980ff070e03344e783e5086a10fc4de858520ea051c4e089cd073202e41b24007802200a4032804100ce001c2dc863500e5001e0148065000e01040158021018605dc0339213104a3d6c0248031012e0a24019802f002a028c16086e5194626c47cd821b08765372008c02900ca01040158021018605dc0339213104a3d6c024803100661004059807d010615fc0518f9b00220be406692c907e6047404b403380ce00840619213104a3d6c0bb802b0052019402082e5009200c2017c0670042030c90988251eb605dc003801500561004014806500821aa45ef804905e600c404b828913160b0403e808f20fe26941658062804300840338041006a00a40358064804300d4059857f0056010404080e3170e4c9c18782f1295205b40df81a9019a025c0b48021003608ac1f282eb02920534063402b808200bc9938041008600bc048803d02b61e140148065012e00ac01980c2805f00a40328041005e028c03e8035007a011c0c6402f8062010c03382950dca00bc48780c2807b010c01780c302f201043c2802900ca00f404880338066304c059403d808600bc0618179000e1e140148065006202b4171848b134626344ca82f70ff2088c4cf88bb0dca0f3c1a5803d014501ae03e84f9014500ae033802b006a01ac059402f806a02cc021802f00d715fc035402f804e019a014c029019a00bc04280c2805300bc06180350f7a00a406385f3017e02cc2e8857f000e1df403380270206010c56b8f090f6e023401880a905ca27145008a0300b6111487f408d805e))) (q (ReplayFast.packedGroup 6 0x197a005c7bd001e00d40068017000a19e433980192822004c00540198d8a010200bc7bd001e00440028203041a00341aa86e708da11cc02d8066801f1ef400280810056021c00683d7016a01dc24180cb00be00dc035400580120004006828300220014022800f010a01740168059009600540128f98801f005c3de8005013a003c0068011006a0194009801d009e00fa00bc7bd000a0274004804909260034008838107be283cabc803b200e01a403240058f7a00240248493001e003400b80970ce219d401d80190a5a011c0088065004e00d43de80048033003400480490926005c33a803b006a1ef404b867109a6006c02386c125bd005e3de80090092124c006801100620f7c5078673007600d40328033200e134c0358019002e09c405380890d8e00f40548066806700341ef87bd2af10016009804f00f620ac7c68033000a002201dc00900220174011805900761ba481486648063010c0184049801a0a0c00880490d9e0132021c7bd00850136004800105ca0cfc437911700fe417c032802c809301243be8b74808717ec01a85f2801f003c000800900861234373818f0f022a5a007c0110f7a003c0268057017a017402f404d801e021201ec3ad04e21b1c3dc401d87be1d7c0378705075a1eda007c6e700860024170801100ca0024246800d0506562c41688710dd20cfa006c0110f7a014c041803500ca002402085f32032003400780311f9a1b04194801d009a0282009c04d006a0614009401d80021df40304013807a0072006c0110106080c0fc80410026020c01a87bd203217cc373800d154900767e687b30f6e054400e80c0807f00fc10280308113056c061804e8107014c0318009010a005402f8083066a1df400180230096021400a809b0012017c243848d0f7a02f4000802d00b2168404787e30111023e5d28b4915622b140c5843b02822d8c06d884b110e0fa491987672b5a2eaa041c0630096021400a809b05f20004016805f00b200240298f990fb61f8458f4013816e007c009405f80960024001802300b2026c92182f9105a21c4374833c80a700443de808300be07e4029405f8022020c047806503ea07ec0f8804d009e024402f8a5f14b9024650e8a150fba2862047c0850022020c02e80158326000c011801500b24b52041c7bd0106023c7e680a100810216004801100ba0b94042408f806a0104046c08b0161021600880650109020e3de804100e3028c023866f0139019e3de8049012e2a8455687c3155d018e02e801080a70f6c065403784460bcc0554011806e0104008801f015d00de01b805300c601244cf406385b6019c01b958b105621544128f5b105a223c00487bd012e0274057808b00e2007c03183e503264b5c409917100860054219843d25be3f3433780d6806f013c373806705b605f482f882d0efa4024a00803707e601c2029c00100a6020c0c78191009a022c031408380a610ec038c071015d014e3de815b012e0234006844300a6020a046c7bd012e01240ad81550f7a025c0248524810b000c2ef952f0045019e02580af0081014e0338779089605544ca95090fc2014c4d04067800226fc033899f132a1f6c4d14067806a019a041c04913da05543ee89fc81030e941d88084800f0194003407984e201ba005c0bb001501de1ce83a70109017602e809e80e7017409b406f80ba01ca035c05d00dd01a602e806a807701a401d406580ca00ea025c04b007500ce000803280cf03440c8405b8116029202cc2e50011014e3f38aa6809f000406740498dd2002201ec04d07ed00e60008622806f00042e7402f800216b2011c0010b05005601a805703fd004e00884330189002602080010132004c0498035012a002404880d3005e0bac03340098026024c06680090026024c0268049016d004e0018041006e020405684f90105002602e80c8800f00ec02580ae8003004c01e808100122ad4001805d013e048c0008449051205dc909804f1052064c411867700b5000601c803d0026002455a800300ba027c0408699002a001c000817702ca013c24581930086187c058805b070e023400f80532889002601e8013004600d4004844900021b6401780590e6201dc0214009807a004c011803b004e020401a8467002a0b7414480010db201f42bf80590e6200247ce804324da0be40b584d700a301345d1403d802a02b40204015807a004c00a8423156a13e40014015807a0124000801500ba027c0574015807a00ec0018014807b008c1ea8001011600d4063803c804b0be404d4013804a004c01bc4ef000500960118078802701e40098015893e010400a805106fd005602580930516184401281930caa328c07881fe8027004c020852d01260b9400a837f235e20b441590091f1a0364287808f0de2028a00ac04b1c3d002e0058014800f00dc003403f801600fa038c071000d034e2c3800680eb01d4003408f8016023a068c115000d0166005805880fb002c03e40cd8016058a065c00b1fbd01de00580768193002c10540c78632001a062d18b000d011600580448187406c00340c19652001a05fca8f000d02f600586dc81774f6400340b997f6001a05bd01f000d02d6005847c8167211400340b1800e002c83b40afa03a001a056c91b000d02ae984800681534aec00340a7a216001a052c00b2089) (q (ReplayFast.packedGroup 3 0x140048035000e010403e802f2a5a1792003c0410012001c0048035026a0164a9784f90071002600480410016177c0118059040e20947ad80b90119002e0368022800b002c00287bd0f19002e020800d0016021400287bd00ea022c00f80bf00a2026c05480a7009e299c0388710801b00440258065010a005405b400b806a018a002c011001a00141eb800f00ca07e4005806b00aa09c404d400b801e004400281f900ca00341eb800b00de01e402a809a8017003c0088005002e080c106800b002626a4953804e8027003c002801709420044101820d03f200d400683d70f7a1d34a088b1b00261c5c02780b30d82) (ReplayFast.packedGroup 1 0xa077c001805d000a000c00081df0082048c0398007005200840278972800f00140ef8001000601cc0918252800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41447 : (runProg 6 (evenMask 217) (s41447,get4 s41447 0) p41447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h36 h38 h44 h46 h54 h85 h98 h102 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s41447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3309,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z816,(R Z4887 u8 8),Z816,Z816⟩,⟨Z1500,Z6178,Z1500,Z1500⟩,⟨(R u121 Z2516 121),Z7260,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3577,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z985,Z5111,Z985,Z985⟩,⟨Z1603,(R Z6502 u104 104),Z1603,Z1603⟩,⟨(R Z2697 u100 100),(R Z7453 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u91 Z544 91),Z3832,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1167,Z5383,Z1167,Z1167⟩,⟨(R u37 Z1882 37),Z6777,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2929 57),(R Z7697 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 (R u6 Z691 6) 46),(R Z4747 u8 8),(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨Z1344,Z5793,Z1344,Z1344⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7083,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u46 Z3174 46)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z859 65),Z4922,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1516,Z6259,Z1516,Z1516⟩,⟨(R u98 Z2587 98),Z7305,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z387,Z3644,Z387,Z387⟩,⟨Z1019,Z5174,Z1019,Z1019⟩,⟨Z1635,Z6594,Z1635,Z1635⟩,⟨(R u54 (R Z2776 u38 38) 54),Z7503,(R u54 (R Z2776 u38 38) 54),(R u54 (R Z2776 u38 38) 54)⟩⟩,⟨⟨(R u44 Z581 44),Z3882,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1193,Z5416,Z1193,Z1193⟩,⟨(R (R Z2035 u8 8) u38 38),Z6802,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2946,(R Z7774 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z733,(R Z4765 u8 8),Z733,Z733⟩,⟨(R u91 Z1380 91),Z5857,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z7126,Z2382,Z2382⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,Z5033,Z908,Z908⟩,⟨Z1537,Z6354,Z1537,Z1537⟩,⟨Z2639,(R Z7362 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3742,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1038,Z5294,Z1038,Z1038⟩,⟨Z1654,(R Z6628 u104 104),Z1654,Z1654⟩,⟨Z2841,Z7538,Z2841,Z2841⟩⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,⟨Z1230,Z5495,Z1230,Z1230⟩,⟨(R u44 Z2175 44),(R Z6848 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z758,(R Z4802 u8 8),Z758,Z758⟩,⟨(R u27 Z1397 27),Z5984,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7173,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3266⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3495,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z933,Z5082,Z933,Z933⟩,⟨(R u27 Z1564 27),Z6452,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2665,Z7406,Z2665,Z2665⟩⟩,⟨⟨Z495,Z3787,Z495,Z495⟩,⟨(R u6 Z1109 6),Z5350,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6750,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u54 Z2870 54),Z7642,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u46 Z675 46),Z4463,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1253,Z5689,Z1253,Z1253⟩,⟨(R u44 Z2230 44),(R Z7045 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z783,(R Z4845 u8 8),Z783,Z783⟩,⟨(R u91 Z1430 91),Z6102,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z7210,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z820,(R Z4899 u8 8),Z820,Z820⟩,⟨Z1504,(R Z6201 u104 104),Z1504,Z1504⟩,⟨Z2541,(R Z7268 u104 104),Z2541,Z2541⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3593,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1001,Z5127,Z1001,Z1001⟩,⟨Z1618,Z6525,Z1618,Z1618⟩,⟨(R u54 (R u37 Z2706 37) 54),Z7460,(R u54 (R u37 Z2706 37) 54),(R u54 (R u37 Z2706 37) 54)⟩⟩,⟨⟨(R u91 Z554 91),Z3839,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1175 85),Z5390,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1959 37),Z6782,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),Z7704,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z709,(R Z4751 u8 8),Z709,Z709⟩,⟨Z1351,Z5819,Z1351,Z1351⟩,⟨(R u46 Z2332 46),Z7091,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z872 65),Z4940,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1520,(R Z6263 u104 104),Z1520,Z1520⟩,⟨Z2606,Z7315,Z2606,Z2606⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z3666,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1026,Z5179,Z1026,Z1026⟩,⟨Z1642,(R Z6612 u104 104),Z1642,Z1642⟩,⟨Z2806,Z7510,Z2806,Z2806⟩⟩,⟨⟨Z592,(R Z3975 u8 8),Z592,Z592⟩,⟨Z1202,Z5432,Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z6820,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),Z7790,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z742,(R Z4776 u8 8),Z742,Z742⟩,⟨(R u91 Z1384 91),Z5871,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2391,Z7141,Z2391,Z2391⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3446,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z913,Z5043,Z913,Z913⟩,⟨Z1544,Z6367,Z1544,Z1544⟩,⟨Z2645,Z7369,Z2645,Z2645⟩⟩,⟨⟨Z459,Z3747,Z459,Z459⟩,⟨(R u85 Z1069 85),Z5315,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1658,Z6732,Z1658,Z1658⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z7545 u104 104),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R Z643 u5 5),Z4187,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1236,Z5506,Z1236,Z1236⟩,⟨Z2211,Z6855,Z2211,Z2211⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z764,(R Z4809 u8 8),Z764,Z764⟩,⟨(R u27 Z1401 27),Z5995,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z7180 u104 104),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3270⟩⟩,⟨⟨⟨Z179,Z3539,Z179,Z179⟩,⟨(R u27 Z945 27),Z5087,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1571 27),(R Z6462 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2674,Z7425,Z2674,Z2674⟩⟩,⟨⟨Z500,Z3811,Z500,Z500⟩,⟨(R u54 Z1113 54),Z5355,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u36 Z1824 36),(R Z6756 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u54 Z2874 54),Z7658,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨(R u6 Z679 6),Z4547,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5729,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z7054,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z798 u8 8),(R Z4851 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1470,Z6122,Z1470,Z1470⟩,⟨(R u46 Z2451 46),Z7227,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z825,Z4904,Z825,Z825⟩,⟨Z1508,Z6225,Z1508,Z1508⟩,⟨(R u54 Z2554 54),Z7288,(R u54 Z2554 54),(R u54 Z2554 54)⟩⟩,⟨⟨Z334,Z3613,Z334,Z334⟩,⟨Z1006,Z5141,Z1006,Z1006⟩,⟨Z1623,(R Z6570 u104 104),Z1623,Z1623⟩,⟨(R u54 Z2757 54),(R Z7467 u104 104),(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,⟨Z1180,Z5401,Z1180,Z1180⟩,⟨(R u37 Z1969 37),Z6789,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),(R Z7711 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4755 u8 8),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1357,Z5847,Z1357,Z1357⟩,⟨(R u46 Z2341 46),(R Z7110 u104 104),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z887,Z4984,Z887,Z887⟩,⟨Z1526,Z6295,Z1526,Z1526⟩,⟨Z2621,Z7332,Z2621,Z2621⟩⟩,⟨⟨Z406,Z3690,Z406,Z406⟩,⟨Z1030,Z5190,Z1030,Z1030⟩,⟨Z1646,(R Z6616 u104 104),Z1646,Z1646⟩,⟨Z2827,Z7517,Z2827,Z2827⟩⟩,⟨⟨Z603,(R Z4027 u8 8),Z603,Z603⟩,⟨Z1210,Z5452,Z1210,Z1210⟩,⟨(R u46 Z2124 46),Z6827,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u121 Z2974 121),(R Z7808 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z749,(R Z4784 u8 8),Z749,Z749⟩,⟨(R u91 Z1389 91),Z5946,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,(R Z7148 u104 104),Z2403,Z2403⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3469,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z5067,Z921,Z921⟩,⟨Z1549,(R Z6371 u104 104),Z1549,Z1549⟩,⟨Z2651,(R Z7376 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z482,Z3754,Z482,Z482⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5324,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u102 (R u98 Z1755 98) 102),Z6737,(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨(R u54 Z2860 54),Z7562,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R Z665 u69 69),Z4279,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1241,Z5568,Z1241,Z1241⟩,⟨(R Z2220 u108 108),(R Z6862 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z770,(R Z4815 u8 8),Z770,Z770⟩,⟨(R u91 Z1422 91),(R Z6000 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2438 46),Z7193,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3274⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3550,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z967 91),Z5091,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z6478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2680,Z7432,Z2680,Z2680⟩⟩,⟨⟨Z507,Z3818,Z507,Z507⟩,⟨(R u85 Z1123 85),Z5362,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u36 Z1828 36),Z6764,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2890,(R Z7665 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z683,Z4711,Z683,Z683⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5737,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7064,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z805,(R Z4857 u8 8),Z805,Z805⟩,⟨Z1477,Z6136,Z1477,Z1477⟩,⟨Z2471,Z7234,Z2471,Z2471⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z829,Z4914,Z829,Z829⟩,⟨Z1512,Z6238,Z1512,Z1512⟩,⟨Z2571,Z7296,Z2571,Z2571⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3618,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1013,Z5147,Z1013,Z1013⟩,⟨Z1630,Z6584,Z1630,Z1630⟩,⟨(R u54 Z2766 54),Z7484,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨Z576,Z3868,Z576,Z576⟩,⟨(R u85 Z1187 85),Z5408,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1973 37),Z6795,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),Z7729,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z727,(R Z4760 u8 8),Z727,Z727⟩,⟨(R u27 Z1371 27),Z5851,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7117,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,Z5025,Z901,Z901⟩,⟨Z1532,(R Z6318 u104 104),Z1532,Z1532⟩,⟨Z2630,Z7341,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z417 1),Z3697,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1034,Z5209,Z1034,Z1034⟩,⟨Z1650,(R Z6624 u104 104),Z1650,Z1650⟩,⟨Z2831,(R Z7531 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R Z614 u108 108),Z4107,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1223,Z5463,Z1223,Z1223⟩,⟨(R u98 Z2152 98),Z6834,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2978 121),(R Z7814 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z753,(R Z4792 u8 8),Z753,Z753⟩,⟨(R u91 Z1393 91),Z5968,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2407,Z7165,Z2407,Z2407⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3479,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,Z5075,Z929,Z929⟩,⟨(R u27 Z1554 27),Z6393,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u36 Z2659 36),Z7394,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z486,Z3773,Z486,Z486⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5340,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1791,Z6744,Z1791,Z1791⟩,⟨Z2865,(R Z7635 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z4327,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1249,Z5596,Z1249,Z1249⟩,⟨(R u44 Z2226 44),Z6880,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3089⟩,⟨⟨Z774,(R Z4831 u8 8),Z774,Z774⟩,⟨(R u91 Z1426 91),Z6021,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2442 44),Z7203,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3278⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3566,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u91 Z977 91),Z5100,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),Z6492,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2691,Z7439,Z2691,Z2691⟩⟩,⟨⟨Z511,Z3825,Z511,Z511⟩,⟨Z1148,Z5370,Z1148,Z1148⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6770,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7681,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u46 Z687 46),(R Z4739 u8 8),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1321,Z5750,Z1321,Z1321⟩,⟨(R u44 Z2242 44),Z7073,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3158⟩,⟨⟨Z811,(R Z4882 u8 8),Z811,Z811⟩,⟨(R u85 Z1487 85),(R Z6140 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7240 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3310,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z817,(R Z4888 u8 8),Z817,Z817⟩,⟨Z1501,Z6186,Z1501,Z1501⟩,⟨(R u121 Z2523 121),Z7263,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z300,Z3579,Z300,Z300⟩,⟨Z989,Z5115,Z989,Z989⟩,⟨Z1606,(R Z6503 u104 104),Z1606,Z1606⟩,⟨(R Z2698 u100 100),Z7456,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u91 Z546 91),Z3833,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1168,Z5385,Z1168,Z1168⟩,⟨(R u37 Z1883 37),Z6778,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2930 121),Z7700,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z698,(R Z4748 u8 8),Z698,Z698⟩,⟨Z1345,Z5798,Z1345,Z1345⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7086,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u54 (R u46 Z3175 46) 54)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3353,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4930,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1517,Z6260,Z1517,Z1517⟩,⟨(R Z2589 u118 118),Z7308,(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨Z396,Z3652,Z396,Z396⟩,⟨Z1021,Z5175,Z1021,Z1021⟩,⟨Z1636,(R Z6609 u104 104),Z1636,Z1636⟩,⟨(R u54 (R Z2777 u38 38) 54),(R Z7504 u104 104),(R u54 (R Z2777 u38 38) 54),(R u54 (R Z2777 u38 38) 54)⟩⟩,⟨⟨(R u44 Z583 44),Z3883,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1194,Z5417,Z1194,Z1194⟩,⟨Z2086,Z6804,Z2086,Z2086⟩,⟨(R u57 Z2948 57),(R Z7775 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z735,(R Z4766 u8 8),Z735,Z735⟩,⟨(R u91 Z1381 91),Z5863,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z7127,Z2388,Z2388⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z909,Z5038,Z909,Z909⟩,⟨Z1540,Z6358,Z1540,Z1540⟩,⟨Z2641,Z7365,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z443 65),Z3743,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1039,Z5295,Z1039,Z1039⟩,⟨Z1655,Z6693,Z1655,Z1655⟩,⟨Z2850,(R Z7541 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,⟨Z1231,Z5499,Z1231,Z1231⟩,⟨(R u44 Z2179 44),Z6851,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z2999⟩,⟨⟨Z759,(R Z4805 u8 8),Z759,Z759⟩,⟨(R u27 Z1398 27),Z5986,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7176,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3267⟩⟩,⟨⟨⟨Z172,Z3508,Z172,Z172⟩,⟨Z934,Z5084,Z934,Z934⟩,⟨(R u27 Z1565 27),Z6458,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u36 Z2666 36),Z7407,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z497,Z3789,Z497,Z497⟩,⟨(R u54 Z1110 54),Z5351,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6752,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u54 Z2871 54),(R Z7652 u104 104),(R u54 Z2871 54),(R u54 Z2871 54)⟩⟩,⟨⟨(R u6 Z676 6),Z4471,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1254,Z5705,Z1254,Z1254⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7049,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z787,(R Z4846 u8 8),Z787,Z787⟩,⟨Z1446,Z6108,Z1446,Z1446⟩,⟨(R u46 (R u44 Z2448 44) 46),Z7211,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3314,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z821,(R Z4901 u8 8),Z821,Z821⟩,⟨Z1505,(R Z6202 u104 104),Z1505,Z1505⟩,⟨(R u54 Z2542 54),(R Z7270 u104 104),(R u54 Z2542 54),(R u54 Z2542 54)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3596,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1002,Z5131,Z1002,Z1002⟩,⟨Z1620,Z6526,Z1620,Z1620⟩,⟨(R u54 (R u37 Z2708 37) 54),(R Z7463 u104 104),(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩⟩,⟨⟨(R u91 Z555 91),Z3841,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1176 85),Z5394,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1960 37),Z6784,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),(R Z7707 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4752 u8 8),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1354,Z5820,Z1354,Z1354⟩,⟨(R u46 Z2333 46),Z7093,(R u46 Z2333 46),(R u46 Z2333 46)⟩,(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4941,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1521,(R Z6264 u104 104),Z1521,Z1521⟩,⟨Z2616,Z7316,Z2616,Z2616⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z3668,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1027,Z5187,Z1027,Z1027⟩,⟨Z1643,(R Z6613 u104 104),Z1643,Z1643⟩,⟨Z2813,Z7511,Z2813,Z2813⟩⟩,⟨⟨Z593,(R Z3979 u8 8),Z593,Z593⟩,⟨Z1203,Z5439,Z1203,Z1203⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z6821 u104 104),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 Z2953 57),Z7792,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z744,(R Z4777 u8 8),Z744,Z744⟩,⟨(R u91 Z1385 91),Z5872,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z7143,Z2392,Z2392⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z916,Z5052,Z916,Z916⟩,⟨Z1546,Z6368,Z1546,Z1546⟩,⟨Z2646,(R Z7372 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z475,Z3749,Z475,Z475⟩,⟨(R u85 Z1070 85),Z5316,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6733,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2857 u103 103),Z7557,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z647,Z4239,Z647,Z647⟩,⟨Z1238,Z5507,Z1238,Z1238⟩,⟨Z2214,(R Z6858 u104 104),Z2214,Z2214⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z765,(R Z4810 u8 8),Z765,Z765⟩,⟨(R u27 Z1403 27),(R Z5997 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,Z7186,Z2435,Z2435⟩,Z3271⟩⟩,⟨⟨⟨Z181,Z3543,Z181,Z181⟩,⟨(R u27 Z947 27),Z5088,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u27 Z1572 27),(R Z6463 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2675,(R Z7426 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z501,Z3814,Z501,Z501⟩,⟨(R u54 (R u6 Z1114 6) 54),Z5356,(R u54 (R u6 Z1114 6) 54),(R u54 (R u6 Z1114 6) 54)⟩,⟨(R u36 Z1825 36),Z6759,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u54 Z2875 54),Z7659,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R u46 (R u6 Z680 6) 46),Z4591,(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5734,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z7056,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z799 u8 8),(R Z4852 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1472 u21 21),Z6126,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u44 Z2452 44),Z7229,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z826,Z4906,Z826,Z826⟩,⟨Z1509,Z6226,Z1509,Z1509⟩,⟨(R u54 Z2559 54),Z7292,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨(R Z347 u69 69),Z3614,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1007,Z5144,Z1007,Z1007⟩,⟨Z1626,(R Z6571 u104 104),Z1626,Z1626⟩,⟨(R u54 Z2758 54),Z7479,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨Z1183,Z5403,Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z6791,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),Z7723,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,(R Z4756 u8 8),Z724,Z724⟩,⟨Z1358,Z5848,Z1358,Z1358⟩,⟨(R u46 Z2345 46),Z7113,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z5005,Z894,Z894⟩,⟨Z1528,Z6314,Z1528,Z1528⟩,⟨Z2623,Z7334,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z408 1),Z3692,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1031,Z5191,Z1031,Z1031⟩,⟨Z1647,(R Z6621 u104 104),Z1647,Z1647⟩,⟨Z2828,Z7518,Z2828,Z2828⟩⟩,⟨⟨Z605,(R Z4035 u8 8),Z605,Z605⟩,⟨Z1212,Z5460,Z1212,Z1212⟩,⟨(R u46 (R u44 Z2129 44) 46),Z6828,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2975 121),(R Z7810 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z750,(R Z4785 u8 8),Z750,Z750⟩,⟨(R u91 Z1390 91),Z5958,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R Z7150 u104 104),Z2404,Z2404⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,Z5069,Z922,Z922⟩,⟨Z1550,(R Z6372 u104 104),Z1550,Z1550⟩,⟨(R u36 Z2653 36),Z7388,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z483,Z3756,Z483,Z483⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5325,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6739,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u54 Z2861 54),Z7563,(R u54 Z2861 54),(R u54 Z2861 54)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z4303,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1243,Z5569,Z1243,Z1243⟩,⟨(R Z2221 u108 108),Z6874,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3052⟩,⟨⟨Z771,(R Z4819 u8 8),Z771,Z771⟩,⟨(R u91 Z1423 91),Z6010,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2439 46),(R Z7194 u104 104),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3275⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3551,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z970 91),Z5095,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),Z6485,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2682,Z7433,Z2682,Z2682⟩⟩,⟨⟨Z508,Z3820,Z508,Z508⟩,⟨(R u85 Z1126 85),Z5364,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6765,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2892,(R Z7666 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u46 Z684 46),(R Z4733 u8 8),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5747,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),Z7067,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z806,(R Z4858 u8 8),Z806,Z806⟩,⟨(R u85 Z1481 85),(R Z6137 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),Z7236,(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z4917,Z830,Z830⟩,⟨Z1513,Z6246,Z1513,Z1513⟩,⟨(R u98 Z2577 98),Z7298,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3619,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1014,Z5161,Z1014,Z1014⟩,⟨Z1631,Z6586,Z1631,Z1631⟩,⟨(R u54 Z2768 54),Z7485,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u44 Z578 44),Z3875,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u85 Z1188 85),Z5409,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1974 37),Z6797,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z7732,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z728,(R Z4761 u8 8),Z728,Z728⟩,⟨(R u27 Z1377 27),Z5852,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7119,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3234⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3412,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z904,Z5026,Z904,Z904⟩,⟨Z1534,(R Z6319 u104 104),Z1534,Z1534⟩,⟨Z2632,Z7342,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z424 1),Z3703,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1035,Z5220,Z1035,Z1035⟩,⟨Z1651,(R Z6625 u104 104),Z1651,Z1651⟩,⟨Z2832,Z7534,Z2832,Z2832⟩⟩,⟨⟨(R Z615 u108 108),Z4123,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1224 u8 8),Z5484,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z2163 98),Z6835,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2979 121),(R Z7817 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z754,(R Z4795 u8 8),Z754,Z754⟩,⟨Z1394,Z5970,Z1394,Z1394⟩,⟨Z2414,Z7166,Z2414,Z2414⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3483,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,Z5076,Z930,Z930⟩,⟨(R u27 Z1558 27),Z6394,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u36 Z2661 36),Z7400,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z488,Z3778,Z488,Z488⟩,⟨Z1095,Z5341,Z1095,Z1095⟩,⟨Z1811,Z6746,Z1811,Z1811⟩,⟨Z2866,Z7638,Z2866,Z2866⟩⟩,⟨⟨Z671,Z4343,Z671,Z671⟩,⟨Z1250,Z5606,Z1250,Z1250⟩,⟨(R u44 Z2227 44),Z6883,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3096⟩,⟨⟨Z775,(R Z4834 u8 8),Z775,Z775⟩,⟨(R u91 Z1427 91),Z6022,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z7204,Z2443,Z2443⟩,Z3279⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3572,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z979 91),Z5101,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1596 91),Z6497,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2694 u100 100),Z7440,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u27 Z518 27),Z3826,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1154,Z5371,Z1154,Z1154⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z6771 u104 104),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨(R (R Z2908 u104 104) u118 118),Z7683,(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨(R u6 Z688 6),(R Z4740 u8 8),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1324,Z5751,Z1324,Z1324⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7074 u104 104),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨Z812,(R Z4883 u8 8),Z812,Z812⟩,⟨(R u85 Z1488 85),Z6154,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z7246,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3311,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z818,(R Z4890 u8 8),Z818,Z818⟩,⟨Z1502,Z6190,Z1502,Z1502⟩,⟨(R u121 Z2529 121),Z7264,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z317,Z3589,Z317,Z317⟩,⟨Z990,Z5116,Z990,Z990⟩,⟨Z1614,(R Z6504 u104 104),Z1614,Z1614⟩,⟨(R Z2699 u100 100),Z7457,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u91 Z548 91),Z3835,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1170 u21 21),Z5387,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1885 37),Z6779,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),Z7701,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z700,(R Z4749 u8 8),Z700,Z700⟩,⟨Z1347,Z5799,Z1347,Z1347⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7087 u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u54 (R u46 Z3178 46) 54)⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨(R u65 Z866 65),Z4937,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1518,(R Z6261 u104 104),Z1518,Z1518⟩,⟨Z2594,Z7311,Z2594,Z2594⟩⟩,⟨⟨(R Z400 u70 70),Z3661,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1022,Z5176,Z1022,Z1022⟩,⟨Z1640,(R Z6610 u104 104),Z1640,Z1640⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7507,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u44 Z585 44),Z3885,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1199,Z5427,Z1199,Z1199⟩,⟨(R u121 Z2093 121),Z6805,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),Z7787,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z738,(R Z4767 u8 8),Z738,Z738⟩,⟨(R u91 Z1382 91),Z5869,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,(R Z7137 u104 104),Z2389,Z2389⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z910,Z5039,Z910,Z910⟩,⟨Z1541,Z6365,Z1541,Z1541⟩,⟨Z2642,Z7366,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1040,Z5310,Z1040,Z1040⟩,⟨Z1656,Z6694,Z1656,Z1656⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z7542 u104 104),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R Z640 u5 5),Z4171,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1233,Z5503,Z1233,Z1233⟩,⟨Z2181,Z6852,Z2181,Z2181⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z760,(R Z4806 u8 8),Z760,Z760⟩,⟨(R u27 Z1399 27),Z5993,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7177,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3268⟩⟩,⟨⟨⟨Z173,Z3510,Z173,Z173⟩,⟨Z935,Z5085,Z935,Z935⟩,⟨(R u27 Z1566 27),Z6460,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u36 Z2667 36),Z7409,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z498,Z3799,Z498,Z498⟩,⟨(R u54 (R u6 Z1111 6) 54),Z5352,(R u54 (R u6 Z1111 6) 54),(R u54 (R u6 Z1111 6) 54)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6753,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u54 Z2872 54),Z7655,(R u54 Z2872 54),(R u54 Z2872 54)⟩⟩,⟨⟨Z677,Z4531,Z677,Z677⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5725,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7051,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R Z3103 u108 108)⟩,⟨⟨Z793,(R Z4848 u8 8),Z793,Z793⟩,⟨Z1447,Z6110,Z1447,Z1447⟩,⟨(R u46 Z2449 46),Z7213,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3315,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z823,(R Z4902 u8 8),Z823,Z823⟩,⟨Z1506,(R Z6203 u104 104),Z1506,Z1506⟩,⟨(R u54 Z2548 54),(R Z7271 u104 104),(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3602,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1003,Z5135,Z1003,Z1003⟩,⟨Z1621,Z6530,Z1621,Z1621⟩,⟨(R u54 Z2754 54),(R Z7464 u104 104),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1177 85),Z5399,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1961 37),(R Z6785 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2935 121),(R Z7708 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4753 u8 8),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1355,Z5832,Z1355,Z1355⟩,⟨(R u46 Z2335 46),Z7107,(R u46 Z2335 46),(R u46 Z2335 46)⟩,(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z883,Z4962,Z883,Z883⟩,⟨Z1524,Z6285,Z1524,Z1524⟩,⟨Z2618,Z7318,Z2618,Z2618⟩⟩,⟨⟨(R Z404 u104 104),Z3670,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1028,Z5188,Z1028,Z1028⟩,⟨Z1644,(R Z6614 u104 104),Z1644,Z1644⟩,⟨Z2815,Z7513,Z2815,Z2815⟩⟩,⟨⟨Z596,(R Z3991 u8 8),Z596,Z596⟩,⟨Z1206,Z5441,Z1206,Z1206⟩,⟨Z2117,Z6824,Z2117,Z2117⟩,⟨(R u57 Z2956 57),Z7793,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z747,(R Z4781 u8 8),Z747,Z747⟩,⟨(R u91 Z1387 91),Z5907,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z7144,Z2398,Z2398⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z918,Z5058,Z918,Z918⟩,⟨Z1547,(R Z6369 u104 104),Z1547,Z1547⟩,⟨Z2647,(R Z7373 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z480,Z3750,Z480,Z480⟩,⟨(R u85 Z1073 85),Z5320,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6734,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7559,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z650,Z4263,Z650,Z650⟩,⟨Z1239,Z5508,Z1239,Z1239⟩,⟨(R Z2217 u108 108),(R Z6859 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z766,(R Z4811 u8 8),Z766,Z766⟩,⟨(R u27 Z1404 27),(R Z5998 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z7188,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3272⟩⟩,⟨⟨⟨Z184,Z3545,Z184,Z184⟩,⟨(R u27 Z954 27),Z5089,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1580 91),(R Z6464 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2677,Z7429,Z2677,Z2677⟩⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,⟨(R u54 (R u6 Z1115 6) 54),Z5360,(R u54 (R u6 Z1115 6) 54),(R u54 (R u6 Z1115 6) 54)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6760,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2879,(R Z7662 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u46 Z681 46),Z4659,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5735,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z7059,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z801 u8 8),(R Z4855 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1475 85),Z6134,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u44 Z2453 44),(R Z7230 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z827,Z4910,Z827,Z827⟩,⟨Z1510,Z6230,Z1510,Z1510⟩,⟨(R Z2565 u34 34),Z7293,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3615,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1008,Z5145,Z1008,Z1008⟩,⟨Z1628,(R Z6572 u104 104),Z1628,Z1628⟩,⟨(R u54 Z2762 54),Z7481,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨(R u44 Z569 44),Z3861,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1184,Z5404,Z1184,Z1184⟩,⟨(R u37 Z1971 37),Z6792,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),Z7725,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z725,(R Z4757 u8 8),Z725,Z725⟩,⟨(R u27 Z1363 27),Z5849,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2348 46),Z7114,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3386,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z896,Z5021,Z896,Z896⟩,⟨Z1529,Z6316,Z1529,Z1529⟩,⟨Z2626,(R Z7335 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z411 1),Z3694,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1032,Z5192,Z1032,Z1032⟩,⟨Z1648,(R Z6622 u104 104),Z1648,Z1648⟩,⟨Z2829,Z7520,Z2829,Z2829⟩⟩,⟨⟨Z608,Z4071,Z608,Z608⟩,⟨Z1219,Z5461,Z1219,Z1219⟩,⟨(R u46 (R u44 Z2130 44) 46),Z6830,(R u46 (R u44 Z2130 44) 46),(R u46 (R u44 Z2130 44) 46)⟩,⟨(R u121 Z2976 121),(R Z7811 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z751,(R Z4788 u8 8),Z751,Z751⟩,⟨(R u91 Z1391 91),Z5962,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2405,(R Z7151 u104 104),Z2405,Z2405⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,Z5070,Z924,Z924⟩,⟨Z1552,Z6386,Z1552,Z1552⟩,⟨(R u36 Z2655 36),Z7390,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z484,Z3757,Z484,Z484⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5326,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1765,(R Z6740 u104 104),Z1765,Z1765⟩,⟨(R u54 Z2862 54),Z7566,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z4307,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1244,Z5570,Z1244,Z1244⟩,⟨(R u44 Z2224 44),Z6876,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z772,(R Z4822 u8 8),Z772,Z772⟩,⟨(R u91 Z1424 91),Z6014,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2440 44),Z7198,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3276⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3563,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z971 91),Z5098,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),Z6486,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2686,Z7435,Z2686,Z2686⟩⟩,⟨⟨Z509,Z3823,Z509,Z509⟩,⟨Z1132,Z5365,Z1132,Z1132⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6767,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2894,Z7678,Z2894,Z2894⟩⟩,⟨⟨(R u6 Z685 6),(R Z4735 u8 8),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1307,Z5748,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7070,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z808,(R Z4876 u8 8),Z808,Z808⟩,⟨(R u85 Z1482 85),(R Z6138 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z7237,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z840 1),Z4919,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1514,Z6250,Z1514,Z1514⟩,⟨(R u98 Z2581 98),(R Z7299 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z384,Z3620,Z384,Z384⟩,⟨Z1016,Z5165,Z1016,Z1016⟩,⟨Z1632,Z6588,Z1632,Z1632⟩,⟨(R u54 Z2771 54),Z7488,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,⟨(R u85 Z1189 85),Z5412,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u36 Z2017 36),(R Z6798 u104 104),(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨(R u121 Z2944 121),(R Z7771 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z729,(R Z4762 u8 8),Z729,Z729⟩,⟨(R u91 Z1378 91),Z5853,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z7120 u104 104),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3236⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3415,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z905,Z5029,Z905,Z905⟩,⟨Z1535,(R Z6320 u104 104),Z1535,Z1535⟩,⟨Z2633,Z7344,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z434 65),Z3706,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1036,Z5221,Z1036,Z1036⟩,⟨Z1652,(R Z6626 u104 104),Z1652,Z1652⟩,⟨Z2837,Z7535,Z2837,Z2837⟩⟩,⟨⟨(R Z616 u108 108),Z4131,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1225 u8 8),Z5490,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2166 u108 108) u110 110),Z6837,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u121 Z2980 121),Z7844,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z755,(R Z4800 u8 8),Z755,Z755⟩,⟨(R u27 Z1395 27),Z5974,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,Z7168,Z2415,Z2415⟩,Z3264⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨Z931,Z5077,Z931,Z931⟩,⟨(R u27 Z1559 27),Z6396,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u36 Z2663 36),Z7402,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z489,Z3780,Z489,Z489⟩,⟨(R u6 Z1107 6),Z5345,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6748,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2867,Z7639,Z2867,Z2867⟩⟩,⟨⟨Z672,Z4355,Z672,Z672⟩,⟨Z1251,Z5634,Z1251,Z1251⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7039,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R Z3099 u108 108)⟩,⟨⟨Z776,(R Z4837 u8 8),Z776,Z776⟩,⟨(R u91 Z1428 91),Z6024,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z7206,Z2444,Z2444⟩,Z3280⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3574,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z980 91),Z5104,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),Z6500,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2695,Z7442,Z2695,Z2695⟩⟩,⟨⟨(R u27 Z524 27),Z3828,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1156,Z5372,Z1156,Z1156⟩,⟨(R u37 Z1879 37),Z6774,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2909 u104 104) u118 118),Z7684,(R (R Z2909 u104 104) u118 118),(R (R Z2909 u104 104) u118 118)⟩⟩,⟨⟨(R u46 (R u6 Z689 6) 46),(R Z4742 u8 8),(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨Z1329,Z5752,Z1329,Z1329⟩,⟨(R u44 Z2246 44),Z7078,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u54 (R u46 Z3172 46) 54)⟩,⟨⟨Z814,(R Z4885 u8 8),Z814,Z814⟩,⟨(R u85 Z1493 85),Z6162,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u57 Z2490 57),Z7247,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3312,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z819,(R Z4898 u8 8),Z819,Z819⟩,⟨Z1503,Z6200,Z1503,Z1503⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7267 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3591,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z992,Z5125,Z992,Z992⟩,⟨Z1615,Z6518,Z1615,Z1615⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7459,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩⟩,⟨⟨(R u91 Z550 91),Z3837,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1173,Z5389,Z1173,Z1173⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6781,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2932 121),Z7703,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z703,(R Z4750 u8 8),Z703,Z703⟩,⟨Z1350,Z5811,Z1350,Z1350⟩,⟨(R u37 Z2291 37),Z7090,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3188⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4939,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1519,(R Z6262 u104 104),Z1519,Z1519⟩,⟨Z2600,(R Z7312 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3663,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1025,Z5177,Z1025,Z1025⟩,⟨Z1641,(R Z6611 u104 104),Z1641,Z1641⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7508,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨Z586,Z3886,Z586,Z586⟩,⟨Z1201,Z5431,Z1201,Z1201⟩,⟨(R u121 Z2100 121),Z6818,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),Z7789,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z739,(R Z4768 u8 8),Z739,Z739⟩,⟨(R u91 Z1383 91),Z5870,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2390,Z7140,Z2390,Z2390⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3443,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z911,Z5040,Z911,Z911⟩,⟨Z1543,Z6366,Z1543,Z1543⟩,⟨Z2644,Z7368,Z2644,Z2644⟩⟩,⟨⟨Z455,Z3746,Z455,Z455⟩,⟨Z1041,Z5314,Z1041,Z1041⟩,⟨Z1657,Z6731,Z1657,Z1657⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7544 u104 104),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R Z642 u5 5),Z4175,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1235,Z5504,Z1235,Z1235⟩,⟨Z2207,Z6854,Z2207,Z2207⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z761,(R Z4807 u8 8),Z761,Z761⟩,⟨(R u27 Z1400 27),Z5994,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2433 u103 103),Z7179,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3269⟩⟩,⟨⟨⟨Z175,Z3536,Z175,Z175⟩,⟨(R u27 Z941 27),Z5086,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1570 27),(R Z6461 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2669,Z7423,Z2669,Z2669⟩⟩,⟨⟨Z499,Z3810,Z499,Z499⟩,⟨(R u6 Z1112 6),Z5354,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6755,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u54 Z2873 54),Z7656,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨(R u46 Z678 46),Z4539,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5728,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2233 44),Z7052,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3105⟩,⟨⟨Z796,(R Z4850 u8 8),Z796,Z796⟩,⟨(R Z1469 u21 21),Z6114,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u46 Z2450 46),Z7214,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z824,(R Z4903 u8 8),Z824,Z824⟩,⟨Z1507,(R Z6204 u104 104),Z1507,Z1507⟩,⟨(R u54 Z2552 54),Z7285,(R u54 Z2552 54),(R u54 Z2552 54)⟩⟩,⟨⟨(R Z326 u5 5),Z3603,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1005,Z5136,Z1005,Z1005⟩,⟨Z1622,(R Z6569 u104 104),Z1622,Z1622⟩,⟨(R u54 Z2755 54),(R Z7466 u104 104),(R u54 Z2755 54),(R u54 Z2755 54)⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1178 85),Z5400,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1962 37),Z6788,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2937 121),(R Z7710 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4754 u8 8),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1356,Z5845,Z1356,Z1356⟩,⟨(R u46 Z2339 46),Z7109,(R u46 Z2339 46),(R u46 Z2339 46)⟩,(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z885,Z4972,Z885,Z885⟩,⟨Z1525,Z6293,Z1525,Z1525⟩,⟨Z2620,Z7319,Z2620,Z2620⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3689,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1029,Z5189,Z1029,Z1029⟩,⟨Z1645,(R Z6615 u104 104),Z1645,Z1645⟩,⟨Z2823,(R Z7514 u104 104),Z2823,Z2823⟩⟩,⟨⟨Z602,(R Z4007 u8 8),Z602,Z602⟩,⟨Z1208,Z5443,Z1208,Z1208⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6825,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2973 121),Z7796,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z748,(R Z4783 u8 8),Z748,Z748⟩,⟨(R u91 Z1388 91),(R Z5922 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R Z7147 u104 104),Z2401,Z2401⟩,Z3253⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z5064,Z920,Z920⟩,⟨Z1548,(R Z6370 u104 104),Z1548,Z1548⟩,⟨(R u36 Z2650 36),(R Z7375 u104 104),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z481,Z3752,Z481,Z481⟩,⟨(R u85 Z1079 85),Z5323,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6736,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2859,Z7560,Z2859,Z2859⟩⟩,⟨⟨Z656,Z4271,Z656,Z656⟩,⟨Z1240,Z5535,Z1240,Z1240⟩,⟨(R Z2219 u108 108),(R Z6861 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z768,(R Z4812 u8 8),Z768,Z768⟩,⟨(R u91 Z1421 91),(R Z5999 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2437 46),Z7191,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3273⟩⟩,⟨⟨⟨Z188,Z3546,Z188,Z188⟩,⟨(R u91 Z964 91),Z5090,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),Z6474,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2678,Z7430,Z2678,Z2678⟩⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,⟨(R u85 Z1122 85),Z5361,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6762,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2884,(R Z7663 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u6 Z682 6),Z4663,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5736,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z7060 u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z803 u8 8),(R Z4856 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1476,Z6135,Z1476,Z1476⟩,⟨(R u44 Z2454 44),Z7233,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z828,Z4912,Z828,Z828⟩,⟨Z1511,Z6237,Z1511,Z1511⟩,⟨(R u98 Z2570 98),Z7295,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3616,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1011,Z5146,Z1011,Z1011⟩,⟨Z1629,Z6582,Z1629,Z1629⟩,⟨(R u54 Z2764 54),Z7482,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u44 Z574 44),Z3866,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u85 Z1186 85),Z5405,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1972 37),Z6794,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),Z7728,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,(R Z4759 u8 8),Z726,Z726⟩,⟨(R u27 Z1364 27),Z5850,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7116,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3232⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3388,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z898,Z5022,Z898,Z898⟩,⟨Z1531,(R Z6317 u104 104),Z1531,Z1531⟩,⟨Z2627,Z7338,Z2627,Z2627⟩⟩,⟨⟨(R u1 Z415 1),Z3696,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1033,Z5206,Z1033,Z1033⟩,⟨Z1649,(R Z6623 u104 104),Z1649,Z1649⟩,⟨Z2830,Z7521,Z2830,Z2830⟩⟩,⟨⟨(R Z613 u108 108),Z4095,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1222 u8 8),Z5462,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 Z2136 46),(R Z6831 u104 104),(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z2977 121),(R Z7813 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z752,(R Z4791 u8 8),Z752,Z752⟩,⟨(R u91 Z1392 91),Z5966,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,Z7163,Z2406,Z2406⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z925,Z5074,Z925,Z925⟩,⟨Z1553,Z6388,Z1553,Z1553⟩,⟨(R u36 Z2657 36),Z7393,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z485,Z3763,Z485,Z485⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5333,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u36 Z1773 36),Z6743,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u54 Z2863 54),Z7634,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4319,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1248,Z5587,Z1248,Z1248⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6879,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z3074⟩,⟨⟨Z773,(R Z4826 u8 8),Z773,Z773⟩,⟨(R u91 Z1425 91),Z6016,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2441 44),Z7200,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3277⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3564,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z973 91),Z5099,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1591 91),Z6490,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2688,(R Z7436 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,⟨(R (R Z1147 u70 70) u118 118),Z5366,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u36 Z1837 36),Z6768,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2903,Z7680,Z2903,Z2903⟩⟩,⟨⟨(R u46 (R u6 Z686 6) 46),(R Z4736 u8 8),(R u46 (R u6 Z686 6) 46),(R u46 (R u6 Z686 6) 46)⟩,⟨Z1318,Z5749,Z1318,Z1318⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7071,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z810,(R Z4879 u8 8),Z810,Z810⟩,⟨Z1483,(R Z6139 u104 104),Z1483,Z1483⟩,⟨(R (R Z2485 u104 104) u110 110),Z7239,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z852 u21 21),Z4921,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1515,Z6258,Z1515,Z1515⟩,⟨(R u98 Z2583 98),Z7303,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z385,Z3642,Z385,Z385⟩,⟨Z1018,Z5168,Z1018,Z1018⟩,⟨Z1634,Z6593,Z1634,Z1634⟩,⟨(R u54 (R Z2774 u38 38) 54),Z7501,(R u54 (R Z2774 u38 38) 54),(R u54 (R Z2774 u38 38) 54)⟩⟩,⟨⟨(R u44 Z580 44),Z3881,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u85 Z1190 85),Z5415,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u36 Z2028 36),Z6801,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 Z2945 121),(R Z7772 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z732,(R Z4764 u8 8),Z732,Z732⟩,⟨(R u91 Z1379 91),Z5854,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7124,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3239⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨Z906,Z5032,Z906,Z906⟩,⟨Z1536,Z6341,Z1536,Z1536⟩,⟨Z2636,(R Z7345 u104 104),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z437 65),Z3727,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1037,Z5288,Z1037,Z1037⟩,⟨Z1653,(R Z6627 u104 104),Z1653,Z1653⟩,⟨Z2839,Z7537,Z2839,Z2839⟩⟩,⟨⟨(R Z617 u108 108),Z4139,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1227 u8 8),Z5492,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,Z6838,Z2170,Z2170⟩,⟨(R u121 Z2981 121),Z7848,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z757,(R Z4801 u8 8),Z757,Z757⟩,⟨(R u27 Z1396 27),Z5982,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z7169,Z2427,Z2427⟩,Z3265⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3491,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z932,Z5081,Z932,Z932⟩,⟨(R u27 Z1560 27),Z6450,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u36 Z2664 36),(R Z7403 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z492,Z3786,Z492,Z492⟩,⟨(R u54 Z1108 54),Z5349,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6749,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2869,Z7641,Z2869,Z2869⟩⟩,⟨⟨(R u6 Z673 6),Z4359,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1252,Z5661,Z1252,Z1252⟩,⟨(R u44 Z2229 44),Z7044,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3100⟩,⟨⟨Z777,(R Z4842 u8 8),Z777,Z777⟩,⟨(R u91 Z1429 91),Z6026,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R u44 Z2446 44) 46),(R Z7207 u104 104),(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,Z3281⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3575,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z982 91),Z5106,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1598 91),(R Z6501 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2696 u100 100),Z7443,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1158,Z5382,Z1158,Z1158⟩,⟨(R u37 Z1880 37),Z6775,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2911 u104 104) u118 118),Z7687,(R (R Z2911 u104 104) u118 118),(R (R Z2911 u104 104) u118 118)⟩⟩,⟨⟨(R u46 Z690 46),(R Z4744 u8 8),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1330,Z5789,Z1330,Z1330⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7080,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R u54 Z3173 54)⟩,⟨⟨Z815,(R Z4886 u8 8),Z815,Z815⟩,⟨Z1496,Z6166,Z1496,Z1496⟩,⟨Z2511,(R Z7257 u104 104),Z2511,Z2511⟩,Z3308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41447 ok41447)
