import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s26160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293521) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 8855446060660679245876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126458200178887) (lf 891787499989942280) (lf 126458200178887) (lf 126458200178887)) (node (lf 131957302051044) (lf 846773490995822634) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10470137988) (lf 1008892088102420508) (lf 10470137988) (lf 10470137988)) (node (lf 7315365931) (lf 1112477078286237708) (lf 7315365931) (lf 7315365931)) (node (lf 1098999269653364884) (lf 1152998479011069964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 9445723861019995635772) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 6198808653873847435288) (lf 10268893331) (lf 10268893331)) (node (lf 9002857884217955877012) (lf 98418102698032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1135030266232520916) (lf 8117459186528457113620) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852675792889672658288700)) (node (node (lf 121506840682651) (lf 7822257242551085383708) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472891) (lf 8781316786604770230280) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564843680) (lf 8117414157129253093408) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304358969537))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 9298239982621621616704) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 9445732839631948070920) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 1062958370958917674) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940553) (lf 837761899331797032) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1112518859728715788) (lf 12819243183) (lf 12819243183)) (node (lf 6510272537) (lf 891789699013197836) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 9445723866517553774662) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954929289) (lf 8855193843688383250456) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 108863664488518) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 6936696432321592819738) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345131228)) (node (node (lf 121508719730829) (lf 9150611967044938924060) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341871) (lf 6493974564656153624584) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 8781587015776552484896) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 8855464099248444571744) (lf 15503581351) (lf 15503581351)) (node (lf 1712335) (lf 6493947545257412608012) (lf 1712335) (lf 1712335)) (node (lf 70926084202545) (lf 9445579739234849751088) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10134659219) (lf 1116994971833925690) (lf 10134659219) (lf 10134659219)) (node (lf 97318524493969) (lf 1112492472791433248) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376104027) (lf 1071933684510949388) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 9445732879214366670928) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 8486511163792654336024) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 135805524607080) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 846761399320805402) (lf 70925010329693) (lf 70925010329693)) (lf 141304358756543)) (node (node (lf 10671579287) (lf 8855247895680004816936) (lf 10671579287) (lf 10671579287)) (node (lf 70922862469153) (lf 8191093033839028895752) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454243881) (lf 1071946878649974820) (lf 62129454243881) (lf 62129454243881)) (lf 3326229))) (node (node (node (lf 92919001391241) (lf 702645114417414168) (lf 92919001391241) (lf 92919001391241)) (node (lf 828759099802173604) (lf 9372081032898448162936) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14698586323) (lf 6493992581253686394892) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 999895881279586352) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190675) (lf 1026943870007279712) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 1153019921904435236) (lf 1482931) (lf 1482931)) (node (lf 53332555767837) (lf 7305649324896429572116) (lf 53332555767837) (lf 53332555767837)) (lf 17114833147)) (node (node (lf 51129237069837) (lf 7084306414808068325404) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 630578721601978376) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838113) (lf 1071941381092343834) (lf 8657838113) (lf 8657838113)) (lf 70927023611969)) (node (node (lf 106113677910161) (lf 9150611973642008690728) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197630113) (lf 8117360100739585015816) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315742763) (lf 7674737337554715590692) (lf 7315742763) (lf 7315742763)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3195229) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 8855301948771138011194) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 8117504215927661133832) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1957999) (lf 999895880608120874) (lf 1957999) (lf 1957999))) (node (node (lf 13892968583) (lf 1134992877669023772) (lf 13892968583) (lf 13892968583)) (node (lf 7315267621) (lf 806241099718197260) (lf 7315267621) (lf 7315267621)) (node (lf 122609976533143) (lf 8191147079233580695564) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 1071960072790016060) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 8264843990133075312664) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 1153057306105086000) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 8117504222524730900500) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139105067180221)) (node (node (lf 103914386186381) (lf 8265006121918684200988) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472861) (lf 6493947543058389352456) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789603) (lf 9445579730438756728864) (lf 15369789603) (lf 15369789603)) (lf 141304224686273))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 9372081002112122585152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925339) (lf 8781713103371979554824) (lf 1925339) (lf 1925339)) (node (lf 8855513644349823500462) (lf 114356189265962) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520417976457) (lf 1080956279210246184) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040583343) (lf 1062947928283119636) (lf 16040583343) (lf 16040583343)) (node (lf 794709) (lf 8191291194421656813580) (lf 794709) (lf 794709)) (node (lf 16980582645) (lf 1071965570348154950) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349897) (lf 7084387477402337886232) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 1153057307581481030) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 8707583863400931000346) (lf 122610245099679) (lf 122610245099679)) (lf 9335178535360133824700)) (node (node (lf 8117414157133615939724) (lf 9372026939125384740892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114341567) (lf 8117288043145546956808) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 9445723845626832846880) (lf 131407143526599) (lf 131407143526599)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 9372026976508780085344) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8191048000041778364428) (lf 16040845519) (lf 16040845519)) (node (lf 62129722695729) (lf 891809490222497840) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161240211) (lf 1035933477075992640) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849681) (lf 1062947929088426016) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967087323) (lf 5903651739295679725588) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 8781713142954398154832) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952629915) (lf 8486529178191163850776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064422427) (lf 1153051258992459884) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338081) (lf 8117459189826991996954) (lf 6510338081) (lf 6510338081)) (lf 9445881521099733975230)) (node (node (lf 14966841503) (lf 8265006128515753967656) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744829) (lf 846751500763217928) (lf 141300197744829) (lf 141300197744829)) (node (lf 66528037642341) (lf 8117360116132747804708) (lf 66528037642341) (lf 66528037642341)) (lf 3326235))) (node (node (node (lf 756688309476966532) (lf 864774701003046936) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 828759099802157192) (lf 1112479277041090568) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14698569875) (lf 8117306059743079727116) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347153) (lf 1071953475720249392) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117110136283283) (lf 1144037460319125600) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 135802974158890) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 891794094777778196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816747)) (node (node (lf 51129505521685) (lf 8855193845887406506012) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107771) (lf 5682263782215928414216) (lf 8389107771) (lf 8389107771)) (node (lf 123710025212065) (lf 738678306798600224) (lf 123710025212065) (lf 123710025212065)) (lf 70926889525345)) (node (node (lf 106113677893785) (lf 9372026945722454507560) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595480224) (lf 9445525674049088651272) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846266603) (lf 9445624768634053771300) (lf 16846266603) (lf 16846266603)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 860231) (lf 8781587002582412951560) (lf 860231) (lf 860231)) (node (lf 110621361578709332567834702) (lf 891816085010481194) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 113261375897744) (lf 954849992085504030) (lf 113261375897744) (lf 113261375897744)) (node (lf 4093943821) (lf 1112497969007476748) (lf 4093943821) (lf 4093943821)) (node (lf 1108007568553853078) (lf 9445525676248111906828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056371) (lf 8191291226307494019142) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 7822131139562495524888) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 1112511166368432188) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 8781587009179482718228) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719037)) (node (node (lf 103914654638229) (lf 9298113862040845713436) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 8117261021547782684680) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1053968771944571042) (lf 891800694129475616) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141303956119745))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 6912548903) (lf 9150593983432754987092) (lf 6912548903) (lf 6912548903)) (node (lf 6376005711) (lf 6493920523659648335884) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946281) (lf 999920069864292394) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817677) (lf 837765197866680366) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416622121) (lf 1112485875318915098) (lf 35737416622121) (lf 35737416622121)) (node (lf 696345) (lf 9445669791436188024844) (lf 696345) (lf 696345)) (node (lf 16980549861) (lf 8191345275000580702288) (lf 16980549861) (lf 16980549861))) (node (node (lf 828746454143238280) (lf 8265096191712208519192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526453) (lf 1062963873282097232) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 936833390257455130) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023726687)) (node (node (lf 52229017165851) (lf 7822176178857304195102) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819226783) (lf 8781370829800298774536) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 1153009474127855648) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3309953) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 8855473108646722584676) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513271053890756686) (lf 720652909012058124) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153425) (lf 936845486496284720) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 46731190542357) (lf 1144019868133081152) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 891811143516471332) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070931) (lf 6493974571253223391252) (lf 14967070931) (lf 14967070931)) (node (lf 140754200477940) (lf 9445732885811436437596) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 18143888236565) (lf 9298239960631389061144) (lf 18143888236565) (lf 18143888236565)) (node (lf 138001394393243) (lf 6051162634893771505672) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510321745) (lf 8191291202118238208026) (lf 6510321745) (lf 6510321745)) (lf 70927023841401)) (node (node (lf 53330676293663) (lf 8855392010868080934952) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171377) (lf 999873890375516168) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738601) (lf 8781442902787499622436) (lf 66527500738601) (lf 66527500738601)) (lf 3277089))) (node (node (node (lf 221195) (lf 1116976280136253464) (lf 221195) (lf 221195)) (node (lf 3288686629) (lf 1112497968739041288) (lf 3288686629) (lf 3288686629)) (node (lf 6241820693) (lf 792710503452721164) (lf 6241820693) (lf 6241820693)) (node (lf 1153054011731837136) (lf 891816087292264508) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117108257235077) (lf 1144039659342381156) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447589) (lf 12013338666) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890978005) (lf 7674638249566820237332) (lf 123709890978005) (lf 123709890978005)) (lf 16846119099)) (node (node (lf 33537050976269) (lf 8855220867485170778140) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575901) (lf 6493920521460625080328) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474257) (lf 1062937480237760544) (lf 141302345474257) (lf 141302345474257)) (lf 70926621089857)) (node (node (lf 123708011454621) (lf 8855446057362144362542) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674885) (lf 8191201120230085984264) (lf 15369674885) (lf 15369674885)) (node (lf 1941613) (lf 8707800041680603316260) (lf 1941613) (lf 1941613)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 9150593972437638709312) (lf 125905424130211) (lf 125905424130211)) (node (lf 663561) (lf 8781641045777941495816) (lf 663561) (lf 663561)) (node (lf 132507192090799) (lf 1062952873400696874) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 1116979578671136798) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 1112510063635562508) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 846753702739410956) (lf 8120885333) (lf 8120885333)) (node (lf 9224480056518695862450) (lf 9445669823322025230406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 7895963151853741735960) (lf 2214797333) (lf 2214797333)) (node (lf 2023615) (lf 1153024870713393212) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 8707863083279293595668) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527069)) (node (node (lf 121508719763613) (lf 8855446047466539712540) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592315) (lf 8781343808202534502408) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 8117504229121800667168) (lf 15369789605) (lf 15369789605)) (lf 9482770506747171569856))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 15503532199) (lf 8855446079352376918102) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 666609717644263436) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202601) (lf 130849266532394) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 114910844559497) (lf 954865385248292922) (lf 114910844559497) (lf 114910844559497)) (node (lf 7583703081) (lf 990890334647713818) (lf 7583703081) (lf 7583703081)) (node (lf 8120967193) (lf 999876090070286348) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 9445723872015111913552) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590831888008332066826) (lf 9298113859841822457880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 120958292394076) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 8117360110635189665818) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711701987074490430)) (node (node (lf 10805829783) (lf 8855446048566051340318) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 6936714436824497684488) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274597) (lf 936838887815594020) (lf 7047274597) (lf 7047274597)) (lf 3178773))) (node (node (node (lf 9740061028098481635332) (lf 1135030259721961483) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121808009) (lf 9372026979807314968678) (lf 97318121808009) (lf 97318121808009)) (node (lf 131955422773392) (lf 8117288045344570212364) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991998988336) (lf 8191345257408394657840) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 83418980840616371656237074) (lf 1144030863249358932) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8855301943827497287824) (lf 98417297391652) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846119067) (lf 8117288049742616723476) (lf 16846119067) (lf 16846119067)) (node (lf 140754200477880) (lf 1153043558988316766) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 15944730714125) (lf 8264852999531353325596) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 7305541231908302716936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 9445669799132769419290) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808609)) (node (node (lf 10625756967207516209176) (lf 9298167911833444024360) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728417) (lf 1152996279987814408) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584161833) (lf 846766896878944292) (lf 7584161833) (lf 7584161833)) (lf 3375413))) (node (node (node (lf 85771571798148) (lf 810733704497758236) (lf 85771571798148) (lf 85771571798148)) (node (lf 4093992997) (lf 135798813687816) (lf 4093992997) (lf 4093992997)) (node (lf 16443482325) (lf 990868890009813004) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011597390000) (lf 8707800054874742849596) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7822230220957885309074) (lf 1144046256412147824) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 891811144321777712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103322218709) (lf 8117414150532183326740) (lf 139103322218709) (lf 139103322218709)) (lf 70926889361469)) (node (node (lf 85837127663781805736280084) (lf 8855247889082935050268) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 8117233999950018412552) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 8191147090228696973344) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 116061638501487749844697152)) (node (node (lf 123708011454609) (lf 7822284277342989189172) (lf 123708011454609) (lf 123708011454609)) (node (lf 15302557828) (lf 9445579717244617195528) (lf 15302557828) (lf 15302557828)) (node (lf 139104396091627) (lf 999889284209819684) (lf 139104396091627) (lf 139104396091627)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 9150666023434607001652) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117661570228358) (lf 8707754990291166740488) (lf 117661570228358) (lf 117661570228358)) (node (lf 138554573168874) (lf 891809487940616234) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10671497351) (lf 1026906486611935260) (lf 10671497351) (lf 10671497351)) (node (lf 7315218445) (lf 806234502648332300) (lf 7315218445) (lf 7315218445)) (node (lf 1761367) (lf 7305703363693911605260) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 999902478349353020) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 6641530511643681980440) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 135801498042416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 8191246162823429537812) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224768221)) (node (node (lf 86322065875085) (lf 8264979100320919928860) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 5903651732698609958920) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214430625952) (lf 846764697855688736) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304358772929))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 810740302977712260) (lf 9372026958916594040896) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12175328519692063621130) (lf 1062924286098735112) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203773255855) (lf 1153030364848504874) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11879587985) (lf 864783497096069160) (lf 11879587985) (lf 11879587985)) (node (lf 131404458762415) (lf 936847138716516372) (lf 131404458762415) (lf 131404458762415)) (node (lf 991319) (lf 8707754992490189996044) (lf 991319) (lf 991319)) (node (lf 8121131061) (lf 999907975907491910) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954912905) (lf 9150341748868272947224) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 135802974437446) (lf 4362543157) (lf 4362543157)) (node (lf 123710025097375) (lf 7674566195271317061658) (lf 123710025097375) (lf 123710025097375)) (lf 9445872513900345131196)) (node (node (lf 6936696433977169445004) (lf 9150620974244193681436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575611) (lf 6936696422425988169736) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 9445669802431304302624) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 15503515783) (lf 8855473106447699329120) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 6936669403027247153164) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7674737344151785357360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 1135009370343440442) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 936847139521822752) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255152219) (lf 1152998479011577868) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 1062963868517335120) (lf 2040055) (lf 2040055))) (node (node (lf 102814874558611) (lf 8855446045267516456984) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622809) (lf 130849266532403) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 8707709964190497603610) (lf 53332690051105) (lf 53332690051105)) (lf 140203773386943)) (node (node (lf 12819095707) (lf 7084387486198430908456) (lf 12819095707) (lf 12819095707)) (node (lf 96718788228421268288241712) (lf 738665112659066888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121032807) (lf 6936768495413189017636) (lf 8121032807) (lf 8121032807)) (lf 3162395))) (node (node (node (lf 6198790635083801870468) (lf 756688309945958424) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 792726454291169416) (lf 806221308240166920) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916691) (lf 6936714439023520940044) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 8707863098672456384560) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117108257235091) (lf 1080987065535823968) (lf 117108257235091) (lf 117108257235091)) (node (lf 1532083) (lf 98418102239274) (lf 1532083) (lf 1532083)) (node (lf 68725987057693) (lf 7674584206371291693076) (lf 68725987057693) (lf 68725987057693)) (lf 16980599019)) (node (node (lf 51131384569883) (lf 8264898035527627112476) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124085) (lf 8707493781512778776584) (lf 4094124085) (lf 4094124085)) (node (lf 70925010214945) (lf 9445795899922336022554) (lf 70925010214945) (lf 70925010214945)) (lf 70926889590897)) (node (node (lf 123705863954577) (lf 8855473075661373751336) (lf 123705863954577) (lf 123705863954577)) (node (lf 7121298999747529801888) (lf 792708308187611144) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960491) (lf 8191246171619522560036) (lf 7449960491) (lf 7449960491)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3244381) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 9298023806540972556346) (lf 11208532131) (lf 11208532131)) (node (lf 663623) (lf 8191291192222633558024) (lf 663623) (lf 663623)) (node (lf 69826572574823) (lf 96764002959402) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95668115996806) (lf 1144000076923781148) (lf 95668115996806) (lf 95668115996806)) (node (lf 4094042125) (lf 1112485874379390988) (lf 4094042125) (lf 4094042125)) (node (lf 1108007568553951430) (lf 792710507210866700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023603) (lf 1153024867290644540) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 8855139800492854706200) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 936852088599216188) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 139105067049149)) (node (node (lf 121506572230797) (lf 8855301932278463594524) (lf 121506572230797) (lf 121506572230797)) (node (lf 864795044787683484) (lf 6936669400828223897608) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15772475619) (lf 7674737335355692335136) (lf 15772475619) (lf 15772475619)) (lf 141304224555201))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 8265105231896812109908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15705260238) (lf 5682263784414951669772) (lf 15705260238) (lf 15705260238)) (node (lf 9372026984762365821102) (lf 1062963868517138474) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 97316510998665) (lf 1116985076229275688) (lf 97316510998665) (lf 97316510998665)) (node (lf 1071961176731410598) (lf 1112518860265586708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967253) (lf 936825695286984716) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 1153030364848783430) (lf 16712114405) (lf 16712114405))) (node (node (lf 6789122479188201341064) (lf 7822284261949826400280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120705081) (lf 1112511167710609488) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 7674584209669826576410) (lf 140202699612319) (lf 140202699612319)) (lf 9445872510601273245884)) (node (node (lf 8117414155484147122316) (lf 9298275991627431346204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325103) (lf 8191075019440519381000) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 9445732852826087604256) (lf 131407143297191) (lf 131407143297191)) (lf 3260681))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 9298276029010826690656) (lf 57727649128485) (lf 57727649128485)) (node (lf 1827023) (lf 693631315408535564) (lf 1827023) (lf 1827023)) (node (lf 70926084186193) (lf 8707755012281399296048) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7748434236364146507923) (lf 1080969473349779520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751733905) (lf 1112518861070893088) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853203) (lf 6936669407425293664276) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 9445795929609149972560) (lf 2039929) (lf 2039929))) (node (node (lf 981886983818403986) (lf 8855464059666025971736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665770) (lf 5460866824533992112136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329681) (lf 891797395594592282) (lf 70925010329681) (lf 70925010329681)) (lf 9445881518900173848766)) (node (node (lf 8191210140627843104918) (lf 8855301938875533361192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 891787497708011528) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584161893) (lf 8191147092427720228900) (lf 7584161893) (lf 7584161893)) (lf 3522845))) (node (node (node (lf 756688309946753158) (lf 963853892805378072) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3959808043) (lf 98415417835528) (lf 3959808043) (lf 3959808043)) (node (lf 981902380739747986) (lf 738667311682322444) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419347121) (lf 1153018270220877872) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516339658901) (lf 1035953268285292644) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661720085) (lf 114361222430762) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492374438441861148) (lf 936830091722571796) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816731)) (node (node (lf 33537319477261) (lf 9150341751067296202780) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 5903624711100845686792) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490641) (lf 8781388857392947822624) (lf 141302345490641) (lf 141302345490641)) (lf 70926889525313)) (node (node (lf 123705863938201) (lf 9298275998224501112872) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933327044768) (lf 7305757404690416893960) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040943843) (lf 8117504231320823922724) (lf 16040943843) (lf 16040943843)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 3557105701) (lf 8855446063959214129210) (lf 3557105701) (lf 3557105701)) (node (lf 581641) (lf 9445669789237164769288) (lf 581641) (lf 581641)) (node (lf 110620845065368920025317422) (lf 936852081955274794) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113261375897734) (lf 963857191340261406) (lf 113261375897734) (lf 113261375897734)) (node (lf 7315365925) (lf 936847138179645452) (lf 7315365925) (lf 7315365925)) (node (lf 9076798001593970114710) (lf 7305757406889440149516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 936857581124190278) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 8264852997332330070040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466519) (lf 135802303348796) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 9445669795834234535956) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653533)) (node (node (lf 121506840682645) (lf 8265105201110486532124) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135011022429913244) (lf 8191047997842755108872) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 8707755003485306273824) (lf 1876069) (lf 1876069)) (lf 141303419248833))) (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 9150666041026793046100) (lf 11342766243) (lf 11342766243)) (node (lf 7449747535) (lf 6936642381429482881036) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202605) (lf 120953259130922) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 114910844559501) (lf 1008901983707070510) (lf 114910844559501) (lf 114910844559501)) (node (lf 62125695688745) (lf 1112492472388780058) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120868889) (lf 8191345237617185357836) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 990906274210873424) (lf 16980549845) (lf 16980549845))) (node (node (lf 828750302635278472) (lf 8412670144302153367576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1071971072536854608) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 1062934181702877210) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023595583)) (node (node (lf 10805829787) (lf 8264898036627138740254) (lf 10805829787) (lf 10805829787)) (node (lf 17114325167) (lf 9445453616455050592264) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 792723697592254500) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260685))) (node (node (node (lf 13356032135) (lf 702645109250031640) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 9150621013826612281444) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353681) (lf 6493974566855176880140) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084153393) (lf 8707800048277673082928) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 46732801155093) (lf 963886878154211412) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880040) (lf 1112497970618089508) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846151899) (lf 6936696429023057936404) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 1062970465587101788) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888236557) (lf 9372026936926361485336) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 630578717441228808) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838173) (lf 936833391868379162) (lf 8657838173) (lf 8657838173)) (lf 70927023841393)) (node (node (lf 35736342732825) (lf 8855401018067335692328) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557171361) (lf 74773770354696) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258153) (lf 7305757420083579682852) (lf 7047258153) (lf 7047258153)) (lf 3326241))) (node (node (node (lf 352267) (lf 1134990678645768216) (lf 352267) (lf 352267)) (node (lf 4094042155) (lf 936847137911209992) (lf 4094042155) (lf 4094042155)) (node (lf 14832804051) (lf 846753699786473484) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837104) (lf 8781541995173441486908) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 117110136316053) (lf 1080990364070707302) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 16576741418) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218715) (lf 8117360107336654782484) (lf 139103322218715) (lf 139103322218715)) (lf 2072701)) (node (node (lf 51129237020685) (lf 9150368772665060474908) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140541) (lf 6936642379230459625480) (lf 8389140541) (lf 8389140541)) (node (lf 123709890896033) (lf 7305703374689027883040) (lf 123709890896033) (lf 123709890896033)) (lf 70926620958785)) (node (node (lf 106113677861009) (lf 7084387492795500675124) (lf 106113677861009) (lf 106113677861009)) (node (lf 1867988) (lf 846751503716155400) (lf 1867988) (lf 1867988)) (node (lf 8389501035) (lf 8781587017975575740452) (lf 8389501035) (lf 8389501035)) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 9298167925027583557696) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094281) (lf 999873891047030792) (lf 7047094281) (lf 7047094281)) (node (lf 132507192058031) (lf 936857579513495594) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940557) (lf 1134993977180651550) (lf 14026940557) (lf 14026940557)) (node (lf 61026184060971) (lf 98415686778892) (lf 61026184060971) (lf 61026184060971)) (node (lf 5839167513) (lf 9445579719443640451084) (lf 5839167513) (lf 5839167513)) (node (lf 2007157) (lf 8191345269503022563398) (lf 2007157) (lf 2007157))) (node (node (lf 1677893641) (lf 8264898033328603856920) (lf 1677893641) (lf 1677893641)) (node (lf 1368215) (lf 1153057306910392380) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 1062930883168501780) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104664527037)) (node (node (lf 103914386137229) (lf 9150593952646429409308) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 9445426594857286320136) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 8191291205416773091360) (lf 16443613413) (lf 16443613413)) (lf 9482770506746634698944))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 9150593984532266614870) (lf 11745419427) (lf 11745419427)) (node (lf 14027448519) (lf 8707529812508821061644) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 7305757426680649449520) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7674638256168252833928) (lf 1008908580776837178) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7583834161) (lf 1112510064575086618) (lf 7583834161) (lf 7583834161)) (node (lf 991257) (lf 8707863078881247084556) (lf 991257) (lf 991257)) (node (lf 16443416757) (lf 999913473465630800) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957989897477251082) (lf 8265105198911463276568) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 135804450832476) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 8191147086930162090010) (lf 1843297) (lf 1843297)) (lf 141304358985951)) (node (node (lf 12819112095) (lf 9371954882630858309662) (lf 12819112095) (lf 12819112095)) (node (lf 35738221944865) (lf 7305649318299359805448) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273498665) (lf 990882084149346340) (lf 57731273498665) (lf 57731273498665)) (lf 3195157))) (node (node (node (lf 92918464454791) (lf 1135030259721961539) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 9298276037806919712880) (lf 101716168319113) (lf 101716168319113)) (node (lf 1080987069898670224) (lf 720652913172807692) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991730552880) (lf 990888682024828976) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 83418980840614172431630340) (lf 1008923973939626070) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080969475564830864) (lf 135800692736036) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9224371956933029675162) (lf 720657311219318804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 1071986461069115496) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025429) (lf 9150296715071022415900) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 7674476113383164837896) (lf 1548349) (lf 1548349)) (node (lf 70925010313249) (lf 8191345245313766752282) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808577)) (node (node (lf 123705863954589) (lf 9371954888128416448552) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 6936768480020026228744) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121032745) (lf 8707709969688055742500) (lf 8121032745) (lf 8121032745)) (lf 3391797))) (node (node (node (lf 85771571798148) (lf 864776900026302492) (lf 85771571798148) (lf 85771571798148)) (node (lf 2885984269) (lf 1062947927477813256) (lf 2885984269) (lf 2885984269)) (node (lf 14832803989) (lf 76972793610252) (lf 14832803989) (lf 14832803989)) (node (lf 2023669) (lf 9445669817824467091516) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 1135043455203901560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 936847140595564592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 8781496937186935144468) (lf 123709890928797) (lf 123709890928797)) (lf 68726792364093)) (node (node (lf 88521223397525) (lf 9150395794262824747036) (lf 88521223397525) (lf 88521223397525)) (node (lf 8389107741) (lf 8191020976244990836744) (lf 8389107741) (lf 8389107741)) (node (lf 1013431976714698912) (lf 792721502327144480) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304359002353)) (node (node (lf 7084274890716363292816) (lf 8855301945472603127860) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15302557828) (lf 7674737322161552801800) (lf 15302557828) (lf 15302557828)) (node (lf 139104127639781) (lf 1062939679261524004) (lf 139104127639781) (lf 139104127639781)) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 548869) (lf 548869)) (node (lf 8265006124671490523280) (lf 9298239976024551850036) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 126457663250566) (lf 8781541966586139164680) (lf 126457663250566) (lf 126457663250566)) (node (lf 138554371817700) (lf 936845484885409834) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745353873) (lf 1080949682140479516) (lf 11745353873) (lf 11745353873)) (node (lf 4094042149) (lf 98415686270988) (lf 4094042149) (lf 4094042149)) (node (lf 6376054855) (lf 7674638245168773726220) (lf 6376054855) (lf 6376054855)) (node (lf 2056439) (lf 9445732868219250393148) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 7084252369413516525592) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 1062947930162167856) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 891794097059708948) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224768189)) (node (node (lf 103914386186389) (lf 9150422815860589019164) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138589) (lf 6051225685288554807304) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 8707709967489032486944) (lf 15504023779) (lf 15504023779)) (lf 141304224751809))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682362613922) (lf 9298276011418640646208) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1794255) (lf 1071931485487693832) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017742) (lf 990906273405468714) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14027071633) (lf 963862688898400296) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 1112503467102568468) (lf 16040468655) (lf 16040468655)) (node (lf 712729) (lf 9445624755439914237964) (lf 712729) (lf 712729)) (node (lf 8389566549) (lf 8781650087062056714310) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349909) (lf 9371702677753190219800) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639449) (lf 1062958375723958342) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 8117288053041151606810) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345000124)) (node (node (lf 8117288054694580748428) (lf 9150666010240467468316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575599) (lf 7305631303900850290696) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 8191345248612301635616) (lf 61029942616135) (lf 61029942616135)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 9150666047623862812768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 7674539165976971395084) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 8117459201921619902512) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 1144016569598197818) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783057) (lf 1112503467907874848) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869851) (lf 8781713105571002810380) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 1071971067906293840) (lf 2089207) (lf 2089207))) (node (node (lf 837756402579759250) (lf 9150593950447406153752) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405299277976) (lf 135805658841192) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338129) (lf 9445579727140221845530) (lf 6510338129) (lf 6510338129)) (lf 9445881521099734106334)) (node (node (lf 14966579355) (lf 7822257249148155150376) (lf 14966579355) (lf 14966579355)) (node (lf 96718788228421268288241696) (lf 8781388844198808289288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500754985) (lf 7305703376888051138596) (lf 66527500754985) (lf 66527500754985)) (lf 3195163))) (node (node (node (lf 684626317392527492) (lf 783709907710230552) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 828755251310133384) (lf 1112466082901360648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698602707) (lf 7305649320498383061004) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 8781650074967428808752) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626131) (lf 1117015862554853472) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466531) (lf 103366105989162) (lf 1466531) (lf 1466531)) (node (lf 68725718556701) (lf 738671709728833556) (lf 68725718556701) (lf 68725718556701)) (lf 16980599003)) (node (node (lf 18143888187405) (lf 8412471988117571960860) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 8781280757807751200776) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212113) (lf 738678302637850656) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590881)) (node (node (lf 123708011454623) (lf 9150620980841263448104) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545776) (lf 8707655911099364409352) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040960235) (lf 891802893152731172) (lf 16040960235) (lf 16040960235)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3277149) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 8412670162993851039802) (lf 15235063971) (lf 15235063971)) (node (lf 7047094343) (lf 936823496263729160) (lf 7047094343) (lf 7047094343)) (node (lf 69826572574767) (lf 1062946276330831914) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113260302041222) (lf 756691608480841758) (lf 113260302041222) (lf 113260302041222)) (node (lf 7315365937) (lf 846775145632071692) (lf 7315365937) (lf 7315365937)) (node (lf 1108007568553951382) (lf 8707655913298387664908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 9445795918614033694780) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 9150287705672744402968) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 1112510066856788028) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 936830093333495828) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719085)) (node (node (lf 121508719730843) (lf 8265096193911231774748) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135012671898730676) (lf 7305604282303086018568) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15504007331) (lf 8117459193125526880288) (lf 15504007331) (lf 15504007331)) (lf 141303956250849))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682362613892) (lf 8412679184486756958292) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695823) (lf 5903624713299868942348) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 1071971067906097194) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 114908697043081) (lf 1134999474738790440) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450033) (lf 1112477079225761818) (lf 1450033) (lf 1450033)) (node (lf 6510256153) (lf 8707800028486463782924) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 9445795924111591833670) (lf 16712114389) (lf 16712114389))) (node (node (lf 720660063086346376) (lf 9298023787849274884120) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120639529) (lf 114361222627408) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 738675008263716890) (lf 140202699579551) (lf 140202699579551)) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 9372062967922403770396) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325087) (lf 720650714149552136) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846534) (lf 1062937480238268448) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 9372063005305799114848) (lf 57727112224777) (lf 57727112224777)) (node (lf 1958095) (lf 8707556834106585333772) (lf 1958095) (lf 1958095)) (node (lf 70926084186161) (lf 8117504237917893689392) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1220629) (lf 1116998270368809024) (lf 1220629) (lf 1220629)) (node (lf 132504104607913) (lf 98417296883748) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846135515) (lf 7674539170375017906196) (lf 16846135515) (lf 16846135515)) (node (lf 8658034793) (lf 9445804936808404729936) (lf 8658034793) (lf 8658034793))) (node (node (lf 981886983952621714) (lf 8855473066865280729112) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 5682227753418909384712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 9445624763136495632410) (lf 53332689952801) (lf 53332689952801)) (lf 9408965512754617893054)) (node (node (lf 1318945) (lf 9150449844055423057960) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 936823494652805128) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454227497) (lf 792723701350400036) (lf 62129454227497) (lf 62129454227497)) (lf 3178785))) (node (node (node (lf 756688309946753156) (lf 1008889889079164952) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7181131819) (lf 806241099449761800) (lf 7181131819) (lf 7181131819)) (node (lf 1744981) (lf 8707601870102859120652) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 8781713125362212110384) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525703317) (lf 1080989264559079524) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 135803645329450) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492372788973043740) (lf 1062930883167993876) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816699)) (node (node (lf 51129505521677) (lf 7084333436405832597532) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362575925) (lf 6051198663690790535176) (lf 4362575925) (lf 4362575925)) (node (lf 123710025113761) (lf 792721498568998944) (lf 123710025113761) (lf 123710025113761)) (lf 70926889394241)) (node (node (lf 106113677893777) (lf 9372080988917983051816) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602263833815416992) (lf 7674692286165279014920) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16846282987) (lf 8191291207615796346916) (lf 16846282987) (lf 16846282987)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 9298239979323086733370) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047012361) (lf 990866691792273416) (lf 7047012361) (lf 7047012361)) (node (lf 110621361578709332567638062) (lf 990895278289027114) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9731940489) (lf 1008893187614048286) (lf 9731940489) (lf 9731940489)) (node (lf 7315169293) (lf 1112503466565697548) (lf 7315169293) (lf 7315169293)) (node (lf 6510272597) (lf 7674692288364302270476) (lf 6510272597) (lf 6510272597)) (node (lf 1859763) (lf 8707800060372300988486) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 6420223625954293252120) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 1062952878165819452) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 8191345242015231868948) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653501)) (node (node (lf 103914654638221) (lf 9371909845535072895004) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898681500) (lf 693629116385280008) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15906676963) (lf 8781541979780278698016) (lf 15906676963) (lf 15906676963)) (lf 9482770506747171700960))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 11745435815) (lf 9372026969911710318676) (lf 11745435815) (lf 11745435815)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946257) (lf 1062970465587003434) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97317584773257) (lf 1080959577745129518) (lf 97317584773257) (lf 97317584773257)) (node (lf 62126769446959) (lf 936847139119169562) (lf 62126769446959) (lf 62126769446959)) (node (lf 991329) (lf 990868890815528972) (lf 991329) (lf 991329)) (node (lf 16980549813) (lf 8707854109065387671632) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635262088) (lf 8855392002071987912728) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 1112519963803762768) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 7305703371390492999706) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634747966)) (node (node (lf 105014166282395) (lf 9150539910550412492830) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 738665108498317320) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 846766893926006820) (lf 62129454243941) (lf 62129454243941)) (lf 3293453))) (node (node (node (lf 1122313) (lf 1008892084880957468) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 9150666049822886068324) (lf 97318121824393) (lf 97318121824393)) (node (lf 131956429430990) (lf 6936696424625011425292) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129454063665) (lf 8781587024572645507120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801187861) (lf 1008922874427998292) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026295952) (lf 936847139790258212) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14967070875) (lf 7305631310497920057364) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 1071977664976060508) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477275) (lf 9372062965723380514840) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004373065261234) (lf 6493884492663606050824) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321697) (lf 8707800036183045177370) (lf 6510321697) (lf 6510321697)) (lf 70927023841345)) (node (node (lf 10625756950164884652056) (lf 8855446054063609479208) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557105825) (lf 1062924286098227208) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098345) (lf 7674692301558441803812) (lf 8121098345) (lf 8121098345)) (lf 3309867))) (node (node (node (lf 1155085) (lf 1143997877900525592) (lf 1155085) (lf 1155085)) (node (lf 3288686605) (lf 1112503466297262088) (lf 3288686605) (lf 3288686605)) (node (lf 121510330785941) (lf 891789696731267084) (lf 121510330785941) (lf 121510330785941)) (node (lf 1085498367919390896) (lf 9445624781828193304636) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6641530511650192507012) (lf 1117024658647875696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 129754385449002) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733455517) (lf 792714905257377812) (lf 121510733455517) (lf 121510733455517)) (lf 70926889492573)) (node (node (lf 51131384569877) (lf 6862999529118679597084) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074909) (lf 7305577260705321746440) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474209) (lf 7674638256163890004000) (lf 141302345474209) (lf 141302345474209)) (lf 70926084087873)) (node (node (lf 123705863905425) (lf 8855274923874838855732) (lf 123705863905425) (lf 123705863905425)) (node (lf 1736836) (lf 8707709954294892953608) (lf 1736836) (lf 1736836)) (node (lf 13429788193594314408036) (lf 990882084955062308) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747)))) (node (node (node (node (lf 89070240841860) (lf 3457383) (lf 89070240841860) (lf 89070240841860)) (node (lf 125906229469349) (lf 9371954901322555981888) (lf 125906229469349) (lf 125906229469349)) (node (lf 860169) (lf 8707863076682223829000) (lf 860169) (lf 860169)) (node (lf 140203907735727) (lf 990900775847247914) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715081) (lf 1144001176435408926) (lf 10805715081) (lf 10805715081)) (node (lf 11142328850567662002214) (lf 135799082123276) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 794711) (lf 7674737324360576057356) (lf 794711) (lf 794711)) (node (lf 8389599349) (lf 990900776652734534) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797321) (lf 8412471985918548705304) (lf 2214797321) (lf 2214797321)) (node (lf 2023591) (lf 936857586157355078) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 1071938082557460500) (lf 123710025195735) (lf 123710025195735)) (lf 139104664395965)) (node (node (lf 121506572181645) (lf 9298167905236374257692) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341791) (lf 6051252706886319079432) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 936836690403262496) (lf 15906676901) (lf 15906676901)) (lf 9482770504547611443392))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 9371954913417183887446) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 5903651734897633214476) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 846773493948710960) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1026922979286351930) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 1112511164086730778) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449786155032) (lf 9445732841830971326476) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 991351) (lf 8707863116264642429008) (lf 991351) (lf 991351))) (node (node (lf 85232590957988797898440714) (lf 9150548914451132366872) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 1153057309192093790) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 792718203792261146) (lf 6510338141) (lf 6510338141)) (lf 141304358887647)) (node (node (lf 14966595743) (lf 9150368779262130241576) (lf 14966595743) (lf 14966595743)) (node (lf 70922862567473) (lf 7674584199774221926408) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642343) (lf 90166933143588) (lf 66528037642343) (lf 66528037642343)) (lf 3227925))) (node (node (node (lf 92919001325703) (lf 1144037459110920203) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716705222793) (lf 9372063014101892137072) (lf 101716705222793) (lf 101716705222793)) (node (lf 131956429430928) (lf 8707583855704349605900) (lf 131956429430928) (lf 131956429430928)) (node (lf 141303419363565) (lf 8707854091473201627184) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83418980840616371454885892) (lf 1035945571703898198) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 434227) (lf 1062947929356861476) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 8707583860102396117012) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1153051255569743976) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 9371657643955939688476) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026805) (lf 8117197971152999383048) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838161) (lf 990876587396923418) (lf 8657838161) (lf 8657838161)) (lf 70927023743073)) (node (node (lf 106113677910169) (lf 8486529186987256873000) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 7305703361494888349704) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925227) (lf 8781496945983028166692) (lf 1925227) (lf 1925227)) (lf 3522869))) (node (node (node (lf 9664831620) (lf 954848892573876252) (lf 9664831620) (lf 9664831620)) (node (lf 7315218469) (lf 806229005090111500) (lf 7315218469) (lf 7315218469)) (node (lf 134705007206549) (lf 1062926485121482764) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 990895279094595644) (lf 2056437) (lf 2056437))) (node (node (lf 7822230220957885309060) (lf 1144050654458658936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 1112503468981616688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103322218653) (lf 9445579723841686962196) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672658419804)) (node (node (lf 88521223397517) (lf 9297969746852769595420) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557187765) (lf 666607518621007880) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564941984) (lf 8707655924293503942688) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002337)) (node (node (lf 8264866511433774596240) (lf 9298023803242437673012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630279) (lf 8117459179931387346952) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1071946878650482724) (lf 139104396091621) (lf 139104396091621)) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 9372026952319524274228) (lf 1335331) (lf 1335331)) (node (lf 126458200121478) (lf 9445624753240890982408) (lf 126458200121478) (lf 126458200121478)) (node (lf 138554573168868) (lf 990888681219162154) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892837521) (lf 1116978479159509020) (lf 13892837521) (lf 13892837521)) (node (lf 3288637453) (lf 135799081615372) (lf 3288637453) (lf 3288637453)) (node (lf 122609976631495) (lf 8117360102938608271372) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 1062952873401057340) (lf 2023651) (lf 2023651))) (node (node (lf 14429659287) (lf 7822122132363240767512) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 1153019922709741616) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 9445624759837960749076) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180253)) (node (node (lf 121506572230805) (lf 7822284264148849655836) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472885) (lf 693629112224530440) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 8781496943784004911136) (lf 15772459235) (lf 15772459235)) (lf 141304224686305))) (node (node (node (lf 1409392645) (lf 3260783) (lf 1409392645) (lf 1409392645)) (node (lf 1026913085091496068) (lf 9372062987713613070400) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1925327) (lf 1152996279988322312) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017710) (lf 999913472794427434) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14027202705) (lf 1035920282936459304) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1112510064172433428) (lf 16040452263) (lf 16040452263)) (node (lf 8120885273) (lf 8117504218126684389388) (lf 8120885273) (lf 8120885273)) (node (lf 8389566517) (lf 1062958370959196230) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094446217) (lf 7084360455804573614104) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 1112518863621029958) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 720660609754202138) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513899808129212)) (node (node (lf 8117414157133615939732) (lf 9298239962830412316700) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575583) (lf 7674566185375712411656) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118569510) (lf 990879885931806752) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 9298240000213807661152) (lf 1384489) (lf 1384489)) (node (lf 1695943) (lf 8117261023746805940236) (lf 1695943) (lf 1695943)) (node (lf 62129722695761) (lf 8191246178216592326704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403111059) (lf 1008911879311720512) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 1112510064977739808) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 9445795892225754628108) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 1153035862406922320) (lf 2023655) (lf 2023655))) (node (node (lf 981871590655615122) (lf 9371954879332323426328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 140754065293416) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 7674737332057157451802) (lf 8657838175) (lf 8657838175)) (lf 9445881521099734106302)) (node (node (lf 14966579351) (lf 8264979106917989695528) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 792708304429465608) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274537) (lf 7674638258362913259556) (lf 7047274537) (lf 7047274537)) (lf 3244315))) (node (node (node (lf 756683911430455428) (lf 837753103238774808) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828759099802173576) (lf 806234502379896840) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430134419) (lf 7674584201973245181964) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1062946276331290672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 1135030261064368224) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 108863664209962) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 792714901499232276) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980598971)) (node (node (lf 33537319477269) (lf 8486258964412544385052) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124061) (lf 9445363544462503018504) (lf 4094124061) (lf 4094124061)) (node (lf 141302345490653) (lf 7674584212968361459744) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590849)) (node (node (lf 88521223381137) (lf 9150666016837537234984) (lf 88521223381137) (lf 88521223381137)) (node (lf 9445602264933595545760) (lf 8781442887394336833544) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726115) (lf 8707755005684329529380) (lf 15906726115) (lf 15906726115)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293533) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1017911383462019235) (lf 8486457139288823463994) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5436399625) (lf 8707800026287440527368) (lf 5436399625) (lf 5436399625)) (node (lf 69826438291503) (lf 1071953475719790634) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 113261375783046) (lf 783713206245113886) (lf 113261375783046) (lf 113261375783046)) (node (lf 7315267597) (lf 1112492471449255948) (lf 7315267597) (lf 7315267597)) (node (lf 1108003719927611542) (lf 8781442889593360089100) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056403) (lf 8117504250012521594950) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 9371648634557661675544) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 999902483382517820) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 8707800032884510294036) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719069)) (node (node (lf 88521223348365) (lf 8412670146501176623132) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298023808194401697948) (lf 7674539163777948139528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772442787) (lf 8191246169420499304480) (lf 15772442787) (lf 15772442787)) (lf 141303956250817))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 3154452519) (lf 9150548947436481200212) (lf 3154452519) (lf 3154452519)) (node (lf 5436465223) (lf 666609713483513868) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 1153035862406725674) (lf 1974385) (lf 1974385))) (node (node (lf 97317584773261) (lf 1144006673993547816) (lf 97317584773261) (lf 97317584773261)) (node (lf 7583703087) (lf 135800021139482) (lf 7583703087) (lf 7583703087)) (node (lf 991317) (lf 8781587004781436207116) (lf 991317) (lf 991317)) (node (lf 16712114357) (lf 9445804931310846591046) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635278484) (lf 7896161310237346398232) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639513) (lf 135803645526096) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194702) (lf 792718200034115610) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023824991)) (node (node (lf 1302559) (lf 9372080982320913285148) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 8707583853505326350344) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 1071944679627227168) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195149))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 9372081019704308629600) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 6051252709085342334988) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 8191291214212866113584) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29139004497941) (lf 1135012668878323776) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030800529) (lf 806241101328810020) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832853147) (lf 8117261028144852451348) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 999920070535397468) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 9150666008041444212760) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 5903588682303826657288) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329633) (lf 8117504225823265783834) (lf 70925010329633) (lf 70925010329633)) (lf 2105473)) (node (node (lf 35736342749209) (lf 9371810772940340330536) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 990866690986557448) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032805) (lf 8707655926492527198244) (lf 8121032805) (lf 8121032805)) (lf 3211553))) (node (node (node (lf 106507) (lf 1080947483117223960) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 891811141637423112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7852499029) (lf 8781388846397831544844) (lf 7852499029) (lf 7852499029)) (node (lf 141303419117745) (lf 7674737350748855124028) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516071190661) (lf 1117018061578109028) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 135804584968234) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441811996) (lf 7305703368091958116372) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846250171)) (node (node (lf 51131384602653) (lf 8264925057125391384604) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311925) (lf 666607514460258312) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 936836688792338464) (lf 141302345490593) (lf 141302345490593)) (lf 70926621089889)) (node (node (lf 123705863938193) (lf 8265006131814288850990) (lf 123705863938193) (lf 123705863938193)) (node (lf 581699) (lf 8117414143935113560072) (lf 581699) (lf 581699)) (node (lf 1126030764565946594) (lf 936838889426518052) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 8855446067257749012544) (lf 99517145063587) (lf 99517145063587)) (node (lf 860241) (lf 8707854069482969071624) (lf 860241) (lf 860241)) (node (lf 110621361578709332299202606) (lf 103361072824362) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805715085) (lf 1080950781652107294) (lf 10805715085) (lf 10805715085)) (node (lf 7315365901) (lf 990890333708189708) (lf 7315365901) (lf 7315365901)) (node (lf 712789) (lf 8117414146134136815628) (lf 712789) (lf 712789)) (node (lf 1728691) (lf 8781587036667273412678) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 7084306412609045069848) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564823) (lf 1112518862949941308) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 990873288862040084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224522429)) (node (node (lf 121506840682637) (lf 8486511165991677591580) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 8707556831907562078216) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 9445624766435030515744) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506747171700928))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 11342766215) (lf 8486511197877514797142) (lf 11342766215) (lf 11342766215)) (node (lf 7449731143) (lf 8117234002149041668108) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946225) (lf 129749620686890) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114909770817673) (lf 1135002773273673774) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362477609) (lf 1112503467505221658) (lf 4362477609) (lf 4362477609)) (node (lf 794649) (lf 8707854071681992327180) (lf 794649) (lf 794649)) (node (lf 16443547861) (lf 8781641085360360095824) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 9150539907251877609496) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 1153035865829670992) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 7674638252865355120666) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634616894)) (node (node (lf 122606352326811) (lf 8412724190796216795166) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 6493992579054663139336) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 891802890870800420) (lf 66527500755045) (lf 66527500755045)) (lf 3326221))) (node (node (node (lf 2751537159) (lf 1080987063388209219) (lf 2751537159) (lf 2751537159)) (node (lf 101716705222821) (lf 9150666050922397696102) (lf 101716705222821) (lf 101716705222821)) (node (lf 123159329751184) (lf 7674566187574735667212) (lf 123159329751184) (lf 123159329751184)) (node (lf 70926083956785) (lf 9445669811227397324848) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 83418980732527781374738436) (lf 1135023663994601556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880016) (lf 1112503468176310308) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569883) (lf 7674566191972782178324) (lf 14698569883) (lf 14698569883)) (node (lf 136905708437688) (lf 1062971565098729566) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129505521691) (lf 7895918118056491204636) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126003273486450842) (lf 6936606350433440595976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313297) (lf 8781587012478017601562) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808625)) (node (node (lf 10625756967207516225564) (lf 9150593959243499175976) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197728433) (lf 1071931485487185928) (lf 141300197728433) (lf 141300197728433)) (node (lf 66528037642281) (lf 8117414159328276348964) (lf 66528037642281) (lf 66528037642281)) (lf 3457327))) (node (node (node (lf 1206980094170578948) (lf 756690508969213980) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7315267627) (lf 98415418343432) (lf 7315267627) (lf 7315267627)) (node (lf 14295916693) (lf 936825693676060684) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011731607728) (lf 936852083566051388) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7822122132367603810436) (lf 1135039057157390448) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 846775148047990832) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103053766813) (lf 8707655917696434176020) (lf 139103053766813) (lf 139103053766813)) (lf 70926889492541)) (node (node (lf 51131384569869) (lf 7084360458003596869660) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107765) (lf 7674512142180183867400) (lf 8389107765) (lf 8389107765)) (node (lf 141302345375905) (lf 8117360113933724549152) (lf 141302345375905) (lf 141302345375905)) (lf 116061638510497148122693696)) (node (node (lf 123708011454617) (lf 9297996781644673400884) (lf 123708011454617) (lf 123708011454617)) (node (lf 1867908) (lf 8781496930589865377800) (lf 1867908) (lf 1867908)) (node (lf 132507057873125) (lf 8781641061171104284708) (lf 132507057873125) (lf 132507057873125)) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 9150666030031676768320) (lf 125905424130181) (lf 125905424130181)) (node (lf 745551) (lf 8781650052977196253192) (lf 745551) (lf 745551)) (node (lf 131407411994799) (lf 108858631045162) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 783718703803252776) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1062947927746248716) (lf 11879702695) (lf 11879702695)) (node (lf 8120967255) (lf 8117459182130410602508) (lf 8120967255) (lf 8120967255)) (node (lf 8121131109) (lf 8707854103567829532742) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520954929301) (lf 8486258962213521129496) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023575) (lf 1112503470458011718) (lf 2023575) (lf 2023575)) (node (lf 123710025195679) (lf 720660605593452570) (lf 123710025195679) (lf 123710025195679)) (lf 139104127525053)) (node (node (lf 121508719730837) (lf 9371954881531346681884) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 720650709988802568) (lf 8523341883) (lf 8523341883)) (node (lf 16443547813) (lf 8707800039481580060704) (lf 16443547813) (lf 16443547813)) (lf 9482761497348356702400))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 11745419399) (lf 9372062999808240975958) (lf 11745419399) (lf 11745419399)) (node (lf 16040730831) (lf 693631311247785996) (lf 16040730831) (lf 16040730831)) (node (lf 70926084202577) (lf 8707709976285125509168) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1812111379) (lf 1080966174814896186) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783081) (lf 135800021647386) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 1062926485121990668) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 8781650092559614853200) (lf 1040503) (lf 1040503))) (node (node (lf 87421711769747) (lf 9371909843336049639448) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416524441) (lf 129754385449064) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 8117414153830718210074) (lf 53332690051153) (lf 53332690051153)) (lf 141304358887615)) (node (node (lf 122608365609119) (lf 7084360464600666636328) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862567457) (lf 8117306057544056471560) (lf 70922862567457) (lf 70922862567457)) (node (lf 7584161895) (lf 1062939679261016100) (lf 7584161895) (lf 7584161895)) (lf 3277077))) (node (node (node (lf 92919001325701) (lf 1144037459110920259) (lf 92919001325701) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 9372081028500401651824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430150867) (lf 738667307521572876) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 8781641067768174051376) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840616371656237060) (lf 1144031962760986710) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 483379) (lf 1071955128611618852) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 8781370836397368541204) (lf 68725987057749) (lf 68725987057749)) (lf 8523833403)) (node (node (lf 33537051025421) (lf 6420223628153316507676) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362575931) (lf 8190984947447971807240) (lf 4362575931) (lf 4362575931)) (node (lf 6510223393) (lf 1062934181703385114) (lf 6510223393) (lf 6510223393)) (lf 70927023743041)) (node (node (lf 123705863954585) (lf 8855464068462118993960) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 7674638242969750470664) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976939) (lf 9445579732637779984420) (lf 7449976939) (lf 7449976939)) (lf 3473719))) (node (node (node (lf 10470162573) (lf 963856091828633628) (lf 10470162573) (lf 10470162573)) (node (lf 4093992973) (lf 1112473779751305228) (lf 4093992973) (lf 4093992973)) (node (lf 16443416725) (lf 1071933684510441484) (lf 16443416725) (lf 16443416725)) (node (lf 2007267) (lf 8781641074365243818044) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 1144052853481914492) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 1112510066051481648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 7674737328758622568468) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658419772)) (node (node (lf 103914654638235) (lf 7084387479601361141788) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187741) (lf 8707529810309797806088) (lf 106115557187741) (lf 106115557187741)) (node (lf 9445746397716005126304) (lf 8781442900588476366880) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304359002305)) (node (node (lf 8265006124671624773784) (lf 8855392017465150701620) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023044231) (lf 8191246156226359771144) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399416036) (lf 1153011673151111204) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p26160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18aa65dc28d197530f661e816b02aa05bc6234c3da06605dc0b18c3ca06731640af8d24a06300b403e502f91a2231c3ac88cca05b156c2754fd79fae02423e1c7c301ae20ec3dc502b882a3b0a814c45f0d31409e0499025802e0532811c019044d4086146828b1959407e0aa81671999198e331845ca03b040c7cb501b836240662a49017823a075280ac1190046035a809c4e920233f2c3fd4fb9838a3ee23ddc83d0f75403e18b83e2a01b00e403d84fb07e9400680085009fd711e42398fea87bb040c1ee500b88f6400a804c03f07ed401e3d987d103b140160528fdca00700f41fd500188f23ffe2398fec9ffb02b422b4ffb8232035a7fcc79b0f2a0cf41f147bd90621ef27fbc2350555123e7d98531011a117c247435585c60d527fac043014202327f9c7c310761f327f8c043012a023a7f7c197012e01fa7bfc4c91efd1f4e3f387d29fdb3fac2154f6f8d923dba7f5c5ed0bd61a627f4c3bb03ad3f9e0c9847b0a113f9611482f506413f8e7528e9708723a42752c43308623a927f0c1930a053eae2b78faa9fbf1d0c29a4fdd8ae6115a7edc6e706a93f660be807a9faf18642154fd58a8213aa7e9c09b00fd3f46008807a9f9f026c7924fcd808602843be47b78fce1eda79ac56909923cd23e8c8290fa13f2e41e8808891f012c2474fc98a663f1e2688fc58d92123a7dac0971f6a00440464fc3899214d27e0c2771c213efe021809501193ef606189c29f77010c04e808c9f73030c7dbc4d5028d3ed604b819700f53ece36486c50a713ec636486c50a5d3ebe18886950b5d3eb612d80689ee7054c7cc80bf1ee53eae39e85348e2300cc03447058e0a1c4434c4fa9879e0f7c1904fa785ce0b9400e4fa58aa2157c6d24fa3825201927d0c1bd0a6115762ae8fa10a8a15447684fa18aba3ae429e8ec08abb151c2ae85531d613e7e00980809f3b08e41908405080e08cc221801d08ce12327cdc03d08f60fd27ccc06f004e059403b4f9780ce019419f812e9f2b06e40dd83209f2700cc1fb4f91807e0fe229bc33f026514ce29b84250a653e3e21384290a613e36085848c9e971b141d78f4a8e931b143a44f8b818600727c4c6db0d7e1d4c30687349f0f0b84075833505f90d4e17183529f0b2f8420e8e5a9f0711dc34c46d78d861b5a7c0cc5302c235da7bfc5690a091fde3fb84229efb1edc3f3880286a70eb41a9484987520f923d4c8310f5120ce4198848904320f44104f7b8b52101236ac3430da90d360b68d3885bf0b7c09b834c9ef30b7c1a646d98d861b62425c84b10911b4e36183410da53dde18b83ea9eeb10747354f7382723dc677687ac9edf117c2474f6d902620ec3fc47ed8fda1fbc42347e190961f827b5c16117053da636186d29ecf1b0c36a4efd8d863bf27b2c68f0e493d8e1d986289eb31ac47ac47dd82ea311a3d2c7a50fb90bbe16e82ee9ec31b1437087449ebf0b841c383310d6a0bf2419c84b106520e617186ed06b11fa63f48837907220da7aec6b10e490c0617083009eb70b8419882fc9eb317f439147db8fb620d27abc15d18793d560ea8f538f5e3d4641e87ce9997332c0b08cf8905f357465a81531b4d2076417881c9e9f1b0c35783370da53d362c285b08fb7210c3ed4f4b8dda1d22416c82f105933260b68cc89e931ae417f4f4782c2054c66c42fb85c20bea17fc2e105fd31c67a28e0d052a31c27a2c27b04fa32326d9c2971c010d2e16f834a98c3373c63082831b653d0e37087469e8304040984245841609123dfc8290f7d270e26781468e570b8c1aa868506410be617082f88e4f1cac33e8726937f25844df836513853cfe17186e706ad3cf6364810708be123249bc6c30d5624da79cc2e306a53c563618f38939f1b0c78a43ed8d8e08f42c685ae826b19f43478480825b04d4185812c87d30fb418383e8939b273c4e4875913993cee389879f0a023ce61a086ad0dad3cde50e8a490ee2293252dca1f14b61d5452e4f35832611ec2814f338186051a798c1971e5f00e403d4f2d867e099a795c18f1e4d3ca60768f27806a01ea1eec33b03ba04ca1e6c3dd079a0c82792c03700f93c8e19c82671e430c541f24f1f806a067403d4f1d867a1b6278dc03907ed1f5e36187d69e3300e403e47d786821b62134c269062e1d2a39cc339067e080a14ec6bf07421ce414e884f105e1f5a789c107026509a6362848d0d1e1d12131c263061209a249bc3410dad12567898937127a12544a24f1786861b6278ac3430dad3c4e497893b093224c2497c49f095624ba788c2410b0a16ba787c6ab0da13c36046808f00ce019408783b1067e08e2785c7b3101b20a440647d58bca1f5400a820f0b62167431283fb0bfe1bac35984610d311f5611e823b0c511e8e3d187d49e1317942154f078cda116a782c4d10d313c0e32f85e50c013c0622084589dff13542154efd86821b5635486d49df7019c0328ef9867e098277bc25900cd3bd608b81d49de7197c778c43f08b114961da86e10a493bbe09083209ddb20ec3e1477d8882023a292c6c50a4a1df43a442398d8e08e41904eeb889a024a10fc219043e0072774c33f020e123c76f813108863b9e02484049dcb0cec0f4812e9dc70cec0f981329dc33b8452b85cd13c93b862da85bb13cd28b611c85ae926712ac25c849f126628b476fc1070919) (q (ReplayFast.packedGroup 6 0x156c277510d864e1af2885c31b0555243e398890ea213141428186b30dc61a62376c0bf21d10ebe37683af0e8d0eb61d6814aa0db010c223906c9f7f112c0e28fbea20f02ac03e5105826a17ba7b9c4d909ae36d62ca859b0d31325604c8f7297db20342114b0b992a00e458591051b6a2fb40248403080a0254428501da03a0192882c4471b69384e11e858d041d37560878490992b32547098dd4a0d3131487485431dda41a273cd0ff09d1375673c8dd4a20710e43d05049811a41240475101866a0bf287fc7c1102143f623a90b2a0ab071c0e48320a0930ec482a4e79a11239e48248c949def00c4021809f1ded43ee2338fc4a10f150c84350f9830e030c0a550f78d1e0d5287ac42b02961bbc1aa50f389921402878c0c521df121c235421b84360072876c1b1098e210a875c307039543a60d884c70271439e226808ca1cb012c0268320a087070c82150e3a16610aa870cea50a71437e7f981d4a1bb160c47350db8e7a160a7fdc4711ff543660298320a1af04b443050d5817e035a869c3ad06a9434638c847d0a0d433e2f29072a19b110c21550cb875a2062864c59d211d431e2ce900aa18b0cd409950c38a82139a860c037010142fe2f2905aa17b01dc3dfc7bf0f651f1e3de87c690830ce41304217842e0072151c2a3108142ee0de844b1f7542e604e844d054e3e547dd50b78aea141285ac33305f53e262268f88a16717a4858c5e70d3142be07a80f70d760bea856c6b90601036e00d80bd04460ba406d50aba0821a642f4842aa153173c4b550a7807a0fda852c7df1029414600d822681fb414417e40f981fa004c07c50a38366024a850c4d70d3141960d99064a13f0eac40c507782b241da81dd03b00ed427605490309cdf00cc83d4db59b6a39ba7cec7130bfd1d0e2ce8f928547198422285e5016a0124019907b07ea019c201812902423cf47ce8743054618aa420c0b5009200cc83d8f9307ea019c091859504aa16bc420509b86661aec17e5099807e16741fd5097875e1bb43a650958b0a16ba40ec4270c010c0e40e8302a12702340258320a11300fc844509188be1232847c5e50cc21802846c0af1e31422e2258534a11316741fb5087898213a2777c1291ddd41d62609074a10b1edc03b48419082101a841c59b0c0a1acc1fd50818d661c92709c27b1c2541fe01b8078a0fb118c065507b8092019283cc0bf02ba04e283bc0bf027141d629e84e8a0e7112477f50718d6e1682837c049003941b61fa80651e7a100a835c0971e3141a640384e8a0cf413c031506582f63cca73bc0431ced418e1508354a067082c00e4ff5898a04ea774c17b1dd1167e2cc859f0d313f8e35585850b410976090825c9fbf11c42744fdb84ba01aa7ebc04900cd3ef677684c50272002c3d04faf88e213ba7d5c0bf027939de04e8e769f13028c152808e9ee70a94048411f823e04941904f47888a100a7a2c0a3054a11340484f0d888e013c0494ee9818603da752c6ed075e0d5212ec25504ba0c82497c447009e02323eac4250fa9123e225848e90a3010c786484380e23dca420c45f1dd120f61469036907711347eb473f889a1cfa418c4491f551cde2248fde8d9f09c47a246c182b23d1a134c6c504d112e625c892e8b4f1b042d3426f80e609ba35ec6bd0d9d1cd635f873685db1afc39a413d80e204f209dc071027504e6038813885bb0b74176407780de01da411c17b1f7920661718fda8fcf1f9c7f147ef889640ca3f3c42f1d491f963f787e48f971fbc3e547c98fce1f223e0c7e70f811f7e41e87de9027210c42047e390861f8a402c81910a11fd641888048f4320ec3d0400f9076003a3f9c83b10451fc641d881288471fd421147df8fe6108a3d0c7f108450c0e3ef8302801f1e8400746d58d861b521d0c3a11f113e362338f8c9e871b147a14f4d8d8e3d3278bc6c31e2d3c3e3618f0e9e3b1b0c78e4f118d8e3c423a2c6c50e890d66171835886af0b8c1ab474d8d8a1d323a3c6c50e8d1b4636186d08e971b143a540cb85ce032a17ec2e105f916c636385b08b5b1b1c2d64a2d8d8e28b22d7c6c70b5d16ce36385b2841f0b941074edf8d923b7a245c6c90915124e3648492891b1b2424644918d921242153c44d054d1a2e3458fae905311047fa48179052205a830c04920bf00c477b505d807e11e42cf83faa0b7111421550598e622972820c4cd2081415e36688f49cef048c017806497db2fb420e8e76848b0a7c1225055853e0c82415c8191055414e39886149f43112c26485691f41414601d8226a09f011482741978152065a827c047064141360578f30832f065c825c02d00f541261418e129b6b104473b406d852a0a0c6da406b80d6004403650478ae2116a116c11d0aaa0762112c22d002a0892153c04d054e023a822c46109b5410e0e08320a083132c34c4fe39fc610d421b8ebea07f1f3c0eb47c5907a1f1281ed03d02c605bc691503d9b3205546a74f5186720f8a404cf51101140ce26a81c5206534866908c551886055c64b4d219a42054c0b68d3e9a4336040b08d20a06f0a3c81b503b8f4e1ebe41e87aea0730a3c13a8e18a06f09dc63950358992140a819c1471ab7005c0464c499ab632cc0b18c489ab7057c0bb8d5a9f7b06cc7de49ed8dd61d22331c5770cc527ae4f589d90eb227b239fc73f0552) (ReplayFast.packedGroup 6 0x496e2b28454a203117c2454e8d808620a4019919103bf077c0324ddf8cce3bc2316d14f17f20a3c1438f931d1a16746ef46278c5a109c31347dba4b61f6c5fd503381860512690c053206530f62bb80b108b51fb63a58f4b07520e42311c6210c4610aa380c6dd0e011f6661e8d208d7b1aec07991008d3f1a7c2e8832d865a1af239ac39f0e690f163f087d886570cac34e83610dba0f143f686fea4b71a8c16e52598662495e35a82faa4ab1e1419e8f66a4a703ac097525181d6068a927c295050636e2926c1992479492e12c8226a4931aa436852478c8e322a922c3b30e95490e1d58358a4831c7c1ca523f8ad207fa91ec7170a0948ee19986b9043a0bfa39ac6df0a221cd291cc6af066e1b5a91bc3370d5e0bea8cac66b0e2a180a80ec71f0c05212629d84508f030cf43c08848824f0ec40328067232a40740938235064140c60569030a33310ec8cc49cf8d5a273a0dfc741037e14d291ac3bd0df21dda919c53b0a6948c601680a923fd48be0d090c08e3b1c7434c522b899210f4915522d809e0072915c5650a6948a60529190a44f02c403d52258ab21142911c3bb02de08b2910c1691de9487e02682aaa43b0cfc12f521b888e013c4978403035e120c28b52198f12081217cc33505f1485e0278447021e100a7d6c11903a918460188fac8a33013c4008519105610843085215854a02647a15213a02213aa908c2a51e8545de1529176a0470044811520f80320fb4202520d8bb6229a905c731149948262c285aca07740ec02c520780861df2902c34902c604f2901c18b2095480619982f8a3ff065403c51fd85ee088a8fdc1851f7147e60c883d9072947de129820b044547d6225808c8c2f45ec8bc4519888e20043fc882b0fe2146428a81af0906024c20482990b46185a8f9c09303c6023a8f8c53f23df10c422851ed866a03cc0984f7b889a013c7bd51eb886618d422851e98142010c80e8828a3cf02cc79251e5898a055c09c51e3885217e428351e1821e12343499170a3bf16542cd90410a0147760468203009601347d451db88be4766087848c9f2f019420181071f2d475e2759085a10a20428eac4d5090e11ae064846aa3a715ac3348454a3a3025478c51cf812e47360de892ea3971c5430350d98992159c89d405180a243624fcc1c5029903561a4898281a700e41fd40d181a6035406880cf13f1035606a8904a393045c8e3c2eb1205035649380d512554716027844708050f9e19d83e6a387041c7e251c1862e0c1c09951bf910e12ac440498780660fea069c90512ee034c4c351bd8946236a8ddc44101191ace27c86b30e4144a60d0808081e33f14894848c81c703c4071801c892b123424a51b98b3e3e421b8c37106ea0d9c4f951b1852e46c28dbd1b71c6e0a5c70b51b7850609fc74351b5891a1022706c27f051636cc70651ab85c60b848d551b383320e428d8c27f052236fa6d9c2831b6528ee0798a3a82030414080801ca35f186c20251ad83321c5c28451ab83320f6438b838ea353105c72451a78cba458a886c10b0039370e2d4840894771aec17f493d852e0a546e144b7896e38fc1488dce896f0a2c1438dda894b129425b893b096a24f225bc4bb096e28ea252c49d094612944a24bfb8d4644323d2c7a5108d28c63f0883e945f16fc2ea85d913c928ae214842509731b1c3628624895b014420244a7807603d2250c411082e10745fd4495892a129c25684a1093628c2256ca2f095a28ea253c4b30972129c5155121807603e407b82e1224146968d291a70bb2172c4f051a7a34a279c2e98a54a34b17542ed85cf13bd468e2388f0aa343177c21987a0a33f10645e1519d835e120c28d519b838a20a2785c17322f23c2c27451998092100a3efc4c108621f7a8cbc3b105554656086810300c9464e0328067046a3be2883c02d220d46462208456a31f1cc428c518d834201fa8c5c181138546266f2885180662142836c03320d941e62629078a30f11c483a51858f9220428c1c12507b608128c0c731133d45fe0d9808ca2fb06cc414517b9efa11428bcc02702e601da8bbc44d011d45d61418dbc9fe311347f851738e961d14183867d1ed145c630d916f848216ba8b6c4d5029108ee00e8fa704760c828b5c6e30dca10aa8b4c011003208aa8b3c2a90376024278ac9371e2a0fe28b2c57308b53d0e0278447011d1dee3bd83b30c3a3d0a8b1c5e50c051b8637087489fab13047ea51618992457e224842aa2bb19842268628a2b70ed43a65159884e3e3c29783b50e8d0eb61d68f32a2af132489a5155885218028a9c4290a05454601a819d01013e0e23f8f82a29f00848a6c16d00ed452e0b084c509d1108e211880d09cd45260bd81b71e6542c630386010dc642c28a3c44b037a02325f6d07509822fb28a2c6930bdd450e14c8090a28317a42f3913f88f211cc34c513d8e7a14ca89dc7130a0144e62ce8224a26f20640a65135889614c2899c4c50fbd44c60de8f44a25f06f4845512d8b12161400e8407080a110c7c64fad824e3eb2895c5670a0944a62218404a24f0cd409751258bca18aa891c0951e5d44860608320a23f429428b511d838e023288dc00700b144662c28698a22f134c2688db4a22b134c2155113888a3fb2865c14b2196051a428c447009210144288402a223062c03d510f8dea))) (q (q (ReplayFast.packedGroup 6 0x465a0bec17d1fb14a5e21c9296a633046c0ae80d6a62f06bc4975273890606bc73d417d8022004c04b81b302fa49ca98ac08d002e03d419881faa627120c73d42f585ea03e2988cfc50a714c3e36486c50a654c3637d816309d5462e0d9918aa61709dc5a953098d7a0bf435a8508a60f3e342045287806204a49435305874a0f92981c3bd1b454bd684880fa9fd3055497a8ff31fd14c060b380d6894f066c17b8b1b0036129a97fc5df086e1e8297ec79307d14b0608c92c0a5f70ea43a552f988561bbc1ab52f78b56102297ac34925213c4e06181ca81f73e3407d80f7066a3c4a2c8c20d0b21440e0399102a5df01c497752f38a7e2eaa895c4c922554bc62b38500a14b01c426390a50a2d4bbe26291a0a2170c5c88552ed86de0c9a975c2e105ca08a2974c5591cb14b9e0cd8078a3cb1f148f252e5862a072a12dc25b04a60c82971c34704dd4b860c2814aa5bf040c1904fe983623fa295ac80110564ad296ec6470c6a39a296dc6430caa3b6a96cc3ab05554ad663e85e325694b5e00d82229fd305547f441c983920aa478652d5888e36026adc44b038a356c0a652d39f1a0072967c4c5259d20260ec880909dd4b4617b838ca59f055c27452cd802e062c4e1808300f54b2e15481c91dd54b261e0854f03ad4b1e17480dea46748947de87f8904b177c3fd882523d648cc30a52c5818e0532919c72d24654b0e2678506a583059c0ec47c3822e1bb40a880bf0f85145e0d884c70a2d4afe3988a22a57b030c0c284a6a577133c0a4511f8982150c88f529780e24a5a93bc4d524ed4ae617b812ea32f24bc8cb8f42a56f06340a452b58536184a959c18d0a1143e626790f89a4b010c0188fa699930a8404883a705ad1b063608cc902ca05cc6924cc98d823324667421b8442086a828c01320a14a3e027892f1e8610ac7888529081123b6947814b019242ca475c8eb11da16f447752b182d605dc6cc52af84fe0a446dc52ad835a49dc0d4511d80964472955c4c502c213aa812c1c5204a3baa5fbcbd704fe2fda954c3d507294a9e2148602a093013482451e38146013c49781b92091360636386c9009e102266cc60723c61812669ccd902ee05cc6694cd99b0205c466c52a59c3e09ec6f252a381460a840dd808aa54313142608b92821b028c152927d22ce179422686610c56043416b869107c21d226d5c53f0aae36aa94fcda702e6336a94ec6c708114a6e0b69086a53317fc2148500a52f131c3d042c3844a45a416782c3011d440e26085e322054a5612b9278a52713142608d50a523131c0d8813aa51f0b9c171814a9da315342b18ed0a51b1104945c0a720954a260c081b31ab6270a943c25b00c54a16061818500760bdc07d50a189b242828f7c54d23dd4a0e2148604a5031fec8f8527fa2f601da93ec44b037a024293dc44b012549e61788224a4ef030c0a65275884e1812849c6b905f53e567ca9092a2bb013c2238404821b0a9422685e522ba45dc31582d505ae024408683b5067208e292fc441209549662c08504a4970e340a083948dc31c54370520785aa0b5c19c8264a40b1c7c0cc8f7ea0a710e48294a598b4a18e43988a58a25b040c0974f7d9efa4892022c0b5008941a6343912c9f7b01c47de448f925e123a3f6cf610fd90cae3b3832a8fb7055c8344327864e1f6a8fec4c5240906fe2b781be9c1b0d6c706493d851e24f28fbc28f1b6501b614b806ca2bb0a948ae4e8d816e3a328e9c03123ed3f6604b8fd8a35b10f48e94dc3888a370a8c7c5752359459e2269166992b113464a50b5889607241d98092a0f70e1c92c505b80720fd251dc33514753f760838f6e9f1b1b247c646d38d561b4a7edc4270c053d8e0c2903291ff23f4468876711fd03f607e82249dd3133c82d4e8b8e261412742c4cf03021412740c71f036d39ee26085169c8315048c74d89805e048c7744d459ec6189267ec0312495326e2c28a2c97f315a42814b1b807647f258cc039010118b62b8845484bb13346da41b7899e063428341b582fe0d3c0da8144808b0114032825d00cd011602380451dde3f6a05cc1b709aa05fc0a340ad96322c6c92f8bf924ea39ec01980ad0142010c4149207228e049a056d2751cf6497c5fc803307ea11b40568c9b1d0a3f747408d4519fa362484388110f6e15f43168e410172464273ac4c11e1533f673a8cfd1fba3a046a28e85230e02b464d8fdd1d0220443db91789ceb49d473d925f17f202dc0198e8b024641ec73a4d45a4ea39ec92f8bf91f2600cc1fa86b7015a326c0a7816d02e605846c48cfd1a8a02dc09180c300d603d410e90b49fbb49d473d925f17f23a2c93b80b71fba10ec73ac4111ce949de93a8e7b24be2fe47cd803323d1489e2b2845aa09719b422c4ffd814220a48cb92069f2f157c7d640ada4be2fe401680ad1b1202a493a8e7b244e3a2c2088e7508763ff40f58e6e815b07340569275161502b692f8bf9005a02b48258e8b082239d47cb83f501da39ba93ac4171d153e5e056802d009210ec7cb504b815a412a939c147084a0232938c0e1003949be279842aa4db130427546ed82a21bb2935c09922ed3ee60c18fb8a1ab054486a526988761162933c6ad0da13fb623984f11fd9499626c809120c640ca8a4c4d52291498e05191cca4c300cc1fa525f883a3a2a92ec0350101) (ReplayFast.packedGroup 6 0x3d609980f4a0ab06c44ac4f7d9dda47f228bd0b10e32181a060d3ad274a030428b8f7d252e011482a52978c6a10cc02284191f362ff40b68297244a2fac3fd87f923f61ebc5c693c300ed3df628b80c1274a4eb40228f7d20ab10645ac4f7d8c6a177c022806f1efa2ffc8f787fb0f5e3e6c5fe816d27921f7a7bec63508663df47cd82831c39145e060804520aa145c9e55055a52e03049d2841926fa1fec3fc87af052a3e6c01e804f088e1824022920f003a030c4458077000a0a5c141905525de2f3a82ac04f007a3e9c0228b8520aa2e2a94bd3a50c1248ce01e911f809e111c999920f25a542960ab92328a2f1064060d3ad008a030424bc4a11d2503069d28609008a4cf45ad8a73279a030482a8295177903069e6806f0bbe18240228c0b087200f46068631018230240b684c10a8615ec88f8b8f214a145c403849709d1447e2a1804f088e030c0c2801d133221541f693c7081206bc241911e8ef31b343bc5055888e41549078b1aa0ab013c22392d504a2095c82a40c1807a013c223847b2016067c07d840907da03028f2c5990bdd42967769297001643a228bc5430362429428b800b23ca2052970c0c306a24b8282ad05527414f3614b8b0aa78f4f1c49740c1a12a3c4400e831501823c327becf7d229d4f0e00292eea783451421553a5808a4f0c9e093a52797105c5b053c9800a01da9d2d37d0ff61ebc7cc804527494f1e1648f0ca78b105c65a5145891a1a3c8a253c388324f06022933d16b601141418bcca67b4efc20e933ca77f107465553bd8b1616ba9ddc1d51cf61fc43e653b99d72150c7605335858a4cd29dbc4250a0d4ed604c92e7806a4b9a9d9c46d20b54ec604c8f24a58f42649639138a6130cd498453af88262d6a9d6c40b082601149d5cc0d07fa12829d4c1c501254b1e23692c6a26b13540e29134a74f156430b53a585062dba9d1c6350c76308a12ec4cb04b94bc626492f0a743024c160808ca73f11b41f9539d8cd6160a6a1cd430a114d162b1863f08a149de26a81c5028d3bde0e2927695e71bd49a24ad3a206201c9364a91814e3c02022cef700891a1e8598f6a813f1c5c0db4045a20e011496a809f0d0e2a442068a9c8d0f011496a868715a609ec5744687813e0114343840d15b51a1e04f804504f61034579409f808a4b5404f939d163d027e04f80450d0e19ec2208f93209616829cec04508222cba9cdc4171d514e667469380a72f09ec716511da23a1eca022c043008a4e460198fa6a71f3a8c20b8e90a71b105c6c852a5882e352a022c043254a4a8c0198044a54b441c9c0809f254a4e349c7841727214e565268f17128d4e4e3668a44a723214464e538f90a232829c6d2a51037102c9c547c98f92206a9c5c41119554a9604f92a527164e3420b9188a71b21446f0538ba54a0ff49c5840d270d4e2e95284111bdd4a9613d92a52716105c04f88511c354e2e20892a5813e4e2c42892a4a71709ec2058e28a7133ef44035387881637929c2c41119394e0e632840d18d54e060198126a6ff1a3c3914107820e12429bec55f23d51c762af871c95572aac5548320a23b20348c34a7f8896447253eca7f14fa0c82543ca87150a0c829bdc03126ad4de664c815518b54dc60ac8d3ea69f4dc46de827f1bb146d60d9934e9ecb1a047b24ccf8d2e1a2c8da4ccb9996057c0bb8ccea6ef1cc4474537595ea09ec56e4acb95922b2c1905359829a051c0bf8354a66319ac9ac51b18e3e4cc28bdc71726611c768bd8f988e171c2c38e4ed18ab23b426edc55b1d6101b60368dda9b0b17ec2804d43899e068a5d4c19105ee0e2a062c475018a03da445cba902da054c5c84885910a21ec3af888a9a5336146a1816b1a51376e8d88ddaa6e7095c1288320a6e309ec1488e169d133a2431f80aca6df0c6c184812ea6db4abc585536b847608fc190535fa6be09fc1488bb497f313240c98bf8a6d306441ea8204a6cf1be47ea5365890a28f62a3873114794d8e2148506a6c30a4413f8dbca06b159481a4ddb9bb609ec70c535f977209ec5e44f6b8e3e18125d4cf6b17514d764ea89db0ebe272266cc71f19b14d6e0c28f32a6b30f5c16d535785c20b9411153558896071404653538cde411a5bcc16d02ca2de27f2c03b25d600640258fe485b30f3416c531d85c24c72122c04f04a216ac1225351831a41444e1502f8e5a40bc3ad876111c94d3e0bf81faa69b17bc215534b82ee057c6a7534989b610aa9a3c74f268e191476253478c6218cc7634a798092101a53bca7914ee0c829a2c5df0c6617d29a1c6c50c4d4d061418ceaa67f0f5416d479d8d861b143ce533d850638a299dc509139e1e7a99cd0a102994cde26c8698a66b2064752879aa667013c201502d82da1bd48165331899e063428252bd85ee4af2093c04301423f340938828a587061c96150f38aca43ca997c15900ed036e00980daa4db150c93652b38e2e4aca996c043013a4a1c85c502589aa40926c2c15f02a6361295dc27519d93c4e0c092ba81830304789532ba0863c32994c3c103b14c9e106801ca64b09042d9532384ea38aa704c2831c1120ce41982ec868b0bc41a24e0f8506383a990c2871bcd4c7e68d81591abd4c76198832099cf0a0c6734edd8cae195476e4dbf850e09d46df51ff806e47fa98dc04f088e10147eccf430482)) (q (ReplayFast.packedGroup 6 0xa3c6e641e59bca10dc6fe842f1bde07943338dcd039210d66fd82771b7907966f2842f1bde10d46fc842d03ca35a4052856d08b507966f284371bfa10bc6f781e5281631aa0f2c1cd03ca37d42178def086a37e40e48dfb083e2b6c56c851f0ad637fc81688110f6e4e048a78bc28a3f10bc6f7842d0a3e116a0f2c42f1bde10d46fc842d0a3e489a0e4c42d0392379421a842f086e50346fc8def1bfa31ac0f2851f8142104c5e141e58cbe179456d8ad908b6489c29d8df5085641cc88b8d2d0bfe1bcc96441c9839237e421884391bde37f477981c91bf210c46f784391bfa197c85f85e503ca35a456d8ad9013602840538c6b178637341a58d2d099e135c26c8df502da453c3d9880d24da1bcc6da85fe839307946b48adb15b20724635851f0a56198c6fa8dc31bde10cc6fe90bf0cc2134c26893ff0175370e0b680a1014e19a45e18dcd1bfe453c1e087b30fa208b2331c51f039231ac9f18dfd1b7a10cc6f780a70cc514ae216852b1bea4f8c6fe843324b637ba295c51f039231ac0f28d6902da14ac6fe84331bde02840538bc31b9a453c08e87b30fa2221699491ad1bfd14ae28f81c918d610b42f290bf0a563c3415290e88a3f0724635804f0a3e37bc2198dfd22ee43a2331c2751b99147e0f28d69039231ac02793551a5a107c49781af108633940a9842d0cc6147ca0286690cda22146ff8dcd0782370c6fa856509921c7c0cf85049b8707946b4841f0ab6502481f48858bee4a3a331c42d08b1147e85f865f0a3e116a0e4d40f03ca35a421684331bfa4f8c6fa8559039202548cf452b810a14ac31541c98bca41cc69690bf09a2134c0e4804f15b62b644978f4322ee147c2948dbd06b237342048dc31176186c34c834911c6376432b871b234e37fa0f2c1e5282237ba0f2c42d014a505c6f2804f239a24bc9fe8df9087237f485f865f0cc627b422d8dff03b607944429165282637d2a0bc42d086a10dc6fc8dfd0ada505632f845aa827504c635816102e634b46729149036637e449784351bc9504e0be93ed1a5a058c6ec5411886237e485d919ea8133f2c3d7940918d6453c7c98bc2a81350246fe8433281f50046f75409a8121794379940f1bf241cc6968157280213ac2ac8deea81f10c49368def029e05a404d8f2719c9503621784371bde37f432f940b81363bc2a04c5e50c09501e21980451b9a190c8f892251bf242ec6b452c9a55620443db93f7252300845e1804521d337347e9c2751b7918b6321843308a10ee656d8ad927310d2ea02835b280231ac7e985f10362131ca0386ed252243a4672800328121ecc3e8880d259237fc3168df50a8613a427581d70dba1a941dc86ff107e1f8413a834a8c5b19a4220862ca8134fdc7cd8df4a80f3f4c56d8ad91dda1f349cc901b17855016a009403a69e31aaa00c09b1e314be61ab86f125f13f4e0a781531fa631aa976c189218149ee021927a988708f42c685b095671e3c7b4497f8ece4bb24bbc161156525d64d489a50eb226621b8c37112fe25d41af897692ff0db41b1897e8eeb310c3ba8a190ebe2932700c29104f638023bac75d0eea289a621c7710ede1d5c50e410580760bdc115410382060414046413f992e30cc0ae8c4282131d4446740e7821204fc073907ca7ff36d47c94e89815a1944744535388824d4a9fec08f0762023294fd3fd253e316a9fed3fd196a059468b53fd82d205b461c53fb8dbe0d2a9fcc2b70785478e22391e2a7ef058403b53298ab64ca29fac4670216032a9f9c44108b54fc63568f68913f22a445182b5113d00de188830504ce00da9f7c0971e5500de17282e1006e088a9f6c19500fd270617589c0a7a32c0413a8af0a45b0b94173922c9ceb0b8c1708e74a79316f42eb88a6964b09c4543440f964a0b9417392d3003a013c20753a58902034a73ac3d507152c9620c8033007e00e49e84af995922b3c13d8ae295930a1c13a8acc955714fc73a405b889e0c44187830506262be4156805b274a4f2456492d3017629ec5928fa7007e00f456e825f155604ac124811710c52c969d293c925a629ec027841316494f2657c828f27d9103e20793c8a7db016c9f5d3a5153e0c3c182831306222a1c13b8af8a7d32a7c13a8af4a7cf112c9f2c4c908554f8e264915ea7c31d343ca4b2180be017400e440f87fa1034188830f060a0c4c590840f25a629da9d2c05b15f20c44187830506264e94543827127bf3e5c54153a595f209d41438acd1f2f00fc9d24ad1850a09c4572405b95f20ab4188830505ca0b849ed803915a23c94111805b04cd2b9e0a88f9695a34f6c0218af915a209c49ed8a6b009e103c5734ad1a7b6010c0278a67081e2b424fac36f06c227d29eec03927494f6e01c8fa6a7b30a0c5665375852a4dd29ebc48120b54f563fc91eaa7a711b493053cf82ca3e643d987d11f2d457e2f2915ea74b0b94170859d04554dee12c937a95f32be402282e505ce4f3c9d2804f003a00fc20c93d194c6299c13d8a6aa74b10649d253cfa6fa2be29e6c48d23894f2620c8a6e8c530a9422685e50cc218a29e1c03d00394e96022840b14dd4df604c8f18a67b0b94173804f00720072999c0450832298a837c2e505ce41ba977c2e505ce00bc8374d5b89aa356a969c04327212be657c841914d92be69c8804908162be294bc28315c5) (ReplayFast.packedGroup 6 0x37363128d4513d935a61e080ac97e31a4c33f848096233c3c9339002961f35a45f88b11161e4e626dfc03d07e9186e30d8f109ad310747414d2d814e1df2672c441014a4a22635c521212128ce49a84bb14652f0e147932083bf0a3c6df40b7816e20a402181de95b70a3c701461d8c3a0ecc3a3493d8026005c03344b7927a12da56cd3fd0555298634b8fc494bf10bc52d8a25885e297a2c6ca2514b610bc2c64a258eae1d7c3a98a2494bf1dac530442f8ee21d6c217458d8eae1d44510442f8ece297a1dcc7510eb2286a134c3130d2e12320e4c5491f59007e00f8c6b0392503a0c1d17902e6447200fc1c91bde09a46b480a507722f0c00f834b030509a61dc8bc3039237bc00f84131bca09a46fd834b014e10ba1a5d1c5009e11042028459125e47843be4269839237bc220826925163732134c01f039237bc1dc8bc31bf2104c6f291c51f1a013c220840515b62b641a58d2d04d2339401e83f5003a447c23f84770b1a4cdc85f4269839237bc00f8df9069634b41dc8bc3082637948e28549023a073422080cd025a376422a8f551bea133c2b890bf1bfe09a46fe4f558982468a134c74f0e62190413489529bb307246f7801f1bf219a432f8dff04d237f4398887508a6251a404c4412009187e053845a885b187c12093bc877307241dc8dee8393007c0e4841908162f0c6f2803324c201244048c6b085a11dc022911f238a45742468edf0b560c2c13080688f6f1edc8a6480988322f0c2058ad9012a462228fc4d925c1131e7c9804920d240b20e4c01f1bf2202469684c70a8a072428f8d691fde31ac7cd8ce5004e4cbc3d6841908161fc45e18de5013a486a573c02720ee3dc4997451f803e37e44048d2d0a3e06c45738ff30dd920268cf80451b9a20247e94885823221260b28f551f31202604a92028fff062c04c8f2e8eef062c58c46638e2642da216cce5003e37e46fa93d3155508b67be880683cb36d478d418fa54e141200fc1e5003e1ffc6e6401f803e31ac0f28095013608b200fc42d003e0794053809b1fa637320c1c4131bc9007e0c785e51bfa10a46f7801f0f5e1fec0e48adb15b2060c6fa914121b20fcc6ff85fb0c7e212428044e98bd2109c024926127fe117c20141839bde060c696801f0f66203426291a718d605842a884e9083211b49308bc2831f37bc2058de515b22b6c22186628307060c672801f0f661f440f28777101237d44428def014a502405080a71ad24a7c0c74885901237d400f87af0ff622146fe9407233d221626a90bf270d202600f87af0ff6072438f91b1031a3dfc2b285671ad237bc6ff90cf268a37f23bbc1e50eee1ffe053804504591dde88c8dcc88eb4ab48b6422da07e2f0a0c7cbc31b9a045c4424183a3f63ee4a0140ab89aa433200fc475003e4a44635401f88ea007c0f28081015635a4054818f0ffd02ae23a801f01021ddc6fa81e5015634b4a008099012a37345e1802319ca08b40cd8dd8815711d400f80810eee37d40c1818919ca50246ec80231bde02ac5e147ff9786008c672477788ea1ddc63580270a3d1dde0f2915119ca008c404447583ca4d3c8d78df508ea31ac04b877703422c623bbcdef1ad2148c0f28dd91632062c0ce8ce50eee1ffc6ff90d921160eec04c8dcca1173764696855f08da02fc84587cf0f76046498047ff8392158c1df908b0fa21ffc22893450c5e458c6fe508b83b2045c40447778992072437984fd0e2637fc9f18563077e37f431f93451002200c40287d30eee075c39681af2115148e0a78b1888eb46bc6fa84c915b62b6403b814f235a35a47cc816b02a633946ec8d2d21a21c7c9ad91b12586148c23a90e2a35b053c8d68f7f0e3e37628d7d34f234e31ac8a691af00ed4ece0ca8b18a34f079481f8809812a2f0a055d4050ab207940e480ab1b9a0eec08c8471258220243e886f30df21ffc6ff9225234e190c6fe422d898a50146f7855903ca0eec04a8bc3045a1f3c7e593b309d14d3e0f2934f013631aaa04c09b03c950160a78169010200d4672534f80ee053c9a78df5229a46ba9a7c4c90aca141438f934e9b7b450421541e583ca36f46f78419178600cc7c9840b1bca4e062218049080a326c0334dbd9b7a3c64635843d04ea373482582831bf54b260088053212a0fda947c1890fdd49b69aa81c51ab6013496c8090a35b05c40af91aca35f46bc6b451758d5a1b5a0f2c1e51e3231aa0f2c1e522e9496e1eb879aa2eb45d46fd5073838a14d2783c01107e907960f28dcd0cc2179422491630de6496c6ff934f0e3e37d48398d2d259214ec2ab8f071bdd496e38a934ea35f05840b991ad9a5a45246724fd39fa631aa88ccdd904e636f2874c593273d3fae21491170c013bce26884d30852112439e865d234e1804312870d22313bc67f591608a3f3e6c67241e583ca37bc2248adb15b236f428f85e50cc710ac20c84d309a24ffc5e1451f84ee37ea21ac715234d079677984348393198c6fc84311bde079402781c90a3e1df2216c28f1bf507262168c6b0cc637e421c8dfd039237ec152842e885b198c6fc84391bfa10c46f781e5009e10b404d8f43235e3bc2331c1e50392198c6f784331bfa467c7bd902ca07f10646f7502d9f2641c49304dc3814a4732331c1e50a3e14ae49791910a42471228fc1c91bf6026c0538c6b085f)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0498e421b841608fc10d822684a30f9c1f0833505f607cc17e8f4f07ba3e1c0ee903303ee0f2c10e896704a227824b3c72704a24c745a38b3b157e2c4c0b185ce84a3094416a495d866a3e6c17e48db91d2236c289889491e329e4201844507d923be4779379189523be4778d4102d6349a477c15f02a6360a470c6c30d8a1e5245ec9a713561d5c4d745cf92ea173c3b48753133d173e4d5876f133908e611c8d831a82055c73e42398472349c0b18da687cf0cd40228132847305bc0aa8d5c843b48e419a821d07ce0b4411c82fd0d72469211cc0ef0471170e4778a2f0b86176c4f145c98a66255c58743e78b9e08741f385c88b97170c2ed896687cf172c1f38585117a0cd435c82fd01c2086a45ec6c704864c742d883cb009247022e4c5c324190f9e1ee85cb1346173c10e85c90d7a0b8481189dd01de03ac113907f0416278447888bd03ee1e4c1f3905f238122f647088bd0eb22574255898e92bb25741b380ac92bb0f841e687890a1225724f0c6c507524c724eec33502620cd417e867b0b9633f4105931d079604ba4d1c9a3043a0b524d1c5cf043a0b1c4ca89a30bae171447949a3a79222a24cac3a50d8e090498e48ef945e295c2e389e691d725ac2e389a28b9f172c2e488ef04b3088411cc6bd07e908762e58259218a172c10e82cb059a172419a82e1079608e447545c9866a0b842e782cd132a0f2c11c85c8932b173c2e58259218925660758ee48fbb31340aa8c5c8b9f164c8d282d10b9d1cae39587dd1856058c61b47dd82b61f72395c1711995173e2e985cf1155175617e86810195172e19a82f901de424c35e83f88b73172c2dc85d30b9e27922e5c5cb0b86171c4f045cb93ba176c52945bf8b9216fc52885d514a516fe2e185bf14a917262dc85cb0b9e295a11ec23d0e550f7619a83a307ba45fc17d45b78b6e3b8452a85c914a51cae121916487bb0e8c19a82e1132a25641aa86850e56413c1ee4ac189ca138c46a4a9d8ba616e44f145d98bb2172c2df89dc8e570cd41d183550cfa0bf4395916495032a745a08297162526568bf8f8692bb25745408a9902de2a3a4aec95d161a05ac563495d82da05dc5604959a3420e8c4ac8f331e71256621290cc92af255c4ac89930a26267a4acc5110a1e26524abc95912ae14344ae51ad809a46ea8d3c04d053e022a8d0c33507460bf48bfc67d06a9137e270888109be21f2270c88911ae13844734e63809a022a65dccbb05160a5c7314cbb99763222395c20b0e55459607792709e7708dc8bf4851812a2142737c02308e24c6271dd16f08111f2624187c897b7468471d8f3b10a22f6a3e6d3811cdd072677687cd03913e3e7e2845f20b5188621485391f1e18841d9856b0e8d17b62f6842a8f6f1edc4084f3b97b6028479d4fd58dea3f526c2d1411b0a034a71ed14120b52f6e5ed841d1c793cee58584171c791dee22080a522c9123e2b284c9014a06f479d927d2456123c3bd90f2a343104471e519f8da23c3c35485fea00f453c0b6900690ff21fc24f8880a313221c257887ca2ff08cc00e45898b1200728b3c6e90e89447617b91d2a233167c8dc86990d7608aa784c44d1e1144263a083b10a69196e497865b01193fce8848dc91fe62efa884d1091cb6092460a5109849609345f0420f8b12083a87dc5211ba943c6349868d09b5438e10786930d1a163c9a445c98b8227822dec441085516de2de85c913be16dc4f145c98ba2171452845bd8bae16f42e489dc909f10ec21543ff9f1a00741ff865b82221242176c60d05da196c416884ea1bf01540994035806a02cc03e50d183364972866cf3906aa030c26c90f484bf0c54183825e98c3445c871461d88ee11fc85845f98bf210aa2b6c43d0ada06f40528a7f0122116c630861d1f8941e60ab901a875b0eb487a4f75814a45fa72bc03d17d336d41fb4b09a3424f523e4d0790f9239ea583cf7517d2395c5838b09273142de39388e69caf39ac72b508b8a863c2a735c4171cd531c61548eea8c3b1a3c268861d0a693186298853309a618725fdc6dd0dfe28c65188f7893e71d7c527437786ee0da44f94455888211523f4c7830e950f0e1e187e917f5296e3ad875f13cd27de6388c6086db0d7c1b9836d13ed10be2c68a5b085e288a836c309063604ca737c049006639bc0338f3d193629e281fc5952155131e01984c6a05b00cc02480689c1b3834802c2491fe7093c00f4e0d97e6092c5dc4cf982da059467c4de5a17637926fec1b11bf937d67068df48b1b1cb42c643b98eb60ee2700c2871c013f7e21f94149fa7192c9a34fb98c9e4b6a7d6c64f25b91f0e01187c29b5715646d54fa3a5aa478a195c39906552ace19e8ab29ceb065473a43ad81860eb21cfc39f27f53dfe05393529efb4b4c9cc4f7189a243c279dc43d244d214696988509d0f19ac8e54e8380224b32635c10f18d5042e08590fa9587016c5614b31881e2cc23cec79d1e75146621c85189bf310a48844bf58dd210aa58bc43b01363d0c8ae861b08b12c565fa8df916162c5c58a939897eb2fd420e8e869c7f15447ef4e198366028c4974dff889a025c15391671f2937f6376854d02a2045c86f4dfb87de4bfa6fcc4171d0d37d68fb8e1904ea38fa6f7c043217202747d14de5813a41b2587ce83161e105c5854dd98d261682453c5a5114d) (ReplayFast.packedGroup 6 0x7cc0fb83dd095622ea075c089066a086c02e831507c607dc02f83e50e9e07740f9815509ca1a941b586dd01d6211441f8847106e1f843e5817905fa1ae410b821d095626cc34f89b6843b086c19a805d062a0f8c0ee81f31131085e1ce82de82f307340668179026e143c44a4155866a086c02e831507c607cc0fb88e70112086c19a805d062a0f8c0f9872a827f34e481981451122004c03d4089866a086c02e831507c607cc35e88d7066a086c02e831507c607a40fb86bd0a1207cc46a805f066a086c02e831507ca1d3c1f181e903ba0f7435e84e3011226d4508839d026e0dac36e8f791a7e1f94819884705fa1a6c075408980be138c19a821b00ba0c541f2874f07c607740fb831d07ba1af434e808902aa17442e2821706d62f6c125824f1bae2fbc018812305fa1a0435c813f1265085e35e8335141a283c35c823d05f905560f9874f09c61a741968835102622e4075c36b0e0102264d889c5073a04dc1b586dd14621c0202fd2390436017419a831507c607cc0f481f70d7a0f3c440405da47208742ea821b01120cd41308f2d00be017410b40898112087407586a102aa148c19a8259212508be07783f481130cd41b486b501121e147b4408984360da4176821d01d61a840aa8251072e0c6404489e107ba0b84117839f0e9e3ea43c4837b066a04cc35e8061096a0f2a1bdc6bd06f5022e021808a8797260c2eb899e873f086c1b482ed045e087407586a102aa1af41f481f306f72204255887c85db07dc3c583e8845f055410e80eb0d42086c4cd822f0e9e0f2c1f4422f82aa09441d3821d01d61a844ad89e1135a14441ee89850dbe02244b98369072e0c6410d82e1073e2c1c7d48789134a0bb4227837b048e08ba1cfc985135a25cc4ad8735109a1f8c1cf8273051631ea1cfc26b073d0f3e3c9887c86f7221c4b5806101750da6075821b06d22f6c64c82751c2d0da610e80eb0d42055412883dd0d7a0dec25481f7079e174c7a784ab06d112a61ee86bd02aa087407586a106f6086c1f488330f2212a42e948338d7a0f740aa821d01d61a841bd84af06d326141b489aa8d4307a492840eb92b203ac35081f703e63c7c98446a1866a448c09945d78dbe267c4b7898d133626644b186a10c1a20cc14ec5d7065908be4d68973134a25ac306822f05660a72075c15504361af407583e903ee07cc0f4887d1e9e46fa3c9c4ab110d03ae10e82e104a20c647d480eb1631174e4c183691339172e2e588ea8a47148c2e990a88a4726842ed896481d703ac0d3421d84a20e9c1ee8335043a10a429181488b9f2c54646827318f9087619a821d0a4707a492943e78a8614fc6ba421d843608741f381f725f90f9e1ee8251074e0514819916d1f1a0cd417e86af02aa04bc0f9887f110d08761ee8251074e051419a903305fa1ae435780c900263d7c8b6815513c2086c2ff812f03ee07cc1e785cf00f602b476f89571975055612883a707ba0cd40a7821d03ee0554819812e82ab1af410d821d03ee0fa43c9878b0a46053c3ec93630c06055210ec14f04a20e9c10d83dd0d7a0f9c1f4889d2066148c3ec85090e26055610e88d90502236c0aa815f18a1236e61f816b1a3d236681b8bda843b087458a48d38a8a3e9244ec3e7224d04fe0a7930922da020409f43e7829e09441d389e107ba1af419a81f307ce0bf47af93090d02224c44e814522da004c03d8edf0a1a2c3c65981711a2922760a7930905f241fc09f4893829e2b04270489197b633cc0b88c868fbb057c64346e597b605dc0b18c4087cf0f744f0808904a20c641d381f3079e0f9c7a786bd24fa1b92395c4ab11f51b960a790330e563c9c372472b8a1a3b7c340868f0e4a1cac45d88d5112a239c09b84e506d634fa395c72b0a2223f425588d88e572244287c4ab1131143646d850f113a143444946e598922c3a1f3c6bd07ce3f82287c50f0a22237a1f3c335029e1af4284925705c21b9426591b884a30cd410d83e3263a19ec17e83dd03ba07a481981f703e60f944f086bd07ce1cac1288f1f0a121c4c6fa8a8e8e5719ec17e872b155e09cc558472b82be094478f85090e262a841468a8a87cf4c3c36186c907cd02264f0821b07ba1af419a83a5132a4c141f1931d03ee07cc0ee81e90d9219ec361930f05fa40cc39582ab01121f741f382519e5609423eec50922a61e24312472b866a086c1d283e303ba07cc87382aa8b930e9411f931c87cf0f9c4ab85c90e562af22eac33501c21752395c34915dd187e029844525ed0fe645e87630ea226a21f3c981130a12ac4c143cb83e6221a17dc66f0c3d0afe105822684a3094415f897716190afe0bb815f1575094618e8319153229f40b18a8e843b34a43ee413f8e5604fc665817326e104fe395813e84370f7435e833504360b4412882fb1f0e087415f90c503ee0f847a79189079612d41f342bf859a0b4482f902300922acc8c482bf07961e247ac868f238612bc25188d287cf0d9c45d43cb86ce230210ec33504a2086c17d8f8705a2087435e907f193242648db425184361af435c83cb059a0b4419a82f92046417c098421b8d7a086c35c825105f20f2e07783f886f726041b48990857f0dec1b388c284a3086c35c86bd1f21086e19a82fb0d7a426419a82fb07ce07cc17e8f8720fe0f2c07080ef043a257412882bf0436)) (q (ReplayFast.packedGroup 6 0x88c13390312462016c57d40f382be0c441828b3115ba2a7c111903104cd00de058819f04ca03cc0af8acd006e2a12132c15f15122b3c01bd031006d03ce058819f27be0c1434186691ed20c3c32f815f06220aac8188267006e2b7c57080f305361b344de419f881e2a4c9ee8ad48163057c207819f01622bec1388aea833f057c5688af704f22b8a058c265033e02c49f6426582be0c44187830506262c94544419f860a067c334830f02be0b8c17083eb071a17f40cf865f0d16057c18283110422098434186691ed216e20cfc15f033e2c141388af4833f057c13e828915c5057e0af866d04ca067c1668a9f04fa2a12166c15f0cda067c1089374833f067c167837b0446007a0cfc26502be0c14341866f1ed20c3c34886670e8e19b4188831305c60b841728b4915ba2a7c9bd822314f60b3457a827f162a0e741c6838b15961c8427e819f02560e9c55442e582be19bc33686910d060b941cf872086f7057c18286830cde3da4333868b0cda1a54167822306f50e7e172826507ba088c166815f073e0b8c170838b09ee057c33686670d221a542f783a4874f045c8178874874b16f40af42e584ca0b8c17083a504460b341c682e505060e9a172ca85052e2b92111c2e505c200fc11143a587ba09960af83050d0619bc7b486670d1619b434a83112062479c13285a1074a16e400f43a5874a09f4578815f23ce19b434186950b420c44182903104ca19bc7b486670d1616e21d2c15f0cda1a0c34a91e70b420c44182903104ca19bc7b486670d1616e459f415f8d221a0c188830f060a0c4c0af83a50cc219ac207868b16661d1c7b48b3715d62cb456a827b04f22a4c58591071cea4344539826515862a8c095824d022e247c49289230c1e1d6c48a82c7122d0e960af8b31079e0f2c1d243cf82be2cc41e783dda7b22a0a1e7cb3104fa0a5454243cba11a016a1d2cad504fa2baa1cec3d50739057e7cb83a502bd0e9e1408a8c82bf2cc401f815f15360a0c57843a5874a2cc49bd803f02be298c1418a6a874b106c598803f02be2a4c1418aea873f1a44341866d0cde1c8a1cec6910d060b8c170838d071606643904397889615a40de8fc2870b0c4c0278447239a333a1bed15d16390dee2d085b8845f27344f587550ece1db45264221855649f20afcf25059e4d5a0aad3eb152504de09b8a6f081a29ca09bc41508362c72079d00506220c3c182831314ee092c53340ef8b36318203cc1371dc604dc19a813300a303cc0288385066a05548ff807901de3d220aac05107aa088409b815f070a0e1c19a91ed02620bdc0aa4221826e057c0288385070e47b4284413780a203cc0af822f03e60f6409183351e92088491d83c703ba0e141be838705c2019c49e8047209e05144f0813686d335e41f38d7682ab0554075422f80a20cd495c822e86cf011412183ea845f0cd40798f49147608ba12ac31504aa0faa196d36320390be63a989ac82bf07dc19a812f01de07dc0af83f481d703ac17c828704ea36ea17ccdc904f6381a176cdf3272e32ba15fc6c1057e311c61b815118b10b7e225805e81e70fcc07991ec83d3324437a8c8c81e701441f98a3b01e61aec0f4833505c2086c09783c71dde1a24240421b8062086a12cc259196d0afe15f8f5718590afe0b48157185508de4fb8289046d096613b8c7884a34aec67b405d804e0172121c3a7074a022a11fc28f047b09d471a423784ee317a119c4cf0996032a10ec02d225107a60f481f702be261c10e41df83be27da10ec1e903ee43120f4c051070a0e1c28491ed00a20e141c38509147600c40f4821b84a60afa0f4c051070a0e1c1be82e113c207a40f981dd078e3bbc1ec8f13026f4c3c09b41e980a20e141c3815f0a1104fe417813f189605b4693415f866a03cc097413f82be20ba09bc6c30d92143455e8b3d026e04fa0bcc31d2091057e0ab816118b5055644984de826f05540af813711021d94444415f91861d9445d4155912a1d9444d413f910e230409b889881d7321c634827118f103862a9853d197902261388c7a80bf0134046405d82e645e43df80de80a30cd402e805100be0be4129813080bf08cc11b916480a30cd410d805d062a0f8c0f481dd03e607dc1f283dd0d7a0b8402f80890d6a495c7af877f041603bc070903300a22f6c075813f02aa014c00e413f9a76058c0af8e591e3e3222075cbdb20663c9c5fc86e50fba04fa028c31507c6077410583e50f121dfc0f981f7063a03ac00e805102aa05e42998fc517f21a3c84c872882f305e41b38b0e82ab142c083850c81d70c5418e823f0475022602f83350436017418a83e303d207740f981f707ca0f7435e850901121abc91b87810f1e0bf481980eb02aa08f4449821c847b082c11f9164843b05e41b58d3f026e223c44682b3112d05e645088bf056622c20aac3350436017418a83e3041607a40fb86bd0a1207cc18e83dd17b60dac8b285c90486189c44988c5117e22c43068e5e81d70cd410d805d062a0f8c1ee81dd03d207dc35e850900be07cc46180eb09c20552075c3350436017418a83e301121abc17e923704160f943c781f301d622b20aac13f026e226a075c0e101de0cd410d805d062a0f8c0f9831d11ee007415985c9116d022604480eb066a086c02e831507c607cc1ee88c1066a086c02e831507c6) (ReplayFast.packedGroup 6 0x18bc512488782d23fea060c1cd018121fe21488ec90fb023c0f0809286470c2479042dd86460b72426c2731901211e35d830087870c8c1e145ed8896134c2f6483986163dda0aecc45186a057465348358c9618fc736483392f625e43b1897c905f118c2404813899e42fa3fbc68126fd1f96262815d1c7d1a6e334869a8fc7120c8e2478fa30a41da36ec6511cd505ae3c786dd02d605bc0b38c368fc310fc3eec7231e9a18923e6c4131d391f2e36386c30b851efe056828b160d1e4e30683f68b8f2a744ef85c714a11e3e66986dd185a05d462c478b9aee15446ba478998a209dc629478589c635f23c0d3411a1d1dfe6b782831b3d1b763bf8cf90dba325a3bfccd318a91db626a844b20e51d9682d8bf120e1040619f8101164204c2369c6d30c0d1cd687280928e570cf49f8472986d602b2391c625048218aa380c59d0c011b760b4816f18651b3e621801c8d6b0a0c56d46af812a4b9a11bcfcd046a3ff20efc23703be31f43678c6c846f077c11b46ad8e2a0bdc8fc469b8aee02949f941598d5a2e3c0ac815f0d3505663568b8f02b219b45c49089050e2e120acc159172d1a6e034869b11151ab620b8b948d373e6c5b44695948a291c3b38a1682b30a0c5c340698d2a056434d80690d4b2e5420b8b8e87bb15d491e40698d361abc0ac86b502e22c2c3528165079e053c0348d59231e0f6438b857507ba198c26686dd0e021e6435692390dae0e3c18383588e0348141ec8717212e46ca36ec65d0db90f761ec8575156e2ad41ee809d040a04a485c46dd8aea4cec04e820487bb0f6438b85750cea1e7c3cd933b247207fc1c783b5107101a634d86af02b21ad469b817116161a940b283cf00d248141ee40698d361abc0ac8d530d361abc0ac86b51a6e05c458586a500d21c7c1eec28f1aa901a6352874f0d5e056434d814f0d6a00cc35e86cd1a6e194c55b8ab500d21b742088d470dbe498422283dd0a091b766a8874f1aae19dc97d905880d31a9435781590d36053c0b283cf02e22c2c06680690822351a034c03300921b7c28286dd00ce07d403446dd9f2648ec1ca46b58d361abc0b28159079e2adc55a86b51a8e10446a946b5854602d435a46b989f24982357c0450d5d1ad683084c68d5f1abc35a86a50d3605940ac83cf02e2053c36e85750d724a94066840d051e4c7a35cc6df0a0a1c5c35c46dfa4c211cc23c8f93009200cc21284cd1b0241bc83486988dbb19e401986bd051e357c6b1809d0caa415a35ecf0f24ce0fea35ac15902e21ad435cc4171a811ad60a7815902ca0f3c34d86a50d6a105c55f46b580661c7c207825d0a0e198c8a0901d1bde19da357c159082e34f2352c15902e635740b981590d36105c6a7469b82e61a6c0ac80cd0d2a2e4455d8ab91f2600cc1fa813517e21adc34c845f233235242088d5c8d43169451b469f8e6222ba34bc2831a5d097612e92828d2b1a5434b869b82ca056440483ce8d2f10640ac841d1aa51a560b98159083a3572348ca4d149e1d9c50e46898cc2458a341d0411ffd189e2fd842a865b1c7c196460da22e457a2fec19b2181175e26086f52185175612f8f508ba71ad417e45c9834233622d5c189163114a629491d88847130421c84228ad313249264553882e007a295c92f27fa148e90b81ca8a23104400f450f80661f32284c09900f913de1448bda89cb41940d9817b01461094932432986524fe2271c4b518ba138c5d7841d1b59138e81884e19b3e137e20b8dac896b09d41478d7104ea0a1c8448d64895712ac4d68761133512ae3ad8773133d12a69fe81ca879f12a46918aad1efa0f3a202c473207d014e02985ab08090f9e22683e68953105c693412f820204ba22ec3d70f2d0f9e27d84f509fe40021eec4791fd90f3e5c1841d1a4d0f2e9ff847724c10ec601e83fb1ee203ba1d3d0990b3a11fc23b81052166083430287090d310e96993869885ab023c02582d519924dca1a5c52b069507760ee912c873f0cf47b4439d867a1e449f8438587624b7a16ec6a706de0b721a9c14106a50446088910c86fb459c7b0860286f743042ce9099228213fc302418f83421c7c0c742e58de6475a059c0730bc610dc3fb40af8162011405780b3016102be057840f16590b8e0d98f44859f0b8c17384d513f10b360108265a7ee1ec4111c7bd026f02fc73740af816200dc34a869106220c3c09b82a5015e028c8988f430b62189c3a483e105ad02be152805b0822067c58e80af1e85067e0538dde826f02c401b81371522016c34593ad06f904de05880a3070a00dc5488136815f029c051805b083a29ca01ac0af006a2a4c059c037152100d634186970072088c059803500f60fd40cf84fb0901088e99e93ad163902be341869700b64ccc057904d1e564f5a0cfc03708b9057e22080a508b102c696980b081e7163452f8a2881632c0420e8a6c806f057c01b8b01006e02c41388af0816302c401b801e816302c40af8311060a099c11140b1806e057c20793d1165a40c454d403782be00dc0588f9715f102c601b815f01624a5c58240b1806e01d414793e8806f0c441878305062602c401b80f3033e0994543828d02be0c4418282cd15d62b34572805b044648c413342cd82be0c44182903104ce088c5664265833e057c571419f81e6057c188830504ee0a045448acf17b6))) (q (q (ReplayFast.packedGroup 6 0x104475d403594ae102c1fe80af006a04347284035806a295c05783fd021900d62348a57081617c401a8b0b04fe38122fec5e521061804302865d0bf911a652b80af07fa043452b80af0be200d42058afd08d233c41d38dc704f63812234ca57081611a420a8bde88d3295c2058f09097e17c401a85e507fa468c5368b070cba1c5423485fe94db156c2a08d752176393a535c4111d65297e1e0855b142d295e2f88035082228ae844897d850e007a3eac413181911a6969804300663c242ca897d0faa11a24bec5e5089a3c2496984b90fba1bac88b8f7309b525ae14382751b7108ee0e081c30436410c12d9278808f0c6c1848047019608ea4b3c4db21c611a6234801c8bb343c421545c78bb2171a4b2cf73085522361268dce8dff38345ed40e981d22c2a314c6ff0c52303217ac41112c903a64ae93031ae90396106803b111a4c9c114916501ca03a417a47e188164eba314c6ff17be092c5de45fda2d61c92292d0e3003a11a406540358a4a102c1fe87e100691496314840b0a4a17f40ef8b191e32066c04d8b151ca60a146f845fd8a4a102c4b38fcf0bfa394c4be8e2a92cf14942058cad14ae25aa306c73d0ad614d2292c40b07fa4224292860d1e32434404d8b0b12b2381413c8dc692b309cc1428db88c1b102c1fe860d14d51bfe8028e51049a371a370ce2504e63932314c40b07fa1b844ac8035806a4df402282a5021a32b40538667054e481a086c629021a1b1c37f495988161f86864937d054a11346568a9f1542029c33382d48dc3104c4ac460d8bca1134536865f1e0612e48b187e114ce259c142827118e62a1430686e092cf2a0c62f860d04e61b8463149599456102c1fe852594be259c4ac852528022d5252fc1df1e32474404d8c0e92cf259c78c91d10136297a4b3c5e5089a29b432f8f030a4a458c3f0859b0b2a299c5a88a6312ce0a143708b5694db319c1388c7694d710546454525889a0284292882894bf2ef41388bcc945728ac5358fcf14be105465f4a6b881642248154a67862a3d346a24a2b881628ac7e78a5716c6297e2ce8f0294af3df43a18aa0945728ac8448c0e945728ac8e88cac945700fc84c85e5210628aa292c65f1e0617947ef87dd0a4a458a4accbdf23a23212136d17905062f3a09ec0c3055a02bc01f82f7146e4c9c2cc916880071f143d78161098a25649fb826d000604f2512c59d144929560b0815894a70a0c1478bc6878f15ec44041ff83320f1c0ff4a5182ee2f6a51bc51f1f064a12518c043013a28be56c808e9347268c40e44ab89562622515c48108c23c22514c28b04ea38524d1c9a324e90dce2fa83732581289638f860688fb11f487e4351899e00fc0c69351138605242cc801b01920d4488c4a11807e23b2507c74f0b0128362f2865d0c4925ee32e897a93f3131498649f782fe0d440a449ed88e642624f5c4c91b7927962f491148b23179c2c849e388ca122a4f0c045178923563898575254e238446a49df8aea46c24eec275176927362628ae6938b15e447149bd8026432a4dbc045177d26d67cd8d1c9367097421549b184e22d4a3efc7df250126be2ac816d24fd210e0d88842935705dc9b349a9819205324d3c4c10a7e484c8f849a38e2a19da4d0c195218126762ac88f0932b06540404991812a01f217ac2f52241263e22593a8931b47ec77b84d5038a43824c3c6070e1a42c24c2c20b25b1260610392e292fb09cc58a497b8bca3e724bcce8324d50a4e894829292ef15347f4495d92ba2c1c1df8bda92eb1d5447c4973817a221a4b5c41316c50eb606183ac92cf11248b5895a92cb104c5b0495d877635a2016c02d012a010c8c98ff092b7112425c8f0508552566038913292af09c45e747098cc21c2249ed0990b3a11cc8a086050e0e236a0adc15b079d1c263849162926705841e749258e7a15ea48bc283051e35b248acdab1b510d5e378835691e3102c9c648eda0ba11341fb83f50b321a0a475c6c72685142693580110a11239e86d853888d7132c239846a89c709dc27148df8b3a181a37fd08f0d120a9422686291e1218348b58f4d1b6a0c6c184831509ae1bfa46dc227044a083435d869891b3030c9e148d782f640ca46ac501118b450430148c3882e306a460c6bb1eb522fe2f3842a91771adc8144843898a210a45cc617083e3c2a45bc781186922c63aa875b11f5037e27d84f90729036606f800301b122be2398502915b0ecc9b545d5859617523a4c9ed17ea1d223d2d1a51e9a170a37fc1cb0e6913de612824b17890d3627b8153069913de7c083ce86df10ec20192c90801093e8028e61049e09346e542dd86de0b721e2c3d90f3d0a4e14984f685df0c2c807421785de0f1410b46a7881e2b5216ec6a705ba1e9437f48a1a07a2c2a44ec1890101226e61d8c2f04ee30c2030c06124390e1619d838491333ee47d68e6687330e645fd48979f8a043c29a41278852456205bc0b7024d20d605b91e88ad3195c41a4237808a08da1eec19907b9159e2b3856881670fbc059437ba7ba0dea12ac30904a90bee22082fa912b012447840b7816e48a21bbc37306ed22263af888883bb0cec0ee405183e60142449c4411ee91fa61d487e88a5311942944053888a014a412c63510491f5651587d48a87150c9dd4891824a4c52447c4cb24b122360268fe49113) (ReplayFast.packedGroup 6 0x25820f2c1d7217e135c26c804f25aa4f6c0f2440181d20fa42ae89c885cf075c15680af211e1a243588661217e11142f282e708c210044ad42e783ae0ab405784450d1245ac85f82e709b60ab4057908f088a179433084b91ee642fa117c967102600b401a822f154208bc00f81d70cfa10d4207802d0a121b743128527177e43445b693b3173a05a45e08471150519f601a822f0cfa2a92384c6f106a919f6117840f0cfa0b9c016862517722edc1398bb48bfb00e46da85fc8cfb00b41178625177208bc00f802d081e075c2848bb70caa2ed45df8bc114d242fc8f887fb1f9600e42928b9d12ee05bc8438b8508da3dcc069452582fa1492312ca93045f103c0eb802d006a179438484490bda10ac268822f0c4a29c40f24625845e075c33e8708845f103c11787090a4f075c2f28449085613442f690d10072420c96a8db5274910062d486250a4e1002384c1d7045e10d401680350e461c245fe8bff180e30048688b750ca247c401c87fb132a22743e288f10dda2e32391c70903ae08bc86880350072265444e88f108363a8c6a58dfd1a091c260eb822f0473013c01c889d217e434411c4461a17e111421a85e50cc21c2434484b91b9a1c6c2d484610d3108be11789668dff105c60042e78bca112421585ed0cc212e417346ab8836387a33ec40f006a106c5918722845f075c11792d5081e1c8a32ec65d0d550cae20b8be2845f075c027822f156642fc222840f005a1ca4131803908ca19f4375916b0a4a15ec469832b0e7a3fcc37f83e90da21cfc34886f90772292a39fcc2704962c1a292d2d5009e42fc222809727de37fc153830b0a490cae2bd88d30e7a0fa419589c912ba2eca39ec5e50cba1cfc7fc472983ae4b54222840f0bca00e44b285fc8e4700e43c942e785ce1cf2195c9db139108e622280531e8e438c0888524845f075c01c840f25aa1e4c0eb8ab9045e3c6458c8097034d08be0eb90bf1572013c01c84650de211148b586eb005a2acc13185f127de15ec46987230c5e19741f48b11045e21dc4e389d913ae27244ae832a845f08e412689c7045e1ca44ec47238072111485f804f08ca1bac2f287230c4a438c1ff91c488cb11142324877a00a3fcc12786ff151a2c1a10ac8791106085443b473d8c023d7495346aba17e11142f2873d141a16a44ad870d0bfe1aac3ca851d23892ae60eb8445081e179496a89651e352ad62ac92f29567075c85f840f088a179433084b9254e45ac30086b10e4a0b9c55984db89b61186230905a9567179425c840f12c918ae20e801e83af18ac00f802d03ae18ac20e8bbc892f00b424b462b83ae00b401a862b092d2ac63a78578955f394420e8bde8c5700b40eb862b1555276e4ec875513b518ae31581d704f60a1c7024aad883a2d6a315c1d70c5600b4555d3bf16b518ae0eb8661088a179402782a50c563bac89283b50e9246541488b0a9553013c7c44aa5805a2a865498bba83af00b420c803503ae2a762508c0083af075c409c40f088a36047848f7b099a132c8208db508f20fca291c4450cc2204c02782a50c563e247869125076a148a0ebc1d70aa52a4e20d801e83af00b40eb8419151f105c60a452d8e2a1e6a0ebca8f12ce075c20c8417005a142c8e2915d1c260ffc0c1803d16f9075e5478967005a075c20c852d050e2f8a296c4450cc20a948928f0d0a5a306a0ebca8f12ce00b420d81d7050e09ec5e341d7a5aa013c22285e50cc20a947c491251e1a06bc1da862b17561564014840f175645340b687ad0f663bb43e881d708561d2425f919523ae2c3c37983610bfe3fd44b28b928a2b120c28a462b888a179433082a51e1a18ac296c52d23892a3e20c802d27952a3637c89a692cf00b44b34a8797ba106c7244967806a128420c8c00805b01140168a9d154a07345508967089a2a4c5468aa90d4e37ac69584c5151e49845438ded08da422c6714a87a5de2a1a554ca93050e2a940e68aa1008a11340588a86951b2a842268a8c95272a940e68aa112ce11345498a86953b2a745504aa5954211346f28ac3150d2a864b38045006a390c64e8a89850e37824b3c553008a00b44b34a87951e2a1a254c4a901192a1e2f2842b0dbe2a24543496792ce103c5508a8f80662a3a550c967008a11342f292610856471402984611509259e01a804512cd2a7e65586cd19612a7636f90be951b17945464a9b85d611c408c805c951b01249c88a8d08552a3e2228d810f252a367c98d811ee500be0178f8a926f4cc449b87969517105c62d4a89888a01249308f930b2a3d1c0298d8108be22ec3848a84950f111402485e5006649847c9842b0b363d1c6c084611ee612047c68edf091a06a418590ae92cf29ec641827118e9187e00f84171bc111964b384db08ca187a36ec6550db92a1679e902d04c20c2c2464a838a7e130480991f09503391c5558cee94fb105c7514a7b84f60a1c7014a7980061fea53bc4171d3908b605f822c94df105c65042e78bca1124779842a845b08b43f242e18c0e455489b416382c6311207ac2e705c20c4c18280f494db15247f44a578816295a01ac40b14da00d478484cd099610445978b2d27fd29b62058413275529ae5528aa30d31295e2098bcc92b717b44ad4195832a2c2a302c541196100d601a840b14d511a69fb914d079d0ff62088e50821b)) (q (ReplayFast.packedGroup 6 0x1d4c3ab8a4a89d71cac1cf859b253110d62a582a308621d3c26086f902de13ac42c8a4f10b6201c3ab87a1149617741cf859b0bfd09ae13587310a9610d2392c59d21251c063a792671e1e0fca36ad3bd08111b4e3a78a4925f63d8419844358c7e1d3c01686d3086a3d8447c81f512a62ac4274c71909f21b4451a84b314b910d6016863f0da61d3c2748509086a4bec05182b48a1345cc933919f11f207bc9b144e9805a2ac4369443591f207e4079442f8e9e10ba135c41704d510be2848331a2e610d2151c42f13e6286a135c40b081e00b45a28ea905461064612418f84fe38e209fc54b0e9e00b409f818f04d61cc42c086d284d7063c09f874f005a0df42a5826b0b021d6a135c18f027e1d3c016837d0afe152c471874f045e0f4416282cb13e22754169836d070e0e0450091391426084c1358dc085a70e7c7b3859b0c0d08be2a58a490e9e285c28483310eaa1c6c3658efd1e9e3da44ea8a010686084c4a18d6b1bee074e0e989a6831f00b4380875c827f1d3c016863f0ca21da409f8daf168a1c940c789b51ac243b4660413f8ed2194431f802d027e16ac88393b5039f36bc6b08c251bfa347209fc7690e9e15fc328863f005a0df42a5813f076e1dac3af8331149e136c6d78f670daa0d044a382d3039e02144dd413f8ed21d3c2bf802d06fa04fc328863f1b5e1d3c6608ed502da060c68e8b11030a08ba09fc7690e9e15fc016874f06fa102c3b786510c7e103c3a7813f1e3a2d14754822f08320e2461284e90c051dbe3a7837d0a960cc42178a1b0e361b423b4c63f005a0734380802d0ca236bc3aec74f0a9615e43ae47618052475a3aec74f005a0df41ea80a309b51c9615680af0e491d6e38f92a70e9e14041b6872b0a1101fe0c584cf00fe3e7c4e181c3010e43d2392c71f1d02063480e8607111e1adc85946d38e9e1c9452483b71ec2491421a86d305a51bae8b387450dd610aa1bbc3771b0d063e2c0818e8a330fa44ae8a1687cb111c02787310862152c3fc83e50a321fc414c85a31e1a467420447598b0246c228ad2870485108663a827118c90f96223804f0c7e152c21c873110021fe428c882b0fe2168c829840908421452045c09d0e9649140dd808a8487090c1f2472594924bec50b47018e9e1c7c80e819907aa4aa48b38f4f01e51b764e58a5b13d1195e32b86dd0e4a3942371d0990e021b8c840473f949226e42898a388e7b13e484c47298eea0cc439487730ec22972394c3310eea288c3ac8a1e8e4b1904762422f845e1dbc3ae89ac86d73adc2a08ebe83e314040f8850686bf0d7c1b546dd8c72194c72a46578cae1b7431f8e688e471c2421546cba4ce4262312c76b0c4912e636584b911ea1d6447c46cb91d223943ab88e28d2b4b549954691884a3732344c045146113de80284f6869b01d41a6439986c20e62088c013022117f678785fc885f1dac217467f889626321d3cf97074d19f636488ba82f30c440bc45979a4a4cb2268c4d121dd16462cb85908cc310cc412465d885236120bcc31b02f10fe636583f88c43109c310456d9b8615b22c6c67f0d1a1c922b1c8f11b15155e0de93108927320c5288e4486d728844c5836b1411119e7218c8315023912129c46717b6324c13a8e1080f300c418d830904a6474c03c906688cf119c641827f1c05119e139828b18e904462338111092507b60f681f90a090d5e2ab835704ea389c2a08e24806b00d42b1858d1bb6366a312c2bb160d0146090805123a63bba1b6ca4506da291a302ca17056e275215ac2b50c0a1dac3b888fa8c0b23343b188ce8bfb3d3c3eb8224806b00d49dc8da28b1b153c2a08d988ac7158c6d5854b1b49155e2ab854b1c6209d465945278a4e15042ab8e4e8a4f39642a58e4c8a4b48e43cb436986d21534974452391ea23e43a888f68a1329245238755142d136e46388e30ebe23a225cc76f0eba23f224bc79f124a1e5a232c8cb12ea23da230c01325ad0db63a88a48857b0db415e87710ebe23f20bbc17716150af647a875b11f10ad647b88f50ece232a159d3f500390ac6159898b12d20ac44b842b3857a0ad41598960857b257c15e896c886b1a5421a8a4b0ee2286a21ac76b0ed21d8c50c442f8ea61da450e410991fe22c408488cc88032c1c05687bf10990f9e0e18c7087731a441dc8a4b0eaa28621c9c6c9253900b6844802c86ef0ef450b436d919623343ab88d086c7117c204435f93ea28141ae8a1482c7058c585417782ee329c0ba8c3482ef05dc0b88d0882c74d2c0b18ca686af329c3028ca886631dd479b8a450eb6285a117c99b0eae267a0f2c98306be26220ebc36d06ee27f41b18a0a81e71634079842f11121d8c51340359da22452016c22f006a125c0eb81e5217e13342f28ee9005a43440d0871f1ed608e41ac82e784720c1c1d18f49072908e61c9839106623d22016c1d7007208bc585802d03ca148c3148263217e132c26685e51dd24b547f7922d1f3636d41ab897b01a603a41f483e708f20c044df41e583ae079402793db0a4e08e20f2c1e505ce118402781d727b608bc016862904c610048e7865d034e228421a4401809e075c9ed80390a4a1002230c04f03ae4f6c01c92d5045e00b43148263217e11149f784010bda13442fe4401809e42fc222822f08ca15ec375916b0e7a100221ac0e907d2) (ReplayFast.packedGroup 6 0x32c0d98e6281f703ec32482771c5103ee16980fb1b3a10745d340fb82220b4c19280fb08f60cbc1318629045d03ee08880d3064a0b4c15a803901f60cbe917828d161503ee027844704c618a44e8822f033a03ec20489d31fc612644f3422f825a08bc490432583a6044416982b50af61524181c0391e36416c35b804f238a41a47c68f3d08be1234838821f09020c2c18b84a707c6181215ac4a105690b4e8e88110859710442b142b58faa3a4a151d385195509ae75984111d1d09560c18d0c849b04dc87f91868463059c8e34195851a065458c422f823a04645bb4217808602740324111851e09dc63b401b803604420f7c289051e319a0e9c1d303de105c73041ef83a6105c0f742139e36416c8ae858520e107d696a804f0072016c78d905b238a457483486b71f1a0ffc22f848d0b42087c1f6830b11da1b5c2bd88d3148a176c4ea41ef83de074c2058ea310a207d20f7c1d303de07e620b8ed683eb106460d41ef83de074a0f9c033223d07be20b828f1971078e09a867c83c315ec46988e281bb037487f84ec83a73af472782771c4d073e04a8f2481ff0ab4057905d03c102d63a7802d016a195c07f813f8e62078a07fc0ff016a02042a3802d1d8a39543a7865706621c7c58583bd142e49549c940ff805a1d3c05a8657010203fc39886d30a821d3c01a8527027e00e44ca86e1161504fe3a7835681ff00b405a80811caa3adc1b581cf195e04fc0168e550e9e195c78c8b1901fe368428c838914bd073e01682751c5904fe016874f0cae073a05ad37d027e020405a81d30e62151c38f8b0b0e3200b415680af0da618e46558b2f03c24d820e9c02d195e0ab4057802d166a1c7c585871903a607862ce89ed216102d6016874f016a1cc40f0863903dd078605a8731005a1d3c09f8f610de602047598cab0a8223a40f080a31b39078642f816d15a638a205ac02d0e9e04fc7b08081195e3adc1b584c1005a3adc59a86f30e9e02d46d0816d23ae00a40138df31a220e9c37140b58e9e00b405a83d516161b8c0e9c2911be502d60168ec50e9e1ca426d86cb1dfa02d46f9935d049a304209fc2ad015e02043a7802d027e423430181d30a9e00d4562865c83a7181c2cd874f06fa074c217839f06d9074e303859b0e9e0df40f082a3073e177209fc02d027e1cc40e981e38a8e1b4a0e9c1e3027e0ab405780810c722cbc0e941e3827e1cc43a7802d03c607be2ae86d283c704fc3988081005a18e4759854103c31d3c1be86070546293c2cd8763073e29320e9c8c5031f477c94c413f810200b4303859d05d9033e7c9850f24c10206040874f0b020204016874f03a63d840c780cf0e6223e40fa895309d215e2067c08103a6033c35c8ab0819f033c040802d0e9e074c0c7813f15621c6427c86d12132415c1318e6909ee22a2067c08103a6033c35c874f0af20202067c08103c607e4205802d0e9e074c7b0818f027e15e438c84f909e61b4484c826304d61b74786844709ee49bc3138e69085a16da040c02d0e9e074c7b0818f027e152c36988e30e62033c07f81e100721c7c0408389045d03fe01680a92112098c4ea84f71cd22f9c1268dd0819f00b42a5818f0da61cc4471874f03a63d8409f80cf017603fc0f0c51907d20ddc6bf40ff8e9e1c7c38d86d10e520e241c389991402422407f821313aa0ce412a826081ff35ac6fb816d18dd033e016854b031e1b4c39887330e5e1afc471840b0e9e074c7b0813f019e078404e874f249203fc52287290b2a07cc7918a412016250c4ea85d1184a046c68e41e1805a152c09f818f03a61d3c7b0840b11c61b4c3978731019e1ccc35f858d013a03fe3a79249148a1ca40f081f306463c8c4dc89430b5e275407f832f1486171411885a716860c0a067c74f0e361b441ad8a450e520e241c3838103c207cc4cc8a01142626e44a180cf064a1a8c10b41d3805a152c0c782d30e621b4c09f840b05961d3c2c0874f005a2ac428481d30e96425c8b392fb062a0c1c2ff82b5212a1c942ce81ef0dd609841af84470b8639c2169c18f0a961d3c01681cf05a6160215ac74f056a45cc23242d3805a152c0c782cb039e102c3a7870103a61d2c84b916725f60c1c2ff82b50e4a1bac0f7835f088e39ca165c18f0a961d3c01682cb05a61604198c74f148e1b4c217875109d62912169ca25031e152c3a7802d039e066438081d30e96425c8b392fb060e17fc1c78f9b1e910b2e0c7854b0e9e00b42bc81ce84d73aa420d8c0483a703cc0fc8522839f1d3c52386d3085e1d4478e8a44831f04fc3a7802d0cad04fe135854b0e9e00b40c7813f0e621604369413f831e09ac09f874f005a073c7b085810a96238c0e982d3148a1ca416589d5066241ec50082130d9a007a198c59d2132431c460822485a71c643a786d083a7152c47186f3081e1d3c0e9872905961b8c4ea907b1402084c6ee8df706ea269a0e9c58d1eca1bcc3618f4f0d523d9c92a869914020d0c50b86e71286284c1ae8d8703a639fa0e7c02d04d6063c2a5874f0b021d3c369842f0e5a0db419e82d2831f09ac09f874f005a18fc3288e891b5e283c1988435039e063c66041cfa20e1ddc8a881ce886b18fc328874f1d121b8c00f82791c710cc62a5874f086a4bec19844358ca218fc2a5874f054610d476a84eb0bba293c3b18a4c8bbb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a22088c1231bca390c0789231005a04420cbc6df07b9065601684c68247048c07892312715048e1fe812312d6064e040867501e2167410d89a30d11048e01680750221048690485b30d9e0fec18d907c81e3020409186752112065c04080cf0aea048c33a87131d0a02740788043013a00cc10b806707ea3bec09084730329048e040809d032e033c0788043005a11340478fbb0c3206e4215823300860274019822f03de019a078c5750246064c0788fe6832f065c04086751cee074e021809d0066085c0338f9307ea422477c859b105e3cea0cbc08121763794317802d20d6065c0e9821f08c9065e016906b032d039e073801c85670dac045c08b1f25090e24c83de843f102c2318e4683df087c7c941e1851640e2088c1112645065e41e8df50b9d03c63c39218819f19e401686768117048c078902d08860e22040cde5011602048d4840b01170f7c040c081013a010c94381e1019e1d3c36590bb005a022c32b82b3057a2894121408183c200b416990bb019e02043a7865721760274019874f08160acc6f181970d7a0a1c0f742d383c200b4067874f0cae0b4c1918a2516160ef404e80430a2a232a191c1e105a600cc067874f0d7a00b432b809d008642ec04584b90a460af438f832303ee210403142d383c200b4067874f0cae0ace04e90bb0aba27120f0cde50566078421742b385a6078684e8de50566078424c42b387be07860f080cf0c9a00cc3a786bd1bca027414781ef881623d43668ca083c3033c32680330e9e078435e90bb03de0a3c54a8a9f1952165c52e8731195d07be36285970115078684e81ef056607846f2850e83c3379415981ef052a0782117c04300663e6c7c982171df6464c0338325024208bc79d42b383de321414a8dc683df131c14781ef05124e0a067d0bb019d09ae20b8eda84ab11c42a888b883cf100c90782b2831f05fc100410d99ea103467740cfa13a02a4016810d031e095406780f106d6079c20b8cc284ab04341b6818f821a02a40168cb10546033c07881e706d503c609180f0821b02a4086840f031e095446a8b0684ab3794205802d0fce29f47cd8417081634147558ea9004e15d438985450c8649fc7428068831f0434054818f04aa0dac24c4255815200b409180f1021a12640c7c02d0816063c12a836b0fce340c7518e9b0caa154430b4255881600b409180f114f9063e205818f06d609d467481831c39063e016812301e20a1c13a9089081636da086c0a9021a063c58380b111a9063e6f2818e83cf1b7c2ba87130cc607b40f3879d2059063e054810d04aa4b4c2088b1f1d3215d4389835f031e2c2c8a08f9d0b3a0a146f0425581522cb446a8ec6821b02a473b836b021a02a473b836b04d60954208839e86d700cc9308f930b360dac240439f830633fa086c10d1d2103c69308f93205a1d0c02484770b2a28b420380f106362a12181c30327c102a605480fb0657394c0fac4171ccd074e729840b1c9502a605481d301f60cac24c885109b6191c0fa432b955e21441ef40a981f6074c054832b083202a2195d09d065507862058dc481532abc05493ed17b60a0470241d381f6142428c841b03a6142407d839f017615142538527125e06bc0f08f9b025a139c08e884910de191c67a44e7910a2dc20f0c4e703c1149e20c8ba0873f074c07d850908361264057839f0a4e150632382831c15149e29380010925149e20b8d7a800305b42a6843124fe269c2f980008837106c28480fb09d5119e3c791868837142420d80fb08ce2c1a28cc4171915143e2058c8288cf0d7c6f2803308ce048c10b446788163914233847119dd142607d8c850506381227bc13709d31f1c83b435f813a0d7a232cde507bd109621283dc883703ec0e9841b08ca13a4275c41709b513a6057839f0931139e32384db88322f8a253c40b150d128636384068933102c8d443df87fa390a0fec575104606040d9918b03fa08041ef8f408837106c2328db318a62f6c643816f17b61bec92389a6883711942188bdb23ee321c64584c10df614fc3238451134e1fec37281751f9630c4273846d1b12106c5aa4493882e396a232d1f71909118e2058bdb1c8a124c37d89a6886b3e348e243a990ae2c221beca3b07290c0e3cf83a90f2903ee07d830306fa10be20583ff882e3a9a1bec37d10a20c0c1bb80fa87c72dfc08c8bae878b046c66e439f83e649842398f930d6e1b7c2228d8122250dde20b8376871f013c22391971fb24c1c690438999363b9a1bec30301f60df41c04387882e3b4a1bec0fb060609d41be4381882e32fa1bec4171c6d0dde20c8c2286eb31f471a861719d90c0e18191d106e90c0e07d830306ed000600080050fbd0dde20582770d562f2a181c37504260dd418180fb04ee48bc146837c860703ec1ba837711a6193c2bd830286fb2f2420d8e1686ef41ac1bac28f01f609dc20b8c7a86db102c537435d9f36105c5be4357a38a49cc78643319baa196a07dc0fb06620d74761885106ad0dae024846308be225400e435f8aea06641ec832f231e273c102435d981e1074761433181f60cc21abc4111d290cc69918cac85a73a542088ec2832b032c79d40fb81f6065419882d2867b39e409b42d3867a1074169433d851e2d6a198c0fb213a0442197c5750e2e0f12192c6811bb10b4e1478caa845f) (ReplayFast.packedGroup 6 0xf5c2cd82ff06124ef48ae40e5a5aa111c26483c5085645042f3823280db0ddc036844f082e0e22036d3cb009e111c9318fa30146023c04680e506160f6c1da840922de10b4346842b022201b21c4cc2501822eb217ec71f07110b0e786810f86364b92036c06d033246cc279810e84af417486389ed01fe167412b82c30d0e0bf217fc6d705fe1e5c84b838c84af00fc12b893c846747142648232878b111c264842b25aa013c9e38f0d085a102424380ef0a2d08ce243852121561c6428040e5807e4b54223804f01463e8c9518f43125e0c2c1848257076a10241f6842d22de3c4400e842b01ca08ca1dac52927810e7e36484a08727425c3f683918e2a0e421c5c507276e0e4c820438984ba1402159c3ab06a9021604284ea817302e41594325991e0f9464442419fb210220b5c4dd089e05aa116c11d0236334210dd10b088e013c96a82ab061209042048f8d26d5051e7c6848d09ae051a0f2c44f0c5e192c054416b8ab21e2a0a5c44f0c5e15a40544085883202149be840b16b2052c5e5908902b309ec5dd414b98060a0c5e5408580f6106404293cb0436105c1418bd28247384c1928408810b106405784b9024605ac2a88085045a154426e82bf089e079420384c507fa468c5bf4085810a12e426e844f078a06bc0a58b65173227345c0414ba79615441cf814b098a22145b4414b88660f7c5738b6f16fa18ec0ac408589720e240a5844f09ba15ec9508ab5057e06949e5808507be4154461416b815e05ac25c844725aa13741c58b6517322ec444584c50ab248cc20d82bd06be0e9c0779283178a1bcc3b0438b8972111c96a84dd089e48cc2a883b503ca222c20384c50715101e1e780c1172d0e2e96a844708660ed41fe8b9717aa4e8c0acc15908a2001453c41e596c603045a7416b897215440b581e5045b2d945cc826d170107962a881e5045a0e2c5cb826d16fd08b61168551073e101c2628b6917162a6c8448b84880f468c5b9827f16dd0f7e8d18b68873f0f3c5b5826d898a468a0b5c4b904da05ac5fb8b6482d7111c96a844f076a05ac24c438b969a2d5c1ef8b6284db12e4919826d16ca2e645d88c1f10862e02136c1e50866126426e87d9045a101c31d9089081a2f04587827917a108b65ab822d1695052e5a78bab03062daa091c44f015e106425c8447009e4b5426e81230716052c0e284d5278e3c34150839f04da2d9420dcbd7050630a2136cf0d0532111c26e844f083603043308b4f16d61ebc136441b88662d8c9d18424829702bc1c5814b07132d9423a8c1e829712e41c5814b156a113c1c48c1d16fe3d545b1438981822d3c1418b9e829710cc25c838b2796106c26e8b7902e62daa091c4b909ba052c5b28bb1024606b45c080271f321ec43de8389078f07144b98fb687132d940c18c1e829712e422384dd0296071478680f105420d520f2c44f02d703045d18297169d052e25c84dd024606b40b583c7156a1374227857b03ca070c1c4814a83cb111c9e38f0d13320a84162863b06aa07945f943c78972048c1e344b9a4c63e8c18591c506121234253c6930b5e457224ccb6317aa09fc58a4477882e308a23ac1831701119620b8c2488c74654743859b21650b4e1d382f70b3a0b4a0acc4510ff61ebc9fb815924fd0e5638a866b0a4a0e52006d103001a09ba116cb4d045a2d4a1e3c4dd02d606b41e34425975e4e9c5bf43c789ba113c55a83c68837101c31d8c1b081b060c5be4407880e09545bd44078a7e2a0c30b927f08da00a484c8b6c87fb01bc31a84331612001493f43df8aa247ac80889f883df3db40f7410d8dde04321e2c447009e4b549e38f0d05420e7a1dac9e5076211dc72b438b809e4b5409e832311b1081608e83c4821f0e2c19a820481cf166c0734085888e013c304844f11a615ec440808512de043c0e58315076a267c30783df132d043e18d810f08120f7e2d793bd0bb10e7e7f5842b073e10b42c18409090e03bc4c3439f93ca14c42158535090e42cc3a380ef0e1a181a0a5c44706aa052c009911e871314a48e2435586aa1bbc391435f93ca0ec445f8f82864b00f497a4123809e048c46c43239c264572179d0ff259d0b4e8b48392857b11dc7b842b3837a47d400b8a7f089613546ad93591d4a1a3c2ab422f8eca3c6a073d0b312c901ee8ae804f00724ec404c905b00f6384c073892e843f11b46df421b889e00b41bb4125824a0bcc0c8936901f2085e63591c483df10c429f8e7a83a714fc42b87de837342642ce861c832f4b3c87f90d483270d3c08f412387da4572088c0a31c32490c7a1410d8de210aa017c043038a3bdc017898524f503c626a847481170f6438b83dd0aea1e6436290408103102c30b8cee808f379408880f124620db408880f10102033c31781230cea1c54023808b240a277c2ba8fe7032e043401380690fce102c723854524fd022e04081d30102048c33a808b0326011e04080cf01e2048c33a8715006606e4212918f13be15d47f38473013a010c04793fd0d120c7402341b98102048c33a82b3037202040e9c12303a619d20dcc081024619d407880cf0d5a0444205828704ea36da091cde503263794088840b0246165c13a8ae8824700b426381230327126408841238222102c0168bc28223044407892310246379464e41118246379472181110326)) (q (ReplayFast.packedGroup 6 0x11c02d80491e8e12241cf92cb04b640b41458b1500a60c8419d802f08923b9c2d4848709ba18bc0428edc83cf000c227823b000207d20f2c44f000600b4036823b0002011c26f41958816000c000844f00da00b40ca8851070106568e88ca282d70004227806d0476011c02d8003005a05ac082838682d7036411d840b00060004227806d008e016c0168033164e23b474f40d9889e000c016806d098e01ce0f3800180e60a3c000400583de47c2000c003089e00b411d800503ca01cc06c816b000238220b5c44f00da011c1418d6c800b01cc147816b00da0014001844f0476011c02d80491e8e12241cf805325960c8403981950c221504039823b04aa339a0e9c295003d05ae039828f01b3113c036823b008e016c0028003005a0414249402f80663c54017407382d6193c0368003089e00b411d804700b600140828851088a3b9c2d4841904ae0a4c06c857b082e32e463d843123de01cc2f087f903a61fc412940d98526095c227806d0476011c0028851000600b402d810508320654108816b0c9e01247a38483073e014c965848904b60c848168611022a105c61c929f08e20c94912828d0ff61ff47e587bb0fea443c06c832709790c96238841f1c7e0a3440588110f7a1fd43e980d9097a4ca41934293889e01b411d8047000a21445454257889e01b411d8047000a2144001802d00b604149e24195889e01b400281950005094e8b8835682d701b4002885102d50416024839f006623b42634005820a0a3c002836c847b11340e288e7226907d601681f483cf113c001802d085d05ae11d8518820b102c11d91a8810b1c1424b402f868640b2001c16b020a102c001908900da05ac11d91d104d629ec2a9400382d60ffc001802f03ce48bc7cd823b02d608f42c98085051a3f02042c44f00da011c4788cef010a2f6a11ecf1b03cf08ec0b581e70d6a0d320f3c6b5190500be0b583ff0476000c0b5802f047a01b401981e6847b087403641e7852637141468dd2805f08ec0b580031f3600bc7258bc3194500be227806d008e23c40178c650512320a0b5c06d000600cc0248f9b01533e4c040c44703ce447a017c63508660a5438e8ce0800702a4001840b14ed000e205800301524e6a001c40b015201b4022800304a600168e8806c8007102c054806d04ae011411e83250866113c023899d11e211443fd87f9135e00a4002861702d609d400191031a6a02046e2802f1c8d0c9603680450d6a388413a8e4a84af02a40368033064a0da44c8825686d301b40228369012a3c946e28de704ee36da1b4c06d008a320c651834d84ee31d2192c0a9042201b402291d104d710846414257a1123192128c3730af108f6321863b1c9105ae6748db715d20e9a082c40b273502a60368033223e08ec0b580a900da03341928105196e08f472e4105864a05ac11d80a904ae04146be82751ae104160b580a9064a09ac0b580a9047601b4066832504ae10cc2218ee7241e0d349d381df1bea09440828c9b16350d3631d889884af095c192c06d0092110c201848702d6016c1cf836b13ca395a12bc16b00da033420c84431dce168c11d80a9198a32342198643256a18b211dc04500d905ae036844f0297011402340a9883617c40368049073e113c022885122ba168c0b5814b04ae10941b4845101520c9411d8e651cbe00046bf423b80da0114227836908a21fec14a806f0be202a43a7857f100220ac410805b0bbe0f9414b8613075239646e58bdb053213145798f0d1a76164c11d416b80da0114428841b02d610cc232416b80da0114428841b08ea05ac64382831c0d05ae31a85df00da45742d1804510a201240b591eb10021fe44158613053249ec4c781af08ee0d347de869688ef314c8528c4088eb01b40228851083611967078c8e884b113c33a441b883607cc03644198aa2106220dc06d019a106c2198277051e31fa20dc06d019a110c77385a30c9e012413b828f18f2314463f92250bbe20044158613053249ec4c781af214a30fa20cc55f18b1033602484430806121c7738f1b20b61adc64d84810e2203b458c406d882e106403680cd04ee2f4a1bbc48d0a5222ba0f3d15d03ce3c444c740cd86ee1064066840b211210641bb8bbb00da0ddc20c840f84e22f2a206c097228d101e216842a86ef0ddc2038419081e113c0168039223e4b542068e3d27cd1036844844f005a119401c806d081a154431687fb1f96106c868889d084a09c45b687e5170910965b787e5170d106e20d827104e62ee220dcbb5050a2f22206c957177d101e20c8477211201b41fe89b116a10ff614389dc87bf47cc43e8728878b0afc0d28860875b04741d643b5855a401413188a8866f0cdc19040fb855a113c31780fa875b046c66f438f855a03aa1c4c1c5125d064e0c988d686e70e4c38a866b126e3a1a1aec4cf030e0eb217fc0971fb10bf688584a884af10cc2188e648317133c0c59111137a1412119c0a324f9044636288ac80db01b427540e58072473c1c7406d883201b420586fe819b102c601406da6fa01b2042c5df0c6a157c8f587fb100620843e9837280db10640428a8f00da4f2c1528f0d035e2aa40668417175a4f3c5be40cd819a0d72036c0af010a1064547806d09724f2c96a844704ae3e6c22780e526be1c7c12e842b22820bf42c0866b1d0e) (ReplayFast.packedGroup 6 0x4632017c02f044d1f1e0b689328e930a0c20c45e58502173a0adc16702b510fe016843f0cbe17943ee8a670e911bde13b841a800711c400145358dee1bec29a47bf979610445e947bb8026016a3d7c41306ea0b3422247a1808e0a4a3cfc0470a411e7620984448f331f841b4442f883a10ba341c5990bd61a0a3cbc4131b291e5639182a28ecb00fc00f4599899e10aa261c4131d51125e612841118090bde3b284b885bb125c3524229851e09dc2e7420d818600f451b82f7257a16641068b210451084623881690aaa04648d1805d22f21da426187b304221f44406932903b20b7427747939a9a104c5cd45318af621b42a485550a611e3e209840a8d8f1b1c20d478b823204745a5478785020e1a3c0c413193d1ab6209838089e313c4356421f843e4b3a3bfc41d1a2d1dd65f891048ee7104c3b8c41d1c911dbe7cd86ce8ed3161413d855e8ecb107430b4761882615a2377c6ef05251d76498845312691d6e60d875788222ffa3aac15702da17423a1c43d1dfd1cce08e8555200d1cbe209841d1d4513c6209841d1d4d10ee21d8d8107e64504278884e80b70fd402d83f68e5b10742098d908e573fac1af4725883a30e2004c00925c6053235dc41306e90c06209861e81a742b418086bb01a51c8e20e8424863f04f495e831f061a04ca38ec41d18b51c6e1b580d88e23421483a470d8a2a04dc22446a38d46007a09fc609027d1c16238813721fe13ba24bc41d092d1a26139841a87c71a245f943b583ea04dc227439580aa0ed21c4c3d7072902e61c480b8811746ac0454105a5a60412102c20507c503e678b80f8816b142c05a469188521a420bcc30902f11c06946802c8dff3c0c016465f8cbe00b2341c4790d051bd697588da8d5b1ab461146bfa37a2392115c6bf184d089e113909b04551bc620e85968ddf107421946e78506106a372c597083a1632371c53f083a0c92370cb610dbf10445ac400ba30e201c405800b22051b7626c89f681af1bec0ba84ed100e202c3d0800b8f7a002c06b46d388263402368c41117c511fe2cd847f2005021639880848847177c21146cf8d9e10743e646cf982a10445fe44238dea108a365c41d03291b262e28651162215e490540dd81ba0652363c41d07c91aa63548be28d7f104460340f99e9e499c07c46b994ae102a356c41118050b2e16584248d57047408c84ea8463046411846a988222f72351c27107c91a5e5f1868d88263922344c41117d51a0633490468cf310ec804803f06de0fd42cc845f091a12b618d85af0959075e07981d7015919de2b8917a85eb0bd45ac841d1941198e2088b608cc3104c1b4465d84e2173a000c0012041058e000816282ef00040bb465980022562074c00101d1195600092928ca3000454f464f800229aa325c00112d5192600088b68c8f000480f464380021dfa31fc0010f010576000815c85db0004176463b80024db231ac001249d18b600092b08c530004957461d800229ca30cc0011d91185e0008ec48c27000453a461180022ada307c001161518160008cae8c07000465645f3800236822eec0011545176e0008b5a8bb3000462b45d1800231122e7c00118ed17160008cb08b53000468645a780022caa2d1c0011589168600086588b2f0004761458d8002303a2c2c0011be115a60008e948abf0004715455980023af22abc0011d95154e0008d0e8aa3000472a454d800239322a5c00115f915160008ca68a83000475a453f80023aca29ac0011d7114c60008eb08a4f0004654452580023b02291c0011b3514860008c0a8a33000467545158002342a287c0011a2114260008d0889d700045bb44e7800230d226fc0011a25136e0008cd689af000467844c780023afa25cc001182112a60008ecc894300047274499800235d224bc0011aa5124e0008da2891300046cc448180022bb223bc001199911d60008d3088cb00046aa44518002355a227c0011a5511260008d50888b00046a34443800234da219c0011ca110c60008c0c885f000475d442580023672210c0011d8d107e0008b2e883700045e644198002381220bc0011c49102e0008e1a87ff000471343e5800238a21d4c0011c5d0e7e0008d6e870f0004716438180023a5a1bac00119fd0db60008e9286d3000464e43578002390a1a6c001163d0c9e0008e98864b000460442b58002304a151c001174d0a4e0008bde84b700046f642578002371a12ac0011779094e0008d66847700046dc41f9800237aa0fac00119c507be0008c6683cf00046f941e580022b5a0f1c001190906560008caa82d7000454a40fb80020ad206ec001008e2ab206cc001054502163758a4c80e7110c9f2406d8cde30f202dcbf103c5014e20e8d7a80930004555402f841a42aa002c6cd0e6226b2001c2eb098a02fc06e4001889e000c0168001005e07e4024844f000600b4036823b008e00bc0ca80d903ca010c0398f4709063dec1cf816b03ce03ec000805b000a06c40f08275146e34ca024c44f000600b4017819500ea05ac0f2855909ba079c07d8001009210c413a83748093113c001802d005e06540b581e701f6000412a8d18805f00bc06c806d00e60124227823b008e016c0018f4709120e7c02992cb064218440ca816b000200b420b82551a3500be2278003005a000411d819503ce05ac039806d01b2))) (q (q (ReplayFast.packedGroup 6 0x1a9420d8521230e178c21c938881bb195406b80e501ba143c233845081cb195428a870d09d2112206ec5e3004210e407084771f7a1ee4403907504f611b484c83b481af146427b8474819b011430780cd1c32035c3cc40b9814608cc8a382a1002e02e206bce1901ad033600181770c1e011406684e70bb6174405f81370f723bb48fe85ce819b033406bc04504fe1ae2066c0a3008a498c49781af017a035c32a8021019a037423b847501c311c408d800a81bb09fc23385188007000c06e82ad015e011407080e5096e176a072c04501ca10da07ac28307fd03963b082830f1d03860518fa3024a24ba06ec60f01ba179430140dd80e2183a06bc27f070d033613f83fe80e309fc14b855e800700f4051847f00060f540c880d700e2033206bc00303220f5401e80a3055a02bc0b580d7089608cc0de817911220a847ca40d78c0a0dcc293839301c21b22066c19107aa028c02280d706e60e4c066855d0af20ad425c8a552302148206bc19107aa028c15680af089608cc0de8a7f13ca05e444882a124860c845d4848104f60792066c19107aa028c15680af06e60e4c2ae857926d2460c7d18f69020e03340b0879c819b12ac4c98525090a0c9a001c4e50c1e01140b180030bb6033429392630cc103362e785d10692181402285db014610e429e8661098a013c223892f1e861f5c0d7842b027610b43e28409102a4c4a001c60f008a000c05ec27f0835000e05182ad015e183c13f878f0902111c3eb842b0bd2179c7c19099000501c60d9914900c30944100405784fe09e40f740038b9e0a4411d40018002000c8e886e2801f092448040038a8a153413a84168003000c00080d700c212641958555001e135c23881690232037402b84430312448c096833d1211015e2a88071098a02fc96781970fb6201c01184a11bf60a4c0668356804b0fbc5f6400f81ae0cac000803d001e110c0c280250d5e4304149841303e60d5a012c54b0162078c072820d052a095a007c03d09321554038815701ba1abc0cd82930832430408e8257041200942098357009e457482d81751c2611b400e80e3259e02f4429880700ae003a06ec74903c50186001800100c2086c06e81892245037600180d701ea018406e82290422154a10dc06123a2035c07a806101ba08a42aa855308ca09b430140dd81ba2144165406181ea035c000812d0436155435586e504520bdc0c492ed1e5e0c8c25c850f03ce0924238816900c20cf6483857b0eea112c77f43238d5604b431b832302d20f2a191c67512150bde06b80f504361b9413b82f38aaa106c28c847508e20bcc09b42118422180a10dc0d709c60e7a07ac0d701ea0004357822905ee180a07ac00121a203d20f9c04f06463e2a0bac04f20b63c6c8ae8e131936038c48040619212258c836806081eb00f400081750aaa02ec19e91fb030a15ec07a888102da18142ed85cf023a0a6c20981f311660da48e0821a867b02ec06b800102ea1d5419e836b8452180a19ec33d0aaa04748a787b30fa2104c0ea81af125e1ad42b4433d851e16320bac0dd03360e7c860827104a5037625a85d881af037406b817506d6090a0bac0dd0932035c26b816908e21554000829301ca00e444e8443098a0cf206bc0dd0a96000486881e3074e035a072c49903c605b42aa8293017604748a787b30fa2104c07240dd81ba05d429891d10e3514c6363908904e218ac12a41f3817614c20bac17501ba0dac84481f308221a8a0f9c275081505d60ba816d00ea037409686ab017607cc29881a50cbb112c9364175896a05d206ec00121a203740b583a705ff19740f740dd8002192c17f83a68003000406e860f06560a0420c400181ba183c00091d101ba0f1e307828d0dc9037606e83c703c6183c37780951e4a106413c82568ddf0f1c37743cb83ea09c428c43c7a112196430741758bb247443ca40dd82ea01d406e81ad0df6126426b80270aaa3e640c191a30f62128426287bd078e110a0f9c0bb025a218435582a30236136a06ec60f0c5a037437d82930486152c0588447079627940f946fb8516183a06ec07500aa008405d80770f661f4406e84990aaa104c08e80e586ae4c5c0ea40dd804201dc3d987d1244609cc1cf40038006039406e44b7a7de1982072c0e503f307e43a4832a84cb008423282650aa510de20d82830b190bfe13a848083f30a3c17b41e188723ef2072c00301ca03769d980dc81cb422432580d784ae09ec20c400383f2000c06b854103c2153206bc60f01ae1e1c30c40d78c1e05d417f84b703c61e8426b832b02fa025c08d84710046177c22180e500e213141ab843701ad12de307828d04e6157a17fc2ff0c1d0786146860e82eb07848fb832a80071f2425b800320d61512001c60f0fa6078c12b87a109ae0cac0be802502ea1bec00184428fa741ac307828d0c051f2630784b705ff4fbc301828d03c50bde13a855e83f3422402382f70c1e1f4c0fc825704e608ea0fcc1f90c1e011c17f86898d120a4a17fc60f04f21e3a0fcc60f0f9207e40f7825727de09cc17f47c98c1e1f2413c84168f93183c13c87d90b9e0bfe223804f02fa473c04b82ff08ea0ffc49784090a3210e429e81af0f911f669f785ce8faf111c02791cd1e8624bc87885291c751f4e307827f0fa51f5613f860e8fa7192c20c47cd8132) (ReplayFast.packedGroup 6 0x9fc20c40bf8982390205ec63320a5011e8a0901c8017011c25c40038c1e157c14b85ce80030004001800a815706cc8d384e502f60f540c981fa801701143714009a75a15a2001c00126fa0004001800b004e002407080cd010b104c038c381018215a2013c5d90c0603043024009888e013c000800b008a01c4013855502da00a43558021229e1ed43d887b30f461ef43e881d5035e3c349d08299010a002406080d68013155430c85530ed2157c23891a3110e036c2f184bf00110216132828305e5009e013800080e3111c027800b004e15540b68029229e1ccc08e87b50f660edc3d187d103aa06bc78693a1053201c407280c10abe23642f1820704de09fc1a38f630c1d01c6014914f0f6620343da87a300e2183c055861908a20e1c95585e104fa1bcc04281e681570304232855f2556178c379808504f61612042cb1b13024b42014c0450b1a030425c40278016000c321400b8016003602280fa8017003400182ad015e0114027844725aa00a400585d909ce1e2c2aa847102d202fc013898f01560a8406140278c0a0114096857b0a4e24c409a802722b6251c39885c50cd61c5492d40278a4e24bc9e38f0d016a0a8416285c50e9a14b2005c029088e013c0068045010a05b435580bd09d612e423880270836002c29081c527420174174913901a902fe022812d009e06b448489070af604d40e2898f20c603c205ec04500520214355816d0aaa000c09692d5088e013c00682ad015e00848a787330f621ecc3de87d103aa06bc1cd93c71e1a4e8409d82a1017a0d6c05f842b0187030c2c18463085a0d8c8ea40c3888e279496a91350eda121c2318746817f17c42bd8943123610ac2f4874d128e1d7c19487eb105a1684305842d128102f6307827f0c524b1c28c40858052111c027800d000601142f982a309b60084238817302360e7c0058523038a4e8402e82e922720492014c447001a000c05e85d90c0a1554014857b0a4e02fc0c2851f0186456c1c485c50ca22c4404240c3a78e4d6c05a8429232a171205fc60f02de01142ed811d0c0a111c02782ad015e149c21c88d907da102424180bf035e150a05fc04f11b2030c96a93c71e1a06e4150829f041e0b8205ed2d5008a02f400680c325aa111c15680af004202fc2aa816d023a453c3d987d103aa06bc9e38f0d054204ec9ad813905c104ee25f82e5254d04e6061847f0b2a0d5499c40bfa5aa003400185f3017e18b4307839f074e049613d8252817f01bc014857b0a4602cc29e8439030a0e7c42a85e317da09ec236928504a500a60e280be801b003401480cd0f5e041e9d68368819b011409240298006003415f81a5008a00a42ec84e70bb61e2c2e8855508e2008c0cb4029808a00a427582a30d4a11c408c80270aaa065a014c447008a04b40148555229e047439982f312121ecc1db85830af61f440ea89e5035e3c34921827f0722183a014c3cf059a136a006c003055a02bc022800d089603342ec816b0bb615543aa811d275a0da41af83b1057a041c01484630ca22c444cd80ed128900a62e880290b9d041e15680af273a3faa066c003008a03340708107024b4eb454e41078aaa453c3d9880d0826087c22240e1a75a158a066c04525aa033405ec0bd08360e9c06ac27b04a902f602280bd0c1d033696a80030f8e003422582ad015e03341e78555229e04743d987d103aa0d7c0d793c71fd5033696a844b055a02bc3918555229e1ecc40692cf08da0ec205fd2d508960ab405793c70e5502ce307827f073d003600180450af6003402440298c1e06a497c80d4801b01143e3800d054612e4352852103624eb421c8a9d088e106c2f1827f1f7a183c3d682d304aa00a4234400d801a0184209856301661112030d3ad271d00363e38061088e013c29580bf004211a43d687b30fa200340d780cd0a4603762aa9016819b40642f983cf0bc60782006c0bf088e4f1c786829905420b1400682d304f6096a006c02108d21ecc3e887b50f461eb432a85f10a7a1c4405a91d708de1bcc95380cd0e6641e41cc84510bc60032066c49308561e6c2f4874c817f0e7c1ff84750167453c7a9907880c3183c01084690f661f4413f839f07fe41e423a4003808a028c0018061019a0f540598e1902fe46d43f781150f3210dc35d86b901ba05cc23880210ec2002c07a40b387aa028c15680af008a02fc2258233037a498c16f82a10166139c30285db0ba20da42e784c5020e04da059c43701c218fc05980e58c32035e1418386816701bc06b80b30506119206bc4750abe102c26281371bf61ee205fc045017e139c2ed85d102ba093429340bf808a10dc070806f0caa02fc35d80d70ab24e3c38687b91bf6131a06bd1870826202c1118444817f00840708655014624bc0d780d701ca02fc238811b001603761418618817f0a0c2a94061814603341ea80bf036605fc05c8060817f000c051804501ba139c2ed85d102ba131405f81370f723bb409c81af125e198206ec04501ba498c07d40b388e2131409b87b90f7a1f04776880b01663eac276834d068e09ec3798f95071a0bc430f40dd81c2028c02280dc81c305cc0b0847681bb01bc06e81af125e1f9c35c80e109d612e42908a9d08e2178c01240e18d5a1954070870d271e041e3e080b281c3008420980e106e9037606e84eb0972)) (q (ReplayFast.packedGroup 6 0x59e96a85951e2212b42d7868b1e1a0c544b281ca826b04d48224025804a1a6c052856d18360d2c3ab40258d3602941a5850b004a07540e7815f19ca05d4052844103660244449804d002e1a6c336816707c606d415541d58cbe3c2421f915482cf19b4317822b0a7a1be44d5880f100a059c5f38c25077a1de20b3c731246a1aa20acc4410bf21402012c1d5004a142c22080a50d360d2c19881670c1201440ac86eb0ef615cc3369365160d059e0f08be117ce197c3bd402583aa142c26e802503c22f9c0b38f0883c3029492f4025887218240ea850b0882029434d81cf0dd60d2c0ac86d102f219b42d981e303c242642f1846d0049078e22086090a161bac0ee81790cda16cc0f0827b0a2107865ec8a5917a507765e3827b176d0566052844106961824285869b0dd6073c0ee815917950776304850b0cf217f46008c0717ba18e436687310cda2972012ca5500de00920eac1cf145602941a584112112103c5dd41cf814a003c5b0834b0dbd059e878865f014a1a6c153926902cd06766ad83af0ed905ae0c68354819b05ac0668b4e82d70a8c5cf816b174609cc13c8ba123ce2e720b5c2a306b63f3c03e8b9d04fa2eba0adc441038a356c94782b30121034e22084d5038a1832066cbad08222e94066834b0545033615180a7096a2e82054c4c11bf6035a040c79f008a148203fca1100b500e6027803f01024022014c0550259003e03e835b280200b4000807f280200b40008fef26fa01f4007905b09ea13fc27d80290b3a0dec93a86110a96168c2408fb114da169a014c07d280200b4000800f033a416c23c847308da4df401c80cd005202a201cd401005a00047f7807d04a609e41cf4029850a09e420c400f80720fd489190c1280200b40008fef00fa0d6c23d8847025a003c15184db04a6046c175815b1205003e8919401005a00047f7847b025a01f4860847908e611b4797937d0052034c3558647019a05ac00780a88353111c96a8dbc80fb00e40d4912900fa026c09c41a9a802183a0d0c44105fa1df20cbc04f048105d60288c1882cf16c4348402b8056092408b911b2029034e0178055025a0d6c26b825702ce034c8e4416b805e0154096835b2402175412f816b0776135c118825682d700bc08e835b120a249c1bc8365125a206449440cd889e09e423a40a9805e07940fa86a721661f0c9f3825a80e71edc94d402f805e01140398197005e3e4c01780cd00e602a40218033211202043258174815301140fc4073805e00a430781a100020874017926103420004019815502d602a4301914100e60362054c02f0066068400080cd0be2206c0548368834300bc0d081a9039307bc016860304fa173a0d4c0330086011404a82a71df5068601781cf005a00bc0228192819b00bc014860f034249840668045005a1abc0c941a1805e0114930847b0002065e01681f8819b11ec000402f8052183c09d80cd0f9a176c0178436819b0a4c017858d019a0a3c2ed40cd805e04ec014860f245e084c07d402f827600a4307871f019a06dc017922f034243442e4850704720b9c2668358805f00bc14985db04ea106a066c0290c1e04ec309861d019a45047b540cd819a03ea082c6b70809033635b86130c3a04ec2238404805f00bc12a841b26fa09ec2ed402f819a111c014860f02761c7c309861d213245044d94029835200a40cb82550276184c30e8a108053065c0d48255007e04ec82e86130c3a0d6c08293b1019a00a4223909913da431c2ce802e820b06a434440a98086041405441b9a5aa0d320d4c1a9008a3c6406141a9808a0254061c0c303c609cc2e74197835247440cb407380e6447a0cbc045032d06a613c841a832f0d6c700828503c5064e1b581e283231c4c8ef417b8e2e06dc97881ca82ef195c01681770b2e193421941778ca61914195415182a2176403484da82a305dc2e8815109cd05de034815308ed05d6022824282df0724376416988e2065a06ed14f0f661f4406e4163a75a0dd20b0c5230182131a0aec6e70bb504ee000813b26fa00b42c686f7052504ee09d85da82af0a5c307413b805a10da09cc02d000103ae4a88751129d01e651984af0962253a028c05100f203ac2a68aff1ef903ae0228079864a11040288be1014e01e48258c1680f301445f08325179e09f44db91e705062d72028c0510c12000402182ad0c1211040508fcd27fa0aac18e8f7c80a3014431e8c1480c7110404d845a80a3014409c91d100c6151454b8a9900f200c405b4079a3a20e3a031c2b723a20ab413a80eb0c1200c420b823701423f347eb8e33264a229c70e40518272014411f806320620962031c541051e47442a2405180a209d420b805104ea010c1568609088202844148fcd27fa01e409d803100c63f5c9928e331c3a0aac51485a5223a0774464413ba3a203aa03cc609046d01468e886090a8a08dc02191d10a8a110405093fd15323f344148a97055a014445180eb006201e41c2806280a3010c304903101423f3454b8a9927fa32d41258c690062018c7eb8c9f264a169446488f300a20cec3348366827304ec09c8b5c82775004192413984ea2f3a093c42b024e039429741258d1e134c07288970a5d03962698bf4817f035c3f880be81b74ca466340d7900e207c57990e90bad035632092be817b177c05e40c38516) (ReplayFast.packedGroup 6 0x44d429d81df02aa17f41a282470362226c08e802300b21e9c3d58fcb0fa205ac06d81d904ee0f0464041b1800a008481d8005045a0a3c102418f838a112c049804b00223c3404b40db996e036c646416b990e2c1c0f4855b1f5d05563c289170f1101b626a82cf038a112c2b2922b22c244d439b86230bd640940b5806c8287014422584d5038a3ecc167805f02861a0c93087770176356c3f7818d02a9050e0a1805f09aa08f40e2844b031e024c786804b1f1d063e26a844b028610ac7df842d22ba03ea0a1c14300be17640ca841d005d050e86781f900a301440c7804b009e017c0a184d5000208f47b78f068287112c0e280a7012201440c7804b0022135400b814d009e16f408680970c4101460a180a7089613540e28fb3059e01440498017002205349f3810d07ee0fd42c38ef113d617ba028c143089613540e28fb3059e0a8416481b113d63a041aa805101ce145a0d8c143013206d20a1cd5b0fde050c0d841b580be0a9401382a1058206d40c680038006183a0dac44b09aa07147d982cf22da0d541a881b4837f136c2a980c10a1d06d631a8768800709fc00141b1a4ee06340e284d5029a112c0aa418f931e4d5415280a70001054e0a980771ea6406a0b4cf9301ad057684b850c827715540b4411f82da037206bc413000903360d780dc8193107400240bf836e0634385846b019237544e140bd8366063a037c165121101460e289a8800b047c028806f16aa4c2c00240a9834a04b43c5890880df01445298005800a047c5b1805103622f92028c00500a2308c00280510b1a029c208834b1805014605e813b014e0d2c028806f017e02a414a89e0815301bc05440bf80a2047c5b280bd033e04ea054c0bd0276029c22082a502f2199c903406f83ce014405e813b0882029c08f8a6514c62d9433382a505a901460df875b023e1b8405e813b087201442ef8441014e01bc6008631152219bc603873101ae02fc3f981af22861852037c06f082202f409d8051152202a43378c26817b03340f781f302ba0b2414c81bf023e079c5af8b6716c210e42088731017a151c5ac8827125e205c0d787e30a35057606681b5054a047c1418b64819b07cc0ae80cd005e029c3338f43092e0574066802f014e3d0c0df875b02ba033401780a71e8607bc115815d019a00bc0538f4303e6072c6008731037e07bc33384410dd634b40258011090a124435e8a3f1f3612ec096893e839705740668731037e07bc01780a703e63d0c33384410dd634b402580110d9a124435e8a3f1f3604b40e5895482bb202408f815c83df3dfc08f81ee83e7047c54881ef8bb6079e14181b4837f017c066802f014e0d2c00281b509e206fc08f82830cc506fe08f828316b106d63df841b01e3029c1a54025838a1db475280f0800b0094066802f251a4224002811f036a2d420dec73d11bd0096012800521120952002c005037a0a1c00281bd023e26c2002d28d037e047c09d85db0c2600bc30e860f019a3e6c275800500d206cc8c586dd002603245f44005805e03340df860f027600b425c84310c3a184c02f80810e3e0664016825d07ba141c0ea87ed24ce00120eec59908d6450407383fa837f0a4408f85db023e2d840df866d014e49a408f86de837f0a140dec11f16aa42240ee41aba19e49b20aac35503860eac048411f823e500409d411f9fde0334017809b1fde40340669191005d02e63a1842d131d01b6264843d1f6240d422f8df880bf01b402f856c80db01b402f81e7089607ec2648fa108561ba43a38317216a004402780979ede0fd2036c1e7072e000202fc0b9015e0ab4187806d00be2b24052809702a902e622581e70172000408f81bd1f6a06ac061860e80bf079c0de844b00be088208fc56f037a112c0f380b900023f0c39d84c9023e4c3c051926314fe47747e28fdd0d2643649a641ab837a079c05c800100da066438b83d9231e0df491f411f83ce02e40de856f22ae000205cc1bd0ade112c6e180a514fe49f405c910907663f2205cc0a50ade06f498791ad0896477493e81e7017207d41554111a00a223205cc0a5228e00446e18fdd07e901b60de856f261e112c0f781f31b8602942479147235a29fc93e8017002229848ee8fa904023f1c89781bf0222047c104873900da19bc99f80b903550826052927d037a46b40f382aa83e707bc0f9845f037a15bc987844b007e07ec26485671f86417479a842b0e76081c91686990b3e163c113420788be042c7b7831300960e920fdc1e7000107ce0de856f03ce00fc84c844b000213247e183fb08561cec8f241ef83ce06f42b7915703ea07cc0f7914683eb15bc0de915703ce0bec00041f38ade06f4299874122ae079c90f927d03df029400041e7a0d644c40f7856d03cd07be0f7804b009e06f44188fc70ade44f20f7d147014a103489881e7805a064e0fc819283cb107421041e387460dfc1aa41e19db2078420e8c2083c3149459e8f7c83af388c13d8de883ab0ad4017814b0925073e74d84151d9d039622084290c42039429c41b184ea2f520b7c1b102dd072e242811916e9059e7cd91c525aa42248ae804f08822a4422a857104d21bac21d859b0b2a3c440b390951e1e04142568f0d0bf60c2418a838b039606dc1f58f4906a6075a0bac3f308be05d20dac3fd03b905d62468bf10959)))) (q (q (q (ReplayFast.packedGroup 6 0x2433587131fb60772073d09701ca4f1c78682a126690396022800509220384030811d0a92244c4a385131275012e0c680450286061c096801b099e014418583170636012c0e080c70226039407390f70915039e15680af278e4cd434a401b826e050c0288019008a006c0c3818d025a183c0a28155088e24bc0a080e7008a04b40028723055a02bc0aa844702f24b541e68045000a0474436886910ce15241b0816110e61c4c2ac4155808a00140708061023a15244364145855a02bc22682a50cca0a9c07388eb079a0b5a00dc14300a20ab40578045003607040a2844d054a19948bb9211054e0cc447581152086052629b834109490516267801b038201440a2844702f2013c22383770daa10aa0a2c0190382050c0288045000a37540708061023a1524436813306861afa00dc4cf00a2006449789c30292005c00d917702ba01820a1c019014606cc1f08f45000206042ba8200826f02643e6818a821304242cb4115809a020c16c410b86160c5c0e087348213030430b40e583824b12066d2210aa502f6821873481734eb40dc4091838a0244152819c803300643378a90815702e4055891f0b9a252205cc94d124216ec4a540ab8b6a170448e4019833e04dc54880b900a21d2c9468019015602f433d86850e4203340a180a708820cc4022800502aa042a066c441014e06cc04882c70d86042205ec441014e039c0bc8a91006e02e4190805101560cc400c81370e964a340228005019a0554085889307b6004405e91b50e4e1af408440bd888202e40228005251a01443a58137003202ac0538331019a055408581b31126005c2a383db017a039426c8011066a07ac0a2870925521acc1fa40bd836602f410187271e2e0ee2085c5470afa1e5c3988413021636443669394821704542a38731147a104c085885d10be126c2118d8c82ab011400281cd0afa10742a380a702aa4ddc7544155814e11041988045000a4d942614143808a04063978004819b02ac022800500a21cba055c0510882029c0738179015500660288441014e039c0bc80190157129c9e6401980a204dc22080a702f216cc0a18019015607342be845681570cc40558ca502fa365a055c0ab02fa0552055c1e1090a15f46d48db10a7a1a8200cc13700a2011400280a701721d2c2208331019a104c5488441014e05e42d98137006e039c94680b916523a847568d971d560c8414b889301560f6c056801700220064683817f236a04040b98f170b9503360f081cd082615f4750850d02da03320a1c04502d6001209bc0510882029c073928d02f216649de813702b6050a0b5c4131d5d056e0279145081105562088cc2828701140028413083a3aaa09bc0a719ca137405c80510e960114002834b0192130c397834b000a1cc42098d91023a0d2c43a876f0259043602280c882171cc49b28947023a364a073c04b03820232072c14d021a4d6205cc0a708820a840e1809081531674131409780a2197202dc11d10d10106015809b1e5e010402f81a700560d6c03e8fcf045d00ae02f802b0152025c02d810a815303940964097812e017c02083c4812f00ac05080050e4a017c01580a1000a025c054841d196902a602f802b0142001402d812d0082069415f855508e202a4483856b08a6499c485890d083a312c66187630e09025e050871d0009016e08e811b18590106015919b000a016c02080970f0101068cd800500b600ac02f82cf00a2010406984d50b7a1eec0e2814d0896043409b811d0aaa02e423684710286112c0e284d51f660b3c2c385ef01ce167461c91d5082a09aa05cc2cf0082034c3dd927700be016c0d681c509aa05341bf838308960434028865d233604b42de81430b0e19f449c892b01721d742b586248287025c02080d300a20fdc1f98f6f0022442c4c7413798a631440aa82712112313a02dc09b02b500ae02f805b00a2466c002802b0826025c25a8d7280b7016c085c0e50009017620a8cd480b7017c015805b083a369a02dc02b00be1b041e7805b00ba029c06dc34b0e590176010805f19a242f409b405b80be12d2015c0750896017c02d855502da00ac0d280e5000a04b408e80dd00ba24240d7804f1e1a4574201851d085a16f202ec16d0aaa017c02a8021023a1ccc8a78413025a050c3d9886112121f44406856b08a6242c02e8cef2652341a02ec55508e204ec277876b0f2500ae02d816d0aaa01d402f80510082466c06980050906047406e8733229e104c1cd87b10f661ea43de87f5101a025c0859277035a0d6c20e80db08e2017425e84ef12fe1d9c01583c281b733bc13a8ce880b7016c8cd80970d9d016e03a805f0d82069406d811900b6050e02280a721ad016e02d8aff1efa3e1202dc05b01cb00cc41a405b800a10742258b390d9e013c20182870eca016a06dcaa71efa1dfc00240d389aa16f40e2844b226a14e4072856b075e409a05cc91112620744495404189aa01040a181c50552112c04b85bd01ca042c0a6835524ee06242f585ed219e014416781df007e402433e83f4812f457402780b880db29fc7e24041838a112c049801724ee050c048809b00960044786806d00be01040d680970cfd01062259025038a024c00b927703c6053c0a1809101360104036919b000a034c867805109aa3ecc167805f26b60d3c0968735031e) (ReplayFast.packedGroup 6 0x4ba000c0010882029c825801a8003000c02f801d00361c04000801900ea0bb49d68045001a04b405c844b055a02bc4f590d927ce0fd41f9801301de17dc78784d100f2075c31c836c804f1d4c075400d80361c0400180b90896000415680af13d636fa001c00d088e009c02380490856000c8ae4049a5aa006c3808001055a02bc29484cd09964f1c6da8516808f4714006400380361c0400193bd085a0b0a013c00d0146111c8e2915d1e8624bc2948406803b422400dc049003a006c02f802701ea006200dc04900360434212401b8036012400c8075021a042200dc045009200641528075008e012403d81b90036012401386350031007600e8049004e006403d82830815007602880a3125e0ab402480af1f460c2c554804f088e142c00c8027086a012c215852908120fb400e803f0c69012e223817900950146024804500a200143918045000a0064010815280a3000c024804505b9012e9de815a8093009c0788019008a001403d841d0506387a013c02701e204342cb4035888215942648126804f0114278402587f222f417c89a480330064053834b26fa011417a401b855a02bc5084019a6fa01140244009861643aa001c00300323864006400380de0094267937d0032009c15680af000606a484c80568007013c00482a5131e0ab400c80af25aa111c08580250d063e6c2678027000601142c0812d20021fdc9248494801300947cd937d0006006402280050ce200240df808500a21604096801b0a8e046c4a14025803204e400c802726fa000c025853b004a00d2025d37d0032009c307800300ee012c14b85c48097006400180270c1e4df40398077009614d439383bf010e0654322858314360b4452340878032009c0ab40778032009c9be86030faa157a039c02700061c9c00c860f00ee01cc2ab85410df2437203bc003003214ec01a844b012101ce00c80030b06006400180270c1e14d485b404b852e1762013c0270096026493581891fa1012e03980190096041a039c0270032012c90a81c9004e006402592150b9e00b430185e1000617140ca864500e60a94027898f1e1a06bc15680af089a4b5408583e7008a001409e803f048a4dcc273869507a20bc494a84612496164c35885890de6428403b87cf104217d203bc5d90b8a149c2a792d5089a488477a8545029e021a013c019004e1f34000402780ee071400c80730096000c01385812362000203bc077003201cc0258003278e24bc04c85c5004e01442938581016901de02580190b56041a039c04b00320114002817d1c321982025c04b05c60064006804b054a00640168003008a00140278f0d131e06bc04f807700e60ab405782a5089a4b54085804f131e011418f812311b101ce00c80030afe011409680730c8501de01a8021029e061403b87b30fa2203405e8541019a138205ec035017a3bd424985231faa122205ec4df0a2a3f54284409f8096063426782a5009e263c96a8019089a000c15680af010f1604341850280e7000c00c80730aae0a0c1d44073808a0064355856100ea24240b28648809701d40018019010e063402880730366027c3388009003602142c08547027e185c2f986cd009603e4522409f803201cc0d9808700a2000c3ac4073810e06344e1809f088e031c00184cf26b60064022807301460f548da8131066a0cfc920867105b501ce0288003003216048d88072813f021c0c689c3018e005c0018051099e4adc7a580750032023404980a3059216040a391b10012006c04285470e7d021e00c8000810b3f4c30c86390b2d01ee02280d680e700640708003008a00140288581026e0212004c0030032124c00484a880e3008403940098182155a001c0450032050c0018001054a0024023c00501f6107478681af008d01be00c800c808f14fc0ca811f084900261568019015e000c0008665054a23ac226810b028601442bd8045013249ac90a8c95054e04546ea81c3029202f2001c0190012133c0a182ad015e01140028f9b025a01ec001866b037a021c05c84fb0352011c42381630c1e08c418040038ffe0064022807b028601bc00484cf00a20ab40578005082606e4038800307ae063438b809f042e4adc78693c71386425c1a7829f01be031c19b845c80074df40018026810f002400c800f0cd63a040de80578c1e015c31d85ce80f700640a182ad015e168c070807b0bb202fc321866b1d02021a05fc4cf0352190a043c0ff0c7501be22684cf085617ac0a18019055a02bc33282a511d61a0c0858979005a01440378087017e000a043c02d009e3c341f3817b000501be00c804512f20122004c2ad003202bc0048665054a23ac226802d026e0114002868325661b2c00c80028013133c0a18051055a0064057800900de168c0708447009e10ac28285030e2e1c0c38784730d32162c98390ca80df00640288143026e133c0048e8b003615247cd804a80c342448e2404b808a001408e8027025a01bc0df401b82c21562004c01b099e01440258009010e018424690910d1e1a4c89d934c80c300640288143026e061c0c6860f00964714022812d000a12440708061023a152449d848506d209fc2054009809600640c680450286061c096801b026e133c02882ad015e0014073814d00263e348e280e100c2039408e85490d8a24ec24283810182)) (q (ReplayFast.packedGroup 6 0x2740024077812a0012021c043000901c600383ca80df046409d40278de6009a010c02103f901b60dd81fe80cf001c3274065888e032a030c4410d010176003815080b3196400c40518c960062027c04300c9012e02f808080831d3c05c403f800e16a201ec0070a3100e600384e68057001c26d4021a2fa052a00dc0070bb90066001801900ee01bc20e80bc8033000c017841d00dd004e2208f09018d001e00380bf1f3604e2003cf9b02724744009819b2182001c00c82130ad100668e880130336430400380190426102a00cd1d10026066c860800704fa084c30f40138c1e0f1c042828100c1004622580c0800f00440038413005d00460a580d6800f001c006c5d9096a01da003c41323a20012001d401000600140088007001a00ac20a8018801b00340018011000e2c5c064801880230334a0080070022022400f40118006001420e9401001a16740038cbf04ee31ea003c03d0006001420e800d000e167400180050026006a003c007000600140068441200a02bc01080cd00f6004408280388023004401cc0070006028c0029005019a01e40208183015500460038003000a4014066807b001a00842cd8595015e00440e68441208210ac3138f090bee43cc0b380508043000c002841d0006001400381d30095001e0088003000a0084067803d009e033403c808702ca045c7cc87b10f521ef402c8007202a11b41fa803f03a5004e0098038809f000c00280cf001a167420e801f04f6019a01ec0cd019e00f47cd806c807b00f4057801100060014006844102da104c06e805d035e013c8ae83f520d2024c23686b7085a3c4430d807112b6020a067c0cf1f36003400180cf019a034c143801f051e2cfc5a08a11007213c206fd13b0e26350a06dc4c913c5033e066800d019e034e2ce897c819f033c1478003000a10747698d1b0082060c76b40cf851e004400180050042003401e80cd167e3b4c5a0914d0826155439982870f663a9c1dd801f101a013c8348dbf162a11b451b914b1abd033600180c8800300040d040cb8002065a063c001145d030e00080c2818300040d540bf8002064a005c001001502f600087a08177000420040b9800205da05bc00101d102c6000895c8157000412740a980020bba053c0011fed02960008838814700047f9409f80022f6a04dc00126350266000910a8123000405d40878002399a042c0010655020e0008e6080ff0004067407b80022c0a03cc00119e901de000849880eb0004155407380020fa2037c001086501b60008e5a80cf000470540618002106202ec0011c91014e0008260808f000413340458002098a015c001190500660008c8a8023000400c80a500223cc40be8f2b1e5e003c02f922902be416c2bb81db026a20ec339401180320294001800500220d2c17a401980060014008801901361c7200ec06d0661006600180db0009000e0218e8d014200cc00180668023004400c8001014a017c02a800d08820d2c198801d0b3a02a434d9005114a3c3c25188aa803b02941a5841d0037104c0224019896a0042009c03f25aa4714916807e80230044052800100a500461a580010ee50036853939f07e60004015801b003a159422084c91f6200440528f93025a026c00c800500c20034131805d06260c1401b868b14c245d402385b700250176000805c801b11e42398565088204942648fb1002200647c9803f001a081c89f80d322ae020c0e380cb264d0186239812509923ec41238061007e1bd2030c001000a4014058805d93d6077a015c001003600742b2844109923ec49f38011013600648ae83f300721a2c8a081de803b000400c802b06de0fcc00e91db22163c32015c01b002202947c9812d0136006400282f500561cb400084130ee20474220841d098634140b2828b02de39c46a58677031a1bac4878eaa80573e4c080401b80223e4c04d802b00e60bd4008809b005601cc0528f93000a006c94f806100de05cc02e406f882a363200dcf93000a0084008809b005601cc052801b00de15242aa81ce803740247c980050042004404d802b00e6029400d806e80e70064220817506dd006e7c98005023a0044052812d003600647c983f300e62fc42d6401b8002098c00284531236107400d40738002098c2e3801f050e0142037c4131b1e1c446c6406182da05943694011a0121104008845880a3000434b4011800200447c9826300320d2c0309191000a0fcc037926700a101be000826300c200143c680518b721a32008c0011f26098c00c834b00c24644028801107e616e43c69266802300040288f93000a40141318019069601848c884410b6e00449fe877d05560c248ba86d9200615dc09680ab075a18f41ca4011800200641a580610b6e4644008804d07f645d41ce83070556227a030d3250b6601343be405180023e4c002900504c60d2c220801f02d201446c8811d10c604b408181332016400c79480ed066a3a74650816d0429014600c834b1d524644220805f0aee1bac751869f1d55012e00090050222399a024c04d046a1df2023c9191246127c48d400d86220032022c0011d4e0a3c724401d80c20fca00dc001000a401434640199e361bfc000900903bd004e08e811b19b50036000830504ce4baa001c00125a600cc02180b701423e4c930830d063a019477d821901c6) (ReplayFast.packedGroup 5 0x6430783bb001e00bc02780730061007e003800f005a025c02e81a3225601cc43d40178006005c00d805f0099006e007800c802f000c3078007001e005c28580092112181c856859b0b2a009c20f8425032a00fc00f857502e20bac2108f0f106613ec00d4027800e002484486070b2a166c856860f005a005c2858027007600ac2ba8f0f0b86006c34585ad088e041201dd0890012009c022804300663e9c46283f4804f0c3418e80530f95006e01680190aea005402083bd00b2009c175801b00ae00fa013c9ff13f6280c502803b03ee12cc013405980821a9c00f8057a0821b340f88a1e807727ec3f48a0680570064212802b0be6094c31e824b1381005e22a80b50c1e005c00480150c0e142c016803b0b3a0fc488f841100320a1430f403b91c2140494c8191099a166c18286d70605005e22a800f0c1e065413f83e4801300243898017007601cc02f8015016a0136217804a8077005c01680090e261c1c3079249002a00641de80410e52285c50f87450ac21b3402f8424802f002422a401583ca0752004c01709e61c4c00a84410ef6189c03992490011005e2b28015801e030c30740098e261bfc40e86eb001e002427e87290175002602b803b0e26207437f86eb0c021c643838017009a005400490d301250056042809900290136375809d0b0201ec7804015a1be011c11280fd20a2174c00a820b00ea03dc06283190de9011e11a804680770134021916920460ccc02340098e261bfc300881d0dd6015c00b800f0bce455438c808f0126002402c860f013e02b458780830e5213e401d85d30052020404480b1145a16fc6c1403ba1f200ec087911f008e1e9447782b080b30dc402c80830ba643e408793bd008e16dc47782b100310026186887f001101660278076802f1dec003860f002e0dc42e98309066602149de90230b6e0f7c210405780ae016200bcf3f213e462c00b90a280af3fbc3bd805680b31c4c40e86ff0dd6028439480ad00b2018c05d40a18e26000c2c0409d8e52075403d93f28103027c06a80d119f501de00c828b010d01be294865a80b709cc307403d814a0cec02a4031805e0734003802900b5008e001803100320204146828904ee183c11d803d134248bc78c8b19073e105c03b8189004601bc23a408180623c6437880768063000c05f4005806202040024095809e021a048c441008601ec04681b300d74dbc03540898c4e0892043c02f0bb10216184830700e9020e220804300f6023a02ac0550255013e02a8090808f0154023404580aa0112002c04f000901ae0358004810304a400240338066001203dc0a1000900c6018800480f3))) (q (q (ReplayFast.packedGroup 4 0x1c012839f070e00bc1e081170c82013c465803d10dd0096004835b00fa00b40068015002e09d400c401f944a002200bc019000e171430280390bb2021c04a85cf0c820a6c08b88b510de021404c8054802b00241ad807d002a289400f4015801a0054004801707a600b402f800d25f6066438f86d9004a009c0f89363036e133426585ff00d2166c2ca8066804f00b402f800d002e4bec00481990e3e0f4c36c802508e611e480e8427085217a42f381ed00ce4a24034401f85fe006200bc01f0012066400b832c803f00240cc805f001a00b43f640178012003438f926701e60052006c02d00121c7c00b800d00be0cbc8c783dd0aea273c266879b00da1d32006c01f00120d6c03e800c803f005c0048019005e0d6c03e804f000e00c408e8029057621ba00bc00907b2005c00f8a2504a5007e1cf82710031005e00483d906b601f4017804f079200b400c8007023a00a443782af0572218c0538864801317c426e8009002e073400180070032003c307802f0776013c00f80270e9e00ac054811d005221cc437803b0f221e0c43888750d3a1b6c37e8845107e20dc425829d0742218c4328339008d00ee0e6802f000e00a408e800f009e037c4369091093a21aa015c017039a000c00c860f0776003c017804f0061009e00b81cd0006) (ReplayFast.packedGroup 3 0x197c01b80110e3e004c220866901064ff40638001014e0c742cc81b708fa01aa008c01500220184009c02f0595004600880090cbe01cc0098019005e17cc05b81d50b020e7c291829b0e62151c4f792451439004e26780430882004c1ae804901210056021800f001a002400a86690001005601780b28003002432f8441011a000400a8034801b000c00640158882002487d80db003a117c0ac400d81b200340438079001201fc2ba805f0cbe0194497844700de476c89d400d883a000c0ca4009800600241ad807d003200b40068015002e007c13a83a8803f0064012801f00e10096004835b00fa00b400680150032)) (q (ReplayFast.packedGroup 2 0x1e4004865f0136003c00680510012197c000804b008601e4005807f004200442428033000e048400c805f000a426482e859122ea440404588dd0c1e169413983e480230064007800d001200dc0dc80110b3a27b482e840b0d0e016a008c019050e187a000c00100f600bc00d40018012197c04d80430012) (ReplayFast.packedGroup 1 0x3000204e40114001804600640008003001e003413a83e48003107400088090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26160 : (runProg 6 (evenMask 217) (s26160,get4 s26160 0) p26160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h22 h36 h38 h44 h71 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z827,Z5634,Z827,Z827⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6852 u116 116),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7567 u85 85),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z4761 u8 8),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨(R u22 Z1104 22),Z6044,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z2166 u108 108),(R Z6970 u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2933 121),Z7722,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4905,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1358,(R Z6478 u116 116),Z1358,Z1358⟩,⟨(R Z2376 u102 102),Z7259,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3181⟩,⟨⟨Z701,Z5129,Z701,Z701⟩,⟨Z1530,Z6762,Z1530,Z1530⟩,⟨(R Z2486 u108 108),Z7438,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,Z5748,Z929,Z929⟩,⟨(R u37 Z1885 37),Z6877,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,(R Z7602 u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z386 71),(R Z4787 u8 8),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u71 Z1182 71),Z6092,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2230 44),(R Z7005 u116 116),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),Z7786,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z596,Z4948,Z596,Z596⟩,⟨(R u91 Z1393 91),(R Z6586 u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z7296,Z2415,Z2415⟩,Z3205⟩,⟨⟨Z717,Z5180,Z717,Z717⟩,⟨(R u27 Z1571 27),Z6781,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),Z7466,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u91 Z980 91),Z5839,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z6920,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨Z2868,Z7642,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),(R Z4846 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1233,Z6308,Z1233,Z1233⟩,⟨(R u37 Z2278 37),(R Z7032 u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7811,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z5037,Z647,Z647⟩,⟨(R u91 Z1429 91),(R Z6692 u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,(R Z7349 u116 116),Z2438,Z2438⟩,Z3247⟩,⟨⟨(R u71 Z761 71),Z5348,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1626,Z6801,Z1626,Z1626⟩,⟨Z2654,(R Z7499 u85 85),Z2654,Z2654⟩,Z3420⟩⟩,⟨⟨⟨Z184,(R Z4733 u8 8),Z184,Z184⟩,⟨(R Z1037 u116 116),Z5872,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2096 121),Z6947,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2889,(R Z7678 u116 116),Z2889,Z2889⟩⟩,⟨⟨Z488,(R Z4883 u8 8),Z488,Z488⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6398,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2342,Z7206,Z2342,Z2342⟩,(R u121 Z3132 121)⟩,⟨⟨Z680,Z5077,Z680,Z680⟩,⟨Z1504,(R Z6727 u116 116),Z1504,Z1504⟩,⟨(R u44 Z2454 44),(R Z7393 u116 116),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3274⟩,⟨⟨Z811,Z5405,Z811,Z811⟩,⟨Z1652,Z6823,Z1652,Z1652⟩,⟨(R u37 Z2710 37),Z7531,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3743,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z836 1),Z5659,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1817 u97 97),Z6857,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2806,(R Z7573 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u71 Z345 71),(R Z4766 u8 8),(R u71 Z345 71),(R u71 Z345 71)⟩,⟨(R u22 Z1108 22),Z6054,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2214,Z6977,Z2214,Z2214⟩,⟨(R u121 Z2937 121),(R Z7728 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4914,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z6492,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),Z7266,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3193⟩,⟨⟨Z705,Z5141,Z705,Z705⟩,⟨Z1542,Z6767,Z1542,Z1542⟩,⟨(R u121 Z2523 121),Z7443,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z5752,Z933,Z933⟩,⟨(R u101 Z1901 101),Z6881,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2855,(R (R Z7608 u85 85) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z390,(R Z4795 u8 8),Z390,Z390⟩,⟨(R u71 Z1194 71),Z6222,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z7011,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2973 121),(R Z7792 u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z608,Z4991,Z608,Z608⟩,⟨(R u27 Z1399 27),Z6600,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,Z7304,Z2421,Z2421⟩,Z3209⟩,⟨⟨Z721,Z5189,Z721,Z721⟩,⟨(R u91 Z1586 91),Z6787,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z7478,Z2632,Z2632⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z5849,Z1001,Z1001⟩,⟨(R u101 Z1998 101),Z6927,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2872,(R Z7656 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z450 65),(R Z4854 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1237,Z6338,Z1237,Z1237⟩,⟨(R u101 Z2304 101),Z7173,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7815,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),Z5042,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1455,Z6706,Z1455,Z1455⟩,⟨(R u44 Z2442 44),Z7364,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3260⟩,⟨⟨(R u71 Z770 71),Z5366,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1636,(R Z6807 u85 85),Z1636,Z1636⟩,⟨Z2658,Z7506,Z2658,Z2658⟩,Z3449⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4740 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1041 u116 116),Z5976,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2109 121),Z6953,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2899,(R Z7683 u116 116),Z2899,Z2899⟩⟩,⟨⟨Z495,(R Z4888 u8 8),Z495,Z495⟩,⟨Z1307,(R Z6416 u85 85),Z1307,Z1307⟩,⟨(R Z2351 u38 38),(R Z7218 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z684,Z5084,Z684,Z684⟩,⟨(R u22 Z1509 22),Z6748,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2465,(R Z7407 u116 116),Z2465,Z2465⟩,Z3278⟩,⟨⟨Z815,Z5414,Z815,Z815⟩,⟨Z1656,Z6828,Z1656,Z1656⟩,⟨(R u101 Z2734 101),Z7538,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z5677,Z883,Z883⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6861,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2827,(R Z7579 u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4775 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u22 Z1112 22),Z6068,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z2221 u108 108),Z6981,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2941 121),Z7771,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4928,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),Z6516,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z7270,Z2392,Z2392⟩,Z3197⟩,⟨⟨Z709,Z5163,Z709,Z709⟩,⟨(R Z1550 u86 86),Z6773,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2537 u97 97),(R Z7457 u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z945 27),Z5799,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1960 37),Z6905,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2860,(R Z7618 u85 85),Z2860,Z2860⟩⟩,⟨⟨Z394,(R Z4814 u8 8),Z394,Z394⟩,⟨Z1206,Z6248,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7015,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2977 121),Z7803,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z615 u108 108),Z5022,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1421 91),Z6618,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,(R Z7324 u85 85),Z2430,Z2430⟩,Z3219⟩,⟨⟨Z728,Z5199,Z728,Z728⟩,⟨(R u91 Z1596 91),Z6791,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),(R Z7485 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3891,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z5853,Z1016,Z1016⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6933 u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2876,(R Z7663 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z472,(R Z4858 u8 8),Z472,Z472⟩,⟨Z1247,Z6366,Z1247,Z1247⟩,⟨(R u101 Z2313 101),Z7190,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7836,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z672,Z5052,Z672,Z672⟩,⟨Z1483,Z6717,Z1483,Z1483⟩,⟨(R u44 Z2446 44),Z7372,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3265⟩,⟨⟨Z787,Z5386,Z787,Z787⟩,⟨Z1643,(R Z6813 u85 85),Z1643,Z1643⟩,⟨Z2662,Z7510,Z2662,Z2662⟩,Z3472⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4748 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u22 Z1096 22),Z5996,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u44 Z2130 44),(R Z6959 u85 85),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2906 u116 116),(R Z7701 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z500,(R Z4893 u8 8),Z500,Z500⟩,⟨Z1344,(R (R Z6434 u85 85) u116 116),Z1344,Z1344⟩,⟨Z2356,Z7230,Z2356,Z2356⟩,(R u121 Z3150 121)⟩,⟨⟨Z688,Z5111,Z688,Z688⟩,⟨(R u22 Z1514 22),Z6752,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2475,(R Z7420 u85 85),Z2475,Z2475⟩,Z3282⟩,⟨⟨Z819,Z5568,Z819,Z819⟩,⟨(R u98 Z1758 98),Z6834,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2753,Z7543,Z2753,Z2753⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z5735,Z913,Z913⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6872,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2836,(R Z7585 u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z382 71),(R Z4781 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1148,Z6080,Z1148,Z1148⟩,⟨(R u44 Z2226 44),(R Z6988 u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2945 121),Z7775,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4944,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1389 91),Z6530,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,Z7284,Z2406,Z2406⟩,Z3201⟩,⟨⟨Z713,Z5174,Z713,Z713⟩,⟨(R u27 Z1554 27),Z6777,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2577 98),Z7462,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3313⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3861,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z971 91),Z5819,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),(R Z6913 u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2864,(R (R Z7628 u85 85) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z398,(R Z4840 u8 8),Z398,Z398⟩,⟨(R u22 Z1214 22),Z6270,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u44 Z2242 44),(R Z7027 u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),Z7807,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z640,Z5027,Z640,Z640⟩,⟨(R u91 Z1425 91),(R Z6658 u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z7337,Z2434,Z2434⟩,Z3236⟩,⟨⟨(R u71 Z755 71),Z5294,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1614,Z6795,Z1614,Z1614⟩,⟨(R u36 Z2650 36),(R Z7493 u85 85),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3412⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4665,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1027,Z5865,Z1027,Z1027⟩,⟨(R (R Z2060 u100 100) u102 102),Z6940,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨Z2883,Z7673,Z2883,Z2883⟩⟩,⟨⟨Z482,(R Z4875 u8 8),Z482,Z482⟩,⟨Z1252,(R Z6386 u116 116),Z1252,Z1252⟩,⟨(R u101 Z2322 101),Z7196,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7845 u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z676,Z5066,Z676,Z676⟩,⟨(R Z1499 u85 85),Z6722,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2450,Z7376,Z2450,Z2450⟩,Z3270⟩,⟨⟨(R Z803 u8 8),Z5401,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1648,(R Z6817 u85 85),Z1648,Z1648⟩,⟨(R u36 Z2666 36),(R Z7518 u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R Z4755 u8 8),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u22 Z1100 22),(R Z6016 u116 116),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u98 Z2160 98),(R Z6965 u85 85),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2911 u116 116),Z7709,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z508,(R Z4900 u8 8),Z508,Z508⟩,⟨Z1354,Z6458,Z1354,Z1354⟩,⟨Z2367,Z7242,Z2367,Z2367⟩,Z3174⟩,⟨⟨Z694,Z5123,Z694,Z694⟩,⟨Z1519,Z6758,Z1519,Z1519⟩,⟨(R Z2482 u108 108),Z7429,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3290⟩,⟨⟨Z823,Z5599,Z823,Z823⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6838,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2781,(R Z7557 u116 116),Z2781,Z2781⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z828,Z5647,Z828,Z828⟩,⟨(R (R Z1813 u97 97) u100 100),Z6853,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7569 u85 85),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4762 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u22 Z1105 22),Z6046,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2170,Z6973,Z2170,Z2170⟩,⟨(R u121 Z2934 121),(R Z7723 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4908,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),(R Z6480 u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),Z7260,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3187⟩,⟨⟨Z702,Z5131,Z702,Z702⟩,⟨Z1536,Z6764,Z1536,Z1536⟩,⟨(R Z2487 u108 108),(R Z7440 u116 116),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z930 u86 86),Z5749,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6878 u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2852,(R Z7604 u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z387 71),(R Z4788 u8 8),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1183,Z6202,Z1183,Z1183⟩,⟨(R u44 (R u36 Z2231 36) 44),Z7006,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2950 57),(R Z7787 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z602,Z4949,Z602,Z602⟩,⟨(R u27 Z1395 27),(R Z6588 u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2417,Z7299,Z2417,Z2417⟩,Z3206⟩,⟨⟨Z718,Z5184,Z718,Z718⟩,⟨(R u91 Z1580 91),Z6782,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7467,Z2594,Z2594⟩,Z3326⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z982 91),Z5843,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),Z6921,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2869,Z7652,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z437 65),(R Z4847 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1234,Z6318,Z1234,Z1234⟩,⟨(R u37 Z2284 37),(R Z7033 u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7812 u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z650,Z5038,Z650,Z650⟩,⟨(R u91 Z1430 91),(R Z6693 u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2439,Z7350,Z2439,Z2439⟩,Z3257⟩,⟨⟨(R u71 Z764 71),Z5352,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1628,(R Z6802 u116 116),Z1628,Z1628⟩,⟨(R u36 Z2655 36),Z7501,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3441⟩⟩,⟨⟨⟨Z188,(R Z4735 u8 8),Z188,Z188⟩,⟨(R Z1038 u116 116),Z5954,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2100 121),Z6948,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2893,Z7679,Z2893,Z2893⟩⟩,⟨⟨Z489,(R Z4885 u8 8),Z489,Z489⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6402 u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2345,Z7207,Z2345,Z2345⟩,(R u121 Z3136 121)⟩,⟨⟨Z681,Z5081,Z681,Z681⟩,⟨(R u22 Z1505 22),Z6728,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2455,Z7396,Z2455,Z2455⟩,Z3275⟩,⟨⟨Z812,Z5408,Z812,Z812⟩,⟨Z1653,(R Z6825 u116 116),Z1653,Z1653⟩,⟨(R u37 Z2716 37),Z7534,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3745,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z859 65),Z5661,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6858,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2811,(R (R Z7574 u85 85) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4767 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u22 Z1109 22),Z6056,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z2217 u108 108),(R Z6978 u116 116),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2938 121),(R Z7729 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4917,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z6502,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z7267,Z2382,Z2382⟩,Z3194⟩,⟨⟨Z706,Z5144,Z706,Z706⟩,⟨(R Z1547 u86 86),Z6768,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2525 121),Z7453,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z934 u86 86),Z5789,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6901,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2856,(R Z7609 u85 85),Z2856,Z2856⟩⟩,⟨⟨Z391,(R Z4796 u8 8),Z391,Z391⟩,⟨(R Z1196 u85 85),Z6224,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2235 44),(R Z7012 u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),(R Z7793 u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z612,Z5003,Z612,Z612⟩,⟨(R u27 Z1401 27),Z6612,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,Z7312,Z2424,Z2424⟩,Z3210⟩,⟨⟨Z722,Z5190,Z722,Z722⟩,⟨(R u91 Z1590 91),Z6788,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z7482,Z2639,Z2639⟩,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z5850,Z1002,Z1002⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6928 u116 116),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2873,Z7657,Z2873,Z2873⟩⟩,⟨⟨Z455,(R Z4855 u8 8),Z455,Z455⟩,⟨Z1244,Z6340,Z1244,Z1244⟩,⟨(R u101 Z2307 101),Z7177,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,Z7816,Z3052,Z3052⟩⟩,⟨⟨(R Z669 u69 69),Z5043,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1469,Z6714,Z1469,Z1469⟩,⟨Z2443,(R Z7366 u116 116),Z2443,Z2443⟩,Z3262⟩,⟨⟨Z773,Z5369,Z773,Z773⟩,⟨Z1640,(R Z6809 u85 85),Z1640,Z1640⟩,⟨(R u36 Z2659 36),Z7507,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3458⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4743 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u22 Z1044 22),(R Z5978 u85 85),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R Z2112 u97 97),(R Z6955 u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2900,(R Z7684 u116 116),Z2900,Z2900⟩⟩,⟨⟨Z497,(R Z4889 u8 8),Z497,Z497⟩,⟨Z1324,(R Z6418 u85 85),Z1324,Z1324⟩,⟨(R Z2353 u38 38),(R Z7219 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z685,Z5085,Z685,Z685⟩,⟨Z1510,Z6749,Z1510,Z1510⟩,⟨Z2469,Z7409,Z2469,Z2469⟩,Z3279⟩,⟨⟨Z816,Z5415,Z816,Z816⟩,⟨Z1657,Z6830,Z1657,Z1657⟩,⟨(R u101 Z2738 101),Z7540,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z894 22),Z5689,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6862,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2829,(R Z7580 u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4776 u8 8),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u22 Z1113 22),Z6070,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2222,Z6983,Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R Z7772 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,Z4930,Z560,Z560⟩,⟨(R u91 Z1385 91),(R Z6520 u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z7271,Z2401,Z2401⟩,Z3198⟩,⟨⟨Z710,Z5165,Z710,Z710⟩,⟨(R Z1551 u86 86),Z6774,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,Z7458,Z2541,Z2541⟩,Z3310⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3858,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z964 91),Z5811,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1961 37),Z6906,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2861,(R (R Z7619 u85 85) u116 116),Z2861,Z2861⟩⟩,⟨⟨Z395,(R Z4819 u8 8),Z395,Z395⟩,⟨Z1208,Z6252,Z1208,Z1208⟩,⟨(R u44 Z2239 44),Z7022,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),(R Z7804 u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z616 u108 108),Z5023,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),Z6622,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,(R Z7329 u85 85),Z2431,Z2431⟩,Z3221⟩,⟨⟨(R u71 Z752 71),Z5201,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1597 91),Z6792,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2645 u116 116),(R Z7489 u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5854,Z1018,Z1018⟩,⟨Z2057,Z6934,Z2057,Z2057⟩,⟨Z2877,Z7664,Z2877,Z2877⟩⟩,⟨⟨Z475,(R Z4868 u8 8),Z475,Z475⟩,⟨(R Z1249 u86 86),Z6368,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u101 Z2316 101),Z7191,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3100 u116 116),(R Z7837 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z673,Z5053,Z673,Z673⟩,⟨(R Z1494 u85 85),(R Z6718 u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2447 44),(R Z7373 u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3266⟩,⟨⟨Z789,Z5393,Z789,Z789⟩,⟨Z1644,(R (R Z6814 u85 85) u116 116),Z1644,Z1644⟩,⟨(R u36 Z2663 36),Z7513,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3475⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4749 u8 8),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u22 Z1097 22),Z5998,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u98 Z2148 98),(R Z6960 u85 85),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2907 u116 116),Z7703,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z501,(R Z4894 u8 8),Z501,Z501⟩,⟨Z1345,(R (R Z6436 u85 85) u116 116),Z1345,Z1345⟩,⟨Z2358,Z7232,Z2358,Z2358⟩,Z3158⟩,⟨⟨Z689,Z5112,Z689,Z689⟩,⟨(R u22 Z1515 22),Z6753,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2476,Z7425,Z2476,Z2476⟩,Z3283⟩,⟨⟨Z820,Z5587,Z820,Z820⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z6835 u116 116),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u22 Z2762 22),Z7544,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z918,Z5736,Z918,Z918⟩,⟨(R u36 Z1837 36),(R Z6874 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2839,(R Z7597 u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z383 71),(R Z4782 u8 8),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1152,(R Z6086 u116 116),Z1152,Z1152⟩,⟨(R u44 Z2227 44),Z6991,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2946,Z7782,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z580 44),Z4945,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1390 91),Z6532,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R Z7287 u116 116),Z2407,Z2407⟩,Z3202⟩,⟨⟨Z714,Z5175,Z714,Z714⟩,⟨(R u27 Z1559 27),Z6778,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),Z7463,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z973 91),Z5820,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1985 101),Z6914,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2865,Z7634,Z2865,Z2865⟩⟩,⟨⟨Z405,(R Z4842 u8 8),Z405,Z405⟩,⟨(R u22 Z1216 22),Z6272,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7028,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2982 121),(R Z7808 u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z642,Z5029,Z642,Z642⟩,⟨(R u91 Z1426 91),(R Z6660 u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,Z7338,Z2435,Z2435⟩,Z3240⟩,⟨⟨(R u71 Z758 71),Z5297,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1620,Z6797,Z1620,Z1620⟩,⟨Z2651,(R Z7495 u85 85),Z2651,Z2651⟩,Z3413⟩⟩,⟨⟨⟨Z173,Z4667,Z173,Z173⟩,⟨Z1029,Z5869,Z1029,Z1029⟩,⟨(R Z2061 u102 102),(R Z6942 u116 116),(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z2884,(R Z7674 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z483,(R Z4876 u8 8),Z483,Z483⟩,⟨(R Z1253 u86 86),(R Z6388 u116 116),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2325,(R Z7198 u116 116),Z2325,Z2325⟩,⟨(R u57 Z3106 57),(R Z7849 u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z677,Z5070,Z677,Z677⟩,⟨Z1500,Z6723,Z1500,Z1500⟩,⟨Z2451,Z7383,Z2451,Z2451⟩,Z3271⟩,⟨⟨Z807,Z5402,Z807,Z807⟩,⟨Z1649,Z6818,Z1649,Z1649⟩,⟨(R u36 Z2667 36),Z7519,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z4757 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u22 Z1101 22),Z6018,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u98 Z2161 98),(R (R Z6967 u85 85) u116 116),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2930 121),Z7711,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z510,(R Z4901 u8 8),Z510,Z510⟩,⟨Z1355,Z6462,Z1355,Z1355⟩,⟨Z2368,Z7246,Z2368,Z2368⟩,Z3178⟩,⟨⟨Z698,Z5124,Z698,Z698⟩,⟨(R u22 Z1520 22),Z6759,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2483 u108 108),(R Z7430 u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3292⟩,⟨⟨Z824,Z5604,Z824,Z824⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6848,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2784,(R Z7561 u116 116),Z2784,Z2784⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z829,Z5648,Z829,Z829⟩,⟨(R (R Z1814 u97 97) u100 100),Z6854,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7570 u85 85),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u71 Z334 71),(R Z4764 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u22 Z1106 22),(R Z6050 u85 85),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u44 Z2175 44),Z6974,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2935 121),Z7726,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4910,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),Z6482,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),(R Z7261 u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3188⟩,⟨⟨Z703,Z5135,Z703,Z703⟩,⟨Z1538,Z6765,Z1538,Z1538⟩,⟨(R u121 Z2516 121),Z7441,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z931 u86 86),Z5750,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1895 101),(R Z6879 u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2853,(R Z7606 u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z388 71),(R Z4791 u8 8),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨(R u71 Z1184 71),Z6204,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7008,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2952 57),Z7789,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z603,Z4951,Z603,Z603⟩,⟨(R u27 Z1397 27),Z6590,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,Z7301,Z2418,Z2418⟩,Z3207⟩,⟨⟨Z719,Z5187,Z719,Z719⟩,⟨(R u91 Z1584 91),Z6784,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,Z7474,Z2600,Z2600⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z5847,Z985,Z985⟩,⟨(R u101 Z1996 101),Z6924,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2870,Z7654,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),(R Z4848 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z6320,Z1235,Z1235⟩,⟨(R u37 Z2285 37),Z7034,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7813 u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z5039,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1446,(R Z6696 u116 116),Z1446,Z1446⟩,⟨(R u44 Z2440 44),Z7352,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3258⟩,⟨⟨(R u71 Z765 71),Z5354,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1629,Z6804,Z1629,Z1629⟩,⟨Z2656,Z7503,Z2656,Z2656⟩,Z3443⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4737 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1039 u116 116),Z5956,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2102 121),Z6950,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2894,Z7680,Z2894,Z2894⟩⟩,⟨⟨Z491,(R Z4886 u8 8),Z491,Z491⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6406 u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2348,(R Z7211 u116 116),Z2348,Z2348⟩,(R u121 Z3137 121)⟩,⟨⟨Z682,Z5082,Z682,Z682⟩,⟨Z1506,Z6729,Z1506,Z1506⟩,⟨Z2463,(R Z7398 u85 85),Z2463,Z2463⟩,Z3276⟩,⟨⟨Z813,Z5409,Z813,Z813⟩,⟨Z1654,Z6826,Z1654,Z1654⟩,⟨(R u101 Z2729 101),(R Z7535 u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3746,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z866 65),Z5674,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u36 Z1824 36),(R Z6859 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2815,(R Z7575 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4768 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u22 Z1110 22),Z6058,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z2219 u108 108),Z6979,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),Z7731,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4918,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),Z6512,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z7268 u116 116),Z2388,Z2388⟩,Z3195⟩,⟨⟨Z707,Z5158,Z707,Z707⟩,⟨(R Z1548 u86 86),Z6770,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2529 121),Z7455,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z935 u86 86),Z5790,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1958,Z6902,Z1958,Z1958⟩,⟨Z2857,(R Z7610 u85 85),Z2857,Z2857⟩⟩,⟨⟨Z392,(R Z4797 u8 8),Z392,Z392⟩,⟨Z1201,Z6236,Z1201,Z1201⟩,⟨(R u44 Z2236 44),Z7013,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),Z7795,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z613 u108 108),Z5010,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1403 27),(R Z6614 u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R Z7316 u116 116),Z2427,Z2427⟩,Z3211⟩,⟨⟨Z723,Z5191,Z723,Z723⟩,⟨(R u91 Z1591 91),(R Z6789 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2641 u116 116),(R Z7483 u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1005,Z5851,Z1005,Z1005⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6929,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2874,Z7661,Z2874,Z2874⟩⟩,⟨⟨Z459,(R Z4856 u8 8),Z459,Z459⟩,⟨Z1245,(R Z6350 u85 85),Z1245,Z1245⟩,⟨(R u101 Z2310 101),Z7180,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u44 Z3069 44),Z7817,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z670 u69 69),Z5047,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,Z6715,Z1470,Z1470⟩,⟨Z2444,Z7369,Z2444,Z2444⟩,Z3263⟩,⟨⟨Z777,Z5370,Z777,Z777⟩,⟨Z1641,(R Z6810 u85 85),Z1641,Z1641⟩,⟨Z2660,(R Z7508 u116 116),Z2660,Z2660⟩,Z3469⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z4744 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u22 Z1051 22),Z5982,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z2117,Z6956,Z2117,Z2117⟩,⟨Z2901,Z7685,Z2901,Z2901⟩⟩,⟨⟨Z498,(R Z4890 u8 8),Z498,Z498⟩,⟨Z1329,(R Z6420 u85 85),Z1329,Z1329⟩,⟨(R Z2354 u38 38),(R Z7224 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z686,Z5104,Z686,Z686⟩,⟨(R u22 Z1511 22),Z6750,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2470,(R Z7411 u85 85),Z2470,Z2470⟩,Z3280⟩,⟨⟨Z817,Z5417,Z817,Z817⟩,⟨Z1658,Z6831,Z1658,Z1658⟩,⟨(R u101 Z2740 101),Z7541,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z5703,Z898,Z898⟩,⟨(R u36 Z1828 36),(R Z6870 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2830,(R Z7582 u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z380 71),(R Z4777 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u22 Z1114 22),Z6072,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u44 Z2224 44),Z6984,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2943 121),Z7773,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4938,Z565,Z565⟩,⟨(R u91 Z1387 91),Z6522,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,Z7278,Z2403,Z2403⟩,Z3199⟩,⟨⟨Z711,Z5171,Z711,Z711⟩,⟨(R Z1552 u86 86),(R Z6775 u116 116),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u98 Z2573 98),Z7459,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),Z5813,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1969 37),Z6909,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2862,(R Z7620 u85 85),Z2862,Z2862⟩⟩,⟨⟨Z396,(R Z4822 u8 8),Z396,Z396⟩,⟨Z1210,Z6262,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z7023 u116 116),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2979 121),Z7805,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z617 u108 108),Z5025,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1423 91),Z6624,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z7334,Z2432,Z2432⟩,Z3233⟩,⟨⟨Z753,Z5282,Z753,Z753⟩,⟨(R u91 Z1598 91),(R Z6793 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,(R Z7490 u85 85),Z2648,Z2648⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,⟨Z1021,Z5857,Z1021,Z1021⟩,⟨(R (R Z2058 u100 100) u102 102),Z6935,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z2878,Z7665,Z2878,Z2878⟩⟩,⟨⟨Z478,(R Z4869 u8 8),Z478,Z478⟩,⟨(R Z1250 u86 86),Z6370,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u101 Z2317 101),Z7193,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3101 u108 108),(R Z7838 u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z674,Z5055,Z674,Z674⟩,⟨(R Z1495 u85 85),Z6719,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2448 44),Z7374,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3268⟩,⟨⟨(R Z799 u8 8),Z5399,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1646,(R Z6815 u85 85),Z1646,Z1646⟩,⟨(R u36 Z2664 36),Z7514,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3524⟩⟩,⟨⟨⟨Z247,(R Z4750 u8 8),Z247,Z247⟩,⟨(R u22 Z1098 22),Z6000,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2150,(R Z6962 u85 85),Z2150,Z2150⟩,⟨(R Z2908 u116 116),Z7704,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z506,(R Z4898 u8 8),Z506,Z506⟩,⟨Z1347,(R Z6438 u85 85),Z1347,Z1347⟩,⟨Z2362,(R Z7234 u116 116),Z2362,Z2362⟩,Z3172⟩,⟨⟨Z690,Z5115,Z690,Z690⟩,⟨(R u22 Z1517 22),Z6755,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2477,Z7426,Z2477,Z2477⟩,Z3284⟩,⟨⟨Z821,Z5594,Z821,Z821⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6836,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2774 u38 38),(R Z7553 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3789,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z924,Z5737,Z924,Z924⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6875,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2841,(R Z7599 u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u71 Z384 71),(R Z4783 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1173 u7 7),(R Z6088 u116 116),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7001,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2947 57),(R Z7783 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4946,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1391 91),Z6570,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,(R Z7288 u116 116),Z2409,Z2409⟩,Z3203⟩,⟨⟨Z715,Z5176,Z715,Z715⟩,⟨(R u27 Z1565 27),Z6779,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2586 98),(R Z7464 u116 116),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3315⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3868,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z977 91),Z5822,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1986 101),Z6917,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2866,(R Z7639 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z406,(R Z4843 u8 8),Z406,Z406⟩,⟨Z1219,Z6276,Z1219,Z1219⟩,⟨(R u44 Z2246 44),Z7030,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7809,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z643,Z5033,Z643,Z643⟩,⟨(R u91 Z1427 91),Z6688,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2436 44),(R Z7339 u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3245⟩,⟨⟨(R u71 Z759 71),Z5337,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1621,Z6798,Z1621,Z1621⟩,⟨Z2652,(R (R Z7497 u85 85) u116 116),Z2652,Z2652⟩,Z3415⟩⟩,⟨⟨⟨Z175,Z4669,Z175,Z175⟩,⟨Z1032,Z5870,Z1032,Z1032⟩,⟨(R (R Z2063 u100 100) u102 102),Z6943,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨Z2887,Z7675,Z2887,Z2887⟩⟩,⟨⟨Z484,(R Z4878 u8 8),Z484,Z484⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6390,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z7199,Z2329,Z2329⟩,⟨(R u57 Z3112 57),(R Z7850 u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z678,Z5072,Z678,Z678⟩,⟨Z1501,Z6725,Z1501,Z1501⟩,⟨(R u44 Z2452 44),(R Z7384 u116 116),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3272⟩,⟨⟨Z809,Z5403,Z809,Z809⟩,⟨Z1650,Z6820,Z1650,Z1650⟩,⟨Z2700,Z7520,Z2700,Z2700⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z4759 u8 8),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨(R u22 Z1102 22),Z6038,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2162,(R Z6968 u85 85),Z2162,Z2162⟩,⟨(R u121 Z2931 121),(R Z7719 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z511,(R Z4902 u8 8),Z511,Z511⟩,⟨Z1356,Z6464,Z1356,Z1356⟩,⟨Z2371,Z7247,Z2371,Z2371⟩,Z3179⟩,⟨⟨Z699,Z5125,Z699,Z699⟩,⟨Z1527,(R Z6760 u116 116),Z1527,Z1527⟩,⟨(R Z2484 u108 108),Z7431,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3293⟩,⟨⟨Z825,Z5606,Z825,Z825⟩,⟨Z1765,Z6850,Z1765,Z1765⟩,⟨Z2790,(R Z7562 u116 116),Z2790,Z2790⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z830,Z5649,Z830,Z830⟩,⟨(R (R Z1815 u97 97) u100 100),Z6855,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7572 u85 85),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u71 Z335 71),(R Z4765 u8 8),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u22 Z1107 22),(R Z6052 u85 85),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2207,Z6976,Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z7727 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4912,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z6490,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z7264,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3192⟩,⟨⟨Z704,Z5139,Z704,Z704⟩,⟨Z1539,(R Z6766 u85 85),Z1539,Z1539⟩,⟨(R u121 Z2519 121),Z7442,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u86 86),Z5751,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1896 101),(R Z6880 u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2854,(R Z7607 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z389 71),(R Z4794 u8 8),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u71 Z1193 71),Z6212,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u44 Z2233 44),Z7010,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2953 57),(R Z7791 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z605,Z4980,Z605,Z605⟩,⟨(R u27 Z1398 27),Z6592,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,(R Z7303 u116 116),Z2420,Z2420⟩,Z3208⟩,⟨⟨Z720,Z5188,Z720,Z720⟩,⟨(R u91 Z1585 91),Z6785,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2619,(R Z7475 u116 116),Z2619,Z2619⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5848,Z989,Z989⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6926,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2871,Z7655,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z443 65),(R Z4852 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1236,Z6328,Z1236,Z1236⟩,⟨(R u37 Z2291 37),Z7035,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7814 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),Z5041,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1447,(R Z6700 u116 116),Z1447,Z1447⟩,⟨(R u44 Z2441 44),Z7362,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3259⟩,⟨⟨(R u71 Z768 71),Z5356,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1635,(R Z6806 u85 85),Z1635,Z1635⟩,⟨(R u36 Z2657 36),Z7504,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3445⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4739 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1040 u116 116),Z5974,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2106 121),Z6951,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2895,(R Z7682 u116 116),Z2895,Z2895⟩⟩,⟨⟨Z492,(R Z4887 u8 8),Z492,Z492⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6414 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),(R Z7215 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z683,Z5083,Z683,Z683⟩,⟨(R u22 Z1508 22),Z6730,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2464,Z7403,Z2464,Z2464⟩,Z3277⟩,⟨⟨Z814,Z5412,Z814,Z814⟩,⟨Z1655,Z6827,Z1655,Z1655⟩,⟨(R u101 Z2732 101),Z7536,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3747,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z878 u85 85),Z5675,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u36 Z1825 36),Z6860,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2824,(R Z7576 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4770 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u22 Z1111 22),Z6060,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z2220 u108 108),Z6980,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2940 121),Z7770,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4920,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),Z6514,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z7269,Z2389,Z2389⟩,Z3196⟩,⟨⟨Z708,Z5159,Z708,Z708⟩,⟨Z1549,Z6771,Z1549,Z1549⟩,⟨(R u121 Z2532 121),Z7456,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z941 27),Z5793,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1959 37),(R Z6904 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2859,(R Z7611 u85 85),Z2859,Z2859⟩⟩,⟨⟨Z393,(R Z4798 u8 8),Z393,Z393⟩,⟨(R u22 Z1205 22),(R Z6244 u85 85),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z7014,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2976 121),Z7796,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z614 u108 108),Z5021,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1404 27),(R Z6616 u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2429,(R Z7320 u85 85),Z2429,Z2429⟩,Z3214⟩,⟨⟨Z724,Z5192,Z724,Z724⟩,⟨(R u91 Z1592 91),Z6790,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),(R Z7484 u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1008,Z5852,Z1008,Z1008⟩,⟨Z2011,Z6932,Z2011,Z2011⟩,⟨Z2875,Z7662,Z2875,Z2875⟩⟩,⟨⟨Z471,(R Z4857 u8 8),Z471,Z471⟩,⟨Z1246,Z6354,Z1246,Z1246⟩,⟨(R u101 Z2311 101),Z7182,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,(R Z7833 u116 116),Z3074,Z3074⟩⟩,⟨⟨Z671,Z5051,Z671,Z671⟩,⟨Z1476,Z6716,Z1476,Z1476⟩,⟨Z2445,Z7371,Z2445,Z2445⟩,Z3264⟩,⟨⟨Z783,Z5372,Z783,Z783⟩,⟨Z1642,(R Z6812 u85 85),Z1642,Z1642⟩,⟨(R u36 Z2661 36),Z7509,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3470⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4747 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1068,Z5994,Z1068,Z1068⟩,⟨(R u44 Z2129 44),Z6957,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2905,Z7697,Z2905,Z2905⟩⟩,⟨⟨Z499,(R Z4891 u8 8),Z499,Z499⟩,⟨Z1330,(R Z6432 u85 85),Z1330,Z1330⟩,⟨(R Z2355 u38 38),Z7229,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z687,Z5108,Z687,Z687⟩,⟨Z1513,(R Z6751 u85 85),Z1513,Z1513⟩,⟨Z2471,(R Z7415 u85 85),Z2471,Z2471⟩,Z3281⟩,⟨⟨Z818,Z5535,Z818,Z818⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6833,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2748 u85 85),(R Z7542 u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z5734,Z911,Z911⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6871,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2831,(R (R Z7584 u85 85) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z381 71),(R Z4780 u8 8),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u22 Z1115 22),Z6078,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6986,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2944 121),Z7774,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z576,Z4941,Z576,Z576⟩,⟨(R u91 Z1388 91),Z6524,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,(R Z7279 u116 116),Z2404,Z2404⟩,Z3200⟩,⟨⟨Z712,Z5173,Z712,Z712⟩,⟨Z1553,Z6776,Z1553,Z1553⟩,⟨Z2574,Z7460,Z2574,Z2574⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z970 91),Z5818,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1970 37),Z6911,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2863,(R (R Z7627 u85 85) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z397,(R Z4824 u8 8),Z397,Z397⟩,⟨(R u22 Z1212 22),Z6264,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7024,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2980 121),Z7806,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z5026,Z621,Z621⟩,⟨(R u91 Z1424 91),Z6626,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z7335,Z2433,Z2433⟩,Z3234⟩,⟨⟨Z754,Z5292,Z754,Z754⟩,⟨Z1606,Z6794,Z1606,Z1606⟩,⟨Z2649,(R Z7492 u85 85),Z2649,Z2649⟩,Z3380⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4659,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1026,Z5863,Z1026,Z1026⟩,⟨(R (R Z2059 u100 100) u102 102),Z6938,(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨Z2879,Z7666,Z2879,Z2879⟩⟩,⟨⟨Z481,(R Z4874 u8 8),Z481,Z481⟩,⟨(R Z1251 u86 86),Z6372,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u101 Z2320 101),Z7194,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7843 u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z675,Z5065,Z675,Z675⟩,⟨(R Z1498 u85 85),Z6720,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2449,Z7375,Z2449,Z2449⟩,Z3269⟩,⟨⟨(R Z801 u8 8),Z5400,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1647,(R Z6816 u85 85),Z1647,Z1647⟩,⟨Z2665,Z7516,Z2665,Z2665⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4752 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u22 Z1099 22),(R Z6014 u116 116),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u98 Z2152 98),(R Z6963 u85 85),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R Z2910 u116 116),(R Z7708 u116 116),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z507,(R Z4899 u8 8),Z507,Z507⟩,⟨Z1350,Z6450,Z1350,Z1350⟩,⟨Z2365,Z7235,Z2365,Z2365⟩,Z3173⟩,⟨⟨Z691,Z5116,Z691,Z691⟩,⟨(R u22 Z1518 22),Z6756,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2481,Z7428,Z2481,Z2481⟩,Z3288⟩,⟨⟨Z822,Z5596,Z822,Z822⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6837,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2780,Z7555,Z2780,Z2780⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z925,Z5747,Z925,Z925⟩,⟨(R u37 Z1879 37),Z6876,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2845,(R (R Z7601 u85 85) u116 116),Z2845,Z2845⟩⟩,⟨⟨(R u71 Z385 71),(R Z4785 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u71 Z1180 71),Z6090,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2229 44),Z7003,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2948 57),Z7784,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z592,Z4947,Z592,Z592⟩,⟨(R u91 Z1392 91),Z6572,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2412,(R Z7294 u85 85),Z2412,Z2412⟩,Z3204⟩,⟨⟨Z716,Z5177,Z716,Z716⟩,⟨(R u27 Z1566 27),(R Z6780 u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2587 98),Z7465,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3316⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3873,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z979 91),Z5836,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1987 101),(R Z6919 u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2867,Z7640,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z411 1),(R Z4845 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1232,(R Z6280 u116 116),Z1232,Z1232⟩,⟨Z2276,(R Z7031 u116 116),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7810,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z645,Z5035,Z645,Z645⟩,⟨(R u91 Z1428 91),(R Z6690 u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,Z7347,Z2437,Z2437⟩,Z3246⟩,⟨⟨Z760,Z5341,Z760,Z760⟩,⟨Z1622,Z6800,Z1622,Z1622⟩,⟨(R u36 Z2653 36),(R Z7498 u85 85),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3417⟩⟩,⟨⟨⟨Z181,Z4671,Z181,Z181⟩,⟨Z1036,Z5871,Z1036,Z1036⟩,⟨(R u121 Z2093 121),(R Z6946 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2888,Z7676,Z2888,Z2888⟩⟩,⟨⟨Z485,(R Z4882 u8 8),Z485,Z485⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6394,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,Z7200,Z2341,Z2341⟩,(R u57 Z3118 57)⟩,⟨⟨Z679,Z5074,Z679,Z679⟩,⟨(R u22 Z1502 22),Z6726,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u44 Z2453 44),(R Z7392 u116 116),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3273⟩,⟨⟨Z810,Z5404,Z810,Z810⟩,⟨Z1651,Z6821,Z1651,Z1651⟩,⟨(R u37 Z2703 37),Z7521,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3577⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z4760 u8 8),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,⟨(R u22 Z1103 22),Z6040,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u98 Z2163 98),(R Z6969 u85 85),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2932 121),Z7721,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4903 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,Z6472,Z1357,Z1357⟩,⟨Z2374,Z7257,Z2374,Z2374⟩,Z3180⟩,⟨⟨Z700,Z5127,Z700,Z700⟩,⟨Z1529,Z6761,Z1529,Z1529⟩,⟨Z2485,Z7432,Z2485,Z2485⟩,Z3294⟩,⟨⟨Z826,Z5621,Z826,Z826⟩,⟨Z1811,Z6851,Z1811,Z1811⟩,⟨(R Z2800 u102 102),(R Z7563 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26160 ok26160)
