import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s26827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961767116830) (lf 57349) (lf 57349)) (node (lf 12953428137) (lf 109962706288684) (lf 12953428137) (lf 12953428137)) (node (lf 1744981) (lf 990873288056143880) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 8781713109969049321492) (lf 8523849851) (lf 8523849851))) (node (node (lf 5570207763) (lf 98965375418420) (lf 5570207763) (lf 5570207763)) (node (lf 8120639513) (lf 1144052857240010876) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 103358119657484) (lf 14967070875) (lf 14967070875)) (node (lf 70926889590849) (lf 108864268189756) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 102815008776339) (lf 139651399639166) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 417806) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 129749620490252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457325) (lf 999920069864292432) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414894044227608580) (lf 900825488791437336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007083520135) (lf 15973376110) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203773452463) (lf 990900775847247886) (lf 140203773452463) (lf 140203773452463)) (lf 3244397))) (node (node (node (lf 1597575) (lf 954855489308098600) (lf 1597575) (lf 1597575)) (node (lf 1532083) (lf 1080969475765305396) (lf 1532083) (lf 1532083)) (node (lf 14832803989) (lf 11006148616) (lf 14832803989) (lf 14832803989)) (node (lf 70926889492541) (lf 8781496940485470027802) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 83417800140907063963435012) (lf 963872584167505978) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001528610971) (lf 1117024664285020260) (lf 138001528610971) (lf 138001528610971)) (node (lf 995415378645057692) (lf 1062930883167813644) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 1157564758855909568) (lf 129755660517446) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 51131384569869) (lf 1026938372113596502) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 16577101844) (lf 17114325179) (lf 17114325179)) (node (lf 6913040425) (lf 891794094777597966) (lf 6913040425) (lf 6913040425)) (lf 3391803)) (node (node (lf 3154452519) (lf 810733701276532764) (lf 3154452519) (lf 3154452519)) (node (lf 1794253) (lf 1112510067527876678) (lf 1794253) (lf 1794253)) (node (lf 1007699) (lf 6051225691885624573972) (lf 1007699) (lf 1007699)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 837764098019508268) (lf 2483200005) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 131954818629690) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038103) (lf 882808885621522440) (lf 14967038103) (lf 14967038103)) (node (lf 139104664395965) (lf 8191345245313766752282) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237015) (lf 105562445185088) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1466376) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530088654) (lf 891802890870751244) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178765) (lf 8117459208518689669180) (lf 3178765) (lf 3178765))) (node (node (lf 52231030431759) (lf 136352529055840) (lf 52231030431759) (lf 52231030431759)) (node (lf 17248559293) (lf 84667764465690) (lf 17248559293) (lf 17248559293)) (node (lf 59930565189677) (lf 1153006175592333326) (lf 59930565189677) (lf 59930565189677)) (lf 3162439)) (node (node (lf 2751782921) (lf 1144000075715575836) (lf 2751782921) (lf 2751782921)) (node (lf 129757137707204) (lf 939622408) (lf 129757137707204) (lf 129757137707204)) (node (lf 8121131109) (lf 103364025614356) (lf 8121131109) (lf 8121131109)) (lf 109961364463640))) (node (node (node (lf 1188972293469052934) (lf 1135014320024813612) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466535) (lf 1144046259633373248) (lf 1466535) (lf 1466535)) (node (lf 136353804878024) (lf 120952453726216) (lf 136353804878024) (lf 136353804878024)) (node (lf 140204578824415) (lf 8781496945983028166692) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 31337759285257) (lf 117661167083606) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399599773) (lf 107764152565772) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 1071960072789655564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424537) (lf 9445723865418042146884) (lf 3424537) (lf 3424537))) (node (node (lf 1581213) (lf 1135033559263707238) (lf 1581213) (lf 1581213)) (node (lf 125908377247941) (lf 1153011673151234084) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590573) (lf 14898937870) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)) (node (node (lf 130304812884133) (lf 1144024267790204968) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580942) (lf 114696) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443547829) (lf 9445615752638705991700) (lf 16443547829) (lf 16443547829)) (lf 810733704162213916)))) (node (node (node (node (lf 155655) (lf 1116979578335592478) (lf 155655) (lf 155655)) (node (lf 1974445) (lf 1116987273641721900) (lf 1974445) (lf 1974445)) (node (lf 51132995510293) (lf 1153002877057400840) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599019) (lf 738675006653104154) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 1035926879670681652) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1144046260975550548) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294557) (lf 120952453185548) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304359002361) (lf 129754989428796) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8043618171440365453450) (lf 116561319559252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523358271) (lf 135802839924750) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820014244) (lf 1071977664975962124) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457327) (lf 1062971565098647632) (lf 3457327) (lf 3457327))) (node (node (lf 99517413531813) (lf 1134990677303361560) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 882808889044140092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855513644349823500462) (lf 1153030364848504846) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309935))) (node (node (node (lf 1335443) (lf 1026913083346157608) (lf 1335443) (lf 1335443)) (node (lf 33538661720085) (lf 131954818580532) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 999889283538255880) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224768237) (lf 8781532969282489057306) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 117110136283283) (lf 131954483085370) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126003273486450842) (lf 1144052859924365436) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135028616360984732) (lf 10334978060) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 3227907) (lf 15838576720) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 1135024763170685014) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371810785588751483038) (lf 81369229582356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1925227) (lf 1062930883167813646) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 3154436103) (lf 900822190524940316) (lf 3154436103) (lf 3154436103)) (node (lf 1794255) (lf 1112518863621029958) (lf 1794255) (lf 1794255)) (node (lf 2007251) (lf 693635711844433940) (lf 2007251) (lf 2007251)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 109964250415148) (lf 13221666949) (lf 13221666949)) (node (lf 417815) (lf 1135039059975962682) (lf 417815) (lf 417815)) (node (lf 122609976533143) (lf 891820483057057800) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345000124) (lf 8781650062872800903194) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893331) (lf 1035933476740448320) (lf 10268893331) (lf 10268893331)) (node (lf 35738221912093) (lf 135802974158856) (lf 35738221912093) (lf 35738221912093)) (node (lf 1144036915261587614) (lf 12616957964) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3293453) (lf 8117459212916736180292) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 139651063988320) (lf 14966579355) (lf 14966579355)) (node (lf 2105537) (lf 12013830180) (lf 2105537) (lf 2105537)) (node (lf 1639370194860933164) (lf 891802890870751246) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195211)) (node (node (lf 11342766245) (lf 1135039057962696732) (lf 11342766245) (lf 11342766245)) (node (lf 7449747535) (lf 98312) (lf 7449747535) (lf 7449747535)) (node (lf 8389566549) (lf 120956211920916) (lf 8389566549) (lf 8389566549)) (lf 107212585041944))) (node (node (node (lf 221195) (lf 954858787842981934) (lf 221195) (lf 221195)) (node (lf 2023615) (lf 16107765856) (lf 2023615) (lf 2023615)) (node (lf 136353670561944) (lf 999920069864292360) (lf 136353670561944) (lf 136353670561944)) (node (lf 9445881521099734106302) (lf 9445615761434799013924) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893333) (lf 13422559299) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472877) (lf 135804584968204) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693605) (lf 999906875724562444) (lf 7315693605) (lf 7315693605)) (node (lf 3162395) (lf 990900775847329862) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 136355549569144) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 13154803780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368015970476) (lf 882808885621522446) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195229)) (node (node (lf 1360147564766552102) (lf 6862999537914772619308) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 22549364817) (lf 120952453185544) (lf 22549364817) (lf 22549364817)) (node (lf 974951) (lf 8781541973183208931348) (lf 974951) (lf 974951)) (lf 878307490923020316)))) (node (node (node (node (lf 1106053) (lf 878296496611885096) (lf 1106053) (lf 1106053)) (node (lf 1974465) (lf 1144046258291195948) (lf 1974465) (lf 1974465)) (node (lf 14832804051) (lf 882790193923571720) (lf 14832804051) (lf 14832804051)) (node (lf 17114816731) (lf 107762474844186) (lf 17114816731) (lf 17114816731))) (node (node (lf 7748434236364146507923) (lf 1135006071473012788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 131956696973408) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 140746078404620) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358969537) (lf 120959433146436) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 33537051025429) (lf 1117009265149542484) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228243487) (lf 122057803939854) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 1153043558988234764) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506485) (lf 1153051255569743952) (lf 3506485) (lf 3506485))) (node (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490503876) (lf 1112497972765573188) (lf 13490503876) (lf 13490503876)) (node (lf 141303419363565) (lf 1062970465587003406) (lf 141303419363565) (lf 141303419363565)) (lf 3424627))) (node (node (node (lf 1089541) (lf 1116985075893731368) (lf 1089541) (lf 1089541)) (node (lf 93091568007182266614972436) (lf 131953475715124) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 13153894408) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 8707755000186771390490) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 117110136348821) (lf 1144016569262653498) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026797) (lf 16576004104) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701911) (lf 84667764260876) (lf 69825498701911) (lf 69825498701911)) (node (lf 3449251) (lf 129757136912476) (lf 3449251) (lf 3449251))) (node (node (lf 14832345237) (lf 125357412614240) (lf 14832345237) (lf 14832345237)) (node (lf 11806492703664705601592) (lf 1112510064172433428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255299691) (lf 10334978062) (lf 8255299691) (lf 8255299691)) (lf 3522881)) (node (node (lf 11342766215) (lf 1080969474154692636) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 135805524607056) (lf 1925315) (lf 1925315)) (node (lf 2056419) (lf 90169885884436) (lf 2056419) (lf 2056419)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 1026915282369413164) (lf 4764803079) (lf 4764803079)) (node (lf 974871) (lf 1144024269400817728) (lf 974871) (lf 974871)) (node (lf 14430150809) (lf 1071964470836232200) (lf 14430150809) (lf 14430150809)) (node (lf 2089087) (lf 108862657576996) (lf 2089087) (lf 2089087))) (node (node (lf 10671546515) (lf 1116998270033264704) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 135805524606984) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329681) (lf 14764703756) (lf 70925010329681) (lf 70925010329681)) (node (lf 3244303) (lf 990899676335702084) (lf 3244303) (lf 3244303))) (node (node (lf 10671595673) (lf 1117018065000661092) (lf 10671595673) (lf 10671595673)) (node (lf 1630403) (lf 891802894159364132) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 1062939679260966926) (lf 139104396091627) (lf 139104396091627)) (lf 3244369)) (node (node (lf 33538124849165) (lf 9372080982320913285148) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 5368807432) (lf 5302181903) (lf 5302181903)) (node (lf 16980582645) (lf 7305757411287486660628) (lf 16980582645) (lf 16980582645)) (lf 1116976279800709144))) (node (node (node (lf 1206988891270258698) (lf 131953073414190) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3825639465) (lf 131956697792612) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 1062971565098647560) (lf 8255168603) (lf 8255168603)) (node (lf 2105473) (lf 990882084149657636) (lf 2105473) (lf 2105473))) (node (node (lf 1515673) (lf 126457260105830) (lf 1515673) (lf 1515673)) (node (lf 139100905971869) (lf 130849870561292) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681093) (lf 108857020432396) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440927) (lf 1153030364848586822) (lf 3440927) (lf 3440927))) (node (node (lf 29140078370853) (lf 139654084452478) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504854511682) (lf 974928) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 69826438291503) (lf 1071960072789655566) (lf 69826438291503) (lf 69826438291503)) (lf 3318163)) (node (node (lf 11745468585) (lf 9297969755648862617644) (lf 11745468585) (lf 11745468585)) (node (lf 102157552558725185994768402) (lf 140746078404616) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023655) (lf 1062930883168305172) (lf 2023655) (lf 2023655)) (lf 107212853477404)))) (node (node (node (node (lf 1597573) (lf 864783496760524840) (lf 1597573) (lf 1597573)) (node (lf 483379) (lf 900822192135553076) (lf 483379) (lf 483379)) (node (lf 121510330785941) (lf 999883785980035080) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372081034554964132026) (lf 7231970438291049119770) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 29139004497941) (lf 864793392365174842) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091634) (lf 139654083887200) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492372788973043740) (lf 846758097832804364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956250817) (lf 140750642741316) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 51131384569883) (lf 1144030862913814612) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575599) (lf 140749501890574) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 738671705165299726) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424567) (lf 9445804943405474496604) (lf 3424567) (lf 3424567))) (node (node (lf 8412490009117514285188) (lf 9297933718055750565916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876635) (lf 1112519962998456388) (lf 876635) (lf 876635)) (node (lf 140753663541484) (lf 1071978764487606286) (lf 140753663541484) (lf 140753663541484)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 1144006673658003496) (lf 4630585349) (lf 4630585349)) (node (lf 134702859460757) (lf 1135039059573309492) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038163) (lf 14898937864) (lf 14967038163) (lf 14967038163)) (node (lf 141304224653501) (lf 999883785980477466) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7822230220957885309074) (lf 954868683447631936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504349) (lf 98416625664008) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 1071941381091704844) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178761) (lf 7305793462074738245692) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 16107266144) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 10335182874) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 84667764260878) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 15503515783) (lf 1080980469271134236) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478226382986) (lf 140746079264848) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1859763) (lf 738671708118220820) (lf 1859763) (lf 1859763)) (lf 756688309610414104))) (node (node (node (lf 108862792450183) (lf 131954482970668) (lf 108862792450183) (lf 108862792450183)) (node (lf 1515687) (lf 1135012667535917120) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 999907975236206600) (lf 16711852233) (lf 16711852233)) (node (lf 141304358985967) (lf 129753378816036) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14429642887) (lf 1144019867797536832) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899516968988) (lf 417804) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6913024035) (lf 17180917772) (lf 6913024035) (lf 6913024035)) (node (lf 3227925) (lf 1153029265336959044) (lf 3227925) (lf 3227925))) (node (node (lf 12953313433) (lf 1144039662764933220) (lf 12953313433) (lf 12953313433)) (node (lf 1459212463387459588) (lf 990882085961695268) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132507057823917) (lf 13153894414) (lf 132507057823917) (lf 132507057823917)) (lf 3342675)) (node (node (lf 1351139265865949220) (lf 131954818400286) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 14966972615) (lf 130849265778696) (lf 14966972615) (lf 14966972615)) (node (lf 16980549861) (lf 8117450179329202356244) (lf 16980549861) (lf 16980549861)) (lf 756690508633669660))) (node (node (node (lf 9961593105863866925062) (lf 878307492533633076) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543129) (lf 136355549610104) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 81365202747404) (lf 16846135515) (lf 16846135515)) (node (lf 70927023808609) (lf 8781641061171104284708) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 85232590957989897477251082) (lf 136352864755832) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9298023808194401697948) (lf 135799618306062) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079461) (lf 1071965570347876364) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227941) (lf 9445723866517553774662) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414894044227608610) (lf 1144050657881211000) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118211393167559) (lf 14898937907) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507192058031) (lf 999906875724562446) (lf 132507192058031) (lf 132507192058031)) (lf 3178857)) (node (node (lf 1433769) (lf 9297996777246626889772) (lf 1433769) (lf 1433769)) (node (lf 14698602707) (lf 846758097832804360) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 8781641052375011262484) (lf 17249018101) (lf 17249018101)) (lf 1135014318951071772))))) (node (node (node (node (node (lf 155653) (lf 109964250300446) (lf 155653) (lf 155653)) (node (lf 16174653609) (lf 131954818514988) (lf 16174653609) (lf 16174653609)) (node (lf 51132995625029) (lf 999880487445102600) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615723) (lf 6936714446720102334490) (lf 8389615723) (lf 8389615723))) (node (node (lf 82814444134824463330082835) (lf 107214464090164) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 131955623198804) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 107756703039500) (lf 14698569883) (lf 14698569883)) (node (lf 70926889394241) (lf 12617121852) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6862900449933387776138) (lf 139651400097918) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 1466382) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 140746078945292) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359023) (lf 1062970465587003472) (lf 3359023) (lf 3359023))) (node (node (lf 99517145063587) (lf 1144024266716463128) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 17181892736) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773255855) (lf 999907975236206606) (lf 140203773255855) (lf 140203773255855)) (lf 3309933))) (node (node (node (lf 1204363) (lf 963862688562855976) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 9298023803242437673012) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 891802890870751240) (lf 16443416773) (lf 16443416773)) (node (lf 70926889361469) (lf 7305793443383040573466) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 83418980840616371454885892) (lf 102263910301754) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855787295844221082) (lf 1117024664419237990) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135028616763703452) (lf 1071938082556772364) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1157563659344281792) (lf 140750776959046) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10537361557) (lf 1035945571368353878) (lf 10537361557) (lf 10537361557)) (node (lf 12819226783) (lf 1112492471986126868) (lf 12819226783) (lf 12819226783)) (node (lf 8121016361) (lf 81369229328398) (lf 8121016361) (lf 8121016361)) (lf 3473723)) (node (node (lf 6912548903) (lf 1080962877084827676) (lf 6912548903) (lf 6912548903)) (node (lf 1925325) (lf 1112511167039520838) (lf 1925325) (lf 1925325)) (node (lf 111830139851395718072385586) (lf 6936669407425293664276) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539321))) (node (node (node (lf 4630683653) (lf 878304193461829676) (lf 4630683653) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 1135017069743407162) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430036119) (lf 990895278289027080) (lf 14430036119) (lf 14430036119)) (node (lf 139104127525053) (lf 8707854079378573721626) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2080579607) (lf 107215269396544) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977645) (lf 2023432) (lf 35738221977645) (lf 35738221977645)) (node (lf 1004422578034032798) (lf 90165322481676) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195149) (lf 8707854098070271393852) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777399830) (lf 138547794247776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 98416626106394) (lf 17248559293) (lf 17248559293)) (node (lf 68726792478765) (lf 11006148622) (lf 68726792478765) (lf 68726792478765)) (lf 3211591)) (node (node (lf 31338833158153) (lf 1080989265364287516) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 81365202731016) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 107762072190996) (lf 8121131093) (lf 8121131093)) (lf 109964250251288))) (node (node (node (lf 1188972293469052932) (lf 1144008872681259052) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1466519) (lf 131955624050772) (lf 1466519) (lf 1466519)) (node (lf 117661972889752) (lf 122052099571720) (lf 117661972889752) (lf 117661972889752)) (node (lf 140204578824383) (lf 882795692287361060) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1261038683667218452) (lf 117661167542358) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021021) (lf 135802839924748) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 891820483057057804) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 8781650085962545086532) (lf 3473689) (lf 3473689))) (node (node (lf 1581209) (lf 1135033563021803622) (lf 1581209) (lf 1581209)) (node (lf 117111747289221) (lf 12616958003) (lf 117111747289221) (lf 117111747289221)) (node (lf 9298240007368016167116) (lf 15838576654) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490135)) (node (node (lf 129754989961380) (lf 1080989266169593896) (lf 129754989961380) (lf 129754989961380)) (node (lf 184724396580942) (lf 103358119657480) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443416757) (lf 8117459186528457113620) (lf 16443416757) (lf 16443416757)) (lf 837755301926486044)))) (node (node (node (node (lf 286727) (lf 1134993976845107230) (lf 286727) (lf 286727)) (node (lf 1581225) (lf 1135001672419639340) (lf 1581225) (lf 1581225)) (node (lf 64327672045589) (lf 738675003700232200) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599003) (lf 8191093043734633545754) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403111059) (lf 131953476067380) (lf 10403111059) (lf 10403111059)) (node (lf 12953526441) (lf 131955757416534) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 122052099031052) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304359002353) (lf 140750105870396) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8043618172539877081226) (lf 1026937272601968724) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 135802974158862) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 1153042459476590604) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 1071978764487606352) (lf 3506479) (lf 3506479))) (node (node (lf 99517145063557) (lf 1080956280014962716) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 891816085010481203) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9372026984762365821102) (lf 120952453726222) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3482023))) (node (node (node (lf 1597587) (lf 1035920282600914984) (lf 1597587) (lf 1597587)) (node (lf 93089501971846011145191444) (lf 1135017069340753972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 1062939679260966920) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224768189) (lf 9445615755937240875034) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 99516339658901) (lf 1116994971498381370) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 98416223772692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 846761396367736844) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 15972810832) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230805) (lf 1135024766928781398) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 81371847065620) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 1071938082556772366) (lf 7449976939) (lf 7449976939)) (lf 3375425)) (node (node (lf 6912598055) (lf 837755299040804892) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 120952453726259) (lf 1925327) (lf 1925327)) (node (lf 2007219) (lf 8117261028144852451348) (lf 2007219) (lf 2007219)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 954857688331354156) (lf 13221798021) (lf 13221798021)) (node (lf 516119) (lf 954873085050912832) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 107757508788232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 9445804907121590779930) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671562903) (lf 1035935129564659776) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311917) (lf 5369126920) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 13153894412) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326221) (lf 8191246189211708604484) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 131956697292900) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 882803944261713956) (lf 565315) (lf 565315)) (node (lf 1639378441399517228) (lf 90165322481678) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3342667)) (node (node (lf 12416524453) (lf 1144046257217454108) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 103358119641096) (lf 5436465167) (lf 5436465167)) (node (lf 7852564533) (lf 129752305074196) (lf 7852564533) (lf 7852564533)) (lf 1026904287253135384))) (node (node (node (lf 1269899) (lf 963865987097739310) (lf 1269899) (lf 1269899)) (node (lf 9076653869361316282518) (lf 136352864600160) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 1062970465587003400) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 8191246171619522560036) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253527) (lf 13423370336) (lf 1253527) (lf 1253527)) (node (lf 139101174472861) (lf 129749620252684) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 1062957271447273484) (lf 7852564549) (lf 7852564549)) (node (lf 3195163) (lf 999907975236288582) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 138554572365948) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 13288128563) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298226494919463764140) (lf 891816085010481166) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277149)) (node (node (lf 16040452263) (lf 7084360466799689891884) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 122052099031048) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 9445624759837960749076) (lf 974935) (lf 974935)) (lf 109961632899100)))) (node (node (node (node (lf 1138821) (lf 783718703467708456) (lf 1138821) (lf 1138821)) (node (lf 1080969475363537064) (lf 1144024268192858158) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 14295916741) (lf 891797393312530440) (lf 14295916741) (lf 14295916741)) (node (lf 17114816699) (lf 108861986488346) (lf 17114816699) (lf 17114816699))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1117018059967332448) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 693635708220506124) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224751857) (lf 122058944790596) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 51129237069845) (lf 1117009268907638868) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 135805524606990) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 1153051255569743884) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522869) (lf 1153052355081388112) (lf 3522869) (lf 3522869))) (node (node (lf 125906229436549) (lf 900814493943431196) (lf 125906229436549) (lf 125906229436549)) (node (lf 745551) (lf 107764152664132) (lf 745551) (lf 745551)) (node (lf 16175194349) (lf 1071977664975962126) (lf 16175194349) (lf 16175194349)) (lf 3473779))) (node (node (node (lf 872488965) (lf 1116999921246863400) (lf 872488965) (lf 872488965)) (node (lf 103916265447589) (lf 1116991671688233012) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470535) (lf 13288128520) (lf 52232641470535) (lf 52232641470535)) (node (lf 141304224719085) (lf 8781541976481743814682) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117110136283269) (lf 1144021520219095098) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738222026781) (lf 98416222961672) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 990876586591076364) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 130856648556636) (lf 3514795) (lf 3514795))) (node (node (lf 14832607389) (lf 126453166162016) (lf 14832607389) (lf 14832607389)) (node (lf 1441222253865320508) (lf 1112511163684077588) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13355992209000642732130) (lf 846761396367736846) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3547567)) (node (node (lf 15503532199) (lf 131954818383900) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 130853897093200) (lf 1925339) (lf 1925339)) (node (lf 2056403) (lf 6936714443421567451156) (lf 2056403) (lf 2056403)) (lf 3441023))) (node (node (node (lf 4764852231) (lf 1026927928967725100) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123072213014) (lf 1080980471687053376) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 1153029265336860680) (lf 16711868617) (lf 16711868617)) (node (lf 70927023726687) (lf 11006509092) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14429642899) (lf 1116999922857476160) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 3422666764) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313297) (lf 14898937868) (lf 70925010313297) (lf 70925010313297)) (node (lf 3260687) (lf 999906875724660804) (lf 3260687) (lf 3260687))) (node (node (lf 1302685) (lf 1135032459752079460) (lf 1302685) (lf 1302685)) (node (lf 1728707) (lf 90167940087844) (lf 1728707) (lf 1728707)) (node (lf 139104127639781) (lf 1071946878649925646) (lf 139104127639781) (lf 139104127639781)) (lf 3260753)) (node (node (lf 59927477723173) (lf 900818892124225566) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 120952453169160) (lf 7449862223) (lf 7449862223)) (node (lf 16712114405) (lf 8117414150532183326740) (lf 16712114405) (lf 16712114405)) (lf 1134990678310223896))) (node (node (node (lf 9887652997285959254020) (lf 1135014320159031342) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825639449) (lf 1144039663100477540) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 1071978764487606280) (lf 6376087579) (lf 6376087579)) (node (lf 70927023841401) (lf 999889283538616356) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 32437673631771) (lf 126457260564582) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905906333) (lf 135805658841100) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 990900775847247884) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490079) (lf 8191345269503022563398) (lf 3490079) (lf 3490079))) (node (node (lf 55528357437477) (lf 1135043454868357240) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 2023504) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13503584176538450182222) (lf 891820483057057806) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3375457)) (node (node (lf 12953444525) (lf 7084387488397454164012) (lf 12953444525) (lf 12953444525)) (node (lf 14430150867) (lf 693635708220506120) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 1153002877057892372) (lf 2023639) (lf 2023639)) (lf 131951865454620)))) (node (node (node (node (lf 1138823) (lf 878307491728326696) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 1080966177230372916) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 1062934181702746120) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 7305757414586021543962) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 109963646165050) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 1144050653250650208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 882786895388639244) (lf 139103053766869) (lf 139103053766869)) (node (lf 1157564759124410608) (lf 13288210502) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 33537050976269) (lf 1144030866671910996) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 140754065293326) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720617126) (lf 9932275726) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473719) (lf 9445804944504986124382) (lf 3473719) (lf 3473719))) (node (node (lf 8412526037914533249156) (lf 6862999529118679597084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12175328519692063621130) (lf 1153057307447263300) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007733) (lf 1153043558988234766) (lf 1007733) (lf 1007733)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 1144021519011135528) (lf 1409392645) (lf 1409392645)) (node (lf 134702322458773) (lf 1144046258828066868) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134471) (lf 15838576648) (lf 14430134471) (lf 14430134471)) (node (lf 141304224522429) (lf 1062934181703188506) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7822230218758660702340) (lf 954870336271843392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 135800021008392) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 1153006175592333324) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211529) (lf 8117450201319434911804) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870927) (lf 16106913859) (lf 34636696870927) (lf 34636696870927)) (node (lf 17248559295) (lf 12013748250) (lf 17248559295) (lf 17248559295)) (node (lf 16040943843) (lf 990876586591076366) (lf 16040943843) (lf 16040943843)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 131951865102364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832738501) (lf 140754065293392) (lf 14832738501) (lf 14832738501)) (node (lf 9224480056518695862450) (lf 8117306064141126238228) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 774702708119928856))) (node (node (node (lf 9740061028098481635332) (lf 1116987274916986924) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1515671) (lf 1144019866924875840) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 1062958370958917640) (lf 14295834777) (lf 14295834777)) (node (lf 141304358887647) (lf 130852890460196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7895918115861830975622) (lf 1144021520621748288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187765) (lf 1466380) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 882808885621522444) (lf 15504023779) (lf 15504023779)) (node (lf 3277077) (lf 8191345268403510935620) (lf 3277077) (lf 3277077))) (node (node (lf 1581215) (lf 131956831969382) (lf 1581215) (lf 1581215)) (node (lf 1459221259480481796) (lf 999889285216452644) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091597) (lf 13288128526) (lf 139104396091597) (lf 139104396091597)) (lf 3391829)) (node (node (lf 12684992677) (lf 1144024267119116318) (lf 12684992677) (lf 12684992677)) (node (lf 16040714439) (lf 140746078388232) (lf 16040714439) (lf 16040714439)) (node (lf 16980549845) (lf 8191237155624174780436) (lf 16980549845) (lf 16980549845)) (lf 756690503801831452))) (node (node (node (lf 9961593105864873598986) (lf 109963243511860) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120705081) (lf 138554572865660) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 84664140283916) (lf 14832853147) (lf 14832853147)) (node (lf 70927023808577) (lf 8781713118765142343716) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 85232590957988797898440714) (lf 136352865214584) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9298023808194401632412) (lf 98416625664014) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497435301) (lf 1153030364848504844) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 8707863110767084290118) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 1144052853146370172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 14899142750) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735727) (lf 1062957271447273486) (lf 140203907735727) (lf 140203907735727)) (lf 3391851)) (node (node (lf 1581231) (lf 900825490133614636) (lf 1581231) (lf 1581231)) (node (lf 14430134419) (lf 882786895388639240) (lf 14430134419) (lf 14430134419)) (node (lf 16712114361) (lf 9445723839029763080212) (lf 16712114361) (lf 16712114361)) (lf 1144021518205829148))))) (node (node (node (node (node (lf 286725) (lf 86870747512862) (lf 286725) (lf 286725)) (node (lf 1581229) (lf 1144024268058640428) (lf 1581229) (lf 1581229)) (node (lf 51132995624981) (lf 1062930883167813640) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 7231862351899992031258) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 1026919680415924276) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 1135023662652194900) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 108856348885004) (lf 16846119067) (lf 16846119067)) (node (lf 70926620958785) (lf 120958896275516) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8043492070650799079562) (lf 963886877818667092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 103366105989134) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 999920069864292364) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408175) (lf 1071977664975962192) (lf 3408175) (lf 3408175))) (node (node (lf 125905424130211) (lf 131951596666904) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489772093634) (lf 882808885621522483) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372026984762366017742) (lf 1062958370958917646) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342701))) (node (node (node (lf 1335435) (lf 92368305651752) (lf 1335435) (lf 1335435)) (node (lf 1466515) (lf 954873084245606452) (lf 1466515) (lf 1466515)) (node (lf 14295802005) (lf 90165322481672) (lf 14295802005) (lf 14295802005)) (node (lf 68726792364093) (lf 882790194729222170) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516071190675) (lf 107214866743354) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004373065261234) (lf 1135043461646352504) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135028616763637916) (lf 1153002877057400844) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162371) (lf 14764703824) (lf 3162371) (lf 3162371))) (node (node (lf 12684861595) (lf 131955757768790) (lf 12684861595) (lf 12684861595)) (node (lf 17114325167) (lf 1112496870032703508) (lf 17114325167) (lf 17114325167)) (node (lf 8120999977) (lf 990873288056143886) (lf 8120999977) (lf 8120999977)) (lf 3522875)) (node (node (lf 3154436131) (lf 9297969746852769595420) (lf 3154436131) (lf 3154436131)) (node (lf 1679499) (lf 1062958370958917683) (lf 1679499) (lf 1679499)) (node (lf 2056437) (lf 7231817312605183361044) (lf 2056437) (lf 2056437)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 864785695783780396) (lf 4630814725) (lf 4630814725)) (node (lf 516153) (lf 1144024268998164538) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 1062952873400696840) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445872513900345131228) (lf 9445723842328297963546) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5838675991) (lf 1026926277485690944) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 135802302988296) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144036915530088606) (lf 1062939679260966924) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244301) (lf 8707863105269526151228) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 138551552344160) (lf 10671579287) (lf 10671579287)) (node (lf 1581241) (lf 84670381948954) (lf 1581241) (lf 1581241)) (node (lf 68726792429613) (lf 846766893925957646) (lf 68726792429613) (lf 68726792429613)) (lf 3227975)) (node (node (lf 2751766537) (lf 1080990364875931676) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 84664140267528) (lf 5436465223) (lf 5436465223)) (node (lf 8121131061) (lf 108861583835156) (lf 8121131061) (lf 8121131061)) (lf 963853892469833752))) (node (node (node (lf 106507) (lf 1144021519279570988) (lf 106507) (lf 106507)) (node (lf 1564839) (lf 1144030867007455316) (lf 1564839) (lf 1564839)) (node (lf 136353804877976) (lf 129749620490248) (lf 136353804877976) (lf 136353804877976)) (node (lf 140203773386943) (lf 8117450188125295378468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330428896601853558792) (lf 13422559243) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557138589) (lf 135802974158860) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806341) (lf 107757508788236) (lf 6778806341) (lf 6778806341)) (node (lf 3490073) (lf 9445732872617296904260) (lf 3490073) (lf 3490073))) (node (node (lf 105563720745112) (lf 1144040762276560998) (lf 105563720745112) (lf 105563720745112)) (node (lf 8412670172896167502018) (lf 12617932860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167084) (lf 15972810766) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539287)) (node (node (lf 1433647) (lf 1080990365681238056) (lf 1433647) (lf 1433647)) (node (lf 22549241934) (lf 107756703039496) (lf 22549241934) (lf 22549241934)) (node (lf 991351) (lf 8191246162823429537812) (lf 991351) (lf 991351)) (lf 878304192388087836)))) (node (node (node (node (lf 548899) (lf 1144001176099864606) (lf 548899) (lf 548899)) (node (lf 16174817449) (lf 1117024660526923820) (lf 16174817449) (lf 16174817449)) (node (lf 64327135043605) (lf 10334978056) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 8781388854094412939290) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 1116991672963498036) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 1135024762163822678) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 129749619949580) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304359002305) (lf 108864805060676) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1286173) (lf 1035944471856726100) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 120958292295694) (lf 4228341791) (lf 4228341791)) (node (lf 6913024071) (lf 1062971565098647564) (lf 6913024071) (lf 6913024071)) (node (lf 3375413) (lf 1153043558988234832) (lf 3375413) (lf 3375413))) (node (node (lf 125906229469349) (lf 6641602571436743295004) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 891816088298897468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762097385646) (lf 140746078945294) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3359091))) (node (node (node (lf 1597603) (lf 131952670761000) (lf 1597603) (lf 1597603)) (node (lf 93091568025198314593337380) (lf 1144024268595511348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1071946878649925640) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067180253) (lf 891797393983979546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117108525703317) (lf 1116999922454822970) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 98417297514532) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 882790193923571724) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326211) (lf 17180917840) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730843) (lf 1144031962425442390) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441187619047702584) (lf 135799618797588) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315742819) (lf 1153002877057400846) (lf 7315742819) (lf 7315742819)) (lf 3408193)) (node (node (lf 11342766243) (lf 9297996768450533867548) (lf 11342766243) (lf 11342766243)) (node (lf 1695883) (lf 120958292295760) (lf 1695883) (lf 1695883)) (node (lf 2056439) (lf 8707556838504631844884) (lf 2056439) (lf 2056439)) (lf 3359103))) (node (node (node (lf 1105927) (lf 94567328907308) (lf 1105927) (lf 1105927)) (node (lf 974911) (lf 131954818678848) (lf 974911) (lf 974911)) (node (lf 14430150857) (lf 990899676335603720) (lf 14430150857) (lf 14430150857)) (node (lf 9335178535360133824700) (lf 103365099356196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268893319) (lf 131954281373760) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 7986610184) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051153) (lf 13288128524) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162383) (lf 8781541999571487998020) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 131956697751652) (lf 14966841503) (lf 14966841503)) (node (lf 581699) (lf 1112496871106445348) (lf 581699) (lf 581699)) (node (lf 13429788191944845590572) (lf 990882084149297166) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178833)) (node (node (lf 101166412513444) (lf 9298275991627431346204) (lf 101166412513444) (lf 101166412513444)) (node (lf 6375989319) (lf 107756703023112) (lf 6375989319) (lf 6375989319)) (node (lf 7852433461) (lf 130851816718356) (lf 7852433461) (lf 7852433461)) (lf 1035911486507892760))) (node (node (node (lf 1206980094170578948) (lf 95666840535086) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515577) (lf 138551887888480) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 1071977664975962120) (lf 6376104027) (lf 6376104027)) (node (lf 9445881518900173848766) (lf 8707755005684329529380) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12416393365) (lf 125357748478052) (lf 12416393365) (lf 12416393365)) (node (lf 103915996946589) (lf 129750358917132) (lf 103915996946589) (lf 103915996946589)) (node (lf 6778560549) (lf 1071964470836232204) (lf 6778560549) (lf 6778560549)) (node (lf 3277083) (lf 1062958370958999622) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 138554572824700) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 655411) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007367613317292) (lf 990895278289027086) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342685)) (node (node (lf 16040583343) (lf 900818893063749676) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 129749619949576) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 990873288056635412) (lf 2040055) (lf 2040055)) (lf 109964250284060)))) (node (node (node (node (lf 1204357) (lf 810740301231980584) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 131953073061934) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 84667764260872) (lf 14295916693) (lf 14295916693)) (node (lf 16846250171) (lf 10335420442) (lf 16846250171) (lf 16846250171))) (node (node (lf 46730922074131) (lf 1144013270727770164) (lf 46730922074131) (lf 46730922074131)) (node (lf 9150449853405299277976) (lf 136355548954720) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839366271999406669852) (lf 738671705165299724) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224751809) (lf 129755526299716) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 33537051025421) (lf 1135023663659057236) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 130853897093134) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846534) (lf 1153052355081388044) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359031) (lf 8781650099156684619868) (lf 3359031) (lf 3359031))) (node (node (lf 6641602578041397330052) (lf 774704904257503260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876623) (lf 135802840023108) (lf 876623) (lf 876623)) (node (lf 17248952559) (lf 1153042459476590606) (lf 17248952559) (lf 17248952559)) (lf 3539315))) (node (node (node (lf 1409359877) (lf 1134999474403246120) (lf 1409359877) (lf 1409359877)) (node (lf 101716973625493) (lf 1135006070466150452) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 655368) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719037) (lf 9445624763136495632410) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6641530511650192507012) (lf 109964048818240) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723839311931) (lf 81371846574088) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 999883785980035084) (lf 69825498701855) (lf 69825498701855)) (node (lf 3547567) (lf 129757271130206) (lf 3547567) (lf 3547567))) (node (node (lf 121508719730837) (lf 126456924258400) (lf 121508719730837) (lf 121508719730837)) (node (lf 1441222253865320504) (lf 1071938083161489428) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040960235) (lf 882790193923571726) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 15503515811) (lf 1135017067730141212) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 135805658841168) (lf 1794187) (lf 1794187)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371)) (lf 3539327))) (node (node (node (lf 13355901063) (lf 1035922481624170540) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 131954281021504) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 108857020432392) (lf 14430052505) (lf 14430052505)) (node (lf 115457138711704186634747966) (lf 120957285662756) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671546503) (lf 1135012668542779456) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 7986069516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585337444088922204) (lf 15838576652) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3326223) (lf 1062957271447371844) (lf 3326223) (lf 3326223))) (node (node (lf 12953313437) (lf 1135032463510175844) (lf 12953313437) (lf 12953313437)) (node (lf 1859779) (lf 135800692539428) (lf 1859779) (lf 1859779)) (node (lf 139104396091621) (lf 1153011673150554126) (lf 139104396091621) (lf 139104396091621)) (lf 3293521)) (node (node (lf 59926403915789) (lf 1080962877219045406) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 122052099014664) (lf 6375989263) (lf 6375989263)) (node (lf 16712114389) (lf 7305793440084505690132) (lf 16712114389) (lf 16712114389)) (lf 1135014318682636312))) (node (node (node (lf 9961448981879698046982) (lf 837768496066019380) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120639541) (lf 131956832010342) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 1153043558988234760) (lf 14967087323) (lf 14967087323)) (node (lf 70927023841377) (lf 1071946878650286116) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 85231410240267290920763402) (lf 16107765899) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7084401006900703232156) (lf 140754065293324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 125909316706469) (lf 999907975236206604) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359011) (lf 8707854103567829532742) (lf 3359011) (lf 3359011))) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 14764703795) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503584176538181550126) (lf 107757508788238) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3490145)) (node (node (lf 1433773) (lf 900822191598682156) (lf 1433773) (lf 1433773)) (node (lf 14698586323) (lf 738671705165299720) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 8191345242015231868948) (lf 2039929) (lf 2039929)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 109962438205480) (lf 1204359) (lf 1204359)) (node (lf 417811) (lf 9297996781644673400884) (lf 417811) (lf 417811)) (node (lf 14832804037) (lf 1071941381091704840) (lf 14832804037) (lf 14832804037)) (node (lf 70926889607261) (lf 8117414153830718210074) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 46732801155093) (lf 109964250529850) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 1144052852273938528) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 81369229328396) (lf 139103053717661) (lf 139103053717661)) (node (lf 1157564759124410560) (lf 120959567364166) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 51129237020685) (lf 117657073090646) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 738671710735466516) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 846758097832804366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506487)) (node (node (lf 8412526040113556504708) (lf 7084360458003596869660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695949) (lf 108863664291910) (lf 1695949) (lf 1695949)) (node (lf 958547) (lf 1071986461069115406) (lf 958547) (lf 958547)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 1080969476167958586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 15972810760) (lf 14430134423) (lf 14430134423)) (node (lf 139104664527069) (lf 1071941381092147226) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7822230220957683957892) (lf 963875882702389312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33539064438813) (lf 98417296834568) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 11006148620) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227913) (lf 8781532987974186729532) (lf 3227913) (lf 3227913))) (node (node (lf 52228882915343) (lf 16107724896) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559225) (lf 846775146571595802) (lf 12953559225) (lf 12953559225)) (node (lf 16846282987) (lf 999883785980035086) (lf 16846282987) (lf 16846282987)) (lf 3293509)) (node (node (lf 1384489) (lf 1116978477548699676) (lf 1384489) (lf 1384489)) (node (lf 15906480325) (lf 1153057309057876060) (lf 15906480325) (lf 15906480325)) (node (lf 2007157) (lf 8191093040436098662420) (lf 2007157) (lf 2007157)) (lf 864774700667502616))) (node (node (node (lf 1188963496369373188) (lf 1116999921515298860) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023609) (lf 1117024661869101120) (lf 2023609) (lf 2023609)) (node (lf 16711852185) (lf 1071965570347876360) (lf 16711852185) (lf 16711852185)) (node (lf 141304358887615) (lf 7231970443788607258660) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1253401) (lf 116561655455828) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 974860) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772475619) (lf 891816085010481164) (lf 15772475619) (lf 15772475619)) (node (lf 3375385) (lf 8707854102468317904964) (lf 3375385) (lf 3375385))) (node (node (lf 1286297) (lf 1117019160754192486) (lf 1286297) (lf 1286297)) (node (lf 11953940565910645915652) (lf 1071946879254511652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 655374) (lf 139104396091565) (lf 139104396091565)) (lf 3359063)) (node (node (lf 15906218149) (lf 131951999320094) (lf 15906218149) (lf 15906218149)) (node (lf 16040845519) (lf 81365202747400) (lf 16040845519) (lf 16040845519)) (node (lf 16980549813) (lf 8707745989688981749780) (lf 16980549813) (lf 16980549813)) (lf 774704907143184412))) (node (node (node (lf 1204243) (lf 109964250480692) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 139654084493438) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 90162369511436) (lf 14967070931) (lf 14967070931)) (node (lf 70927023611969) (lf 9445804912619148918820) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 102815008792731) (lf 138551888011388) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298010295745849426076) (lf 135800021008398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134705543946405) (lf 120952453726220) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375405) (lf 8781650087062056714310) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 15839158380) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203773485231) (lf 1071964470836232206) (lf 140203773485231) (lf 140203773485231)) (lf 3178861)) (node (node (lf 16174817455) (lf 864785692898099244) (lf 16174817455) (lf 16174817455)) (node (lf 14698569875) (lf 891794094777597960) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 8781650059574266019860) (lf 17249018041) (lf 17249018041)) (lf 756691608145297438))))) (node (node (node (node (node (lf 548869) (lf 107212987695134) (lf 548869) (lf 548869)) (node (lf 16174817453) (lf 131952938844204) (lf 16174817453) (lf 16174817453)) (node (lf 46734814781461) (lf 1071938082556772360) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114833147) (lf 7305649328194964455450) (lf 17114833147) (lf 17114833147))) (node (node (lf 10403094675) (lf 1026927929504596020) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 1135039061720793172) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 5368823820) (lf 1810525) (lf 1810525)) (node (lf 14167680482238421467232) (lf 122058407919676) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 8043618172539944263818) (lf 116557561462868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592287) (lf 135802302988302) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 1062970465587003404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440943) (lf 1153042459476590672) (lf 3440943) (lf 3440943))) (node (node (lf 125906229436579) (lf 1116976278525444120) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 882808893070671932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372026984762366017710) (lf 1071965570347876366) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3285391))) (node (node (node (lf 1597579) (lf 107213658783784) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 109963243159604) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 990882084149297160) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672658288700) (lf 8191237158922709663770) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339626131) (lf 131953878720570) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150620029082) (lf 1144050660901109880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 738675003700232204) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195139) (lf 14898937936) (lf 3195139) (lf 3195139))) (node (node (lf 14832345243) (lf 1117010364661170262) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 891794094777851924) (lf 17114325151) (lf 17114325151)) (node (lf 197920146899044) (lf 999880487445102606) (lf 197920146899044) (lf 197920146899044)) (lf 3309885)) (node (node (lf 6912532515) (lf 7084387479601361141788) (lf 6912532515) (lf 6912532515)) (node (lf 1695939) (lf 1062958371697426502) (lf 1695939) (lf 1695939)) (node (lf 2007267) (lf 7305604288900155785236) (lf 2007267) (lf 2007267)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 878307491996762156) (lf 11074183301) (lf 11074183301)) (node (lf 466967) (lf 131953878368314) (lf 466967) (lf 466967)) (node (lf 118211661586583) (lf 1071960072789655560) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 8707863086577828479002) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838725143) (lf 1026927930309902400) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311925) (lf 108856349188104) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144036915530023070) (lf 1153011673150554124) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260685) (lf 891820483728162884) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 139647305891936) (lf 12819095707) (lf 12819095707)) (node (lf 17248559289) (lf 11006271524) (lf 17248559289) (lf 17248559289)) (node (lf 1639378441399517284) (lf 882795691481792526) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162443)) (node (node (lf 3825541129) (lf 1117024659453181980) (lf 3825541129) (lf 3825541129)) (node (lf 6376005711) (lf 90162369495048) (lf 6376005711) (lf 6376005711)) (node (lf 8389566565) (lf 9932767252) (lf 8389566565) (lf 8389566565)) (lf 83572212629528))) (node (node (node (lf 122891) (lf 109964250431534) (lf 122891) (lf 122891)) (node (lf 1564823) (lf 1144031966519083094) (lf 1564823) (lf 1564823)) (node (lf 136353804779672) (lf 140746078945288) (lf 136353804779672) (lf 136353804779672)) (node (lf 9445881521099734106334) (lf 8191237164420267802660) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261038683667218440) (lf 13422911584) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472885) (lf 16576544780) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693637) (lf 990899676335603724) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 9445804930211334963268) (lf 3522841) (lf 3522841))) (node (node (lf 10699552943005363372067) (lf 136355549110392) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 7822338331541218279556) (lf 16577429564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855504637150434525356) (lf 17180917774) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178845)) (node (node (lf 1360121175480778766) (lf 1117024660258488360) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 184724396580942) (lf 108856348885000) (lf 184724396580942) (lf 184724396580942)) (node (lf 1040503) (lf 8707754996888236507156) (lf 1040503) (lf 1040503)) (lf 864776894858919964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711504212951080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974441) (lf 1135039059036438572) (lf 1974441) (lf 1974441)) (node (lf 12544308438262509879316) (lf 846761396367736840) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114816747) (lf 103364428267546) (lf 17114816747) (lf 17114816747))) (node (node (lf 14161240211) (lf 1116999922052169780) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 9150621006130030886998) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 130849265795084) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358969585) (lf 13153992772) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15944730714125) (lf 131955623551060) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 135804450734094) (lf 8523341883) (lf 8523341883)) (node (lf 7449927751) (lf 1071978764487606284) (lf 7449927751) (lf 7449927751)) (node (lf 3391797) (lf 1071986461069115472) (lf 3391797) (lf 3391797))) (node (node (lf 125905424130181) (lf 6862963500321660567580) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512069) (lf 1112510066856788028) (lf 13490512069) (lf 13490512069)) (node (lf 9372022478413690945710) (lf 999920069864292366) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 131954482937896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 1080980470881746996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 12616957960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067180221) (lf 8191246166121964421146) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 117110136316053) (lf 1135009370007896122) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026805) (lf 16575987720) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034719) (lf 891797393312530444) (lf 53332690034719) (lf 53332690034719)) (node (lf 3416479) (lf 122060555403356) (lf 3416479) (lf 3416479))) (node (node (lf 12684861589) (lf 125353654517856) (lf 12684861589) (lf 12684861589)) (node (lf 11806492703664705601592) (lf 990890334245060628) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 738675003700232206) (lf 8255283307) (lf 8255283307)) (lf 3440961)) (node (node (lf 11745435815) (lf 900825489059872796) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 120954265763920) (lf 1794243) (lf 1794243)) (node (lf 2023603) (lf 9445426601454356086804) (lf 2023603) (lf 2023603)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 107213927219244) (lf 1006706695) (lf 1006706695)) (node (lf 974887) (lf 1117002671636545600) (lf 974887) (lf 974887)) (node (lf 16711868629) (lf 999906875724562440) (lf 16711868629) (lf 16711868629)) (node (lf 9445872510601273245884) (lf 107763145932836) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429659287) (lf 131954483134528) (lf 14429659287) (lf 14429659287)) (node (lf 33538661785629) (lf 129754385448968) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329693) (lf 655372) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211535) (lf 9445624786226239815748) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 1117018061242564708) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 891802890870874148) (lf 1614019) (lf 1614019)) (node (lf 1639378441399468076) (lf 999889283538255886) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3211601)) (node (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 108856348868616) (lf 7449731143) (lf 7449731143)) (node (lf 112434676557187076642734132) (lf 7231970434992514236436) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 131951597019160))) (node (node (node (lf 1206988890263601156) (lf 107214061436974) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362543157) (lf 139651399532640) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 1153042459476590600) (lf 6241869851) (lf 6241869851)) (node (lf 9408965512754617893054) (lf 8781541981979301953572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253525) (lf 125357748936804) (lf 1253525) (lf 1253525)) (node (lf 139100905971885) (lf 135805524606988) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 1153029265336860684) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359007) (lf 1071965570347958342) (lf 3359007) (lf 3359007))) (node (node (lf 55528088969251) (lf 139654083993726) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630279) (lf 1466448) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 999902477677985806) (lf 1957999) (lf 1957999)) (lf 3162463)) (node (node (lf 130854635823270) (lf 810742497369554988) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839151123) (lf 130849265795080) (lf 5839151123) (lf 5839151123)) (node (lf 2089207) (lf 999880487445594132) (lf 2089207) (lf 2089207)) (lf 85771235885084)))) (node (node (node (node (lf 1335429) (lf 837761898996252712) (lf 1335429) (lf 1335429)) (node (lf 434227) (lf 7084387492795500675124) (lf 434227) (lf 434227)) (node (lf 121510330785989) (lf 990876586591076360) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 120956614574106) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190509587) (lf 1144021519816441908) (lf 46731190509587) (lf 46731190509587)) (node (lf 11584834534455804051482) (lf 138554572243040) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12839492374438441861148) (lf 9932275724) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224686273) (lf 130855037943876) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 51129237069837) (lf 1135023667417153620) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575611) (lf 135805658841102) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 693635708220506126) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408183) (lf 8781713149551467921500) (lf 3408183) (lf 3408183))) (node (node (lf 8412526040113757855906) (lf 1080958479038251036) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 647179) (lf 1112510067393658948) (lf 647179) (lf 647179)) (node (lf 17248952557) (lf 1062971565098647566) (lf 17248952557) (lf 17248952557)) (lf 3195253))) (node (node (node (lf 2483101701) (lf 1135014319756378152) (lf 2483101701) (lf 2483101701)) (node (lf 103915996881045) (lf 1117024661063794740) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 14764703752) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224653533) (lf 990876586591518746) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7822122132367603810436) (lf 109964250579008) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064504365) (lf 135799618306056) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 1062934181702746124) (lf 52232909938719) (lf 52232909938719)) (node (lf 3383707) (lf 130856782774366) (lf 3383707) (lf 3383707))) (node (node (lf 990895282651873428) (lf 16106913803) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441222253865304120) (lf 1153057304226037780) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15906726115) (lf 891797393312530446) (lf 15906726115) (lf 15906726115)) (lf 3195205)) (node (node (lf 15503581351) (lf 1144024266984898588) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 140746078945331) (lf 1925259) (lf 1925259)) (node (lf 1859795) (lf 7305649324896429572116) (lf 1859795) (lf 1859795)) (lf 3309953))) (node (node (node (lf 13356032135) (lf 131952939196460) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 1116998268757999680) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 990900775847247880) (lf 16711868569) (lf 16711868569)) (node (lf 115457138711704186634616894) (lf 122056797306916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 95509714816837451367415836) (lf 16576004108) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6913040483) (lf 15972810764) (lf 6913040483) (lf 6913040483)) (node (lf 3391763) (lf 1071964470836330564) (lf 3391763) (lf 3391763))) (node (node (lf 1302681) (lf 1144039659006836836) (lf 1302681) (lf 1302681)) (node (lf 1613893) (lf 990882084149420068) (lf 1613893) (lf 1613893)) (node (lf 132507057823949) (lf 12616957966) (lf 132507057823949) (lf 132507057823949)) (lf 3342673)) (node (node (lf 59927477723149) (lf 900825489194090526) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 129749619933192) (lf 7449731087) (lf 7449731087)) (node (lf 16712114357) (lf 882786896194338836) (lf 16712114357) (lf 16712114357)) (lf 1143997877564981272))) (node (node (node (lf 9961593097067773902854) (lf 864790093830291508) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543145) (lf 1144040762612105318) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 1153052355081388040) (lf 14832853203) (lf 14832853203)) (node (lf 70927023841345) (lf 1153011673150914596) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 85232590831888008332066826) (lf 16107765955) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9298023808194401697964) (lf 98416222961678) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081079493) (lf 1062958370958917644) (lf 134706081079493) (lf 134706081079493)) (node (lf 3457315) (lf 8781641079862801956934) (lf 3457315) (lf 3457315))) (node (node (lf 55528894341157) (lf 1144050654123114616) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 14765416540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735783) (lf 990899676335603726) (lf 140203907735783) (lf 140203907735783)) (lf 3514795)) (node (node (lf 12953444521) (lf 1080966176693501996) (lf 12953444521) (lf 12953444521)) (node (lf 14295916691) (lf 9932275720) (lf 14295916691) (lf 14295916691)) (node (lf 13872528070710259515448) (lf 8707854076080038838292) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1116999920441557020)))) (node (node (node (node (lf 1335431) (lf 109964250382376) (lf 1335431) (lf 1335431)) (node (lf 1482931) (lf 864790090944610356) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 1153006175592333320) (lf 16443482325) (lf 16443482325)) (node (lf 70926889492573) (lf 8707709964190497603610) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 46732801187861) (lf 954865384912748602) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 1080990369707769956) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616763703500) (lf 990873288056143884) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 1157564759124345024) (lf 122059079008326) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 51131384569877) (lf 117660831187030) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325087) (lf 12013699092) (lf 12819325087) (lf 12819325087)) (node (lf 8121016421) (lf 882786895388639246) (lf 8121016421) (lf 8121016421)) (lf 3359035)) (node (node (lf 8412526040113757855876) (lf 900818891990007836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679555) (lf 135802974240838) (lf 1679555) (lf 1679555)) (node (lf 958515) (lf 1153052355081388046) (lf 958515) (lf 958515)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 878300894926897196) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 9298023806540972556346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038151) (lf 17180917768) (lf 14967038151) (lf 14967038151)) (node (lf 139104664527037) (lf 1153006175592775706) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7822230220957885309060) (lf 963877535526600768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723570860077) (lf 417800) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 846766893925957644) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326217) (lf 9445615774628938547260) (lf 3326217) (lf 3326217))) (node (node (lf 52228882882575) (lf 136348770959456) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581245) (lf 1112492472388780058) (lf 1581245) (lf 1581245)) (node (lf 1941613) (lf 1062934181702746126) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 22542605918217) (lf 1134992876326617116) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611405) (lf 1153057309192093790) (lf 15906611405) (lf 15906611405)) (node (lf 8389599349) (lf 8781388850795878055956) (lf 8389599349) (lf 8389599349)) (lf 878307490654584856))) (node (node (node (lf 1188972292462395396) (lf 1135001673426501676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564851) (lf 1135039060378615872) (lf 1564851) (lf 1564851)) (node (lf 16711753881) (lf 1153030364848504840) (lf 16711753881) (lf 16711753881)) (node (lf 141304358756543) (lf 8117414159328276348964) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 13745439023113) (lf 116561655914580) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100906021045) (lf 2023436) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 990895278289027084) (lf 15504007331) (lf 15504007331)) (node (lf 3408153) (lf 8781641078763290329156) (lf 3408153) (lf 3408153))) (node (node (lf 12953297049) (lf 1117019164512288870) (lf 12953297049) (lf 12953297049)) (node (lf 125908377215173) (lf 1112519960850972708) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127590605) (lf 14764703758) (lf 139104127590605) (lf 139104127590605)) (lf 3408215)) (node (node (lf 15906349229) (lf 131954818482216) (lf 15906349229) (lf 15906349229)) (node (lf 130856783569094) (lf 84664140283912) (lf 130856783569094) (lf 130856783569094)) (node (lf 16443547861) (lf 8781532965983954173972) (lf 16443547861) (lf 16443547861)) (lf 878296495806578716))) (node (node (node (lf 1812111379) (lf 963869285632622644) (lf 1812111379) (lf 1812111379)) (node (lf 8120639529) (lf 1144050658216755320) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 114700) (lf 16846151899) (lf 16846151899)) (node (lf 70926889590881) (lf 107764756545596) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 102814874558611) (lf 138551888470140) (lf 102814874558611) (lf 102814874558611)) (node (lf 9298023808193998979228) (lf 98417296834574) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260036) (lf 122052099571724) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440941) (lf 9445795924111591833670) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414894044026257412) (lf 1080949682676662296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 15972810803) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773452495) (lf 1153029265336860686) (lf 140203773452495) (lf 140203773452495)) (lf 3195245)) (node (node (lf 1974447) (lf 9298023798844391161900) (lf 1974447) (lf 1974447)) (node (lf 8043744303020015894674) (lf 81369229328392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284664) (lf 9445732846229017837588) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 774706006654812190))))))
set_option maxRecDepth 524288 in
private def p26827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac1f585cd013a039436e86df0d6e1abc3ae870f0eb63c94117840f055a0abc2678f63114520362f588b911821ef41f585cd013a031407286dd0dbe1adc357875d0eb63c94267840e90171f0422c82930bf60a3c12c84d7044e09242f6880d10151f163e286de906324642e6809d0dc9203601280131046136c1c7850509fe06542b0855912d63e04466480b8862009c01183b507fe004c11380bb04b6095c12a80250336202c41887b9101a21a428885770b76181c7c0896a90d3096412b86690b62145a406c3b5075a01ac260814f101a19f448388691009203648c880d10d302747c34831804e0e94009882b86da0e42405c0230026089c05d88b90f7a231404e817517e91f06149828f04ae095412485eb0bda135c3e080c51015208e26d8518901709c410b806b116a239c341867d11fa23d44808607055619a444d857706060abc47881a304a62a9c19647cb8e5a1f163d5870e8f77184c33546b38346068448688691f2a243a284c271042e07140e08f390461092e35b871504a509262f686b30bfe1424125824905120a4c147826d0f761164229890510fe22f43e285cd013a1f2c157822f10031c3c357872d06591eee2f686b30bfe14243dd88e70bda17fc1498463051e096c12b880b0bda17fc14788b50bda17fc12b867d10020a4c3e0480181862404303866b097e2002405c06b1ee2030c41188d5101619f40a784bf12f5208e34188b49043245434188b88ffb224434188768d67175c35980250bae004c2e9819b0baa174426b83b5074a008c3fe845308ae127c05d88e711ba20840ba88ec90431f0404e8dbb091623f23e9c7d70cea1f4a40bc025003619a4335857b0aee11047c147fd8ba617442d285ed09ae2484494891d0d0619d445e8925125a0c6c29086690aee248a284c50908b21eee22788e08a131eec284890508a623723ddc2890d6721fc229887a8a13008c0098289052602ec14784d7004a173428485e90ffa02743598453156a071458e8195041223d2359c21704da22f435987ca8e231c3c35786df01c51426147825904ae135c3dd8711117a1f2c28481a110d607bc2bc89248e230a3c229871111691c7628284ff0ab20652388c45309ae1eec38e87fd013a173413682590bda1c442d8851711ce1a0c40986070aee25aa409c6830cfa1b94306897a8f771c743dd471184ae095403582ab09ae1c743fe809d0b9a09b412c88130dca228c2848939034221b42bc81ee8dcb085c33e88b10d67038c15786e5045e1acc388481384ae095403582ab0bda135c33485770b02229c43881a10a111ff6149828f04ae17b43de87cd0f731f1c7b8867d0f9e1f5c30385770cd11c760d1871d0a121ee43e5c25704aa01ac45082ab0c261834496867712511eee491845311e11ee612b825500d6114c473889b0cfa0aac30989008e3b0a3c45e8453116914262e68217052617ec147826d074a009c0098303055e094c38a86b70e1a08bc116809d02da05c40ba87c50f761f2c22983671ee2158428444d780d620c42f6882d104a135c40c8f730cfa174441c85ff0c0e095412b826d05260a24335866905561ee440a84ab0af615dc40b8217102620ac18185e903561c74411844f097e20843fe809d01862076071876384a63cdc36e471d8bd20314129871d0d661d8c792882108b2207226bc825105a17b4035802500360a3c2ff85a50b5616f42e985d10baa175c41488351042205433a821710720c6c3358669055612ac2bd8577102e20ac0dd86050bd2135c13580c10882208c1f58f3b1e493e560db85790a353e4e2e885fe9f233e243354f8f8b6a09aa7c6c023003611040a580da9f17181c2dd4f89876a0eb40ac84c29f0f01ac5ee8c03027a2fca7c2c5ef064a19ac33685b503d609aa7c1c1bb04d53e0634189389eff25cc7b388aa9efb12fc0a74f7b88aa3de649f83b5075a23444bb86830bde25cc30386670cd20c9c2614f77844217bc30985ba90a321440b9817111092146428817510793dd64628173108908f610f823c8483087c1204f73906a206434188249ee31f1c3e986830f790a6610c82989edf1ebc3ae4f6d8c0e19a27b5c16903751b6e3c386da9ed311ec082464f8c9e16943254f67844218341544f658b6214027b1c22105453d862ed864c9ebf0c147aec33504a62a9e79b872a954b17c40da84df0a2d140e28185a70a11297652e8aa50cee2a9a7adc131085612827acc5df09fd3d5e21f83868e731e6439c4f558f3e1c627a9c351071125de4bb893f0cfa2342384c78b0e113d460d9851a9e9f06dc26d851690ab2154291880e9e9b0d2c273803906b51aae03786c50d561ce41ad4f4b892e3d263638f478f0e1daa7a2c34b09de01141ad4f43806e071402f46fb8ee21bea7a0c47d0b753cfe24083b89e5300f4794806f80ca01ba79ec05100bd01e603380789e77168c3af87ab0f1d1d063d287409e73094c3868f378f5e1c5279ac05300f13cce3608f318f4a1b32797c7a50dd13cb637587a70d9d3cae3c187710d913ca60bd86c50df31e6437c46278916172431347758eee1dd2793c30304320ac414c4f2587d610d214bc21905620a5a791c3210c260a9a790c185031e00ba551c307066914760db851c93cf2a8c29089e69e3f06cc28b40cf8896033c2344f1d84de085c0bb82c304592a3e2f485eb151d) (q (ReplayFast.packedGroup 6 0x8ac284815d127e1f44357809d1222127435b46af927e1abc35bc9730d06058446846af8fa204cc138821700d612747b3891108ca22ac2e686e11012030c07186df0d5e1c3c1178231056e05b40ba885b129e15840f145098456135c0728249111a09c41da83a50fea1c5425084a50a121f4404c871d0d6e1c3c35786df01c60314388471d911a02640358f6711560ae46e0450984560e941da84a101ca142238ac0230026108405e432d89b60094009871c84570394115832d08aa23e2372c5d90aaa13fc358c5b10c890cb611580e5127e0eb41d280270036004c0b188d112ee3de4341896712e615dc303838d0a12118419686450bb220aa196c3a5004e004c2aa882a8457039426b82490d621fd4115846502c224fc46889771ef21a0c4b3857712e6257430385db0c8a1554290894e8457039426b82490d621fd43e8893f111a01ac01180130dc2202438a816111a21a0c18389730c0e08ac09b8649084e02ea115c271042e0ab4179885b02e20cb439686af0e1e08ac04e86e512211c560b089768dc3055437046b18fa22234138810d01321ac435b870f0d5e1b7c07180c50186249c404815b0dc325dc30ec3270c391ade1568271042e08ac0b8885b0412259a358c7f5111a01ac35882d305723dfa358c7f5111a01ac01180130fa202d404c8c990b7b368c08b8dd28493039403587c10fea1f5c12487b9026d09263eb80e50f821fd4124821f076a0e9401280130266127c2ee823f04860a0c4bb89670c0e16f432340e7865a1cac39786b70d621c5437082530382039a3ebc0e50f821fd409880e50f821fd409781610fad1ff62ee86488faf24fc46889770d0625cc3e9c5dd0c0e1922398c6b50e611f061248023002604343e087cf81de02da3e0c10d04920ed41d284a101ca092448887c1091a24fa3e0c0e511f20924488821f004a006c3e087d1050e115407587cf02b23dec4bb89670bde0c9c2bb857b1f051f3e493893f076a0eb40358809098612cc6fa8e410f9b043c68247c1813637223dcc2e505e223444b98683127d1e3618b82a2849303941248711924e1b9622688f88c3b01ac06b8f7c849303944b380e5042209222dec5550aba0662124c431127e178c46889771ef21a0c4b982490fa2142622d88f8849315dc3038431075a009c00d838d01ba119c1c88593083a1912072c0e50606092422c887a84930c0c07282490bda135c44085090ba617fc14788770ffa19f444588950aaa181c32286b30c8d142618188810862009c01183b507fe17b41db8025110a14242ff825504ae0a3c43b87fd0cfa222c44a86070b7619a42bb84e08a1317b42d285d10ffa224433a888b112a0c6c33485770a422222187c5ed0ba6208c12c85fe860717b42eb82890bfd03960128227002617b407285ff0ba6066c2ea85d10b7a169426b824906060c3c2848915121619d44878919063619a42bb85211219142626b82490bda03942ff85bd0ba617442ea8025044e004c0cd830f060616ac2d28431003614244a986751296255c18d86690cd615dc2bd8f8903763e341354509874a0ed424f84310bda142422f88fd0cea240418d8f908a1305d413882270046004c05d85090fa60c6c33487cf0a4215dc3e64509842e17ac062809d046236ec38684cf0d6e1f5a187c3a5076a127c013801306da09c411382170bd6008c483892f12860fac0ba88e708be02ec3e3809d046236ec6da870d0c3a1394372430384e2085c181830f120e24bc4a18175058e08b438786af0dbe239c22f8f71018a103e04e80e2861f0c0c13886831042254c0ba830f1ee2117c47e430f842e031404e871104610c0e1d283b5093e004c11380231172230446288d502ea122c45a845f01763dc404e8dba81cb135c1388227049217ac2f680230026095412b828f0bf60a4c3e084590176039418188b911821ef42e6809d018a103c44c830f11b21424303866b09563c943aec75d0d6e1d6e36e80e28a1322e446083b5074a127c46a848b1b910c3e2f5830f0a11103e03582ab0c1a184c46a867511b10c0e218802700460ed41ff825704aa17ac3ad80c5081e241c2e6809d0f1a16c418188a30c1a3ddc4a18677128d0c0e2e685eb06051e3603582ab11460c0e18185088dcb1adc3c685a2881f031412c825704aa09c42f5843100d619f420787b905561b9448789190aee21a2372c0c50bd6173404e80e30dca1b7433586b709561f5e3ae8f248f7303142f585b10fae14641f5809d06de038c21b8f6f0db9103e33e802700460ed41ff82710f7216c43eb85cd013a103c7bb88128faf20843038918881f1a0c13882170b9a027407186e50dba181c35b8961115e1c540d1840e8f730eb4013867d00460ed41ff8271076e01ac01282ab0b7613843dc84c30cd620c23dcc683044e1ee445788210606173404e85088f730ed41d287b90c92054c25047b98d6619142b0815305e91ace1da83a50d651d6e0138023076a0ffc1db83a5004a3dc43e387b90eb503961248431004e008c1da87c108b20ffc14985fb051e095426b82710bda0edc1d683a5004a006c405838d101a03947b887c70eb719f43e787d70c0e16ec27085550c8a191c359c1330941039612b825504e2085c2f5806b018a039448386b3104219f407389190dba181c35b82ab0e2a227c207c30304a5039606282170bd6) (ReplayFast.packedGroup 6 0xe3c1c38443087617cc1c485110a262c441d1839d101a204c2fe826b0b2a07b42c5481388d203c4135833b101f1654350480d8cb219742dd826b0bf203c4234480b8d4615ec34e4809878e3a4a3ffc3c7077a3a4c40483bd078a0f2c3ff843f1ae520261df83bd079635dc402c3cb09a635fa3ffc3bd07920f2c1d0839d0982196c6be478d807e1e323fac049077610ac1b344c98ee21e0a262c4c9075213123ddc5ef06421eea335c5ef0cd502ae10f80ab050e08fa151c22105451b3602e86cd0f4a1ae23f7c06b04b7096c12b814e8e971d2c1cd47e18e6e1d3a3eec03f0fb301bc3e8c3e30f9f1b2c394875685470c7c15146bd8f321af23bfc7a70efd039e33880e685370864079829a8f5b1ebc3d647cb8f960cba3e3c473027a03da3e0c71f00dd1cde3d387368f7b03dc3dccf2f0d811e3603683590e3f1b2c394873e8e3b1d143cc86d08e271dbc3d2874c845f027411747118f5e1c7a387c18d05e91bc608b8da48dc306cc28c464b8046004c3e74437818e0fac21b40e781ca192c07384d706591ad62f68f928d6710fc26146af882216ea325c20f01c918762d986488bff04c425044d78bda0a447c94455864a1622196c93912ce1a1446642ef927219e44b742eb8bda0a442ff422b8bda17fa0acc0ef0169039e10580e582b20394073822b0c0e0bac41289390bde148c29289330f7a24ba175c0e50d0a039c0ac822b119a181c3e0428d8286094c7aa86f084571c443e840e782c6039a0fec11f1965056607380e5065a135c370871d051a17bc18d82ef01d6056417581fd04d6087c11541fd81ca1b8438e80e7065a0c6c0ac81fd0bde0ed41d68025003606ec387866d0cd2130c2d8843f0a290bbe18d85ef051a03ac1778f890cd619b42da870f04d50bbe1d280270026114422a836685d717bc1da83ad0b4a16ac335881709850ba635a8712845f085c11742498bde181c3334243843e0b9c14185dd047d081e2f8882281cf039407382eb0492213412182070659090e42682e90f8e209401280230026181c49c855d0c96191417782430bb222043f780b5033624bc04c81750d5d0ba638e89470e220ba449c424985d6039c072867f0f721acc30e82488d6720d4407882d05d30ba42ae864e8c3b1ee4072867f05d6187442f8207840e1b8230ec7b905d6039c03580250026181c30e885705d21e3432786b30c9204dc45385610bba1fcc0cd894b11160ae40ba86b68c3b1ee418d85ef0c0e19a417580e701ca17d42bb861d08ca176c32482e910a918763dc831b0bde181c334857705d6039c072861d0fba1f642ed85930c891f7618d85ef043e0a0c40b47d98046004c05d87d90c9e157442a47d980d6090c16e82e910961f7442087ff107a027c24680f31b551ee607286850cf20bac07385f5065a211446688d90aba181c325864505e6176c232861d02c90bae07282eb0e221ee43e8c8d90d0a251a3dcc0e505d60cb407385f50fa2209449c85250f72239c497846506be1b923ebc72f0f3b1e7c3ce47d181ca0cb43038685119a1f0640c85ef0a46149446488c50f7b15dc26d851704ca19a2175c0e501ce0cfc17547b98bde148c29288e7126624bc2bb84db06fa145238ec71d128e19cc4a1471d8cfe19e44bd470f804a006c2bb857b03751b8649c867f12d51abe0358dbb1b42045c64a42eb839e0bac33f867904221aba35bc06b1cbe380c08b8cbe8d67008c00986070c92176c2ee80ba8d5f0edc1d2896f12d6193c30385670a13176432442eb842224e2073c3b5074a1424250813101cd092633c896f040e218a073c0e50a120e941da849f0942039c12181610f7200940098685049221142ee85d90c7a066c0f1424385d60bcc37040e781ca17d42848465074a0ed425080e702c21c42073c06b074a0ed424f86b31ece12842f28243104a1f1c4a388a304fe187410c880501860c3435788c10562039a357c3a5076a058425042438d0a090c303816111b1090e0358f67039e009400986b70c7a0584466855503321abc10f82428d6f01ac7b386470bba17640b086af839e00940098195117220643de889910ee3dd404e82b71b6514260728421083a107c38781330a1218c419f81650e221adc3428819119a23642f783270cd215dc35746b781ca1c4441289470bde0c9c49c86690aee1ada388c6790cf62302387c02500261c740e787c10e2a06543c687d10cfe19e43888835102a20b441c849d0e1e181c3ec86470fae15540bb88288e23073c0128013032a08ac388870f1c991e3603582210f191c3e035849d1ece1c3c3f082bd10e91c460e7817110a2222c38888948fc7181c32347d780d636cc701810f197d1f460e780250026065441287c7114622040b882b71b6608ac04c849d0fdd1f06196849d02ca1f04460867b1272251c2f78607064e191c2c986688f8319e434288d91032233430386470aaa1494462471d8e3a1ee6426820912711c7612482050422215a38ac21f050608fa124c2490cf21a1446c8845119a181c2ae86468e23181c2aa86468e1f0b3c15b87e285df0b9c17786e1908a1a1442646b78a4624ca357c523119114261da83a5094a0cb426b82e50455135e412867f10690cb612489430d022302124c67f0d0a2352115c5230a4a08ac33f892f12720cb4499422b92d6254c196896081cb135c0728249111a))) (q (q (ReplayFast.packedGroup 6 0x20a6019806c8f8f0eec024842b06d91ef60a5826a81db013c03b40e981d203b413547b787b60e1a3d7c04f00f11eae04380b68f5311dc23c84f50b75059e0b382528f4f184c19082a48f4b04f43bd800900ed1e7e01480b48f33013c3608f3100f11e5e11088708f2b0f74428478d80ca1e32067c5f3019d1e4e01d87bc8f230f1444f478f878a0f923c5c34b10d113be1a584ee87830f741e044378bd610da3bdc0690f8d1dc61ec8f5686b30d2c1ac435d86960d721adc34b06b510d62f584348edf17ac79245f78bca17da32bc5e70cad19562f3865486ef0d341bb40f580d203d207dc06901f503e603480f886e30d341b84375869a0dd21b9c51f14f103de03480f680f7019c03d422d842e08b2118c217046101d6033807480ef019c03b430b869a0dca14bc30b052d01b6032806c80e30194038407380ca01ca399c22110711ca61ee88288e4b1ccc39246e78e661b9a38cc79f0e311bd63cf86f48d5b1ca435646d58e521b522e7c7a70b9d0e6e3d3839a801f1e9c00741678f16059a380c78b0e011d663d5878e8a671eac29940838f56020a3a4c7ab0f511c863d587208d4f1ebc35347038f5e1c0a377c7af0ddd1d1e3b887b68e4f1dc439346a98f321aa23a2c7990e891bde3d286f68d4b1e94352471b8f4a1dba2e7c7970b9d168e3ca85a28e331e442d147178f26168a299c77b0a650fc63ac83f087371d241cd46f78e8e0e6a129c71b04a51bd638c82528daf1c5c12941678dee059a353c6f502cd020e36b8082801f1a9c00746ad8d5a003a354c6a9001d1a96352800e91b30f440338f348dc317c437048d58bde3db2468c06b1ed123362f88f4e919317c47a8410780d6041a081c06b020504260358108821701ac085438d86a20e321c2c3510709199e2f786668557088415542a984420aa2337c5ef0cdd19a62f78668820b01ac08243ff86a60ffa1b3c34f06cd19b62f7866c81230894048423f843e08fa28cc5f10a3114762f8851c8a2b17c428a45cb8b963c722dcc5f11e3d145e2f885168a3717c428d438b86a20e2a1c3c351070d13861aa84e086cb0d3c1b2436d869e0db21b5c34f06d50da61a78368889717cc2254429869e10a22d7c5af0b711fd61a787f4918b1a4c26b40e58ce20392460c5e5151d22f620084a08f7b0194087807f0f7a01ca0ddc513037522e613580ed046a02d245ac7370d7522c623d882a8853012c1dd842909fa0db2457c3db0771224623c889091570d441c787f490570eec41546b387b21aca453c39d075212823c4c7710f11228e1dd834f083a0db2355c047033113be01f81d509de1aaa44fc065113d22861ee84750985227e019889e8d7f1ca435f489f87ca1d3c361806c913707547264899869e0eec20e804b06cd22563128496833f01444104197833e005c0cb489188ee16ea375c7a70dd5223601480ba91171aec361c7a70d8522261a983b8910b0d3c025836891033aec30f8ebe90ff088479147879186236c33c88d28ed71dac3c3873a90f711d4250487790ee341408c8cb490ef04540908e4090eb1844335465f8066197a438c83909490a9e110831f054d21b611082a690d70fcc2dd478f8f1e168a3bbc01f03311bce3bb86f290d300fc27386aa90c719842dd485f8ed21d3a031c401094d0186031800100c11b663cc86d88dd31ba43d287348ec31e7c3b042a584420a9242dc4750949215e2dd8f630c31215629e853b0b75214623a88290fc6131a426c02b0771212e2d385b10c99211632d858a908311ec41ec3bb1eb520e630682a4906b0d542dd4831899e125a416c42b016d1b2e39486ca9057107425047698f4e1da2414c4750781209626983e8904701ac0438f68872f00cc1cb4819806601ba1cbc395072d20262f985ef099520162f985ef098116e613085b90a2d197e03686c10d861e943d386e90d7603dc004805e868f208c40283bb068e20641e483cb07420e7c1ce865f161a3224587843f071e209426184c1070a015c02a814d101215dc13580f102a6118c4d98425021e3492412c39f073a2092411c80507760d1c1e383cb1b1d20161e58d58868f20641a383c707920f2c2698823100920961c78f5690470e841cf839d1922367c6cd843f071e130c2608385029215dc6a0811702a626ca410c03300bd20661a383c5079635cc6c483bb09a636021a3c347078a0f2c6ad481782ba11a2376c7870dd920260a48d3a8fff16542c54783887e13021e0c65b098d0d1e1a387ff07920f2c1e083a1073a10fc260865b0cbf35f41dd8d9287830f241e583a1073e0e7424383c1087e0e3c2608385070e17bc32d865f0372015458a826b01e2152e2fe8466872f204c03743478ffe0f141e383c907960e5c1ca839310120eec1a3801d0022007c0268e9f071e2fac6cb8d8f1916366401983631ade152c3c1810d023a349c407c0ef101b109405b4783873e01b436486cb0ee21ca43c1876d0a8e1264271840106d5152e64580330776363c245848f00da1b0c3d386bb00be06f40e28d4f0b2a076c531836103310d1e1a38e9e86c718941b1438981de10940438049016d0d8e0eb81210a963cac0384347873e0e741c78387071217cc21d8443101a0d8c22784231b32144428988170b761964407833b86760d1c1354817873e0e9440ac225044600ba409cf2b0a9520366cc839f073a) (ReplayFast.packedGroup 6 0x6847af5049879601ea521c2d30572290a823c3cb07c941163f083e4938b148c4e247c1807e1f041ac504387660ea4820c5f10bde161281fc04f00bd40f608a8070a077013c7fe5039808e02d281bc34b02361e3279acf350ef73cb43bd4fb3808e02e405b821f1f6540d64ef8a710a4a29e2819c44b06fa11a2818c52b07921bda376c04f0dda1b023ffc65b0ffd40be09c84c2a05b04748098f49092940ae23683c7073540a62278386a04f1b1439c83590802128a254c05306e9128e25183a10951405e3618f31202e01b2153c60d054d204e4098072a04b049c468430b80a60c2a811c48120430524261501f90a2028c15d8498921711bc485501d8ed6126280dc76b09291e5e3cb8104a0331d341f15017800201da80ac2df0171404e01d811d00d94046028830aa01f1f841ac500d822e402e01f806c8adb0c0c0ca45658aca0e8c2b65009836e145a803c481020d4016304860b07713df6024838f1ef919561898654a007004400f819c8a9300f42748548845f172413c82c7045d400633b871386120cc2183c307066112ee17880aa854f03f415343e1878e0f8438984ba8faf1a0413d85f70fae0cc27ffc75107c93ff61e583e50daa01e27fdc5350ad13fe6303866a906311b44184ff788ea3fd61ee83b89fe72244316849e9fe300f40ea806e9fdf0f241f24fed80a23fae3928fe98e8a1e3a7f3c3270cdd3f9626983e09fc70ffc78f4fe18c36127a7efc5290c3615a27d3cfa710713f761d985669fb7049c23d84a09fb3079446c4fd787661282216c411083e3c8a20dc42d083503c67dd83e281d703c4075826a921b0f744864fd58dda1ae27e9c123029220e278fc56d0ace182478f4fd183aa3a227e7c6a90d893f36376874c8dab1b543ab4fbf806e3d6c3c78fbb8d7e1d5a7dcc00f01061b5a458c65b09891d6e7dd83748dc70e4474186e3009222c2371cfb90eb633247418c2f1f7e3a047e380510066024c3c7874d0ea21d0435e830b033e3d6c02e81c7018a038c371870103b13f2e31b849e9f831ccc0854fbf87963f023a2c7450ea13ee67df83908eb70e447418fbf084a33243ad8fb91d013f2601985498a923cae795806e9f8f00cc7e2c78f1f871f3c0374fb98f1e1d3c3618819185d1d6e664809300ca07546178b631d023ee401980ef069a0f14028810d0f1e02dc3a7874d0ea201f43a086bd001e0c2c1ba819f00ba069c26c81c7018a1a9c3ad4fc1878a35aa7dfc8b11d053ef601d806e9f77148479e48b19f7204346648dc1021e047470788b11d093ee66648c2f0f223a027dbcf311f593ed629a858a9f670214135417b86b61cf439f86fb0d7e05ec005805e90db18344364fb189b616ea7d7c47f08fa3e8a7d6c05307a201da7d5c443070d3e762128f9c9edb04247b681049f53184c19086689f4f0c7c08449538086254a7d2c48509063e8e27884f70b753e8635c87410e493e7e20e8f9d871e0d9a7cdc13910713e6629585489f2f17642804f9587a61bda7c9c287047d3c9679280729f2304ac04381089f1b11d424f4f898d763e1e36188289f07061c0174f69877a3da27c0c04b07421214241889f06d93dfe0248f7d877a10941b34f7b88021e327bcc70903d13cfe1a88f3e8f5704ac3d54f7580ae09aa7b9c31f05493dc621c83fe9e6701dc799806c91fb14d403588fc9edb0c7c3994f6989f624ba7adc1c51e793d5e027805c9eab00fc2738f519e4a01b27a7c4cf09253cfe29a88ae9e771c7c1f84f37827a1e4a79ac3d5027a01ea792c71f06b53c8e29c8f1f8a6e16ea78ec07f021e1dea75fc195033213e411f4ebb86ea079428585889d27121441c4e41912216ec29c83b89afb138c1ad4d6f869e0ef41dc4d4188760ffa69dc3d50f5d2036024880c910b0ef4442496f87aa25ba692c43b196b02241ff4c9580520662442c4fb11091aae355823e817f0dd438e88d8817302fc00a80b8963b20644458820962b002c7944b118066071448c88b5104125ee1df84f909e625ea587c62d0b752ad624185ba954f0efc2b188898c7a18b444888890b752a3e0238199005202da4bdc891094a128431686ae92ef0c743994907821e241a497c53503ba24ba4b9c11d08121e32407c049101d25be09e807692d7012c27d88a292c30da41b383b909e213dc1fa847f0b75257631985ba92af18dc2b1495388120d624a7c04b09f60db24a5c3210c2619ba4a3c4db0a2d250e34486488e4b0f3c392493f873a0eac2b34939884a0db2499c535125f164c2b3492d8826108c2dd492988de03ea493c44901b5249639f89238d9601b2490c7410e69247622180da923313b41ad491582d207ba488c7430d8601b2487c5db0c911ba6374890a921b196c260490b80fe044c07b40d584d6034606880d5005d1bb679880768da71bb43698076920f01fc07b4797828e1e5c08449058c3615322a1c5df085d150620480430a86150424c876b07e11ba637483f091fb0f7479f48f9813a1262478c43f070923b645a835a8e5b048c41c47218e421cb2473c58f098a0dde285843106ed23860b4802e81f311bc07c441b883616ea46ec11d007601ca45cc1230f55227e27a84fd0b7510ce24083c087e310241ae4081880a10cc04083f090e3174c26d850090d3011c45c485188de01fc07d47258a1e0dd214cc5a30e4a0a6241cc0870209)) (q (ReplayFast.packedGroup 6 0x4cc42d503d86b62c063f0872280c7018c5804fcf846e065a7cec1d7217d3d7e13b8f5e8dd3010c37445838492160a4b3c11712cd0a5e1588296857341a415c4f3788e63cda2a4c1d50a9115061cc854081030d34040436380ca0d8a16bc1d705ad3dc6021907296eb075c81e489b83ae226a493c055124d25ce1a589728d4f086c3534083843a020a1f8c04307e12b1e18490fa89530f44254485188fa3dc225dc0491f3910ce0a48432850f044c428428385ce0a0a066c28701990eae2ee84ba81eb0eac2b44063a2422dd4563853516fe0ecc07a8643077e2db47f7874f0d861cdc80590b3021a018a563c0f50c860efc0ef803f0ad615a4271859316fe449c5b64abf81f60f92355c3bf21c90866355819681eb44ac1df80f5007e0d2c033821d04362afc59c804f08f61a9436087350f1903ee3f0835a81eb03d408a8b6281eb087410c900b0d823cbc3d280f501f604e42358ac70d662de2563c06706963f3c0278053158d44ae8908b74a25311ec09384a4a24f0d6c892c7e11fdd448655f912116d922f602388bc9253045c494512381d202d2822d04506b144861e5803f0696019c10e821b009e1a947e787350e9a42d424683e2a23f1d3c3914929843a08644944fcf843a086c01f8fcf2015115622a8584a18b011c8624f3b807e3cec80948bd846e238407490388f1b42cc45e900a8eaf0d2c3c646ad87960d2c033821d0436013c01c83e50d5a1d5a411c12b10450b5e10c82170242189416b506380a2418a857c3c5215d44760a48481024a04123b6c76d0d96404a88dc4ed1ea144661ec83b8a22f07943d7483586a620d21e6c34d08da0f3437b4939809224e27e9c4811fa5445623d81271055444e23684988ea712541e38f470ea5253e1de894ea223071401b90d09f3f0eec7cf510f81320182886c95301c5442e21f8462a2130f5403b4f9588da3e522c6c3d907ba14522c3c58d0756161a883c087020523861a8805711c1441608e811b1885140628283bd0a01110622084c286c30d8427f83bf085d160e33687bb06360bea2bec57d0b060ee2881c5e3015e3e4a880c421047d43fe22e80b485070a0c7e8c5dd047939367268fd11991426e0ea8e528b8b171484d50e780d6439a87ec3250cd943ee33b90f98c02195a860c31d0b151bb637688288faf16fc3eb496788de43043dc8070905b004c011882c85df0bbc4b34f898066013c7c4805e9fab164c7ea50f7850a17840c68240a1eb138c7a850eba1d603da051c07f014543ce144823ea1e30a242eb823c9d770f4475d50ef876e0e940ee8568a1db19ac2c250eb872601da874c5970c7215a2873c31d1ec543963218568a1c7174c17550e18f1e0c2c3a650df8c8216ea86ec4430a2609aa82bcf3120ad41d61ea9074a19f0144867878e91e30f644785095887e425286dc0530e49217e42f8496a1231ebc0d0804f00ee00cc02e80c30622424286cc04f00660f943a7874d0ea21b0c79886bd105201dc02e810d21af04e486ac0dd02c9293e33e8a4e8eef00443bb4f5b806e3d6a869c4db0a2943461e5804f07ca433e7dd805ea19b0f947dd8820a1971e3c7dd819e9f4301447d08f3ca1931b0c80950c78116051408250c5846e0652861c12f06860bfa860c11701ed3d267a480709fbb13e427985ba8fa31f448094723899a0f1c1f3434787ca0d1c1f4470187423f7214bc29703b21c0439150bf8c4a14ac40950bd8792254c3f08fe4a17714447a9475b80721d3c3a687510e6e1d0435e875b06b542e61e483e6909b01ac242829f10990c2e1e8830aa16f41148294ebb80a63cc43a08ebb00f142d601c8358a16700fc1ac430b8e823cc4029830b00ee10c481750b1809e2c422a8c3bf0766154425350af80a20dd245ec10d117942ae27390aaa15b0d643b58492a1571cf42648546a1533ce41174923892e248c3b650a7811e0ffa3b8c351071e1dc2852c3510ee1428e19e8212a14318e42b2509f88ea3f2e1df8fca881f09cc207509d818e1dba84dc2750bed4266019908c9eeb01547ba50978f4a1b0284ac47507b21302849c04f07961b043628f310d7a01e403b805f20c6030c18881a1212309f440e508f822a1e92846c04f079603c6078805ca1171b541f35089819e1182843c029002e02ea446c047111a06723a9c75307c542163e8806c915f0d444575083841640d2426c84d021142061c78364a0ff0eec1b64f7382123dcc082507d8d8a1ce483dc045123141e61e8830aa0ef0f2c1f15075827a03b2839c11b00d941c60e88072a0df04d405c506d8b8617da6bdcd7b1a8e139c6a84d7b89da13a46bd506b913e012c1b6506985920b3c15e8a1693d327a415c898d055e264215cc9e905660ae44f5504d83ae41327eac1dd1ff527ce0278fd500bd27a64c789e9058a27ca82cc221043e4162833cc45022a306a832c13305f541360e88e5893f341344ff89f1055e27e2826d04d13e60aec4f5504d856a0b1c4f440cb8196053a066c0af2099032606680c9005d418e01c805ca0c300fc037505f879601e282ec3cb0d9b013c3668078a0b704cc31d84a2a0b304cc1a1863b05f1415e3a683e48f4b3cbc79883d50f494156361874f07c9414e273835aa0a316447fd4f51807e3d42827c0d3005d41362f182408b47013c03a42e985d2168a825c4b10edd1dce3d687729ebf) (ReplayFast.packedGroup 6 0x31d60438123021131be63a8c6909a231ba902c029002e421c0ae80bca40711d42ff52018c4620c28a8c3bf1f22208c18f9151054a1ccc29c8562a3ff077c85051fd879236628fdc819007e424a40ec0c30622207287ac10d21e947e6043812301693f8e3808fe2a27344e41ad51cb89c606f48e551f783ca05841094f7b822e3dea8e4c03f239206f481f50d79eae0f2c86b51f587aa445c10951f387d2358a8c7c50b231d47c618d858aa3df0d6c1ac84e308022a3a8f5c1eb23d5468e11291a2820704e40814129825220e28f6c2ab05ed47ae0f6826aa3d339c44b98db8a3cf075c61751d386b60d642718401008e076c11b813522f5472601f91cb046e4314271802906b640e439f80dd0d7e3d5a89ac047046e472c862802902d63d6405e512d83b604b464a88d0a0431eb432b43418682084a7aac121022a38da795c12323a5396e0ed912c8f17075472d476b82921aca320d1350d8d18ee181819a8bc3076c109454f9e56153a2a0c5e11f25123e3188641112216ec208843b114e0ffc00e838687d31e2c01f81d70c76479c1f4848f0c7600fc273835b0e721d44823873d09920cfc7568dc70a823a94099803f09ce0d6c39c8751208e371c39f86bf0e6a3cc461a804f1eae3d5406e810f02ca385409c8149239201da31dc3e91ace18ec6ae45418c3e04742a0463b891e139c01f835b0e7a13243b5839507860f141e385471ab6358430f8d5f08ea346c7aa810f087e4084698448f8f1600fc0eb863b091e479e273835b0e721d448238e82891f18ec0e7848f007e0cfc097823722ae139c1ad873d0e6a1cfc39c84c91e621afc3a890470c36151c1ca8c35009e47967ab90d7a1ae01da31dc1d71aae00fc24784e706b61cf426481cf025e08dc8ab861b0a8e0e543b58d5c891f123c31d878aa3c711b4249463b8c76426a2a0c5410a8d4786269915aa3bf07540eb8d44a2d745ac7f751dd89c610048edcc95032e467416f8108a3b300a400b80bca3af04c4547407b8796411c36a807aa3ab046c0908dfa9fa303bc09884211fa246a28e9c08710d1204e310811b102547467fc858aa39f021c8cc51cd924212a2445c81911163d5a899c47b218e44ca8e5c1db1f9d44ce098804700d611ec39680872265471e797890aa38717b42f786a0a36f0f2c7e143e9a3860fa48e38c35007e139c1ad873f0d7e1cd4798804f00ba3d5406e810d009e16541a48165027246dc03b50dd87b61a8c34f85fd0cba3dd41c390dd1ea5471e1f491c306921e2c0e791c6a3930f5475351c7986a139c01f835b0e7e1afc39a8f31009e01747aa805f01ba04340de81650b46084a8e2cf752149470e1f48d5ca2b3076c8ac43e9807e13bc1f450538bfa09aa31dc03f09df0f2c85b448f89de350a1f4c03f091e0fa41a4803f0b2a46ac39f86cb20c2075c6ab90b70c760f1c34f865b1ac1123e8e1905287d300fc8d5873d0e7e1ce426486cb0ea201b46af84e7216e0fa41ca848f0a8d470e8928d64a383011c45c51bf956a042a8dec7330f4e1a7a8ddc25903dd3e760908f9ca373045c7c451b787ae3aaa8dac1ed0cba161a2d1c13903ca168a8d9c13902c91e3636187370f191abe20f86ae8ae7179c2f48572a363301c2048c6ca2cf08dc8b351af821e01b28d6c3c91f8546ae01f9052a2cb049c8b251a98842128a16ec31705ba1cca8d3c13109450a0e07781310946059414180b8a33303bc2109198812b025402e51a586aa05ac01751a3843e02ea238c53108e21bda8d0c5251385467e2ec85068ee7195c3b984d4a33b04cc251476b807e42da374c46f0dd112564a9876b08de10240898494a33708d405c47658be617bc26246e78eca1b9c8865199826202da8cbc0ef232b04bc11b80b8a32717b42334fd19fa202e21e7c52b079e1bda8c8c31b0cd9461620a9184a0df1084837518f83ca161a8c6c7351e99462e01c90b6a31310e42dd42a98c2a0aa28c3c513071946160448850a2ff45fc35d518382d613828bbc3c522ed460621c890ca2ff1cdc83d517d8cc218628bdc0bd22f300a40ce4095812a1a928bbc0510eb71d6c3c7517585da066a8b9c65b0d411f863f0907aa2e304a4084516f8a1e29d28b6c029032941be11b906ea2d740c43a651698116042a8b3c087025240e28b2c47b020d45260349148a2c7458425086411121458625284a3083e22427c8c47b1f213e0e0c98f82992b005464a515f839608d40cb515d83a2394a8adc46f022e125a8acc237025e455e19f82fea2ab0e841d985688aa30efc2b285510ad5406e204901b12a52fce08a811b17e5392e72484d11c953c561e483c71e2931d626684d318e9454e2688eaea2a3077c3218564a29f00fc7e1cfc307c945362f8838c8d57077c3554e41877e39028a5c3bf0ac60ecc24f40f5873a03d28a4c4730ded451e06e81bd00c144b60e5912ca28b0f241e28ef6a28708941108108916b011c0cb819d037a00a481c80bd01ba100403088b52169409e0869026a28313441f1513f825a11ec2524f9b82523e6a89ec0870252011c11b80bca27717840778f92956b121455a51398fc20fa289bc3a1076615aa89acf47106144ce0a388e110d144c621d85baa25f00640168194a25b08cc0cb423d8bc208f2895c2f72243049415550fb8b4a16c428250e58be6035c13550bf89da449a834c3bf0c86)))) (q (q (ReplayFast.packedGroup 6 0x2bee3b880111f3d2bde23e847f07660f7432d859120a2159c2c286331f6127a631c90509397045c41444df836a137c28c423184e6027411849a7822a046c68b499d9396271c33c89ba857327a415c89a713360ac44ce49a785860adc4d349ab93562682560c047046e067255eccdf1932044c65549ab856e0b3c4d544e18a6e1382559c45920512ab61df863720a1276653489d9096a29f2555c11700d9034e1fd80d301212056027910884433fa4857410395562ab4581810304422d22081d0470e9e1b0c3a6821516ca2dd440a81028443085429f85b50b56088410f833f161a076c099864505ed2ab65558b03042a411c3a7874d0d86040c82c881516ea2d9240ad1431675040e79886c3079608541f48221044a2ab459d806b16d22d245bb834f0096404c40a8b1f009a048c0818076955b1b0c10a8b7516922d945bb8b0d202604bc58f4aab842a1bae01e81d50a920e547e14223826203bc11140f78dd603da10ac21515822da2131c1c5207d09861e587ae8447108405c421596fa0854130803f160a2bec1318973170201bc362873920f6088c57f8aad23f62af2111c2150446087c0ee819d008e2acc555909315ed2e06111821f039e437c0ce8047163d098e5be8afb16ca2df45828afb04c200fc9168263246601b45a48b770d860efc3a7892f1fde2e02916cb7704c20efc01f806f0d861d3c362873920f63fbc5a4892f17012bee130803f245a043403686c30e9e1b1c7a3904715f52c1613084e3160a04347a8523583ba1412582cb7d245a138c130803f06b63d4439c8751160a48ce08a81211676450c5bb4b05a08e2c12916c221043e0cfc0ef82f4a44b190c8ce5143824e450a8f0c535077e3fda58cc6c30e9e411a586c221043e0cfc0ed82f495832df45868b03163244445604b19969207749124afb8442087c57d4b0da4662c0a57dc1df067e48b417b82f5161a186c31c81251632478457d523380962b048888b48a4631af47a1522f809e3d0a916c221043e190c09982fca04f00fc7a8902700dd48ae1e383e4a4531d3c3c7501780663f0a0bfc74f202e1d32020c04102fd489e3a690b89f6f3edc36052258446087c27d819ca4470efc79f50df9692098e0e88b6484c3098412f825504c6437a910c65b0d3d487e01d9084a28711ec8a1521d877e3c7c31e8564994f074c653490589c6241424f5171810e0a7c8b8454d83ae1532908c08f113d483e0258f9ea3e7137428b51ef8d7a067a8f2c0332359232646490d3154a06628a5c4fb077a24e20cfc033046e011c028819f00ba06f406e879f8f3e4312451c04b1145418e2cb842c9fc31d3c3a886c30e6e1af441490b50136418a2a3c3bb0852012c83f84e309ea151c4488fe0885b18dc1df914b085a158a8eec74f07c5475e0288724a3a7021c8b8517b806e45ea8e4c037038a3e828bdc1d5227f01bc36286bd1eb544ce08a9071807a41c2892ce4f03aa332a429c83f02ea214a887ce7f03a2393a0bfc22902fd3d168928f44a1bf2b7c56d826aa17f011485f461d821e38722d4c5a90c3941be2f984648b7b16f408a81211b5541361df904c8aa300fc361873700da0d6c1ac810d0aa1419e0858105024a0a92826c643227d18c631890de9f1f3a840ea8e50932316b47c7489b91363d8c4f4489b931a04244c88733058e26623d5c89b0f553b0e097823705e9390e20c8089016d38ee11b8e3a94f329e453a852313bd17fe1df85fe97e72fcc607810f17f138ee0238e3a9c3f2a9410c4d51825e190c8d44c45988a04540908e42988b387c08b8ec2812f47cc04b83e91d5200fc8db4ad19d8a3252567c131226522d617680ba8f57413474440978f5635448f9803f012e01b4361874f07d2411c7544097839e0fa40868097180a484408d810f188a306c63283e9159e2b446bd847b218e3b1401f906708f60d6c8ee8358812f22d404b920f02363a0a04bc16d07d2372c1f4803f00ca046c04b90678e721d44823409786960d6c1ac84e5012d22d645a810d20cd025e0278097013641747ab86bb001e06940ec86a70df9419e01f833f201f0f2c02790470e9a1d4479886bd23c93dee23a86b29d8b072c0e4826a9af7051c14e91649aa31eac1f4921d007e0d5c6948bed1aa235ec0e2907b16223d4439e873f00161bec35f910f02f938ee1ad835909c610048bd47aba3e6487c3d588b587d23aa23d5c1cf116a011c1f4803f1c7604343d58f7b022e048470f80ef010e3f4c05b8ec50802403c3914f7b87d23ac271dc3cb1afb00fc82a806c8f57073c45a804707d200fc07784210f56419c210813101de02e48d485dd07960d5c6be91d723de13fc86b85b10692191a6bec1bd13e604e41058164916b0fa41ab812f226a06f445a8d7d18ca3c0c7c4811701de459c71d4d7d825e0fa401f91d30e7e1afc8e48c64916b04bc11b833f07d200fc1a5906f116a31ac077916701723dec60d48b5a1ae35f445a506f81de41ba90fd1f3243b0fa461d83e92162396290dc35b06b2154627184010aa145768ae8e82a4330f141f152178c6e452a90acc2f03a23082909c213240f096490351179e62445a87ac3bf0aca455487a84a4a42330144b98c6aa41f0fa46e550d7809e1cd439f8f310d7e435a906c09b06b1482e08b87a4a4131a24260520784ae07ba40ec27d009e1ebc03b81a11039) (q (ReplayFast.packedGroup 6 0x34fc83581d51a5d2a6e087810d1536025c7084a9b867e0efc0ef864320d20a348ab90650f7639241818e291fde1d3c2a88e271c56296e268865315362a743408a5a9c93164c7fd4e299c5239247258551078e477292ac5530abe0ee2587d1a311220efc7218b0f094d22d645a80b69ebb3ebc7ae525389063f72928d2490ad1493e01c8abea49b0784560524b8c5218cc41a52498c5e18fc41a4f4f88da187c7a7417b807205ea923c5dd047d407e03f846f0812254c39a873b1e5e1b6c7a3901e8faf0c143eb4d2596ee34942dd4fdf8ed20e6c7ef84968ea713342368752a48b14ac2a45217899a1f4287ac47b010e3db2813c63721ea073c3e09217204d181634886688537181414d5243934602744bf40f7a0ea04f4239807f01ee1b3a920c30b0e6948fe1fc8fdc91db00e4476903ea47b015c2898f52a47714d42c986aaa27f00f489f523983aa2062568c08b15a121161ee859110890c362458675061948de3448ff8a46b09ec183428f851e08aa919c31b10e9170e2e183eb0eb143ce2eb804721e1035619180d48f8b08c43e2840ea09f11fc260486d85e21ff22ebc5d721e50a8e07e82a28483175c144824081b3036482742e385c621b2307c60f049215a2916c3cb0792323a913c349244147ce91a856295b72b6c8f952178802138c90b521f8a560f5c3a54adb87d22b6a901c46d099a248a3ccc799103147fe1e5901696df2b6c0818b6ea3f714fc8f9c21516dd12fe25f832701ae19ac2d9844aa35f0c44061824aa3532a5c3398a988c3b26ec30e89c686cf0d9c2825187863619aa308c6111e8143e66568ce70226326a76ecedb1bb604746744e7b860640d260bcedd09d239923c5c78b1cf52da61ec839094e30f2c5b447e1876a0ebc0174773a24a3a52048c0d301220fdc23044b5878e1f8218ac315022e044c65243159a16043c6fd430d8c0212d418a877285370c3414d47ed896a0c5487c47eb8fd61fb401749cf8cfe19d44e7437386e629c255ecc1717a604546214a49873a0e84263487790ee3a1a4e8ce8b1d0e134474149c18cf227424dec9bd137e19cc4e049c980ae0f6c8c3461d8cfe27222dec39f075e12820fec1fd149216f408e861c949307f455e4a0f823a373a4fbca0f05aa0b044fb4a0f941e0af4524509d897242728bfd17f11023a228bfc6230c423b7264fc1d71d29324e1a784fe938b271c4e2898a86e70dcc53a49e793ce25a2550c1d71cfd07f655081fd1926046464f41fd822207f2550c11b0b79279e292882e93c7278c4f38aa0911700cc445517594e2277c2908a7490733e0441c43638a560d8a0d8cf83047906b60d881ac865f0c14197509180720f547c4897300da1b1435e86c11e6242428b8c11d0f210d9e2808366a05f187c4184b3b806e07144f9472580ce3cc437b807708d640ba373c05316761c92078c3c50072014490c80f10e9e1d343a887370e821af41ac901100be100c062827d0dce10d205fc05307a202fa88cc3cb0e6a1ce479887410ea244267d6907909660f8a390cf310d7a207441046678b8217da0d6c1ad005d0cbe7938721065d183e3078666a2030efc23a8637213e1294200810d0ead25861ec8771071e258402b91f311e13f5e14f86189ecb227c83585bb0bc6067254fc6370945060604b83bf0f1905e61d18fd6800b0604002817893cb16947b249e3953e278c28f89e4953f14942918a9e93e704f44f95097878a35f283ecfad0daa4862818c42124052446019891109510d1e361874f068d3d7629a83dd1add3cb681892269e3b0c0c2344b3b8e8a411a554cf1d1e5a41d2530c4810d651dae240876a943b047426683c7243d27fe02880f093e30c2c1d98eba93d741f4838441f883e3e324d6caab022e425a169d17f207d0b3e4d682d305aa0b3c51142d3935a27fc16989ea935b0b2416682c513e106be0d78b3a866f0a2488042778bd209dc0d18f5c86671a241244245866e091419949a58d1e15ea4cdc99b056e0b4416789ac933726944cd82d51439269615f82bd1349285e16882bf142d297e15882cb0586287252eca5f14ba2aa453050df8802124a57fc3bb15fd297e3288a5e924b19ec4924b0d877e2c3282cc03b235d0a0e2108282810311b40404b7789e62dda7d3c0871f4d08c62e68230a053165c8ff4fe9826246a2473c3dd11cd22f609788bc8cbf01a432f4f3580fe044c79a417f827a05fc3914fcd871e03bc212910a9f630124077842511713d2e09c81049a2f0f2c0278fcd07c532ae029865b07ba02fe2c5858503ca142c05f43cf869a0f3a3ffc3dd0ffd0ca63328339065132667e98e1897030d2434f4b7d807e3f123f0c7e107c92dde0b584e18a221382146c5970c6e455458640df862209f40d080df05192da61f28fbb1ead2d961e5918a81e30f140784a898af22332543c5551f2d294e5438a530cee2a2246ec11d1e96237238ec71d20f12d268ba81988af715ec19286688d63176435885068c83047446e861f0c81297e52e8a5f155319ec5544a5f8ce6297a554c68115512cee19190e4924b19cc33c8a5886bb00fc492835c963f017c40e8f56825711ec09584a0920f12148b847b98076241c3dc91ae961b18dc2524095806a0252216c41d085a13dc27888911f952c1626d8f5292c30d3c008801b12c12c0e240806b06a2446257fc42b2405) (ReplayFast.packedGroup 6 0x16122c6c18105c2011c00c8013002213ec2a9855f0bb2163421783f507e60ee439586e91da6339462583d907ba04747638d751dae143c48846e989c61ba41ee876c8dd3138c37490a50edb3cec67f46e989c60f7c26281390dd225cc0a48cb08e5713ec2c6855509c611b4200861b14d2133c39586391d06047c1f88ce50eda12621f8d01d07e11cae76c8d0307e2047480e458d85c2064c0c7816d0ac217642aa8a6914c6102c246858d04e328a450189df14fa2934138867d05860c243e5822c8d53004400a843b07fe0ea41c34695899e248a2c6c0cd08d2057c4d944618be2006400984f30aa6157c2c683b9200a11f47ee41818aaa06040c7846114f217c431684f323f61abc40b897a8d1b134453446679fba16be357885089bb10ec7ee4461830218b431b80190062004c00a84f309f6154c2af85d90aaa138c2f686b504aa0a4c4bd88911fba1abc23183b910a210ec31b83c3021a29a42308e8f1ea2333a230cabf08c213441998ce888c333bc62987911d9d0dee2f6846086cb17b453c43339da6313c3c88eca8303005427185550bb2157c2a984fb002600640238b6f0666063c018801109e606041d484dd112217c41c68390830318b431b8643077215fc1e1839106f60de434682450d5e16bc333818104d2271434a804f00ee04e4833836516411a56562811b156d06063678f3103021d348238b948ccf2be43338b068d1b1284337c15d08c9199e08d89c48b5f2b9c571912715e5146e5068a110cf2281a199c62d09e617642f684591fba224422983fe85c32dbc19986070bde064c023818f0032004c27984fb0aa6157c2b085d90aaa138c7ee851b05c215fc24185af10ea48cc192818f0ac2155410945af8c7218dc346813710fe0ae4743859f1b9e386466d8c41155235a22cfc1fd1ea233222bfc8af07210b8630385ef008e00542cf82491fce19bc4a586390c6e46fc170813703fa271228dc5ef0c222da41dc433389f614fc2d7855f0a36181c2f7818f09e6154c2ec855506663f7228dc60709e613ec2a9855f0bb214fc2bf86650cb6146c2d7c21515b62e4a2bfc5530abe063c27985d90aaa15fc53c859f8d121ad412b88d48aff17bc00c80130b5e163430883b88667181c2bf8333049219bc1708a788aff011c00c80130b36167c31c86370d1229e42bf83b9090604dc2f2c1fd1365167e303851b04ca095c28c86b514f1166e009801107b60e1c1fc8f3e8a373fe400c80130bde19a43088ff489bb17cc305923e866b3d741de8368865f146428d84dd0cca0f742c542e3817622d487842e184ca197428b41a9978e0fa461541a58352069435442a78c0e17443448646848b127448741cd8c1a19320d6c5d309fd06462df867f0bed033634a828e816729fc1538a2d01661e8c3988a5114de1a1413d80cd032228141708aa313b506465378a5114fe0a9c51680b30f461cc4342827b066a0c140fa8a12819b29bc5288a7f054e28b405987a30e621a1412240b394a229bc342827b120624048368a65019a260c2fb85c114e606444f090f7050a063405480b3035a07320c8c27b0bee170453985bf1502167c2cd85e3043e17942918a7d14ee17c454484db14262a1c1828f5f03220cd40628a050e56299c38883f31e4e0b8c2dd40cd94a209ec537868520da2994881866713c20334502852514e60ab413d85f70b3616fc2918a7d150229dc16f8a89148a0cbc509466794a209ec342906d14ca02bc87b866714e50a9e53f8a5114de0a9c34285c50f461cc412242a78d0a09ec15682c5058e0abc4db8a81148a0a9c4ed85c50f461cc455140cda0da14945328a7303220332170c2cb05c22a027b5c0c50f890b8e3068a4485c30ac41648a45136e03f607e831f05c50a8e17082a28b3b031c2598685246a09ec397879d0ec21672725c41d0945167621a859d0bed391e7ba838c9b5717541474cb39b56043c65946058c0a169414741b78b0a06dc2c54e29877a13ec2b34e27949a29ec15a8a409c4300f40e8806e9c2f137c28c8355005d30661358ec51ed606d40ca44118c6e0efc2cb81dd20c615a48aa84f91e4610447e5498d85762632605c5f3232505667ee808902b12cfe31c823703c2430a3d4c7c7107a10a43d4447988f240142534abb88f2129a55cc401046e47649264a9787961f6252dca95152e1a0452a454f883a4672087c365021e30540498bf3072e00ec086854f077e190c8348c19067e077c17f9065051a392418187bb183e296c60e454f98362aec55c83e918220eec415841d08ee11e48ce906b0c36302c0ea84e90a9d2cf61a1922086cb0d940878e1495fb077449f4a9da2c2458c2088630870b17cc2f883849537047408783651c6d0e5e08e810f1c2d0d960878365023a385a1b2c10f023604341cb83651d122a6c1f48e1895372cf459f83bb1056107423b847920d61bac7014365821a046c087803b072e2cf459f83bf15363864415841d08ee11e48358fa31c060d940e2838f219e386a54dc10d0236043c1cb8a9d1d0e11d48808a9b1d152a7608d8397021e00ec1e39045013629c46994a9b877e2cf459f878d094a1d3c316863d01ce48ac7f788351d0e47847104397821e00ec0868a9b105611d420e919d0c36190c1cb8b6f15390e5e7e183c7072e391a54ec33f201e10748ce8643105611e423b83bb15fa))) (q (q (ReplayFast.packedGroup 6 0xd5428285d306a2164c28a8391120124de1a783511ab23a5c74786e71d1908360ef83b1073e21d45b792490ad6164c0168019041a15b41a883550a2a24dc4b189750a4620da49bc35106aa145427389370422234c49dc683128124de27386810422232c291881a9203207c47d852311e50836273834f06a2438c1068391116e23ec34088fe90eb2dbc43a48e5927a25b433f89689063181c4b8867b12d11f2e441867d112d1b3601986cc8eb71b8440d44e78eb61f2c1cf83511a0633ec5ed8c91106200e41ad84e30072014c2738feb05a6344c68a892f198d1d6e1a88ea311ca0d3c1a88d670f960e4404b80531fd61d6c63b859311ed1d6e02983cb0eb523961a783511ace1f2c1c88097007e0ec41d38ef118ce42c473b81dd11ca40fc7d0881f0d723c4c1078eba91cb00fc0168019037a44bc0cc830309c623ec1ad8523239922d67c489110a423d42457c3d11af921d61d8839f03be4942418c35119f60ebc1d39119248234423cfc1110f3d1f2e1a78e988f3f010c80f472b8bb213fa169c1c505a51ba66588c9d022633f22e7c11b20e1167e1dd841d210115fe035847b2445124e0928149200d120e1128f7288c3011c11b81e1025e1e7a227d0e30ad90cce077842102622c3a170c039207909c63318fb4844b08940478fdc830305148b4403186660d24230827109f6138c2aa8561030200c42e783330c5218e41708193008e005435091c308b2114c7ee83ff0f9607f409b8f67089e0ae42cf444f99ca33a46738cdb099a26ac4ca40318906113c19986290c7209c40c082e10326011c018801509f615842aa834916de470c3508fdd08b2117c22983ff0f960e5c09b8f6700da059415c86c10272373c8e38e188907113c4b984e31ea2060456d844f066618e40238015021a04840fe8b230f963db2227c3330c5218e40c08047002a13ec271844f16622cbc6ec8fdd09063d42227c18109f63a442718f5103022b6c19986290c72011c00a811b171e120c7ee438b88da133c85643338302011c01884fb0c361184199838b1db23b842278cee8717118427d8181008e00c430d84931da6339476884cf0715124e23084fb23f60604249874f0de2209476d44938c3615542b0855f09f6011c0c9818104e2124c17080130aa61b0c3b4872b09a22a643748653172e313476f88290afe0e5c3e5c60b24a51cae76e8829189d1ba61388181008e004c27d85530abe186c4188653072e0474090872b1bbe373c2bf862f24a5124e64d8ce919ce0f1c23684d10e4628c449b893b0e9e1da47ef809f09250cce2308181008e00c430d84e306b61ce43a886e906661f2c67f8cfd193a11b4267840921591f2e4128d050de30f1c8a043339a22340c65283331a151ba613884e3006206041ad873f0d961cd479884610ac213ec1c88047031e154c2af85550dd21f2c43a86f11ea121d680988519be6133c6f747cb86b61ce43a887cb1e7620943918dfe8f971cfc365876d1ee231bc39c87510f9613448238d8e8f971cfc3658829021a3a2c19f90d71b291db66fd84d11be9118627d827123f60e4400883d9087e11841c646e989c647ec0238f510eda04746e384e300620d6c39c8751008e449c41287231b9a1ba46ff476d84e2138c7a8803103020d6c39a8f310ac213ec1c88047031e154c2af855522721bc66f68c610236043c7418b03067e3c048fa8d8a872f0e5c3788dd88e572e5c08e8b24890704340fe84831ed9173e56d8ae087173b446eb838b1da5166e0db82070b09163606387c4889f3b942278de0871711b408e89228667102423684cd215909c62c684fb0a7e08541c586e904e2011c018861b09c60ccc2e7835b0e721d443918c031e762f52199c53f0b1a08541c5859b0dd209c40c08193008e00c427d855f0ac21554395833319d2326c671846d099a0f1c391834d13fe2394513874f01323f7a199c333099a29a2199cedd06650d962f883648b37004c2a9855f0aaa22bc821859a8e5714fc10a86e9008e00c4271835b0e721d44391878f0e563cec6f28b330b351cae3748ae90b3633d2374c2e10aa6155423086e88717163413880470062004427d85550c36138c1c5872b0eda0d6c39c87510e461f2c68790a50f1e33e23e5c7231e761e3c6fe90a51bd11db66768ddf22e204747669203214a3b8a395cfed224e3fbc534874f099a1b0c395901319d24294671472b9bb642946ea45cf979a2fec627844f823a480a1c5c58d04e2011c01884fb09c60e2c8938fef179a2fec864874e87172f646288f3b180d09c62c6818105c2064c023818f0062004427984fb02da15842ec855509c6173c39590a504e2402478a8abf1db61a3410983491dc109c653c838b14d20334227827114c61734514472b89c64514869872b0eda3bdc8938ec88edb29d42878df91dbe34247f083e48e57315c8b78c6c8b9f14fc2c6821503020b840c98047031e00c400a84f309f605b42a985610bb2155427185cf0a1617c4230859b0a3206dc1d48e9106b61cd439f8f310e821b2c39590af19e6378c7798d81105220540868f4b1535173e30d8a790b0a161c2fa80cd07860f6c0f28a6904e22afc6738c4d1bb23b246bb905d0f221ebc04c809b0b9e1b3a395cbe918ae4464634459b8026154c2af859b115e182c7ee458d8b1a0604752458d8b1a011c6e346e987ba) (ReplayFast.packedGroup 6 0x113c0b88175129a15e20a8c151075e0e7c46285d282eb00b400c8255033905c60a887e902e205d48788135048105d60b881890fd207c427381750d022654153c4e705e20bb20bac17103121fa40f884e7054e05d4176c5dd0fc60b8a153c34f05da1dcc42e417589ce07c41a78e9512ea188473f417182e205d42738209927606220bac1710312139c0ba893d02ef1a144b4417589ce06240b887e902a20b8c2f7849d04120d541a98b6f0c620cdc342888f0a0605d40bb82a704062172281c2e3073e0d3c72e82af115a3f6c43f433792820cdc2928826866f0d541a886e105e7147c49a42e385c6252433d894085c71a1433e8978854f209c342883282e306240f884e705c617440b882f3054e0bac413867d10750bce2f6815106aa0d4c106863082e30b8c2e887e902a20824271818903e2139c1a783370b6a2d2c32382f302e10cde2e885ed06aa0d3c1a98631106a0a9c30687cb02ea397415788a50cfa22ca171c2e311fe05441d7839f08b2127a171c2090312054427383af073e0b8c4a68677093e14842bb845911e50b8e0c484e70d06054441383af073e174a104c18902a207c4273820905c6141c45442e3869e140c4aa868112a108261aa834f0412467c148c9310d0a2542104c35506a617b428389310cfa277c4ac418983e20d3c0c48503040a0d541a888c70522082446b82e310361b84462890111950b8e10288c70412235c0f8834f1d2a2dbc0c481510fd20d541a982e305e60cdc318817116990b8e0c482050412235c461854510f205d41714545840a07c427385dd21e2191c469860708af19e446d4209840a07c4148834f1d2a1514104884683131fa40168457003206245a48205118e05440f883af073e0d3c74a8337033a0bcc2b688d30ba70bac2ea849e866f0bc417688d70a8a211a0c4c20508ae231c0f8834f0ba6235c74a8545108e0cdc469856d0312149440d456d918e0d54016801906a2066c370856c866f174c22b8151075e0e7c0168019093e175419b82eb0335174e22b82051186233c10288c7005a00642e988d309ae18ea2e9c20509ce19e446d85770adb147c465445782a207c41aa834f0e5607c41a783af073e0d547ac849e82a31fa410281f1069e00b400c815108ae235c32782f105e615b40ce86e5119d15b6102845711ae07c432782f3108e0bc443c834f0d621fdc4634457840a07c4273834f08ae140c4638c170c3e3a5222bc45709ce08144c188d288af0d3c0f88355035a139c0f8834f052245fc181802d00322d24101819c85230814467415182a2139c0f8834f1d2a187c74841518fd207c4273834f005a00640a882910c9e0bc41798457033a176437288310c89115e0f8864f05e6139c1a7877310ba1a1442742e3869e393a148c151132a139a0a8c7e90ada0a442bc815105da43c20a8c5791126054417581f10a0e25541a780190056175448b84570faa174c171809d09d2377222bc45f11fd054644981f10a0e25541a7883702ea39943f884e7075e0d3c1d3894508ae133c733815109851fc62e9845911fd174e3ea834f003200ac48b82e3105d141e1aa834f0a0d15e60f88355069e06b401680190606066c101896c852300b400c857905220c0c0ce45798ada21840f885788a0f174c2834579869e1dca2b6c7e903e2193c2e8856d0fe224c417882f3005a00642e887f1033a0d3c2bc8773107d15e617882f3005a00642e887f1033a0d3c3fb8859118a15e440847f7869e05dc72747f186aa324a2b6c5d103e21914016864f05e6181c273834f003219f443289711d2a23142b691248fd308140f884e70fd227844f387f70fe21a0c33e87f90ff61744303864493cf08143f489e709cd278610287e909ce27843fb89e78d0a1fc24f0c2050fd2276c0f884e706aa0d4c2f687f10cfa1fec4efcb6f0c620a9a4edc3af073e12924dbc4e7003200ac05a80bd08ba2392443c31923e1214e06187c48aef0d541a88576840b0814108833f03e20d3c42c85fb9996327c73f457982e2393a1cbc39721f114762fd851d129219cc4a2451d8cf219fc4be417386aa0d442bc851c82e3214c0b88173110d26ae33b897d0cfa251249dc93b132b25d4342894491ab0c9c46a49838cfe230a49dc6811275259647986e1103d15de2bb85148eb70d541a8875b1195257e46b88db0cea230a33bc6830cee25224adc96d129b1a0c49e49378bde181c41a490191a6147c46348a992aa1a0c498482f813a36d2291c52311f517ee4ba89790cea25022d5c34f06a20e422b5c355069e00b400c856d0ba614120f8c1f1126d1466477851f11f5113e26b882e852300b400c844e84ab438c0ca41f183e20e9c1d8859320820e7c1aa834f06a20c0c106825504b20a442fd8519106a15ac2c2860723e515ae1cf8355069e0d4c89785051e3d09561d8839f0d6a08ac2e98562841b09542d5822a83e30e9c2c989010a1608341d885850f4e1624820839f069e25a4454851f0a46253441781f103ee392442c88cf0ad60ac45c34901841a2dbc1d383b10b264104273835506a2256c370851913ce06dc4a688e50ad70ec41cf8355004e0e9c44486070a11083627383b1069e0e9c106856b173221d62c990408ad70d3c1a88b910bde17b42f8850f12be259433d833f1195083643a820d041e077c1d8839f10ea2dbc924856b069e)) (q (ReplayFast.packedGroup 6 0x58c5b789370bb617442344099804e23ac48188f70d2e139c33c80cd11f5009e47f8099004e1a4447d85bf0ce202bc0b187c305021e6c38883af005a0064010802b02b6058440187eb020a083443f889c815f23fc1a18098804f23fc04c80af103e009c0a888f2804f06bc47f8099004e240c47588e3096223fc30080990ce223ec34d827f02e60644433879b062640820d7c8ff1206180404c867111d606bc479802711f61a6c13f81730322219c3cd83130f5a195c10b84ab01ae200a013c699004d06be47f809902a3148c34c88f6815f23fc4818601013219c447581bd051623dc5b7869902a223ec2df80af048e1e6c3d68273042e219c0d78802848f0a040b187c2815f23ec2df80990ce2238c17487b30f3a1d840c885c50502091c28c887d0f86412c87b80af11bd0ba630080990ce209cc0fc886685c717b483742d58c0e17444a1429181620a42153c5d1126d02b605685db05210a6e15b8e8685230d3c1a9849d085d009e1aa8351004e1452146c03f1e49009e1d88019004e00841d3802b06a206dc70b858481af0d4c1a880d708950a0614085f684e715c432a41138226026446b41e383ae078a137c595244d09560ef90e8848317bc30842318596285a117c03f06b5085e33a87ec841b0b0414d40cd8ba20332104c3db2479026630d8098840b0ab444d4203a3864372100c039212507ce1e88caa83e30e8457b41e38076204a0d6c3bf051906268a18ace82ef0f4c238409d8bbe0d8204cc1890606044c0c4809d0132117c45b409990f2233c0bb88c701321efc0d688bb116e114c45f84ed1ed506b622c88b682eb04cc252409d813a08444b88339031205d4302419b829611020bac21103120ec41cf83a706a205d40f98589061e158c0c4835104220ec41d3817503e61624187802d04020cfc00c863b03c505d60cd8189060605d20cdc3b1073e08442b4833f031202741d7802b21e206b43d3819b02be05540858dab075e0e7c00c802b03e1066e19f809d07620e7c1088569031243c40d687a7075e12944db819a83e302ec24f8136835b219444b82d11c99066e1d7802b0212066c72681fd0fbd066e0cd87df0582210a0cdc2d5057e1f920c4c4e7033619fc08981891185066e08988d30313139c10888e4813b139c328851d09ce02744b68675127902760c4819b08be11643ea8453128a0c0c48b892b112612c4062809d04e61d743b7419b91fe06260bb84e70cea24c430084e70cea179c04c85c70336117c22c87c908a60c0c484891f0312220a0cdc4e70cea23aa0c4c3eb042e13b427282e90461044e273832b03121944089418984aa06240cd817712d9066e273895b031225f42bb89630bd20c0c449821704de23fc22c891703360bac229845f0b4a24ac3ea89a5018a21cc207830503561d8a0cdc9550a4220da0c4c4e70d0609540cd89ab12b615ec2d282eb0311066e12a819b09ce1a0c1aa8351135621bc25f8305123e17ac0d6830305d61b8444185d5126a085c1378909035623ac22f87c9018a42a20d6c4e712b606244d5419b84aa139c34189ab12b621bc403819b031306b4498817782ee06220d6c8270aee148449a419b860a139c341835506a20c0c17586e11106175449a821704de24242f481ab11d6117c3e4822f01863ce20c4d0e30ad505de2ac81ac82a30d541a88964813f1bcc385409989ce081404c809f022726ac4af409f813e05dc2f68151021a0ebc1aa834f06a600ac2e8811316de20d4318860d021205c60b8810f19b6044465641719b9e369408a8c9a822705dc2e8809f02a204340f883b1073e0d3c1d3864f0c8a21340898dc2813f06240bb8151021a0064015809e813305dc181817702a2043400c802b0132027e87f80bc8133081404f809910f2235c0bb8151021a07c42738355069e0d4c4ed917f05f23ddc2ea88bb092205c204fc1770ba2083449b409982ee054408681f1075e0e7c1a780190056062404c845d094e02f40cd8151021a00640c4802b02ee026422e80bd1126245c04f8202813302640a8810d0312006401580b513b607c41a7819b9d2a139c30f8151059a0d3c6ec8209110102660a8810d0312006401580b50faa224c04c820283130c0c0bbc4e7048224ec1208151031205dc273418984820a9c148819b0312087c2ee893685230954120c20509ce234c148820511a60a9c5b789370bb2231c292851f0eb5066e0a8810d003200ac0cd8240854f081427382e30f0d0a464c188d683370814273821f0bba24dc0cd821f0bba24dc1714241817a10840a8810d003200ac05e85db040a07c427386450c0e0b8c0cdc457118506262738355069e0d4c33d81890bb610bc17185ef0c0e2dbc357418982a207c40cd864f04060624104c151021a0ebc0158113021244743dd4113869e3a440898e1084070d3c6e1419b82a204342de41899236027c44b4177821a0ebc1cf834f003200ac17189410bde181c5b788350bb6177425080bd1226223c2468171813e37620a8c1f1069e139c0a8817106aa13fc2ec820882e309040a881710312139c0168019033605dc342835506a21b84179829082ef09040b8802d003206740cd81510312139c4a0820302ed095649d84e68483139c0a881f10fd20624153893a82a305c40f8802d0032054431d81ad86aa0d3c0d641518606139c0a88189037a) (ReplayFast.packedGroup 6 0x50a007c45f03fe1e448b884870a0600cc02880c7078a0d341f290cb04421d3c3a687510382071c28687410d7a4044007805c8497109402488b883ff147c063845f0a06092c220841f03fe2d5c5ac803300a20f141f290cb0e9a1d4479886bd00ba20746a641ff9f8e073c1de879106de124404181ff022a44542298da0883f0ef43c88b6f021a2d7c73c841d010636fc3e384f709e22244250408381061e42125c5190a06117c3c8803300a201941e2834d07ca432c110874d0ea207040e3850b0bd21d040d986bd2022017421880c50a3e107c08680e283ff1b8c3fa8db281c7107406e80e310561b747258179114e119423a824b060248dc2c281ff0b1d147e22f85030f22043c88a841e8a33117c7e380c708821e2a281c0c708be45dc727412b877e1084095845288bf031c61043ed8b224282063c0c7038a432a063cbe1018e00f428c8c3707da164c29a851f1872117c41285030e99147e02983c5099a1c8c0c887d90e9e1d3460692150d863cc475d90131f5a0ea47cd8bf68a33110461e40c78dd6031c61d8519242a1476321854e885b2ac42168bf087db1bac61d40c7807a0f1421a80c703a2073c375844107da3a5221ac4ed157d0fb61df8c4109223142063c03d0dd6110403283c5069a01bc3ec86c10d8a3cc43a0873920f62f9446c8fad20f212a40d584b30622031c28681e90e0e1c143b084350b420fb429986f68a3300f47e244419fde1d4435e86e7088107ce1a4865b03e61a841d9853d0a7617e48c4890c8a2b3e8c49c45078dba2b74125450387ba27c227fc6851441139e0288f31050a3eb44b787bb0272459465642a39e621d041518fac859b01fc16642ed856a0f741768bda89b3048472a44d5837a3cc47ec8212898f3cc440e44bf83a2355a1f7ce8920b6344a041d115021d003e06280dd021a019407186dd0dbe1a9c007807d07de020c40681171b750dde1ee80531e621d0403c8fad03ca04e42c48377114112c609c872c894f048490044978a6a21121b0c0531e621d0403c83611f5912463218e4881c317a403380351eae06cc00780e102cf13640b3448b88da133442f8722859b04441664479a2ee370a238c7090e2d117e61c82b5187d0b26164872288bb44446d842cd80a60b3222bd05720e9114e818828304b63f42227c73512a511066a18f5b17c1107e72a8fbf186d103e8cd8fb285030f7414043b187ba0ec21f5c1e11f9d04a62f78087237e1e9c7bb913d07ea04a21e9c3271f690ee601c90d0876311fc29e8308875f14d44ab43ab8c7a107a1b8c5e90bd60dc21d3c3dd20823d04184439f821a02da1bdc59306f50d060ed834086f7077c3178ffa86c304e40f288e68033006492a4355803211e2068c01901a1035600c80d481b3006406c40c9803203220d8c01903610d4e00c88fc86a300648f0434f80323e0a1a1c0191c810cde00c857c86630064802431380323fda187c0191e410c2600c83b8805f006401743078c860c1618281cf16f90c162a8922885f302347ee42f38e023db2176cebb09a61d3490c42e98a6a0f143c78abf0e9a138c49f8eba859b1dec4b742c98f4a1d3215ac53505690b1631184d310be41da15ac59103e50ace09e809881f31b4c07c409588da133424b405f806e1d3c3a687510e6e1af41ad835900be05bc04a42a7822203da151c4b320210a4601b82d285171b74886428580a23cc43a0905f231e42ba140c65b0b3509fe23a890c84f716442164273823620a2123cfbb0e4508f60908894843b49340d790c4842f18a44ae420d88d205cc23341b58d861d3c7f7416b8332065c0b585e30b7506ce10d821d0d4906be0d98206832304f41ea81171e6505ce2ef886a82af00647d491e10f750546142818d0479044e00c81b5037200ba07eca79119a40d206bd035040e29e2067c03b021e01ca057c0bd08b602d2056c5f306f50266266907c805b00e4538402b9dea143c78b4027a3d2330a00cc5ab0031008640085ca803323dc5b780270032008434782a70225008601388f7003222dc47588fb0d0a09ec273868b11fe008401581910f461cc40168803060e0ab4163910310f900b601388f70032055c010402b91f623fc45b827b11d61a1446f848b20da1e843ba88eb06a60d4426a84ab2111008623488b711d623ec34284e70d1623fc1aa835300420b1c15a887d113a178c7bb402191d623ec45b868509ce1a2c47f87d703fe219a00ccb6f116e23ac1aa834f120619f418484e7013223ec34e827b003200843e184690bb60cc43978c0b0f3a492c14085c109fe23ba010c8eb1206008446f845111c616740ab8802804309ec33e906d0f461cc4389401991d6240c04c88fb04f619f45b783af06a60e9c1a880af015a237c836879b1ede00641d5887d055e227407e84c71006033c84e88e280330ab41d7839f005a0064010802b0fd6128416282c9056621f4424889d0bba15740e640ad855a00b400c8021005602b488187eb058a21f2057c355005a00641a98021005611a42ed8c0b0b76183444e82af056621f414887ea813319f4273802d00320084015869311fe026415682cb059a0b1c15a88490fd621f444e85d70162237c18682a31005026633e84e70d2623fc04c87b50e621ec43a486010c4e237c800827908ba1f0a04ccac7042e12ac258880301ae238a013c0270132))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac043802e83433aec227410380d63e941844051801e333a01ac265040e1152015cd0107da340a007c03502063f1c13f805100560dbc3fa8035001e075c371813503e5020e0eb8e8480a3040c129802b1a36040c01a808304fd00ae0818253095a357a007c103078a068410a827f001e00ac02880e3826203bc02583bb0856390c41682e3114e0d54835405189ce148c015c05101c612bc1b78103006a12b413f87910442043c88a802a81c712b4081827f001e25ac7f68d9280a312b401a810300660144007827f00ca0f141a690cb0f220f94110874d0ea2142c2f481a30e8206cc35e901100ba10c413e80c51ed2038c087911509cf12b46c840e3821a038c6fb44af82063fb470044ad8206094c01a8103095a04846ab800f020600d4256811d1a36146413f41f3806a040c019800f078a0f947e18751039e47ba081cbe102061b9c61e412d89ce2fda081c78f04fe003c25784290a4a2f8401a810300a61d3c3a686c31e621d047d69079027210c40968bf708561f1c41184f5181a2b0c448896f196a07cc61c412d9f7a41648f38c0d158640946bd812d01163b12257c78f0a4a003c01a827f0e9e1b0c2738bf7095e146607785188a4b003c13f8f691875148e13f914b001d14865fc81211801139e8098c36856b01ac15a44afa3ce0c1403842b5810e2dbc02581db046e0ad48d284f520050c1e606811715790c166178121186d0ba608b8c0c84ff0ba413f8253878a06861f280350066014403283c5069a1d343a88f310e8206cc35e88d91f5a0dc4410805d0342030c188827d04a63fb47bc42e99ab245dc13fcc31006a025c01a8be1115e043413f8307060a1b9c1748c470236045460390f518190ba601a800f03ba00fc2c982e888f3011c8e742cd87d230ea13fc4af04fe45dc748427f801e09fc0ed8035095e12b408683c5059a067c35e8ffe859b00d425784ad023a11e213fc035059a12bc256811d024245dc1e2805304fe2e245c284cd0e4642643a687210ea112be61b82cd095e30c225cc7410952142c7988fad027223640f285350b263aec2c383a9127e03d42f78607044a0412257c035115e04844b98bf7095e30ba166c2cd1d2200d425c82cd001e12b40908117023a35a469a84b71a3d12e661882cd9abe45dc1668035024225cc5ee8be3095f00d401f810d001e0f1408b84af039e38ec39f86bf033e303425bc0ef22cd12be3e0848d0fb912b63c8803488bf076c89a4441846e04bc81c441f88423fa423280cd02c9106e694811d1b210fbe1f282ed8f1a1d3a166d09700690ad6483841b22790ace0868121022e2d9c7078e930b750a166b68117018d09fe090811d022e3a1c64c8dce83ff16bc2dd41f387ba014c1e283e51ffa1d340f28f310e823eb483c84a9027210c4285880910c61102096c47b0776012c0ed812d225a234408384f50052023c14f8f648357190c09a81e1046e0bf417f8317055503c62f385eb07c103860f083ec806b31fc01a80e108be1484669403598fe03845e4803516de003c22f8cd115be334c1ee81f319b2134c412861f21c203c43a783a108d611fc23e8ccb0ed2437c83540e184fe2f24028800f02da0d3463f81ff0f1e1d343a88f310e821af446c8fad12de12a40d58139027e0504654882301c2409213fcc7f1792014401a845f0ade0f141a6806703fe1da413f839b19a22b7456c82850a5a14bc266872319b21d543a68f4f0c3e1d1c79887411ffa08847d690790356050425c81e90d0e170c382428588be16545e481ff00ce0144007816d069a3344391902b0e9a1d442948f310e820a1435e8ebb11b23eb44b784a90cb219741d481ab027204fc0a08ca920ce1cb4070c07d01c2325a13fc27f20ee1d3479887411f5a12dc83c427f895e12b420f4099925a19848274035806a45dc04c40e58cc21ff204ccbd70132117c00780e5077e3f540ee8aad17b62f54073835081cb117c0078099077e24bc27180350a4644641ad8043077e3f54497803109e613e45578333178502665eb852308be14d42c98bd301320bb45ea40998a4600d488c845f0b2614d45e9809905661c8c4a98139178a1d345e18ebb07521cb201ac52308be003c15a852509ce33ac21483bb059a34341ee847515fe09fc1858ca11a261ae401a903f037a107441580e51f1a04cc1d88646859b148c15a852509ce33ac02982cd1a26445465b86f10daa25ba166c523001e0ad429284e715de33ac5b786710f52328420e911507de0b3465b44e796de117c1b7800f1ed214d42c981dd077e2ab44978fd519de0e4427c84f30c5a23d41d38ce909ce1d3437842b58a46149415a8cd483e716540f942b588be003c1e28f690a6a164c0ee8ce70a6633a415a83dd09a63aec80c453395c614d40298067001e0f141a681ff099a11b4391874d1e620a1475d8fad12de0e741d480f5127e04e46568fdf0c0e089408681048a4b117c0078bd71ed22f32291c45f001e335429191771781148e7b48c828a430f7423a90e0875f0efc2c883ae8a3f13348f14519884a465222fc45f19ad140e02391988923049414f810688bf1b9c63f41138226385a007c45f001e32f222fcfbf001e2f2215acce9056a33ba220c3dd09960ecc2c7427f8e5209fc09c8431083f1c747d641ff878a1b3c3a1874f2211031e7438d1d1fa634ca04fc1e9013e) (q (ReplayFast.packedGroup 6 0x12b65e487230ea21af401b81c5081b40fc63f4335823e4802131c771071e004400d8334844311bc08c825283eb0ef41ed85350b2641040ef837b12663e8c27884f708261aa41b341c383be428a0dfc1211ba1067e01384ad004e06fc0e18263004e00f40cf891909da1ce47a887510242045c4128e1b1c5e088471a419f8386098c01e819f038a009c29f8215081a2c2c6c18d371396045c23786c30cbe1d3c09c882503ea3622206c1c5081a3e220cfc0270a7e085462c8c1318922b245f3846f15560f2c2c986c3033e1d3c5fe87b9027207d47f28c5e83eb0f0424b81f503e1098e01384ad004e00f4391874f0ea21b0c35e8aab181a098c69b41c3838612bc01384b9004e00f448c87390ea2209426a90b11b0610cc6c444d598b210cc62f44af804e12bc25ccc5721623602257c03d08ed070e0e18027095d12c60de805a895f12bc1de8e8c895f0d4c62c91111b05070e01381c3095b315c8888d808387009c39187510d7a30cc9178d5a837f32148888bce82df04f42668d1680bf0d2c01b804f00ce13343918d170e9e1d4402f813f02821cdc35e90b506b640fc20181c3037e05bc7dc4247848e3d0a004c0091e6511de580891887db39441f68ccc88a73a942048dc687e310241f840fb89da03ec378444f8296249a21ac9c904d50cee1e5803f0869085e1ed83850412164419d8217040510c61378c9088571b1439c8918881b045c7094207840e161a1f6c1d11d010f360138ccc875f0f1c1e58d82817f089405f40e1867e07742c990290c72063407a81e10a6a03842c886390b360bfc17b865922410dde267846d20350a361d78aad09c6073c14643758e9e1da428f436fa256455a197c3dd03da0cbc22a4355821e269c68e40bf877e049c05f42538c46217c7f242218b2218e459e415786621ff207bc5650e023f0205fc47b0f2d009e00780bf190e003c0ab80bf15ce07741b78535004e0efc5568fd51a06039c1898cff077e24bc2798b6f1faa18b435782551fb603dc4bd40bf8442094c0ab85930a6a0f748208b6f004e0efc18980bf125e3f54011860709e6199a129c25302ad06860d0810a84a707747b48b6f001e0dbc01383bf125e095412981271fb612e44bd84010e6a42cc5ca425389c6094c7a88e2518963b4c5548dd684a704340878b2d12f5055e2c9853502ae1aac0134157804e003c667835508f6003c7418593024e45740ab82530236348c8a88f9110823e9c87d82a484a74454129415782ae046c1ba86c106ed0dd60078f311f5a04e44118dc682af003c0ab86c100e60fb442083c482af014c23d8127161a01ac29a83bf06120f0c2c98f310e823eb446c813903ca45940ab85870a160dd21bbd11520c2003c7108e6286ab009c0078e83079a32c470481d1007a164c29a83551a720ddc360906100e638940878aff1b510f361e68026880f181c48743cd86aa0e9c1e643eda0c201cc01e8e62879b14d41aa800f0b26333c0078e83022a45741e280730d820ddc6ae43c5807a00ec6dc437787a20dda1aac3bf08a6003c6ae800f199e003c8ae8354876303bc0f943a7877e40c21c5c119196103de0868bd1196203dc64e43559d4e385479b8dc685473fa411180ef084218dc78e4255877e10847f4822301de17fc171862d0c6e087c23b830308d214541c841f383c211040148ac08367101c206875881030ec41d34051899e340a013c1f3001e0dbc1108053004e2dbc0288081229609542c9819f054600f4029800f0366064470a41b398c606cc71c42a3984a3824739827f8066064212ad14b077a24e45b781230b2614d400783550d821ae413f808700920ef46128b55006620647ab8fa500da073c06e81090242392405a82df1d050206028802716de08841b7914b0b2602040cf83d1001e32c45e88cc3167633fa0cfc3bd127214d41ee90410b3619848c28fa28103452c2c98535001e2f446618f5b06aa1ae2028c051001e08840138f69033e095480986c105460f7404042a38b2614d475d42559b722ffc6d481b3838a46e20cfc027044201447b483bd06a6067c040d0130d8a1af4007825504fe404c36580810d82019c1e6803b07a2014c08e8f33027e11b479888d906221b1435e834d0366003c6128b531e7a244415181c703821434491902d0dae1724301875884ab003c6318f5b1ce5067e0078dc6804f08841b7802700a20e440078e8f0b2614d4007819f1d06048480588b51ea21b0427184ed1d762bf4612419f807e164c00781df025e26cc12a8117182a0b4c0cf8e0884ab164c09789b30a6a09541aacf311d763eb41d484b081f304f407c402786de0e4401385930442003c1aa8e8302420e2c6eb8c4b20263e2436081bd038a3cc473189b311b207748fb438b801e25cc45a8bfe86ab0dbc1c88593001e077c19f83551bae312c08e90131f12135436043558b26003c4b98bff06aa22d408681171b5212e412ac7352166123453441a18f4e3ed2013c221001e09547418ce5001e06841aa804317a20b4c01341a18b2614d400781dd193a254c20481a1023e1cec1ee80f51e8e33fc30d911286ab36e41488bfe84ab077c2c98535001e339464e8043081206841ce83dd01ea095467f861b0716340a13fcf5b1869094e0078d752236352a110c00f1ab9087626f821c833f067c35f873f1c7507ce0078ea48347) (ReplayFast.packedGroup 6 0x164c0f6823a848f0cac52f89f880ab021c0238b6f03ba07d405e80b5015e11441c3801f00aa3b140ca423b9f6a0c6c10941ff87b614d42c9904103fe07b41e941ffa1ca3dd43db41f5810e01ac11d8235156a3e9c7b68f75069e15920f8c617054905be1ba872280bf05bc02f41038f4e430415240c7829a199426240138796366a005c0130016394a009c00b004e004c74d4037956a3cfa009c0c7006e48ec00580370afe0f6c0098e150a6a164c8208b6f03fe3a0c0e8803d022a01cc3608d5d0f4a3a9a009c00b00263a3a01bc00b006e333a063c00b199d00de0058c350016004c01e83db0a6a164c8208b6f006e073c0e88e83018e3a3c1de893306f63d747d78fa30046006c22287b706be0ffa063c5350b2641045b78e8f077a24cc0818e151d4a3574753804f032100de005803d00de1b1435e81c5207e3572009c00b199e004c0058c348027002c8588d5c8017009c01b80131846002c660923b07da47fc6a44013806e32f401b8c21006e002c1ed83bf0a7e085429a85932476410406381f1039e2ab472489330c7a18b488781ff09e23e8c1238891082e008c009836707fe0df422a90ec83e30f6c29a8593208214fc10a88190d821b0c798874f03e207fc0fa826103ca1624288824700263e7a0fac53f042a353c378827b1aa907c6063853f042a164c2bf8d471c0a098483a81e503ea399a063d23b0b2615fc1ed83bf0a6a0d5c06381cf1c9224cc31e84e30a0a08bc7a884db0e6a162479881e504c234bc08a8d44818f14fc10a923b0b2615fc40c91ff0d8a1b0c6978d450e721d3c08a822f051a138c6aa81f10de2353a01bc037004e031c619424787b60efc29a8f3f154e13dc44841ffa476164c29a835108ea07c40fa802309ee13c487381fe818f00dc5e4803d001615fc01b853f042a164c91d80c7050a485412383c707b614d42c99041247615fc29f821500de1f6436084d105a60e4c21687a51efa2fca1c9c27b183d0b4e5f28c11211e3102142c3db0a6a41041a8847503e207d401190e7186213dc27881ff83fe18b48be4247a4762fac90a91b6818f48ec01e833b12322f7c5f1873f0d9644ca01bc0c7079a0a14123800b018e0f6c29a859320820f1c2bf80370a7e08540e282d304f60ba437887510d7a1032174cc9113e632ea169cc8313e632b2142c4b5048f031c005853f042a164c0e28c7f0796013c01b903f0d723cc403c81e503ea334a063c0c7006e002c013923b07da206436286bd038a40fc6ad40c78016031c91d9111078e085e01b84bf1f85031e29f82150b26031c0f884e32476071410b9111097d085e58a8b1c83eb0d4401183db0a6a41041df8fb50b12198428883ab03fd07c61a8802500460f6c29a9041077e158c31e862d09c207fa0cfc04f00ee04e47bd40c7a4763a1c71086c50d7a00dc0e2903f1ac1002e0058c210016395400580c7197905f63a684c721a1031e063800b004e39420bdc7cf1395031e06383db0066002c29f82150a6a164c0bd84ab078e133439187d90e9e1d343a881cf0d863cc435e8829139604840be8261207e07940de8fb504260d2419f92331cba1adc6b7417d8a6a164c8208d471a5e0ef4081893282f7002c063817d02f60f6c29a8593208200cc29f8215033e0f2c1ed853f042a098c21f8e6909a6408c84281171c0905ee24b81e50cb60f6c29a8593208214fc10a819f04c21b3c3618819039e05ea0cfc2631a8d05f60058e5682f707c43c140c792e6018c019800b0b2605ec06383c7099a11b439187d90e9e1d343a881cf0d861cdc79886bd1052272c85a835b021a048420084e30e0215940be9099207e03c440e417d9a3234bc6a280ef202a474a0bdc00b07b614d42c9904112e6018c29f82151a860f2c027905704c201dc0f28139092e3ed42c486650a2605ec41489cb021a048421f80eb2046059419f8e0282f71b0c100874f104a2d82063c59312e6018c1ed8dbd16b6353c1e5804f20ae0804130807701de20a44e581e5027204347058fb5009a1eec883400b801630dc8888d5f0017002c169803d033e0f6c29f82150a6a164c82080c702f6133423b8c31077a05f40e785671ff6040c30d82e9240505f601e8a9682f70cec1ed85350b26410429f82151872098c61840c780162f82026c34902c9002e169803d033e0f6c29f82150a6a164c820800b078e133412384770e461f64027874f039e1b0c5558d59077a24cc0818d30801744440e282d3007a067c29f821502f6002c0be804d2026388455580c7071e07d2026c3db0a6a164c820853f042a1b1435e8f43009a098c26983db0a7e08546cd838f0f6e3d4c2888216801707140be83bd07b614d42c99041007a14fc10a800b155601bc0e78933020612b2005c3bd07b614d42c99041038a14fc10a86c50d8e1b0c35e8f470e9e3d0c1f1800b07260a140e78e491266186c081915b095b098c69e42858b2600f429a8f2909c624cc2b181df0c36456c49188dd0242031a0becd7907b610fc8118d35139612b436181390e9e22c44128d7e82f70714169803d20f613b458889730e7a1ce47a8817b00161bec3a8810d0242073c0be8825044e0a148ab86391acd085e21d8443042d12b608b846f0cbd0b4e6688bc9095a12bc01b82d318fd12be8888c82895b2f240cf83db0a6a164c820853f042a12b488882631915))) (q (q (ReplayFast.packedGroup 6 0x11642c086a10fe601ec43b40c18196138c005805503ba3da42c983db016a07f406081ed06723ed43d382b91d0e04a40ac82c90ea638642048da28183015406580b503fa002c27c83db0a6a164c8208b6f03ba3da40b68f63050a067414783d3030a063c76281f701823ed47fc918721de16cc0648543134625fc3e289b887a707742c9832906eb157c0188509066200940ca432986520d4e4cd8999131a263a194c61d1d1506760fe84e316de0ae4743819d030a063c76287f3019204a40ac82c90ea6490c6d1428580aa002c7b180cb016a0f6c29a859320822dbc0ee8f6916ee0d2415c8e87050a00c43148fdd0652072c0c28ec51eea02343f083528653138c0ee819c850b0d2406584e3001601541ed85350b2641045b781dd1ed243bc0ce8185031e3b1406880c9009906760fe821303ca04a414284cd02b3310c6e98cdf1552387205ac00b07b614d42c9904116de077402380af03da3ed43318158815f011c5b78085016a02bc10480e8819701541ed85350b2641045b7800b03ba24bc2b283a51ece032c0ce8137008e457c194808511c20dd4135432983da053419443cd83923b141bac0e9089d067606580550016164c0ee8565125e0e941ed85352082067416583cd03fa0dd21e6cb6f008e457c04288e10462052c434419d81960154005859303ba15947b3870107b614d48208b6f032e072c0ce81fd05aa1ad41c983391d8a0eae224814b09850e4e15c8e8b06bf271c4d8868513750b560fc8496833b400c023819d005202bc85240cb80aa002c2c981dd0aca3d9c1ed80cb026e07f41c9835f060207b419c8fb505720b544cb89c71346270c4d8827584ea00821c9c1fd026e0dd62eb924706cf072c0dd435f80aa032c005859303ba15947b3870107b614d48208b6f16ee065c762835383fa04dc1ed85350b2641040fc820b1f6a0ae43038ff91d0e18cc2dd808d088e0ffc20087531886374c66f8e1d155235b2065c593001607742b283db008e032c1a981ed05963ed40ae819d210e197420343538196002c0ee915f008e24bc1d2859307b614d48208b6f010a3dd4470826b01d2091e0a9891c82d72a6454a867b14a9032e00581dd22be011c02a85930aca186c49783a507b614d48208b6f1ed202f416580851eea091c11888e1005e21dc0658183081e100420a816b0c0e18a42c581e500f505be08c8cba80f70f1c09c816f157a01ec1a983e309a2391408a8d0a86a71d3c3a687371e6242d440a8d7680f701ec6b642cb8b2607b47da865d0fa5091e00583db03ba02f48af804700aa164c49783a50a6a41045b780851eea08c401788e1019607fc0c1840f08b206ee4c591a1138d02f6023917901790216023801d005202147628195046a09ac8f581ba8463011c47080ff84d63dd422180e901b502f60239039200602f422880af070d01561ed85350b2641045b7800b03ba2ddc02a835309023f4c219814901ee13e42af819904e208942eb87150cc229742c2861909963a2c07f837d059606868ea8ca5023e342a0ccc14907b641048df87a7149103de29a8593208207742b282a104c203dc1468c948217091c4fc823114460adc51f410180d6021c02388e103ea448a02ac06b07b614d42c9904116de002c0ee8f6916ee01540d085d704c2042c00a802901163b140cc8ebf09c613e41a28ab504260064080810d10160b4c52d82e185c23d447728ee1143a3782142c12905e641da080c00b07b601540d0826116de14d42c990410216022c76281dd002a00a475f8345042607940358b77033213e455a8019044a150427185d71ed2202c0b2813902020a1430c858106a227dc30e4351938a4754170cd1119de342c1708bda859726d44c982cb135d09860ee859304ae08ec9238205831a1592085c5d700d60f6c29a859320823da45bb80f709f215041a78ab504c2054c085820520cd09861ed85350b2641047b48483021208162d987a70a8616141c0846881ef0774130815301ed06861ed85350b2641045b7800b16ee09c415084f9156a068400583db16de0a84138806b0a6a164c820820505a3072c7ba830e840b14d40058b7716de0f6c2c99041054213e455a84e304e2081402a81dd1ed20d4400583db16de0a840358b770a6a164c82084f9156a00642718271040a043402a81dd1ed205b40a9815d02c2042c83391bd0f4e16cc2c2854306bd0b1e16382d1146a0b0c52c435f85a60d7c1be82c705a22a344c48a851ed628d2168c2d10596287a163c9ef14160b1c4fe435f944e28041688a6c86a33a1c1e3810d02a60584094810b237a084c74581e509a20f9c179c74f0e9a1b0c798905f0002013c0368bca854309c429a8593208207742b28701032e0a340d0c1ed028e0682146cec50e660602138c5350b2641040ee80150052022c0478195033a3f740e58ec523d609c2102c00b00aa01ac1ed85350b2641045b781dd1ed22ddc13084e309f22ad400c8483218e042408287a7054204e40db858b132207941a291bd050a0b3c102828d05a70b4c26884cd1dc23d4468542d39d5e134c6ff8d111e763b92146c9bf05a22682142ce871d160f1c268812921164122094cd6d1ad2347479d8c8080ab0f6c29a859320822dbc00581dd16ee021c091805504c207b40a384f902523ed213dc1dd0aca098492381cb1929098617985648477) (ReplayFast.packedGroup 6 0x36ba0c1c00b030600640f083db0a6a07ec0fc858a83f70cfc17b83210c2606620c1c00b003207842b283db015e0ef411d81830a8616cc0cc419da30e07ec2c54199867e0dba0c1c3bd0306002c00c81e103fe0f6c11d8b6f0aca138c29a9041015e0ab40b68027067e455c0a982f70bc20434092815d03d60aac30985850d3e142c1c0837d040a24742328a53033a09ac2fa826d045a0b4c02881990ef2149a116c5cd045a1c347b789dd086e2a2a0c1c20907b6002c00c81e104762dbc2b284e30a6a410405783bd02da02f419e82ff05ee054c086812502ba0aac1018613030506667a88d751da61e947124183830608140cc8a6904f71a0c53d40bd9eea3eac13540af803204bc2c980af0032002c11b81e107b6157c05e40af87b614d482080190016078411b82ff05fa0c5c05742719bde3c041f88ed284c30f1c22b424781b62932122c9fb13da0abc4fa424189f22ddc1ed853501020ed47ee8445098508d605381fe840b0b8405b41ff802a45b201bc06b006d06860d08e8a83eb0fe41fa846482e705cc5218a19058228aa0d8ca3709fe28c20ceca3913aa28bc51d830d146106664c089d710a6292a0c1ca2b145a274c513830d144905ce4da89a90576267a0b7c9bd139e27044e64159884e02e20abc04700d6021c4708f2a82ab17cc8a6412993b228a414d8a4081ef3a0c743868d1d15039615b8a3c81b70b0c1588a1a81830f6c2c0805507e60e3205ac0c11d0502ae19383230b150216745807b80f605bc685407b8242045472240558bb63e2a00cc3db0016164c0ee80ab003201ec11d82cb04090066055800b00aa3a0c1ed85350b2641045b78f6916ee175c05a8085026e01ac06d84e309f21c5455a815300321a8c05b8a611d1e3d4467e8cff06ee327206dc1dd0b261c0407b408580aa3a0c05a80ab0bae002c0ee8f690b260f6c04284e309f206342a087150426036c4e287f30b02013405b8a5d0abe055a06dc00b0156164c7b4805503ba02140c684f90e2a084c11f84e31d0602d42eb83db0a6a41045b78b7701b6157c07287fd0fe60cc2072d1730d42096c3f78ab5066d036e351861d016f340c7838df31e763b6205ac0b519fa047c64e40b58242046c6f640858bae07742b2827b248e07f41b3407b8156002c1ed85350b2641045b781dd010a03bc11a8f7500f602dc2c9800b03ba06340a983db0a6a41045b78161016a084a05bcb6f07b614d42c99041001608d47ba80ef03ba0214023892f074a2384123826a80f72dbc1ed85350b26410400580ab046a3dd407781dd010a011c02a8e8316ee07d405b8ab3018201ec3f9834e80f72dbc1ed85350b26410400582351eea07740428047125e0e9403d802e81833d541c58cfc8157015474183db0a6a164c8208b6f001607745bb80ab03da0ce47da83270cba1e9c33182b902ba030409b8271054213e48df40c1808e03942b28245111902ae00581dd00aa0f6c29a859320822dbc7b48b770182036c27184f9015604dc0358271156a3cfc00c8199026e0434741816102a646fc16391bd00a23d447688ed3099e3b6207fcf3b10a102ae00584e31d062dbc0ee8f690b260f6c07f81290e6602ac0ac412983ba164c8aa8155025207f20acc1dd0e660dd41a482b882ab07742c9915506a63d8c094c271020903fe741815b05721ccc7b191bd058e0b3c0a480511d1e114c1ae40db8182002c0ee80551d060f6c29a859320822dbc2b2870101ee065c39981371d8a0ae41a481f71f6a0eac7fc40c1801607741ed85350b2641040578b6f010a05840a9815d0182072c7628f751239014667e805119fd032e55a81048157082c15c407b830606ea02ac3db0a6a164c8208b6f0016077402a80cb09f201ec09b804701b6029c0588187031a02ac11a823b1eea06c43f090ef1a4a18a43038303036e09ac221846481b7002c02a807b026e011c06583db0a6a164c8208b6f01b607b47da815d0cc603967ee8089082a02ea06dc00b00aa01ec09b804707b614d42c9904116de077404280db068a05540af8f75123a47ac60c40db801607745b783db0a6a164c820805500f604dc042804701962ddc06081cb03923b141688f7501d243bc05d83cd03f214d42c990411f6a3fe432c815302e6036a060c04716de0f6c109819502a6057400f920515660a5405ac91d23d501ee005859307b601ec05a81ed067209847da87a7018102d602a807b03fa002c06584f916de07742c98b770a6a02d4072818d0bae1c5410983db138a1fcc4d9858101020df41d084c081cb01540058f63016a01ec0fe80cb09f20f6c29a859320822dbc5bb80c106920a3c1e98ec503ee11240a58fb50482130a060c0b500aa01ec0fe800b019613e42c981dd057203040e582d504560e4a060c00b1ed2138c2c981dd0426079409482f3208d02d602a807b0016032c27c80c10e2a3e4c11f825b02c901ee06583db0a6a164c8208b6f0016077402380b5030e063411a823b1eea021401790ef00f603fc7da849701c903fe5b781eb23d6052c07f407b8b26002c02380cb016a061c0ee8b6f07b614d4820818d0476021411a8f75005e43bc03d83491ff206dc0ad80fe80f7164c0058047019602d40c381dd16de0f6c29a9041031a08ec04282351eea00bc877861b1ed2015410981e503d647ac07480ff0886103c0ff838d0802)) (q (ReplayFast.packedGroup 6 0x9c29f8043003215540c1c1f90b0d03fe0138013001613ec1c8853f008600642aa856104260d940f681eb01ae03ac18180ff0e6603dc0b9c247048903fe005853f004e004c02180190ac20c0c0ff84fb07221554271923b088229a40e18173015e3b1c07f8ee8815f134c2688ef2808708545ce40198026002c29a804307ba00642c8865b0b36060a00cc00b1faa164c005808d00860f7429a904100260ef41c883bf0016006427c859b051e19847ee918508720cfc05790230bc9006602180190b224882053c0a7026d0066009800b00323da41c840198b26002c046804307ba14d400c8013035e07d60fc85888033002c00c81838b2602360ee85648033164c005804307ba004c29a90410b3619847ee81dd07ba004c29a859b0cc200d40058885004e3fec1df8183060600648c2808c8307004c10981eb01ad006600581ff0031023604680e199ba3b0475c89731ba10066005911d0031035606c846681a7099418d8319040d010e00581dd008502363d3810a8087002c00980430b2215948288183011a1e9c01385351c520d241c884e3155a034a046c027002614d400580430b2238a4828834901ea41042b281830cb23f7401a83a509c645545568b3f01c207ec2f08187032608cc0f591eb019203540469067009a04340fa8cf11ea23b1a0fac3af03ea33d45e78c8504c232ba0facf511d923b2c90b8dd483873be467d8ecf1e7637aa05ec3fb0179067671181151d71060e29a839d0aae166a0b9ccf509a233c20a5c459129d02ce059814b124a293a0a5ca6f14da19cc535414595ca2e445cf8ba100a22e8a069ce270115030617b810b0115010e0058f69002607742c980f50a6a15942cd803509f23f541df90ef004e19ac2d98042815f057c233404387221eec2718043011602bc713816102c605cc2338187032602f606c844a815f0c0c147810a81173a0c66e8ec11d0e3ae4028c03f2079010e19f8ec305f607ec2a1815d1e3900de0b084a48027004c1df800b125e00dc1ed853510e900de009800b09f20efc5bb83db0a6a3f545b7862d111222447ee86af00463502012cea7099e3a9200dd1a9152900660f091ec8027006400983db0a6a164c8208b6f00162ddc012837b125e3f547ee84f90482111423e808101561304011801b07fe030419f814b1d8a1782012c00b0032004c5b783a107b614d42c9904103c22ddc01285651cb618fc31785bb088a272426180c70f7900961ed85350b2641040f08b7709f2157c0128493223a0a7c1124025a2b20cfc1d083db2082009419f83db0cca198415585bb05f611140a984c2804b0e841d283db149213042c2815301a60e0c012402b8072010c01f8bc280430f6c10483850179004e010800b0032078400989e907b614d42c9837b033900961a782fe8043002c5bb83db0a6a164c8208b6f002624bc27c80371faa00641bd81e113d20084012810d0056162c0f682ab00a20bd411b821e80a314d42c983db001607844f4892f1faa0434015858b03da2ddc8208b6f09f200dc1bd8fdd065a3cfc1fe816b117a09b2015c1e11ff21eec387823a804b002c1ed85350b2641045b78013125e138c00c837b1fba07844f48f69004a081404480ef08810096010859306be002c5b783db0a6a164c8208013125e00641bd8fdd00420cb479f815d03e900860058b7707b614d42c9904116de004c49784f9006e3f54018861b09c600641bd8fdd03c227a47b483030d6a438c14981c304b6065421d816503ca118400f8025021a2acc79f820508d600ac010827100a23d4401986951da101466588cfd193a3cd4643402b89c605b41698a8b130a2774518858d1505004e005801903c20f6c29a808b0c5e157c2ad863900260b9c8c3819703ee162a010cc4b18c631841bb8bfe80270064045863f07b614d42ad90410c5e002c5bb8639028a3fe412f85bb064a02ac3dd81e10abe06dc05783bd074214fc2f081bd004210ec0098165020e03741368051005631bc03086bb0d86060a028c9c70d0a26c2009c10d024a0574232840100a200ac6378279078e004a13cc2750eae00e41748d1084eb33bc7708de1242e3b92028c27500a21d5c76884cf1da509d626984d118de363c7c48d0480430f6c005801903c2022c31c81451ff20c942ad863f0a6a02ac18087bb0abe06dc0b6853f00420bc44dd8a55148e27745038a1501e60a5a010c2ad05ea05740108a9114aa281c13a8a30804328244c38a9314ae28cc13c8020836f0c0c1758196828b14d4045855b07b6162c0db9041003218e42af862f0c7e02bc1d0800b16ee396c0f68b6f0d6a3dd413585bb088e02341c383ff08b624740a2815303f206ec10f816b04db09b4374810f10a237b2136c21f09a6134465987cd0ed9022e2c9808a843f0c5465d810f1b5d060e4148d0b099a3442015c02b1c7e37cc6338f0d1552363204ec4d322a5022e05783a1074a002c00c81e116ee0f6c29a90410aca13e40c1821f0466061c0c9808b05b60b9444381631eea00bc142826d230e0a3c2d9809d08ca034c0ad8106850b14d482081b70c320be4135426d8cb219747ee8f75005e02341fd84348117002c00c81e10aca060c0c98187031a08cc10f84e307b614d482080af077a0e9411d85e11eea47ac01780d90116391c2c08b8106062974116c205072e0c546598cbb1e76) (ReplayFast.packedGroup 6 0x245201bcd151e363c640288ee6804b002c0098249004a00dc0ee80cd06720d1419f800b05de082c0ad8197192a17743fe8243043216b41188aa5011900de0098025019a0cfc16e81dd0016092427184f309f21424305803702b6058408380b5133900de19f85a9019a0b74124833f0a36056c0b08107006e291c4ee89bb01e60af40fe8e85056632a2012c00b002609240ee8091004a0924048809d02d502f6109900913c50096012816a817308dc7619039017247e415583f704d23f7201bc4d31e2a31bc92780368123135c90986b48117402400d403789a6134476d402f8a2e006e0aa91310719004e00d8013077e07748aa80368037004c1df808b03ba15948aa856909f613cc27c8539005e0e4400d8090815309a405f402f80260efc0ee85690a72159427c84f30016183c8aa80f521de022c0178a5d01233a2c7f49129093e0aa4357810b04ba08fa017c5ed06060bac1a181ff0d5e3502009c00b005e004c0ee856509f613e4869828f011b082c1c88a78805f0774009808b0aca13ec1c8802f0016434c2718a79037a05440c7808d12960304085800f1d0502362b284e314ba3a2c05480b1021603bc8fc8f62805f159427c800b21c6484c115401b94d209ec526401383ba022c017808d01ea45540098155003a09a42d6800b2322056c0b09067170605bc05a887709a2006a009c56509e603d4017800b002643bc19c8090802700bc1a283391eea43bc2b284f909e645540059191011602f40c981870e2a058c0d180131e46215a05ec02f011602340ff8339068a43bc2b284f909e6056c0b080cb046207f47b18328811b0a3c27c808c805f022c01785ed0bde297458d8af5177a2eec5df8e8b0796048426690850ea600fc200894f173500be0ee802e817707c47b1806b061102de0a5888481630684102402f8aca13e427984fb01ea022c00590ef005e06f41758151012202a452e894b0216274452d40a98aca138c8aa8e8b02160b3c18f82050e5a3ab40428f5117b623b464840a798de021401c8f51224e3452042cd7f1dca3b841648e2a805f43bc2b284f909e64554045800b042643f480480a904ae0c741158a5d1d16042c0c98187047e31d40428a79138a03bc05380b108ca0dfc01740a9801615942798213201243f487784f909f6138c04580c914ba3a2c05480b709e6040404289c4816f0d4405b40a9821a0814023823511c207ba045c1e122aa022c05e81e10aca002c86984f909f6138c8ac833f072202ec33680d105d6063452e80a905fd034653c833f0bc203268dd822a811707848aa808b017a07842b284fb0bde17b48ac833f14ba2bd459b8b9b12e62ef2045c1e122aa022c05ec3bf02e9022e045853903c2159427c8f23076e13cc27d80f50016456419f80bb012206642f08193046640240f78f75071a0fec470408b83c2159427c84fb22b20cfc04580bb867e15942718257045602ec10990f703f60bdc52e829d045902ee12b8267067e0c747c282fb14ba02a6092822c811707842b483a50aca13e427984fb09c6455407a800b0122022c2f04091830a072c2dc8ec5031e0364723408b8cda07bc80482590456391c52e843b045a3f5c2dd4089a20a148202cc1d109b1005600a80bc80ab17bc02a4043877e222201ac26312c1009e033921e803303440a74013811210541a780ba801700d41a480350b2214d400581dd00b224fc820853f004e004c02180190c7218a4081892f074a1c047b486370722022c054837309be07e42c5865d1d8a0a34048818b008e04dc15c80e0815314fc01380130086006401a85910d1207e47da408b832e32543bb903521e6044c8ba4059806a1644009853505020162040c12112450166005853f004e004c02180190062138c7b480350c6e16441c88059030a06bc8da808101160eb40a28ec50123032406a408b802600d42c88059035e14d40fa4081806a16440098059035e14fc013804300321a240c14059804e004c0058f690722138c0ee853f0086006401a86290c7218dc2c8853504260d940f681eb011601647ee92370e66166c0b983a90512175c135843d082a32d201ac00b1ed2164c048853f004e004c0218019006a03340058391210614d427984f90abe23d404040a58b621ff2048c00b03ba164c01a853f004e004c02180190a6a0e44048893f01fe221c0fb91d08123164c01a853f004e004c021801901a63fe404881af03ee161a048c0130a6a164c29f80270086006401a80d31ff2166c1d6800b00620e440ee80cd01ae29e419f834502d206e40898ebf032a02940548468806b002c7b48013001600d42c981dd0722009c07f853f008602441ee8535208207241978ec50e020f740cd40ff9cf6065a048c00b1ed200d40058091077e24ba048c0130122002c1c880350b26077429f80270086006426b83730dc216dc2d385b10c9208742179088815f02bc74d4091806a002c2c98f6903ba065c1818058806b14fc013801300860064005853509e613ec27c85550abe00d4040839111e90166009821303d60e4406b4035806a14fc01380130086006407f84d7001613ec1c8855f09f213cc0e185ef0c0e142444886af102e128201ac00b01fe07240c6853f004e004c021801909ae13ec1c885550ac214d40e187bb1ff20bd47618267006a04940488059075a0c3a0e1c013035e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c0898eff0b2a0d24137843322e638c42e889cb019a1b0488b87fe822700cc1e584d3104a42643e8817c81af003c02783cb16de411c80b809f0e9a075c266846d01e2482c79880ff00ee2ce45b58b630272032a04cc3dd01320e3c1c2409f8066013c1e5904720761d3c3a68a7121a21b0c79881c1139601dc18880c3013d031e06380d70016335206bc0d70217444465e40d796de035a084c1070c5618d427a889f156a24b421d90a681eb133439188e901e9035e0078109199a165406b80608213003c66683cb07ca1d34798810919a641d4654410987b60e3c1c283cb009e0f943a68f3100ee04e43a787690196334c66c8cc9205e3d3c19a810d080220e464b40cb87b60e3c1c28125020e13d427e8ab5019612449084107871e012c72d836900420e8400b40fd8292120488e8765011f1244047889f01f9031e5b780c681fb076c240801715a24472063c3cb009e0f943a68f3100ee04e4007876501323332058c01b16de003c05880fd018e323c6ce800f01fa0ef458b8f7d006a34ac50e8d98818f002c646800b162602646cb8723143a1d3c69486c3009203bc21289cb117234fa058c0c7191e1bac6a9804b020e366450e80b11a5614646b84107801e361c1c78fcd0ee223c46958057128e404c1a383688207186c30f8430818f31fc0638101801e356a063cb6f071e0f6c1c280990066031c6b083c7099a421408b8d1b009203bc21288b91a61031e50e8d6081330e3c10483db087e23c4063851101d6026488540ff8066013c1e59047219a29c43a7874d0d863cc4809881c81fb361c0058d8481eb40ac3a740f380163a5205fd1d70e8a42e200dcc31017e006c72740bf81e602fc6658c3101ea03f4070c12101c103f61e4803301262e246b48b85009e3fbc8668a71098e1d3207ac0fd001617ec07a881881fb3af409080fc817f332c0798c31017e03f641480f58d861d3c8238d5881e703cc66584b7186203d47f7874f0d86272c70840f5825e3a5c005845f037a00cc8688d5881e7332c6e18d590796039682a901281c306d441440b79efe02da06dc4e9000903663e88de681830f1c06040d7899a334a06ac00f1d3902be1e583c7191500260ce8479015d000e08b896700060022069c3bb120a41fa068c3d106c103361d9918110a9032611c815881830f2c8fe40bf8242283a05ed0850fa206fa05cc92121b501c67db8070816f0e3c09784bb009203bc28c8425101e0e741b58469003a21c47a9408b88da133404540b18c4a048424540af9d72046c6ea40a9a11e1b045ba40a7800225ba052c15d094502760078ccc812304bc407408d8c4a047c245408b82423d2411e4017828e0a7400b401580520052042c00f19ea1bac7354081801e3a7a03dc64d1ec213f41b64061871e29a2028c1b5201500c6361900a805f003c619402582362fd200fc4cf0c46020200dd1111ab1005e092810680270774009800b004a190c31e896b002e007c0db801b068a01ea00dc1dd077e159c29b893f0c7a06dc4b586430c5a002c0288b830b7248741b983910d5e10ec00d801d1fc5007e0098031004a25ac00b863d0c8618b4005801f019a2e0c030820b005d01867ee84f307221abc4bd843b02be1192017c34509e60efc0ee8a7906ca2a940b088911fba3afc20c84a0803f004c01280610c8625ac00b8e8b0c5a077400582490122007c0a882b9093a05740a98085072200bc17184dc810b3a2c0948244803f077403084f3006225ac31e86430c5a002c109920701fa0e4400f808b06f200bc15c88a70842491a017c49d0cdd007e00e801f23323afa00bc013004a18f432181dd005e02141058345032e325410c8243002e4662042c013005e0b74012808502c22dcc4bd40858aa6033432183bf01ce056c0b0816322ca25ec2f985f105c6107c200849b06120f0c01b81710416271201bc02b208900be00980250c7a190c31683bf03ba002c0488037127e159c29b80510392072c2dc8373072200bc00e80112006466492340518426065c64a92070a06491a01bc06109e600c400581dd0122014410981cb006d0186321862d1ece02a439940518016077427980310122190c4bb9207006f18f4321800b0492146c0b589d1006e44ec923842105c60cca01bc1b101b60392012c1dd0016004c1248025110a253c05b8e290c1214dc487833f006e3ab4005801304920094442894f016e13ec0ee8e290c1214dc487833f006e01440de800f071e317c67d8d8900664342028c1dd001602f201bc16b125a0e3c057800f16e5009601b80250026014403080cd068a0774005807b8416065c4f185dd1c3d0146005805080c33a2c0ee800b01223ab40288701010a02740de808d1fde1d3c3618c3f014a31d403d8060814b0684030409d832e029405e40858c1a3d9c39987fd063e065c39681bd034202347f7874f0d8630fc030c82919b101467568e8b09c61424058860d0c1631d403d80a7010a44e401c8c3e806f00940ee833f0026002c0488ead006e01440de808d07923fbc3a88c3f0d7a018406e81f304ea00ac81f8d9b192234b450e8d94811b34546cf8ee718ee00fc86840518e0218bc1f58197192a0b7c4368109043e06ea01bc62f0062138c0ee833f006e3fbc3a886bd187e023409782371d8602e48a38050811b0f2413a802b224d01461098195063a) (ReplayFast.packedGroup 6 0x445471780e30a8e37943c286cb20b101660078b6f222a0164719907515521b3c6f486c301c63fc473740598066016444c91ad21b2075c19f86e280b344540078261018d01060078d5b013a0354040800f222a01044b580e31c622aa46f34041801e01048888e6c808344540078255018e2aa4066400d80022dbc02c8b6f016e0034020859f1f3e00441c78899083a0eec060809f23be405a020c0c100820e3c7cf80110b3e226420e83bb013e405c0ea81d71cc101062cf84e30a563f240ea81d71f3e00441c788990b3e22ac20e83bb222a027c7018e87155236ca006cb6f016e030405e8c8f191614ac1c7889918fa22ac63c859f09c63e7c008841d0776445404f8c7b1902074c7cc877d0f02452437c800d008102f66698f9f0022167c1c788ab083a0eec88a809f017a338465182a7197102f62cf83bb083a3e7c008838f013e4454271889901b23fbc3a7874d0efe3cc47cc9075194d02de6af80b719a2030405dc33f21b102de1c780b719a2030429f859900663f0c0eb80f6816f334405b8d6d1b26075c8f240b799a2030401983e514e23f0c3a7874d01ba075c3618f311d0e20a440a8349021a46ca04fc133016d016604f8058816f02b454e88a71609027e05b8eb1026610747cf838f0b3e027c2a740b78a3a0304668803307ca1d3c3a686c31e6220a40868d5f009e29c403b80dd016304e419f8164812b252c2c1863905f5022e31c808a80b301647588cd501823e7c02587ab202d016605580b101820e3c4428033012a0f947e1874f00b23e1a058ccd1015710747cf838f0b3e1aa427884f7083a0ef40568ff31f45027e05688a700222c1424740998d8609ca04acd6d2222397a030cb6f011900060308001005d022e2cb8b80803302ac00c403d801e317200dc00f179d000600d80610001001e322829f05e900065b78007000200f45e48be1011a30ec61c84870e461d3c3a6920b181a1b0c7f8812d18422b0c15a4001807a00045e08be317da075c045808d17d50006000808d813203aa000c3cb090e02347d880011796303c743830702fd00061e5808d1f62025404f8121079631c40008c1a812b2f5c5ea8bc50c4a0464245408d811a2f2c743921717f102360468095013f075c0458c38812b301490b8c70811b2f5c5ea808d178500f60058c3c800f2dbc5e4803d000e025404f84cd1871027e1e487d117ed02561c780b6807b15bc0754007800e2f241e4856f007a02c43e88095099a0d8c04f40b1980a0d8c5fc403d8ade03ac01e409f81d63a1a04ad0130d861d3c39180eb18e100f62438089079230e426687530fa24214200803d129e2fd2003c095090e3ec404f8363060e303c2378007099a3f34743400780ca0f2479680072109027e5e58bc50c4a04642458fcd17a902567d883c9090e3df45f68bd71d12306c62280011f9a31c2000d08f027a1b043b3800300da025400082bf01f1018600d8061013d021e15286150175018604380b116de018406580bd00663e746ab40bd80663e741e4856f009e03ac74384cd0322421408680bd0712383a065cc7f00ce14ac2b7838f01d603d46694061810e02c41e4856f16de032c06b8c8d19020ef407584bb191631e4266846d023e094c0308c9081af33541c780d680c3165c03040d9a22232fa065c0870162032c1c78d63110a03841e482171a89032e058838f01b222147bf80ca81b3038474440bd823a04846e04087817a02c42b78b6f071e03ac0438c7f0a56334c03380f4810f2dbc2b780b101d60e3c29583c90066039406c854907ca021c3a785190d86404c69340eb871e0f643b8843f11e20e140088057128e145c1b485b107421acc260814d0cd24714075854a81cb03945bc8b7b01fd0396058838f01b3019429580f4810f353c26687d1210a346408b80871a5d02f6058838f017a335463f80d7910a042a05ec3c9017a3df406b83e50e9e1b0c8098d1a806b0ef41c7803481af0e3c4428f7d01970f24072845c817b0f2424380bd07ca1d3c36189cb105234fc043841a817b0f2405e851901ca372a05ed1111cb1021e043809081630274058800f00663e7405e8d6b248a3fbc6a4874f0a321b0c8098d20817b003c0198f9d0a560f2488880bd019614647f790d114e21d3c3aa874d0d861e2479890130ae62c9c40e40cb801e2e345c580fe817b003c5a78b5101fd02c604e800f16de02c405e81b5139620a48098da7024234846f28dd1222203f46db40bd801e012407784251172032c8a580bd018d032e0078e31017b05ec7f740b1801e00cc1e484cd0162032c05e800f0ade077c06b804b129e221427d88c9089a11648148a1d118237ac6908b270225035e0078fef0e9e1b0c8098d21019b44446db40cb801e0f2406c40b1801e00cc02480ef084a22e4065914b01623612065c00f0e461d3c36189cb018f381c8888d368163013c0c88e30813f006c05880c716fe335c04f80ff099a11b4078403587b20e1401a40c78196031c019804f0796411c888903b013e1d3486884cd08da3cc40e081c701e201dc09f831103d21c1c5a386f48197031c5b780d70066002c007804f019a032c77d84cd0322287484c8e311bce037412540cb819a002c75a80330016013c1e581910e4628743a7874d0d863cc44148077024204e47448519019636b2066c00b001e0f2c04c8ba51752)) (q (ReplayFast.packedGroup 6 0xe2022c09717b2025c7a28bd68087010c5ec8c6d12e6301a021cc0d00563fbc893874f09c61b0c814804317a62f0c85e8bda80872aac82c8c0080830f2401f8051224e045c82284e31572309a01cc04517b231b460e842b155500c65e783e918b500965e4800b012d00460068001002200c40208013185e0efc005802500722f24021811b17ed00e6093847b1f223e9c04382a507be16b40c4402588f6049c586800b008e01645e380390256009202cc04501f613b48938c76808f2f545f5833b185101060068c2f001a00045e48041012e002c0214041822a303201cc097001627ac0288c2c8063004401c8031024e052402087a7149213147ed912908a20b740b24039801a30ba018c001006200341f48bc880630044006800116de30ec00583a7006200e4017800b077e11d41ec8805082242547bd88d502a6216a021c051187900e661083a7006227ac5e4403197e62f140888bc2802300345e48011001a0b34000402d97a60fa46354013812e2f22008c00d0002004400580131792002c182900b00a21b0c636911f18e5004e0078fd300261dac5e74013811200c2008c00b001a00040088c0d002600b45e98bc105922f52016d00b00a21b046368bef241631ca008c00d0002002c6068013005e004401680318eae01448d8402f801e2f3c0288c5c80230f640058011002600bc6368bd917de311c616846f058a3d443ab81dd18ee138c2008597087e03bc2b2870124121192017c051179100466068013002100b65e98bcb0f3e2f0a009cabd022e04645e54011a17e13b47a88bd8801b00340008b6f005e004404b800b01820efc01c8013229e0f9482281cf0e9e100436185512016190c7ed835504aa03bc17180428027025c00580c100be0efc0318039052247fc82b81cf00b209840098065208e00b482280470e9e026c01840659cfa3834378847b05d9017e2cb902680b3025c0058eb7002747fc0e783bf0072449c7f784e30e9e1e3404f8700802300bc006800116de004c6458ad715aa2b4c05780390696017c646800b077e323c008841119221bc432984d10e9e1d3405f87370e3632141ac835b008610042728c791fb631ec034847302ee0f8425e81b30ebe10da008c00b0022323a009c02f001a000400983bf009e02bc01c83e5208a1d342008f311fb6334c4b78ca88027004c66a402f801a0004017809700b20efc00584750f1a1d3c7f78d6480b30f2c04b83bf08ea0fba017c02f001a000401c8059191a002c1df922d001e32148228401213e42547bd88d51f190166006800f199a0f2c82b819e805f00041f4801398fe2d94000400d800200340058097001a002c0008039005e016402f8c8d1a1a004c13084cd0e4632dc846874f01ba1cdc1ac895308024704650405f815e462a02cc0af001a002c0008039216e341a017c00f001a002c0008039005e017c64284ef00b1017e005803900be32341e5876b087e0a4482b8cb7198a03b409c88b11a26134c1108495157e0ee474491cb1941017e8c583950796040c8558f4c805f00340058001007232242778d06801b0004006802f1d6635945bf89730796415c8ff81cf00be011e1e5803907ca2afc82283b9005a1d3c2718401037a037440e86c3192a2cd48058047073d017e1e5905701da04e4148897316ba36fc089820101de39f4805810d009900be00680011a1248b46478b7f009e2bc41f283b9005a1d3c82b827d03821cdc076905f235e030c145400d879200340008039069600bc032809700c63fbc85f912709ca13ac3a78755229e411436187892016017c806812108061234244839b0a62076437f86fd0e321bbc38185e70bd20934127825101e2050c2ba8d1703cd017e7f7874f0d86402c1e48039208a449c27190bf1abe043420083c9229e073c1dc802d037a037404d8e55151e3722017c00119a231fc1e4804f07ca0ee401686ad0e9e09f40e090570e6e03b482f83110186141c886401395d62bb4662805f1a19004685f8c7c801b00041f4922d23150026099887a800300246188009005e0024000800d07b6002c61b838f1f3e10742cf8afb1132004435487b71ea6110c288887120663e5c052400d96de00240008c37001a02ac61d400d8012000461b8bc9187a49149078c208013004c004800d01e635648ff83cb01762a82006c013001200045b78081001a0404006800f001647fc7509115083a0eec00581d701063e3c74f8e1301c62aa46e2408390f604cc740400d80160f6c00640819abe002c75883cb23fe02ec041401380120004665809d16de0f6c668800b001b3e7c1c7859f0022012c1c28f5313ca14444388f97041a05747254009801a3a5c5b78001001a3a44665800f010200245848d7300863fbc68f874f0d8620a4087811b209a35a2004c3bf0012077c3218133094a027c8aa4009a2220efc007808503ba06d4414810d001206b404c8013013f0f2410890d8813340c43b58170810b39740958fef1b6a02643a740819ab200cc1e480bb079217ec7e1406186564352021c421054604c47f482230c9635440778179114e2a7c181812b08ca010c4bd837d230501660078cf6801b0004006805901aa040404e84751056043458c882880b30184006404182924592006c00116de003406a809d001e01046ad800f01822dbc02c8efd0a5602140078ba3083a) (ReplayFast.packedGroup 6 0x1a40198b6f011a007408b8aab0d821b1435e8033009e05b403380b700be01fc00a401d8012018a00bc6c50d7a1b04019804f00ce0354057808d021e01fc01b8015869a1a940618910800f04cc00184ab0012003400280870226044404c80850106023401d901301021b043628f310d7a037a001c051001a000c07f80a9002d000e00a800d0266146408c8003019a00ac003913f0079000e00b813d07aa04cc00a8519001200340038003003300840184015801200340028095002a02cc055812b015d0056006806915520142004c133002a2bfc00683bb083a002407f81d7000a007c36484c91f1a006405b809500fe1b047978f310df621ec0868069009e43ac09c87290046039c189852903c5006607f81d708ea002c025842901a61e541cc8139012a1e4c05b4015826610741dd8005003a012407784bb107a469c11181312332468c41682e307520ecc01480150f52119414183030d26006200ec00d000a007200fc0cf103202aa00ec06900a2025455480b6802f001404a4007884a0e3c024836b01de12ec1ed812f0a320244064801d21761402002c133000a12041ee876b001a44547d88063016e404c360830b00bd001600580e5026600141c7800d222a3ec4003806900c600cc2ca83490ce2017c02880b700ca4324029400780d200cc03180b7008e005c0284005801603940068007023204cc00f83490b2a3ec45b79115018a080c30d8069009e018c08d806f0d8e3d1c36286bd0d921bec0098051016e13a40e2846d023a001447c805a804b017c89f80128047029c012822900b9008601b917b0021007e0998fb1001a001c0a3811900a202dc3208046802f11b408e861f0d29001e0998b6f001a44547d8806b0016012c00380e30202036406b80f107aa00ec08e86ed00da04e436086c70d863cc47a38d3b03ca005c07083490b2a052407583db00f2080c30d802322260e8c200858b06d6196427e864c802f047401d806d0d8e3d1c236804b099e129c81680ff0802049408f8f8106d6484408240078266012c5b7911500d6002c06283db04120e1400383490b2a01e4101802307420e8c00b836b09fa073432681810cb2162c35085fd23d5005e88a884b0b2a0d245b78413084601540e6858b0d4206040f69052800f03140068133222a3ec4005800701fe018c02880b7008e11b401d801e800f0f6c1c28b6f222a04940038107004213f427a8016818b003409991151f62017c0318051016e01a401d811d00da1b1c3618f47205e011c2ca814880f30d241c785950212080a03bc04f0d761b3c03b807902720794026834101ba12c2003c1db067e396c11984fd000e455a02ec1c501b5014e02983d10d761b3c3a1903f00ba205480884a9018a0504259827714a9052636788150e860f4480884b314d1051e0998145a22a018a0a1c81d1115030e0d383d10e820dc4798821b11b23eb402e903f0622030c13e81668267002c096c059025a039206fcfad11b23d5c06f903e825b0fa4006408f82922dbc047407384de16541a491730ba210cc01980ff00021934039853d08fe1b043ff83c11e62168a095c04f04fd008e19880228253046440c407ba48a004a011c04b00f500560118014823f1214248408f8902023c88e4017956a005a05acf5f0fb501ce0eb80728003000405a411b80020f1208cc0012135044e0008b44822300045a0410b80022b2a081c0011e1d04060008bb081ff000474140fd80022eba07dc001175503e60008bb281ef00045db40f580022ee2079c001176903c60008c6481d7000477640e580023aa2071c0011e1103860008f1081b300046f840d780023c0a06ac001175903360008c628197000476a40c780023b42060c0011da502fe0008ed8817b00046eb40bb80022caa05bc0011b8d02ce0008dee815f00046f640ab80022ffa053c0011be502960008b288147000476b409f80023c2a04ec0011e09026e0008e24813300046d4409580023852045c0011c7902260008e08810f00045a14085800238da041c001182902060008e2c80d3000461a406580022db2031c0011d49017e0008e9a80b30004747405180023a9a023c0011d5901160008d5c80870004755404180022dc201fc0011ddd00f60008eea8073000462a403780023ba2018c00118c100be0008c66805b0004566402b800239ca012c0011ced006e0008c24802700047294011800239c2007c0011ce900366678001802600440068001001e0094099833f06ae002c0ef8d51077e190c83481ad209a48940159157094a02542008227226e138c1c8830306b602cc39d8c0917b6307c36d810f0145003e012801b007e002c01e800f005e449c85f8c57023a138c01c8bfc804b003c0184013802200340008b6f0026009402081250696025c0228aaf178248b45ec8bd70352019c7f7916b03b61d3c2358737218e005c0ab8ec500562f0c01b8abf12a6100427191db005901068268bc903be049419f876b0182025404580410e9e1cdc117907b09c600e461b897317ed00e61d88c208027000400680110072009400981330c8641a40ef81ad01823034020874f0e9a1cdc2a88f3124362f040538bd480833fbc1f18c7309a231da01cc00d00020094006800100260044006800100723034021812f1792077c01f804118da30b4555871f1c7500e60068001217e))) (q (q (ReplayFast.packedGroup 5 0xd24019806d0d8a1af436583d70dda04e40278001009a0374077805b017602947af87e7004e03642cb89b08017000405b4009800202dc03484b71f62004c8588058800f13242a64001800a2dbc0038069009e000403d801301ca472402f803500a22aa404a911500c6003c8094001800e01a4000888509f60e3c451805f0012018a000c00700960004020806516de0f5c034803b00ce0394295800b0d821b1c3618f310e823d1c07691d700be02347cf805100c62aa409f811d1f3a40bc7ca809501fe011c092833f00ee1f9c10780b4801f48c4362400780b204b4002897300c60efc0038fdb209a100481b80fe800f01a44b9806307ae043c04a88b50dda2aa402f81391ef60142000c06900020f5c007800700b1003e034800107ae1ebc36786c30017404c01d806d028a043a000c00b000201a408183e9002a003c5548d3b01161b3c88a86c320260272007c3e9002a000407980690076027c00b83d111b21e6436781d703aa1b0c07f800f00da023c0874017807e027c07c808c802b04cc051400b80d2013c0058b6f002e005436086c51e621ce403a88d91a7604e401f809f1ef6023404e8953014500560059013013a005407f8f710b9e028c4b5800e802f01a41eb87af0d9e1b0c809806300d20f5c3d786cf0d8600ec00a907301fd00568348069209a1474087900b01362aa406040098a1e0474488400780761ebc36686cf0d861cdc906900a800b00040214003817246aa000c00b01ca04cc00180011f9a024c006801501fe075c004806910321b24393800705ae206436286bd0d823cc40198041000a017a003c8190d8a1af43608f31006603f407d8037000b0f440a18f3c8003003400a80ff03ae001400480010266000c09b801f0d921b0436287271e5e1b64003811b00322dbc0118625011a009400d4007801a01a40198007026600140048003002a03fc0eb801f02da005c36486c10e4e0b5c3638f471e621b2c362800b0ade2dbc04680730041005e00b80308037006c055822900fe242c16c80a10272018200ac133000600240068005002a0074077812f012201f408c8019004602c44b3401d802a003408c80030266003400a8b6f011a002400c8005003e008c012846f0d821b2c1568067007200741a683d10cb61d2c29480d08033035404680188047021c0448083011a44fc040402188de045c033804700be02dc020861f069a0f4403888d900fe12640d2874b0276102c20281e90a5a14bc238401d8d8e3d1c3608f2f0d96019c018810b005a02ac01c802f022e11bc143890b069a0f4430f874b093204ec296852f0816101414c40158266000c0068519000e) (ReplayFast.packedGroup 4 0x25c57f80ca800701a4002800300120044295800b00660164210847507761f1c4158f8d09c6043409a861b00da03fc00386c8800700240088b6f0016001400980150006017a00ac421015a11d421f90a50d6642542318057064e03a2009c3570696013c002852b07ae00241c883d9087e1c948c6401180c601a4072800b16de0fa400480050066019c7e98059011a0044360809508de0f3c02f401195560252007c033009e000435d86cf163d0026007801300a201a400490750d9e1b0c008800f226603fc00b851d0029005e0278001002a2c446a880bc8013002404a401180120254034800900a2005c007803320ea26b436786d100221b0c35e923901ae00647be8f5b006d00660288069006626b40078011009e2c4406340178066000404c89ad015d003e00080b700a20024034800f006602544d68062801f002404a842100a2002403490750d9e1b0c0078017232e03fa00bcb7501c9003e210914b001e03fc08a900b00b1003e1df81350356190c55d400980a2003c004401582520392007c001016e049c23d8f9104463fa47d382df0e650026031800901fe00040348121006601b43638f47094e003c05380f701ea3ec484880be801f0004034800507ae0484376803300da1b0479886c71e8e129c69d813f08da003c09180b6801f)) (q (ReplayFast.packedGroup 1 0x34004800b00060e9c0318001016e01a40028007001100160198aab0d823cbc494800507ae1b0c020800e800f3f4c04a400380060044004800101b2) (ReplayFast.packedGroup 0 0x8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26827 : (runProg 6 (evenMask 217) (s26827,get4 s26827 0) p26827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h72 h80 h85 h88 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4214 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1238 88),(R (R Z5466 u36 36) u112 112),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2117,(R Z6758 u68 68),Z2117,Z2117⟩,⟨(R u57 Z3106 57),Z7290,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4442 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1404 27),(R Z5788 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),(R (R Z6890 u70 70) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3277,(R (R Z7579 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z656,(R Z4586 u36 36),Z656,Z656⟩,⟨Z1553,(R (R (R Z6117 u21 21) u71 71) u85 85),Z1553,Z1553⟩,⟨(R Z2589 u116 116),(R (R Z7013 u70 70) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3531,(R Z7803 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z909,(R Z5002 u36 36),Z909,Z909⟩,⟨Z1801,(R (R Z6442 u21 21) u85 85),Z1801,Z1801⟩,⟨Z2850,(R Z7139 u71 71),Z2850,Z2850⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4278,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5604 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2156 108),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3173,Z7351,Z3173,Z3173⟩⟩,⟨⟨Z480,Z4482,Z480,Z480⟩,⟨Z1489,(R Z5857 u56 56),Z1489,Z1489⟩,⟨(R Z2377 u112 112),(R Z6914 u70 70),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R Z3315 u112 112),(R (R Z7602 u21 21) u85 85),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z691,Z4626,Z691,Z691⟩,⟨(R u91 Z1592 91),(R (R Z6184 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2651 52),(R Z7044 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3591⟩,⟨⟨(R u27 Z941 27),(R Z5120 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1891 101),Z6580,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2924 57),Z7174,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,(R (R Z5668 u36 36) u56 56),Z1357,Z1357⟩,⟨(R u108 Z2203 108),(R Z6829 u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3203,Z7383,Z3203,Z3203⟩⟩,⟨⟨Z512,(R Z4526 u112 112),Z512,Z512⟩,⟨Z1510,(R (R (R Z5978 u21 21) u68 68) u85 85),Z1510,Z1510⟩,⟨(R Z2429 u112 112),(R Z6950 u70 70),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3372,Z7699,Z3372,Z3372⟩⟩,⟨⟨Z744,(R Z4664 u112 112),Z744,Z744⟩,⟨(R u88 Z1647 88),(R Z6261 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2760,(R Z7067 u71 71),Z2760,Z2760⟩,Z3642⟩,⟨⟨(R u52 Z999 52),(R Z5177 u112 112),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R (R Z6713 u68 68) u70 70) u71 71),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u57 Z2948 57),(R (R Z7216 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4364,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),(R Z5749 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6857 u68 68) u104 104),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3251,Z7520,Z3251,Z3251⟩⟩,⟨⟨Z579,(R Z4558 u36 36),Z579,Z579⟩,⟨Z1534,(R Z6062 u70 70),Z1534,Z1534⟩,⟨Z2537,(R Z6990 u70 70),Z2537,Z2537⟩,⟨Z3434,Z7758,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4702,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1755,Z6399,Z1755,Z1755⟩,⟨Z2797,(R (R (R Z7102 u21 21) u71 71) u85 85),Z2797,Z2797⟩,Z3719⟩,⟨⟨Z1139,(R Z5381 u36 36),Z1139,Z1139⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R (R Z6735 u21 21) u68 68) u71 71) u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2981 121),Z7256,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4242,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5491 u112 112),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2135,(R Z6763 u68 68),Z2135,Z2135⟩,⟨(R u121 Z3136 121),(R Z7312 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1424 91),(R Z5813 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2336,(R (R Z6895 u70 70) u71 71),Z2336,Z2336⟩,⟨Z3291,(R (R Z7585 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨Z669,(R Z4596 u112 112),Z669,Z669⟩,⟨(R u27 Z1560 27),(R Z6132 u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u116 116),(R Z7025 u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3540,(R Z7809 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z920,(R Z5040 u112 112),Z920,Z920⟩,⟨Z1814,Z6495,Z1814,Z1814⟩,⟨Z2855,(R Z7144 u71 71),Z2855,Z2855⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4290,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1324,(R (R Z5613 u36 36) u56 56),Z1324,Z1324⟩,⟨Z2160,(R Z6801 u68 68),Z2160,Z2160⟩,⟨Z3186,Z7360,Z3186,Z3186⟩⟩,⟨⟨Z495,(R Z4500 u56 56),Z495,Z495⟩,⟨(R Z1498 u85 85),(R Z5871 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2381 u112 112),(R (R (R Z6919 u21 21) u70 70) u85 85),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3321,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z703,Z4642,Z703,Z703⟩,⟨Z1603,(R Z6201 u104 104),Z1603,Z1603⟩,⟨Z2700,(R Z7050 u71 71),Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u27 Z953 27),(R Z5128 u36 36),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u101 Z1895 101),Z6592,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2933 121),(R Z7180 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4332 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1369 27),(R Z5703 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2214,(R Z6839 u68 68),Z2214,Z2214⟩,⟨Z3207,Z7390,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z541 91),Z4534,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1514,(R Z5996 u68 68),Z1514,Z1514⟩,⟨(R Z2433 u112 112),(R (R (R Z6960 u21 21) u70 70) u85 85),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3378,Z7735,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z754 80),(R Z4672 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z6350 u21 21) u85 85),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7086 u71 71),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3663⟩,⟨⟨(R u88 Z1016 88),(R Z5188 u56 56),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u37 Z1961 37),(R (R (R (R Z6718 u21 21) u68 68) u70 70) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2952 57),(R (R Z7221 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4386,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1389 91),(R (R (R Z5770 u36 36) u56 56) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z6869 u68 68),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3259,Z7530,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4563 u36 36) u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1541,(R Z6084 u70 70),Z1541,Z1541⟩,⟨(R u52 Z2554 52),(R Z6996 u70 70),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3441,(R Z7770 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z859 65),(R Z4712 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1761,(R (R Z6410 u21 21) u85 85),Z1761,Z1761⟩,⟨Z2803,(R Z7118 u71 71),Z2803,Z2803⟩,Z3743⟩,⟨⟨(R (R Z1170 u21 21) u24 24),Z5431,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6742 u68 68) u71 71),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7263,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4256,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z5505 u56 56),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u108 Z2144 108),(R Z6769 u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3143 121),(R (R Z7322 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨(R u91 Z1429 91),(R (R Z5839 u56 56) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,(R (R Z6900 u70 70) u71 71),Z2348,Z2348⟩,⟨Z3297,(R (R Z7591 u21 21) u85 85),Z3297,Z3297⟩⟩,⟨⟨Z677,Z4610,Z677,Z677⟩,⟨(R u27 Z1570 27),(R Z6150 u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,(R Z7030 u70 70),Z2632,Z2632⟩,⟨Z3569,(R Z7816 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6536,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2887,(R Z7160 u71 71),Z2887,Z2887⟩,Z3837⟩⟩,⟨⟨⟨Z35,Z4302,Z35,Z35⟩,⟨Z1331,(R (R Z5634 u56 56) u112 112),Z1331,Z1331⟩,⟨Z2170,(R (R (R Z6808 u21 21) u68 68) u85 85),Z2170,Z2170⟩,⟨Z3194,Z7367,Z3194,Z3194⟩⟩,⟨⟨Z504,Z4510,Z504,Z504⟩,⟨Z1502,(R (R Z5960 u68 68) u71 71),Z1502,Z1502⟩,⟨Z2388,(R (R Z6924 u70 70) u104 104),Z2388,Z2388⟩,⟨Z3333,(R (R Z7620 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z710 80),(R Z4652 u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1629 u16 16),Z6212,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u37 Z2714 37),(R (R (R Z7055 u21 21) u71 71) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3619⟩,⟨⟨(R u91 Z970 91),(R Z5144 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),(R Z6620 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2939 121),(R (R Z7202 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4346,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1376 27),(R Z5716 u36 36),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2253 108),(R Z6846 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3211,(R (R Z7492 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z550 91),Z4542,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1518,(R Z6020 u68 68),Z1518,Z1518⟩,⟨Z2443,(R (R (R Z6965 u21 21) u70 70) u85 85),Z2443,Z2443⟩,⟨Z3385,(R Z7742 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z804 80),Z4684,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6367,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2781,(R Z7092 u71 71),Z2781,Z2781⟩,Z3691⟩,⟨⟨Z1112,Z5192,Z1112,Z1112⟩,⟨(R u37 Z1971 37),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2973 121),Z7239,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4110⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4406 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1396 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),(R Z6875 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3264,(R Z7540 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4570 u36 36),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1545,(R Z6095 u70 70),Z1545,Z1545⟩,⟨Z2573,(R (R Z7001 u70 70) u104 104),Z2573,Z2573⟩,⟨Z3463,(R Z7775 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z894,(R Z4720 u56 56),Z894,Z894⟩,⟨(R Z1786 u36 36),(R (R (R Z6419 u21 21) u85 85) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2824,(R Z7126 u71 71),Z2824,Z2824⟩,Z3756⟩,⟨⟨(R u88 Z1228 88),Z5441,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2086,(R (R Z6747 u68 68) u71 71),Z2086,Z2086⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7269 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4164 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4270,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5588 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2150,(R Z6774 u68 68),Z2150,Z2150⟩,⟨Z3155,Z7343,Z3155,Z3155⟩⟩,⟨⟨Z471,Z4470,Z471,Z471⟩,⟨(R Z1469 u21 21),(R (R Z5849 u56 56) u112 112),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2354 u38 38),(R Z6906 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3308,(R (R Z7596 u21 21) u85 85),Z3308,Z3308⟩⟩,⟨⟨Z681,Z4618,Z681,Z681⟩,⟨(R u91 Z1584 91),(R Z6166 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2644 u116 116),(R Z7039 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3575,Z7842,Z3575,Z3575⟩⟩,⟨⟨Z932,Z5100,Z932,Z932⟩,⟨(R u37 Z1885 37),Z6564,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7165 u71 71),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1352,(R Z5648 u56 56),Z1352,Z1352⟩,⟨(R u108 Z2197 108),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3199,(R Z7372 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z508,Z4518,Z508,Z508⟩,⟨Z1506,(R Z5966 u68 68),Z1506,Z1506⟩,⟨Z2401,(R Z6930 u70 70),Z2401,Z2401⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨Z724,(R (R Z4658 u56 56) u112 112),Z724,Z724⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z6241 u21 21) u85 85),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u101 Z2734 101),(R (R Z7060 u71 71) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩,⟨⟨(R u91 Z982 91),(R Z5161 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1904 101),(R Z6627 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2943 121),(R Z7207 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4058⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z4356 u56 56),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1380 91),(R Z5736 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),(R Z6851 u68 68),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3239,(R (R Z7498 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z558 91),Z4550,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1526,(R (R (R Z6049 u21 21) u70 70) u85 85),Z1526,Z1526⟩,⟨(R u57 Z2503 57),(R (R (R Z6970 u21 21) u70 70) u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3415,(R Z7747 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z809 80),Z4692,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6379,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2792,(R (R (R Z7097 u21 21) u71 71) u85 85),Z2792,Z2792⟩,Z3706⟩,⟨⟨(R (R Z1117 u21 21) u24 24),(R (R Z5273 u36 36) u56 56),(R (R Z1117 u21 21) u24 24),(R (R Z1117 u21 21) u24 24)⟩,⟨(R u101 Z1995 101),(R (R Z6729 u68 68) u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2977 121),Z7251,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4126⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4428,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1400 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),(R (R Z6884 u70 70) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3270,Z7555,Z3270,Z3270⟩⟩,⟨⟨Z642,(R Z4578 u36 36),Z642,Z642⟩,⟨Z1549,(R Z6104 u71 71),Z1549,Z1549⟩,⟨Z2585,(R Z7007 u70 70),Z2585,Z2585⟩,⟨Z3491,Z7786,Z3491,Z3491⟩⟩,⟨⟨Z905,Z4728,Z905,Z905⟩,⟨Z1796,(R (R Z6429 u21 21) u85 85),Z1796,Z1796⟩,⟨Z2839,(R Z7132 u71 71),Z2839,Z2839⟩,Z3793⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5452,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u121 Z2102 121),(R Z6753 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u108 Z3090 108),Z7281,(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4216 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1240 88),(R (R Z5469 u36 36) u56 56),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2122,(R Z6759 u68 68),Z2122,Z2122⟩,⟨(R u57 Z3110 57),Z7309,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z429,(R Z4444 u112 112),Z429,Z429⟩,⟨(R u91 Z1421 91),(R (R Z5798 u56 56) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),(R (R Z6891 u70 70) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3280,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3280,Z3280⟩⟩,⟨⟨Z665,(R Z4588 u36 36),Z665,Z665⟩,⟨(R u27 Z1554 27),(R (R (R Z6118 u21 21) u71 71) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),(R (R Z7015 u70 70) u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3536,(R Z7805 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z911,(R Z5020 u36 36),Z911,Z911⟩,⟨Z1811,(R (R Z6448 u21 21) u85 85),Z1811,Z1811⟩,⟨Z2852,(R Z7140 u71 71),Z2852,Z2852⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4282,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5606,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2157 108),(R Z6797 u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3174,Z7353,Z3174,Z3174⟩⟩,⟨⟨Z484,(R Z4486 u112 112),Z484,Z484⟩,⟨(R Z1494 u85 85),(R Z5863 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2378 u112 112),(R Z6915 u70 70),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R Z3316 u112 112),(R (R Z7604 u21 21) u85 85),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u80 Z698 80),Z4630,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1596 91),Z6192,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2656 52),(R (R Z7045 u71 71) u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3594⟩,⟨⟨(R u27 Z945 27),(R Z5123 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1892 101),Z6584,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2929 57),Z7177,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4324,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,(R Z5670 u36 36),Z1358,Z1358⟩,⟨(R u108 Z2205 108),(R Z6833 u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3204,Z7385,Z3204,Z3204⟩⟩,⟨⟨(R u27 Z518 27),(R Z4528 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1511,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1511,Z1511⟩,⟨(R Z2430 u112 112),(R (R Z6951 u70 70) u104 104),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3373,Z7720,Z3373,Z3373⟩⟩,⟨⟨(R Z747 u16 16),(R Z4666 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1648 80),(R Z6262 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2762,(R (R (R Z7082 u21 21) u71 71) u85 85),Z2762,Z2762⟩,Z3644⟩,⟨⟨Z1003,(R Z5179 u56 56),Z1003,Z1003⟩,⟨Z1958,(R (R Z6714 u68 68) u70 70),Z1958,Z1958⟩,⟨(R u57 Z2949 57),(R (R Z7217 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4366,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R (R Z5757 u36 36) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6858 u68 68) u104 104),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3252,(R Z7523 u104 104),Z3252,Z3252⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4560 u36 36),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1536,(R Z6064 u70 70),Z1536,Z1536⟩,⟨Z2541,(R Z6992 u70 70),Z2541,Z2541⟩,⟨Z3436,Z7761,Z3436,Z3436⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4704,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1756,(R (R Z6405 u21 21) u85 85),Z1756,Z1756⟩,⟨Z2800,(R (R (R Z7104 u21 21) u71 71) u85 85),Z2800,Z2800⟩,Z3722⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5404 u56 56),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6737 u68 68) u71 71),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2982 121),Z7259,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4246,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5492 u112 112),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2136,(R Z6765 u68 68),Z2136,Z2136⟩,⟨(R u121 Z3137 121),Z7315,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4454 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1425 91),(R (R Z5819 u56 56) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R (R Z6896 u70 70) u71 71),Z2341,Z2341⟩,⟨Z3292,(R (R Z7587 u21 21) u85 85),Z3292,Z3292⟩⟩,⟨⟨Z670,Z4598,Z670,Z670⟩,⟨(R u27 Z1564 27),(R Z6136 u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,(R Z7026 u70 70),Z2594,Z2594⟩,⟨Z3542,(R Z7810 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z923,(R Z5084 u56 56),Z923,Z923⟩,⟨Z1815,Z6497,Z1815,Z1815⟩,⟨Z2856,(R (R Z7146 u71 71) u104 104),Z2856,Z2856⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1328,(R Z5615 u36 36),Z1328,Z1328⟩,⟨Z2161,(R Z6803 u68 68),Z2161,Z2161⟩,⟨Z3188,Z7361,Z3188,Z3188⟩⟩,⟨⟨Z497,Z4502,Z497,Z497⟩,⟨(R Z1499 u85 85),Z5887,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,(R Z6921 u70 70),Z2382,Z2382⟩,⟨Z3322,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨Z1606,(R Z6203 u104 104),Z1606,Z1606⟩,⟨(R u37 Z2703 37),(R Z7051 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3614⟩,⟨⟨(R u27 Z954 27),(R Z5131 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R Z6605 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2934 121),Z7182,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4334,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1372 27),(R Z5708 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,(R (R Z6840 u68 68) u104 104),Z2222,Z2222⟩,⟨Z3208,Z7397,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z544 91),Z4536,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1515,(R (R Z5997 u68 68) u104 104),Z1515,Z1515⟩,⟨Z2434,(R (R (R Z6961 u21 21) u70 70) u85 85),Z2434,Z2434⟩,⟨Z3380,Z7736,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z757 80),(R Z4678 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6362,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7087 u71 71) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3670⟩,⟨⟨(R u88 Z1026 88),(R Z5189 u56 56),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u37 Z1962 37),(R (R Z6720 u68 68) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2955 57),(R (R Z7224 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4390,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1393 91),(R (R Z5771 u36 36) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R Z6871 u68 68),Z2276,Z2276⟩,⟨Z3260,Z7534,Z3260,Z3260⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4564 u36 36) u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1542,(R Z6089 u70 70),Z1542,Z1542⟩,⟨(R u52 Z2555 52),(R Z6998 u70 70),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3443,(R Z7771 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z866 65),(R Z4714 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1762,(R (R Z6413 u21 21) u85 85),Z1762,Z1762⟩,⟨Z2804,(R Z7119 u71 71),Z2804,Z2804⟩,Z3746⟩,⟨⟨(R u88 Z1181 88),Z5432,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u57 Z2067 57),(R (R Z6743 u68 68) u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7264,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4258,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1249 88),(R Z5550 u36 36),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2145 108),(R Z6770 u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3144 121),(R (R Z7323 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨(R u91 Z1430 91),(R Z5840 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),(R Z6901 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3301,(R (R Z7592 u21 21) u85 85),Z3301,Z3301⟩⟩,⟨⟨Z678,Z4612,Z678,Z678⟩,⟨(R u27 Z1571 27),(R Z6160 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,(R Z7035 u70 70),Z2639,Z2639⟩,⟨Z3570,(R Z7817 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z929,(R Z5092 u36 36),Z929,Z929⟩,⟨(R u37 Z1879 37),(R Z6538 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u88 Z2889 88),(R Z7161 u71 71),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4304,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1344,(R Z5635 u112 112),Z1344,Z1344⟩,⟨Z2181,(R (R (R Z6809 u21 21) u68 68) u85 85),Z2181,Z2181⟩,⟨Z3195,Z7368,Z3195,Z3195⟩⟩,⟨⟨Z505,Z4512,Z505,Z505⟩,⟨Z1503,(R Z5962 u68 68),Z1503,Z1503⟩,⟨Z2389,(R Z6926 u70 70),Z2389,Z2389⟩,⟨Z3337,(R (R Z7621 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z713 80),(R Z4654 u112 112),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6216,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R Z2722 u21 21),(R Z7057 u71 71),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3620⟩,⟨⟨(R u91 Z971 91),(R (R Z5153 u36 36) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z6622 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2940 121),Z7204,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4348,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1377 27),(R Z5721 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),(R Z6847 u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3219,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z554 91),Z4544,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1519,(R (R Z6029 u70 70) u71 71),Z1519,Z1519⟩,⟨Z2449,(R (R (R Z6966 u21 21) u70 70) u85 85),Z2449,Z2449⟩,⟨Z3386,(R Z7743 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4686,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6371 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2784,(R Z7093 u71 71),Z2784,Z2784⟩,Z3692⟩,⟨⟨Z1113,(R Z5237 u36 36),Z1113,Z1113⟩,⟨(R u37 Z1972 37),(R (R Z6725 u68 68) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2974 121),Z7242,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4114⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4416,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1397 27),(R Z5778 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),(R Z6876 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3265,(R Z7541 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z621,(R Z4572 u36 36),Z621,Z621⟩,⟨Z1546,(R Z6096 u70 70),Z1546,Z1546⟩,⟨Z2574,(R Z7003 u70 70),Z2574,Z2574⟩,⟨Z3465,Z7782,Z3465,Z3465⟩⟩,⟨⟨Z896,Z4722,Z896,Z896⟩,⟨(R Z1787 u36 36),(R (R (R Z6420 u21 21) u85 85) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2827 u56 56),(R Z7128 u71 71),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3758⟩,⟨⟨(R u88 Z1229 88),Z5443,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u121 Z2093 121),(R Z6748 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7271 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4174 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4272,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5594 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2152,(R Z6776 u68 68),Z2152,Z2152⟩,⟨Z3158,Z7344,Z3158,Z3158⟩⟩,⟨⟨Z472,(R Z4474 u36 36),Z472,Z472⟩,⟨Z1470,(R Z5851 u112 112),Z1470,Z1470⟩,⟨Z2361,(R Z6907 u70 70),Z2361,Z2361⟩,⟨(R Z3311 u112 112),(R (R (R Z7597 u21 21) u85 85) u104 104),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z688,Z4620,Z688,Z688⟩,⟨(R u91 Z1586 91),(R Z6168 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2645 u116 116),(R (R (R Z7040 u21 21) u71 71) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3577,Z7848,Z3577,Z3577⟩⟩,⟨⟨Z933,Z5115,Z933,Z933⟩,⟨(R (R u37 Z1888 37) u38 38),Z6568,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2915 57),(R Z7166 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4312,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1353,(R Z5649 u56 56),Z1353,Z1353⟩,⟨(R u108 Z2198 108),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3200,(R Z7374 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z509,Z4520,Z509,Z509⟩,⟨Z1507,(R Z5968 u68 68),Z1507,Z1507⟩,⟨Z2403,(R Z6931 u70 70),Z2403,Z2403⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩,⟨⟨Z738,(R (R Z4659 u56 56) u112 112),Z738,Z738⟩,⟨(R u80 Z1642 80),(R (R Z6242 u21 21) u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u101 Z2738 101),(R Z7062 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩,⟨⟨Z985,(R (R Z5174 u56 56) u112 112),Z985,Z985⟩,⟨(R u101 Z1936 101),(R Z6628 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2945 121),Z7209,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4062⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4358,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1381 91),(R Z5737 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),(R Z6853 u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3245,(R (R Z7499 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z560,Z4552,Z560,Z560⟩,⟨Z1527,(R (R (R Z6050 u21 21) u70 70) u85 85),Z1527,Z1527⟩,⟨(R u121 Z2516 121),(R Z6982 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3417,Z7754,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4696 u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6383,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2793,(R (R (R Z7098 u21 21) u71 71) u85 85),Z2793,Z2793⟩,Z3708⟩,⟨⟨(R u88 Z1132 88),(R Z5276 u36 36),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1996 101),(R (R Z6730 u68 68) u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2978 121),Z7252,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4127⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4430 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1401 27),(R (R Z5784 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),(R (R Z6885 u70 70) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3271,Z7564,Z3271,Z3271⟩⟩,⟨⟨Z643,(R Z4580 u36 36),Z643,Z643⟩,⟨Z1550,(R Z6106 u71 71),Z1550,Z1550⟩,⟨Z2586,(R Z7008 u70 70),Z2586,Z2586⟩,⟨Z3495,Z7788,Z3495,Z3495⟩⟩,⟨⟨Z906,Z4730,Z906,Z906⟩,⟨Z1797,(R (R Z6431 u21 21) u85 85),Z1797,Z1797⟩,⟨Z2841,(R Z7134 u71 71),Z2841,Z2841⟩,Z3803⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z5454 u36 36),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u121 Z2106 121),(R Z6754 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u108 Z3094 108),Z7282,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4226 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5472 u36 36),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2124,(R Z6761 u68 68),Z2124,Z2124⟩,⟨(R u57 Z3112 57),Z7310,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4446,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1422 91),(R Z5800 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),(R (R Z6892 u70 70) u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3283,(R (R Z7582 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z666,Z4590,Z666,Z666⟩,⟨(R u27 Z1558 27),(R Z6126 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u116 116),(R Z7022 u70 70),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3538,(R Z7806 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z913,(R (R Z5038 u56 56) u112 112),Z913,Z913⟩,⟨Z1812,Z6493,Z1812,Z1812⟩,⟨Z2853,(R Z7142 u71 71),Z2853,Z2853⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4286 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5608 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2158 108),(R (R Z6798 u68 68) u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3178,(R Z7354 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z488,(R Z4488 u112 112),Z488,Z488⟩,⟨(R Z1495 u85 85),(R Z5869 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2379 u112 112),(R Z6916 u70 70),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3317,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z700 80),(R Z4634 u56 56),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1597 91),Z6196,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2662 52),(R Z7047 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3596⟩,⟨⟨(R u27 Z947 27),Z5125,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1893 101),Z6589,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2931 121),Z7178,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1363 27),(R Z5671 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,(R Z6836 u68 68),Z2207,Z2207⟩,⟨Z3205,Z7387,Z3205,Z3205⟩⟩,⟨⟨(R u27 Z522 27),Z4530,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1512,(R Z5988 u68 68),Z1512,Z1512⟩,⟨(R Z2431 u112 112),(R Z6956 u70 70),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3375,Z7724,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z751 80),(R Z4668 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6263 u104 104),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2771,(R Z7084 u71 71),Z2771,Z2771⟩,Z3645⟩,⟨⟨(R u52 Z1005 52),(R Z5183 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1959 37),(R (R Z6715 u68 68) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2950 57),(R (R Z7218 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4090⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4368,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1387 91),(R Z5760 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6860 u68 68) u104 104),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3257,Z7525,Z3257,Z3257⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4561 u36 36) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1538,(R Z6068 u70 70),Z1538,Z1538⟩,⟨(R u52 Z2544 52),(R (R Z6993 u70 70) u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3437,Z7762,Z3437,Z3437⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4708,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1759,(R (R Z6406 u21 21) u85 85),Z1759,Z1759⟩,⟨Z2801,(R (R (R Z7105 u21 21) u71 71) u85 85),Z2801,Z2801⟩,Z3724⟩,⟨⟨Z1148,(R Z5408 u56 56),Z1148,Z1148⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6738 u68 68) u71 71),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7260,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4250,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 Z1245 88),(R Z5503 u56 56),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2137,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2137,Z2137⟩,⟨(R u121 Z3138 121),Z7318,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1426 91),(R Z5821 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R (R Z6898 u70 70) u71 71),Z2342,Z2342⟩,⟨Z3294,(R (R Z7588 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨Z671,Z4602,Z671,Z671⟩,⟨(R u27 Z1565 27),(R Z6146 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2597 52),(R Z7028 u70 70),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3563,(R Z7811 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z924,Z5089,Z924,Z924⟩,⟨Z1817,Z6499,Z1817,Z1817⟩,⟨Z2857,(R (R Z7151 u71 71) u104 104),Z2857,Z2857⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4298 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1329,(R Z5616 u36 36),Z1329,Z1329⟩,⟨Z2163,(R Z6804 u68 68),Z2163,Z2163⟩,⟨Z3192,(R Z7362 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z498,Z4504,Z498,Z498⟩,⟨Z1500,Z5899,Z1500,Z1500⟩,⟨Z2383,(R Z6922 u70 70),Z2383,Z2383⟩,⟨Z3327,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z707,Z4646,Z707,Z707⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6204 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u37 Z2706 37),(R Z7052 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3615⟩,⟨⟨(R u91 Z964 91),Z5136,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1897 101),(R Z6606 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2935 121),Z7185,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R Z4342 u112 112),Z88,Z88⟩,⟨(R u27 Z1373 27),(R (R Z5713 u36 36) u56 56),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u108 Z2251 108),(R Z6842 u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3209,(R (R Z7490 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z546 91),(R Z4538 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1516,(R (R Z5999 u68 68) u104 104),Z1516,Z1516⟩,⟨Z2437,(R (R (R Z6962 u21 21) u70 70) u85 85),Z2437,Z2437⟩,⟨Z3382,Z7739,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z760 80),(R Z4680 u56 56),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6364,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2778 u38 38),(R Z7089 u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3689⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z5190,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 Z1969 37),(R (R Z6721 u68 68) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2956 57),(R (R Z7225 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4394 u112 112),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1394,(R (R Z5772 u36 36) u112 112),Z1394,Z1394⟩,⟨(R u37 Z2278 37),(R Z6872 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3262,Z7536,Z3262,Z3262⟩⟩,⟨⟨(R u80 Z603 80),(R Z4566 u36 36),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1543,(R Z6091 u70 70),Z1543,Z1543⟩,⟨(R u52 Z2557 52),(R Z6999 u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3446,(R Z7773 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z883,(R Z4716 u56 56),Z883,Z883⟩,⟨Z1763,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1763,Z1763⟩,⟨Z2805,(R Z7122 u71 71),Z2805,Z2805⟩,Z3749⟩,⟨⟨(R u88 Z1183 88),(R Z5433 u36 36),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u57 Z2076 57),(R (R Z6745 u68 68) u71 71),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7266 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4262,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,(R (R Z5568 u56 56) u112 112),Z1254,Z1254⟩,⟨(R u108 Z2147 108),(R (R Z6771 u68 68) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3149 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z463,Z4466,Z463,Z463⟩,⟨Z1446,(R (R Z5847 u56 56) u112 112),Z1446,Z1446⟩,⟨(R Z2351 u38 38),(R Z6903 u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3303,(R (R Z7594 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨Z679,Z4614,Z679,Z679⟩,⟨(R u27 Z1572 27),(R Z6162 u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2641 u116 116),(R Z7036 u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3572,Z7835,Z3572,Z3572⟩⟩,⟨⟨Z930,(R Z5095 u112 112),Z930,Z930⟩,⟨(R u37 Z1880 37),(R Z6540 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u88 Z2894 88),(R Z7162 u71 71),(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1347,(R Z5636 u112 112),Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3197,Z7369,Z3197,Z3197⟩⟩,⟨⟨Z506,(R Z4514 u36 36),Z506,Z506⟩,⟨Z1504,(R Z5963 u68 68),Z1504,Z1504⟩,⟨Z2392,(R Z6927 u70 70),Z2392,Z2392⟩,⟨Z3339,(R (R Z7624 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z716,(R Z4656 u112 112),Z716,Z716⟩,⟨(R (R Z1631 u16 16) u24 24),Z6227,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u101 Z2729 101),(R Z7058 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩,⟨⟨(R u91 Z977 91),(R Z5155 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),(R Z6624 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2941 121),Z7205,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4350,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),(R (R Z5734 u56 56) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),(R (R Z6848 u68 68) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3233,(R (R Z7495 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z555 91),Z4546,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1520,(R (R Z6031 u70 70) u71 71),Z1520,Z1520⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R (R Z6968 u21 21) u70 70) u85 85),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3390,(R Z7745 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z806 80),Z4688,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6372 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2790,(R Z7094 u71 71),Z2790,Z2790⟩,Z3694⟩,⟨⟨Z1114,(R Z5243 u56 56),Z1114,Z1114⟩,⟨(R u37 Z1973 37),(R (R Z6726 u68 68) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2975 121),Z7248,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4116⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4422,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1398 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R Z6877 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3267,(R Z7544 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z639,(R (R Z4574 u36 36) u56 56),Z639,Z639⟩,⟨Z1547,(R Z6100 u70 70),Z1547,Z1547⟩,⟨Z2577,(R Z7004 u70 70),Z2577,Z2577⟩,⟨Z3477,Z7784,Z3477,Z3477⟩⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨(R Z1788 u36 36),(R (R Z6425 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2831 u56 56),(R (R Z7129 u71 71) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3762⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5444 u36 36),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u121 Z2096 121),(R Z6750 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3052,Z7278,Z3052,Z3052⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4274 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5596,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2154 108),(R Z6777 u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3161,Z7347,Z3161,Z3161⟩⟩,⟨⟨Z475,(R Z4476 u36 36),Z475,Z475⟩,⟨Z1476,(R Z5852 u112 112),Z1476,Z1476⟩,⟨Z2374,(R (R Z6909 u70 70) u104 104),Z2374,Z2374⟩,⟨(R Z3313 u112 112),(R (R Z7599 u21 21) u85 85),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z689,(R Z4622 u112 112),Z689,Z689⟩,⟨(R u91 Z1590 91),Z6179,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R Z7042 u71 71),Z2646,Z2646⟩,Z3578⟩,⟨⟨Z934,Z5116,Z934,Z934⟩,⟨(R u101 Z1889 101),(R Z6570 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2917 57),(R Z7170 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1355,(R Z5659 u56 56),Z1355,Z1355⟩,⟨(R u108 Z2200 108),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3201,(R Z7375 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z510,Z4522,Z510,Z510⟩,⟨Z1508,(R Z5974 u68 68),Z1508,Z1508⟩,⟨Z2406,(R (R (R Z6946 u21 21) u70 70) u85 85),Z2406,Z2406⟩,⟨Z3353,Z7695,Z3353,Z3353⟩⟩,⟨⟨Z739,(R (R Z4660 u56 56) u112 112),Z739,Z739⟩,⟨(R u88 Z1643 88),Z6250,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u101 Z2740 101),(R Z7063 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩,⟨⟨Z989,(R Z5175 u112 112),Z989,Z989⟩,⟨(R u101 Z1937 101),Z6672,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2946,Z7210,Z2946,Z2946⟩,Z4078⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4360,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1382 91),(R Z5747 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2265 108),(R Z6854 u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3246,Z7512,Z3246,Z3246⟩⟩,⟨⟨Z565,(R Z4554 u36 36),Z565,Z565⟩,⟨Z1530,(R (R (R Z6051 u21 21) u70 70) u85 85),Z1530,Z1530⟩,⟨(R u121 Z2525 121),(R Z6983 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3432,Z7756,Z3432,Z3432⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4698,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1737 u38 38),Z6395,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2794,(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),Z2794,Z2794⟩,Z3716⟩,⟨⟨(R u88 Z1134 88),(R (R Z5294 u56 56) u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1998 101),(R (R Z6731 u68 68) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2979 121),Z7254,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4130⟩⟩,⟨⟨⟨Z406,(R Z4432 u36 36),Z406,Z406⟩,⟨(R u27 Z1402 27),(R (R Z5785 u36 36) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R (R Z6887 u70 70) u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3274,Z7566,Z3274,Z3274⟩⟩,⟨⟨Z647,(R Z4582 u36 36),Z647,Z647⟩,⟨Z1551,(R Z6108 u71 71),Z1551,Z1551⟩,⟨Z2587,(R (R Z7010 u70 70) u104 104),Z2587,Z2587⟩,⟨Z3527,Z7789,Z3527,Z3527⟩⟩,⟨⟨Z907,Z4732,Z907,Z907⟩,⟨Z1799,(R (R Z6438 u21 21) u85 85),Z1799,Z1799⟩,⟨Z2847,(R Z7135 u71 71),Z2847,Z2847⟩,Z3810⟩,⟨⟨(R u88 Z1236 88),(R Z5457 u112 112),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u121 Z2109 121),(R Z6755 u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u108 Z3097 108),Z7285,(R u108 Z3097 108),(R u108 Z3097 108)⟩,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4228 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1242 88),(R (R Z5490 u56 56) u112 112),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2126,(R Z6762 u68 68),Z2126,Z2126⟩,⟨(R u121 Z3132 121),Z7311,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4448,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1423 91),(R Z5812 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2329,Z2329⟩,⟨(R Z3285 u56 56),(R (R Z7583 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z668,(R Z4594 u112 112),Z668,Z668⟩,⟨(R u27 Z1559 27),(R Z6128 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,(R Z7024 u70 70),Z2592,Z2592⟩,⟨Z3539,(R Z7807 u104 104),Z3539,Z3539⟩⟩,⟨⟨Z918,(R Z5039 u112 112),Z918,Z918⟩,⟨Z1813,Z6494,Z1813,Z1813⟩,⟨Z2854,(R Z7143 u71 71),Z2854,Z2854⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4288 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R Z5610 u36 36) u112 112),Z1307,Z1307⟩,⟨(R u108 Z2159 108),(R Z6800 u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3181,Z7357,Z3181,Z3181⟩⟩,⟨⟨Z491,(R Z4498 u56 56),Z491,Z491⟩,⟨Z1496,(R Z5870 u56 56),Z1496,Z1496⟩,⟨Z2380,(R Z6918 u70 70),Z2380,Z2380⟩,⟨Z3319,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z701 80),Z4638,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1598 91),Z6197,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z7048 u71 71),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3603⟩,⟨⟨(R u27 Z951 27),Z5127,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1894 101),Z6591,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2932 121),Z7179,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4328,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1365 27),(R (R Z5689 u56 56) u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2211,(R Z6837 u68 68),Z2211,Z2211⟩,⟨Z3206,Z7389,Z3206,Z3206⟩⟩,⟨⟨(R u27 Z531 27),Z4532,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1513,(R Z5993 u68 68),Z1513,Z1513⟩,⟨(R Z2432 u112 112),(R Z6958 u70 70),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3376,(R Z7733 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z753 80),(R Z4670 u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1651 80),(R (R Z6349 u21 21) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7085 u71 71),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3661⟩,⟨⟨(R u52 Z1009 52),(R Z5187 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1960 37),(R (R Z6717 u68 68) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2951 57),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4384 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1388 91),(R Z5767 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6862 u68 68) u104 104),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3258,Z7526,Z3258,Z3258⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4562 u36 36) u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1539,(R (R Z6072 u70 70) u104 104),Z1539,Z1539⟩,⟨(R u52 Z2553 52),(R Z6995 u70 70),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3439,Z7768,Z3439,Z3439⟩⟩,⟨⟨(R Z852 u21 21),(R Z4710 u56 56),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1760,(R (R Z6408 u21 21) u85 85),Z1760,Z1760⟩,⟨Z2802,(R (R (R Z7106 u21 21) u71 71) u85 85),Z2802,Z2802⟩,Z3742⟩,⟨⟨(R (R Z1169 u21 21) u24 24),(R Z5412 u56 56),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6739 u68 68) u71 71),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7262,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5504 u56 56),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R Z2140 u44 44),(R Z6768 u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3142 121),(R (R Z7321 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4460,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1427 91),Z5829,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R (R Z6899 u70 70) u71 71),Z2345,Z2345⟩,⟨Z3295,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3295,Z3295⟩⟩,⟨⟨Z676,(R Z4606 u56 56),Z676,Z676⟩,⟨(R u27 Z1566 27),(R Z6148 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2600 52),(R Z7029 u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3564,(R Z7815 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z925,Z5090,Z925,Z925⟩,⟨(R u108 Z1846 108),Z6512,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2858,(R Z7158 u71 71),Z2858,Z2858⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4300 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1330,(R Z5621 u56 56),Z1330,Z1330⟩,⟨Z2168,(R (R (R Z6807 u21 21) u68 68) u85 85),Z2168,Z2168⟩,⟨Z3193,Z7365,Z3193,Z3193⟩⟩,⟨⟨Z501,Z4506,Z501,Z501⟩,⟨Z1501,(R (R Z5956 u68 68) u70 70),Z1501,Z1501⟩,⟨Z2386,(R Z6923 u70 70),Z2386,Z2386⟩,⟨Z3331,(R (R Z7618 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z709 80),(R Z4650 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1628 u24 24),Z6210,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u37 Z2708 37),(R Z7054 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3616⟩,⟨⟨(R u91 Z967 91),(R Z5138 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R Z6607 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2938 121),Z7187,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4344 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1375 27),(R Z5714 u36 36),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u108 Z2252 108),(R Z6843 u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3210,(R (R Z7491 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z548 91),(R Z4540 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1517,(R Z6018 u68 68),Z1517,Z1517⟩,⟨Z2438,(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),Z2438,Z2438⟩,⟨Z3384,Z7740,Z3384,Z3384⟩⟩,⟨⟨(R Z776 u71 71),Z4682,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6365,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7090 u71 71),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3690⟩,⟨⟨Z1095,Z5191,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R (R Z6722 u68 68) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2972,Z7238,Z2972,Z2972⟩,(R Z4106 u56 56)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4396 u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1395 27),(R (R Z5773 u36 36) u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R Z6873 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3263,Z7537,Z3263,Z3263⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4568 u36 36),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1544,(R Z6092 u70 70),Z1544,Z1544⟩,⟨Z2560,(R Z7000 u70 70),Z2560,Z2560⟩,⟨Z3460,(R Z7774 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z887,(R Z4718 u56 56),Z887,Z887⟩,⟨Z1765,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1765,Z1765⟩,⟨Z2806,(R Z7123 u71 71),Z2806,Z2806⟩,Z3750⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5436 u112 112),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u57 Z2080 57),(R (R Z6746 u68 68) u71 71),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5587,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2148,(R Z6773 u68 68),Z2148,Z2148⟩,⟨(R u121 Z3150 121),(R (R Z7326 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z466,Z4468,Z466,Z466⟩,⟨(R Z1468 u21 21),(R (R Z5848 u56 56) u112 112),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2353 u38 38),(R (R (R Z6904 u21 21) u70 70) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3305,(R (R Z7595 u21 21) u85 85),Z3305,Z3305⟩⟩,⟨⟨Z680,Z4616,Z680,Z680⟩,⟨(R u91 Z1580 91),(R Z6164 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2642 u116 116),(R Z7037 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3574,Z7840,Z3574,Z3574⟩⟩,⟨⟨Z931,(R Z5098 u56 56),Z931,Z931⟩,⟨(R u37 Z1881 37),Z6548,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u88 Z2900 88),(R Z7164 u71 71),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4308,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1350,(R Z5647 u56 56),Z1350,Z1350⟩,⟨(R Z2194 u44 44),(R (R (R Z6812 u21 21) u68 68) u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3198,(R Z7371 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z507,(R Z4516 u36 36),Z507,Z507⟩,⟨Z1505,(R Z5964 u68 68),Z1505,Z1505⟩,⟨Z2395,(R Z6929 u70 70),Z2395,Z2395⟩,⟨Z3341,(R (R Z7625 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4657 u56 56) u112 112),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6232,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u101 Z2732 101),(R Z7059 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩,⟨⟨(R u91 Z980 91),(R Z5156 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),(R Z6625 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2942 121),Z7206,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4354 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),(R Z5735 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),(R Z6850 u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3234,(R (R Z7496 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1525,(R (R Z6032 u70 70) u71 71),Z1525,Z1525⟩,⟨(R u57 Z2490 57),(R (R (R Z6969 u21 21) u70 70) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3403,(R Z7746 u104 104),Z3403,Z3403⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4690,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1712,Z6377,Z1712,Z1712⟩,⟨Z2791,(R (R (R Z7096 u21 21) u71 71) u85 85),Z2791,Z2791⟩,Z3696⟩,⟨⟨Z1115,(R Z5258 u36 36),Z1115,Z1115⟩,⟨(R u37 Z1974 37),(R (R Z6728 u68 68) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2976 121),(R Z7249 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4118⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4426,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1399 27),(R Z5782 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),(R Z6883 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3268,(R Z7545 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z640,(R (R Z4576 u36 36) u56 56),Z640,Z640⟩,⟨Z1548,(R Z6102 u71 71),Z1548,Z1548⟩,⟨Z2584,(R Z7006 u70 70),Z2584,Z2584⟩,⟨Z3483,Z7785,Z3483,Z3483⟩⟩,⟨⟨Z901,Z4726,Z901,Z901⟩,⟨Z1791,(R (R Z6426 u21 21) u85 85),Z1791,Z1791⟩,⟨Z2837,(R Z7131 u71 71),Z2837,Z2837⟩,Z3763⟩,⟨⟨(R u88 Z1232 88),(R Z5450 u56 56),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u121 Z2100 121),(R (R (R Z6751 u21 21) u68 68) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3075 u44 44),Z7280,(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4276 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5601 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2155 108),(R Z6778 u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3172,Z7350,Z3172,Z3172⟩⟩,⟨⟨Z478,Z4478,Z478,Z478⟩,⟨Z1483,(R Z5853 u56 56),Z1483,Z1483⟩,⟨(R Z2376 u112 112),(R Z6911 u70 70),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R Z3314 u112 112),(R (R Z7600 u21 21) u85 85),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z690,(R Z4624 u112 112),Z690,Z690⟩,⟨(R u91 Z1591 91),(R (R Z6182 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2649 52),(R Z7043 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3589⟩,⟨⟨Z935,(R Z5117 u36 36),Z935,Z935⟩,⟨(R u101 Z1890 101),(R Z6572 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2918 57),(R Z7172 u71 71),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,Z5661,Z1356,Z1356⟩,⟨(R u108 Z2201 108),(R (R (R Z6817 u21 21) u68 68) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3202,(R Z7376 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z511,Z4524,Z511,Z511⟩,⟨Z1509,(R (R (R Z5977 u21 21) u68 68) u85 85),Z1509,Z1509⟩,⟨Z2427,(R Z6948 u70 70),Z2427,Z2427⟩,⟨Z3359,Z7696,Z3359,Z3359⟩⟩,⟨⟨Z742,(R Z4662 u112 112),Z742,Z742⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6252,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2753,(R Z7065 u71 71),Z2753,Z2753⟩,Z3641⟩,⟨⟨Z992,(R Z5176 u112 112),Z992,Z992⟩,⟨(R u101 Z1939 101),Z6688,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2947 57),Z7213,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4080⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4362,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),(R Z5748 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2269 108),(R Z6855 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3247,Z7516,Z3247,Z3247⟩⟩,⟨⟨Z567,(R Z4556 u36 36),Z567,Z567⟩,⟨Z1533,(R (R (R Z6052 u21 21) u70 70) u85 85),Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R Z6986 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3433,Z7757,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z815 80),Z4700,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1752,Z6396,Z1752,Z1752⟩,⟨Z2796,(R (R (R Z7101 u21 21) u71 71) u85 85),Z2796,Z2796⟩,Z3718⟩,⟨⟨(R u88 Z1136 88),(R (R Z5378 u36 36) u56 56),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6732 u68 68) u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2980 121),Z7255,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4438,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1403 27),(R Z5787 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),(R (R (R (R Z6888 u21 21) u70 70) u71 71) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3276,(R (R Z7578 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨Z650,(R Z4584 u36 36),Z650,Z650⟩,⟨Z1552,(R Z6114 u71 71),Z1552,Z1552⟩,⟨(R Z2588 u116 116),(R (R Z7011 u70 70) u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3530,Z7795,Z3530,Z3530⟩⟩,⟨⟨Z908,(R Z4917 u56 56),Z908,Z908⟩,⟨Z1800,(R (R Z6441 u21 21) u85 85),Z1800,Z1800⟩,⟨Z2849,(R Z7136 u71 71),Z2849,Z2849⟩,Z3811⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5462,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2112,(R (R Z6756 u68 68) u104 104),Z2112,Z2112⟩,⟨(R Z3100 u116 116),Z7286,(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26827 ok26827)
