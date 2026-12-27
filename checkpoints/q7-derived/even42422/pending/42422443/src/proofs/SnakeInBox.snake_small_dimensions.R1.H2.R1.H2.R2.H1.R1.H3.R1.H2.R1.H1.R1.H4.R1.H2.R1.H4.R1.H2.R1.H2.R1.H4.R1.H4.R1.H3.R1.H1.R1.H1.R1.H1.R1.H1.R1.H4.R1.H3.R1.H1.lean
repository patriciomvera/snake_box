import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s35070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 8560226083593100328986) (lf 57349)) (node (lf 1368227) (lf 9371657643955939688476) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 120958292688988) (lf 1581121) (lf 1581121)) (node (lf 132506789388457) (lf 1071938084570775572) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793297612932) (lf 3277151) (lf 103365904662576) (lf 7379454317793297612932)) (node (lf 7181131821) (lf 9372080982320913285148) (lf 7181131821) (lf 7181131821)) (node (lf 745539) (lf 882793495881351200) (lf 745539) (lf 745539)) (node (lf 9445818464107210014896) (lf 15973056622) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671546503) (lf 105563317338136) (lf 8191291225207982391364) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 1117002670294368300) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869907) (lf 16577708126) (lf 6241869907) (lf 6241869907)) (node (lf 8389615723) (lf 8560136005003482988558) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682637) (lf 138550143057966) (lf 140753327095916) (lf 121506840682637)) (node (lf 4094124059) (lf 131956832010342) (lf 4094124059) (lf 4094124059)) (node (lf 141302345474209) (lf 8781370829800298774536) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358904001) (lf 8781496937186935144468) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1335443) (lf 3440955) (lf 8707908122574102265882) (lf 1335443)) (node (lf 810742502202294404) (lf 8486276978811053899804) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 141300197728417) (lf 806225706689396750) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255299691) (lf 891800696545394720) (lf 8255299691) (lf 8255299691))) (node (node (lf 1543675923) (lf 3178861) (lf 114361021104176) (lf 1543675923)) (node (lf 11879686285) (lf 6641611585233067819048) (lf 11879686285) (lf 11879686285)) (node (lf 22549364817) (lf 936845487502917680) (lf 22549364817) (lf 22549364817)) (node (lf 2056403) (lf 6493920524759159963662) (lf 2056403) (lf 2056403))) (node (node (lf 101715094446217) (lf 138548935098396) (lf 8781695121958818873412) (lf 101715094446217)) (node (lf 11363716799950966136882) (lf 9298023799943902789678) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057693) (lf 1071986465699643500) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 9445624756539425865742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636831121423) (lf 13423345728) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 98415687041032) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520133) (lf 8117450172732132589576) (lf 59930162520133) (lf 59930162520133)) (node (lf 9482761497348356702400) (lf 8560226080294565445652) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3227975) (lf 7305793446681575456800) (lf 1105927)) (node (lf 11745419399) (lf 8412553052910864777244) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 990890333842407438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554573168868) (lf 882808890453426236) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 8707863098672456384560) (lf 83418980732527781374738436)) (node (lf 34637904994319) (lf 9297996775047603634216) (lf 34637904994319) (lf 34637904994319)) (node (lf 117661972979858) (lf 12616958003) (lf 117661972979858) (lf 117661972979858)) (node (lf 16980582645) (lf 7674539167076483022862) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 94569274638376) (lf 8781641079862801956934) (lf 102815008792731)) (node (lf 2023609) (lf 1035937877538422836) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 6493893499862860808200) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 8707908115977032499214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191075032088930599054) (lf 123159664394326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138605) (lf 1112516660436992008) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443613413) (lf 130851011411976) (lf 16443613413) (lf 16443613413)) (node (lf 3260687) (lf 8781370839695903424538) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 120957017227296) (lf 13356032135)) (node (lf 11342766217) (lf 9371909845535072895004) (lf 11342766217) (lf 11342766217)) (node (lf 114912455614661) (lf 1112518860265586708) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192074449) (lf 999907978323411014) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 122058407919676) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 9298275998224501112872) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364932) (lf 13289021510) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089207) (lf 8707583856803861233678) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569877) (lf 123156845821996) (lf 9445732879214366670928) (lf 51131384569877)) (node (lf 4362543129) (lf 1080987068756918336) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 8781316786604770230280) (lf 53332690051153) (lf 53332690051153)) (node (lf 2105473) (lf 87970862596116) (lf 2105473) (lf 2105473))) (node (node (lf 123705863954589) (lf 16644964472) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341807) (lf 135801498337328) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266164902) (lf 9530605582) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326235) (lf 7305793443383040573466) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155655) (lf 3260721) (lf 120956614574106) (lf 155655)) (node (lf 15369314467) (lf 8412471988117571960860) (lf 15369314467) (lf 15369314467)) (node (lf 70922862567473) (lf 135804585345118) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506789159081) (lf 882790198755754010) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10470137988) (lf 3514795) (lf 107763951239216) (lf 10470137988)) (node (lf 1342104577880981538) (lf 8264916051025648255006) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712327) (lf 10737836064) (lf 1712327) (lf 1712327)) (node (lf 9445818463007429755056) (lf 1062970467734618204) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 18143619768341) (lf 86871887822876) (lf 122058944790596) (lf 18143619768341)) (node (lf 1080969475564863656) (lf 9298194935630231552044) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8255168603) (lf 15972810803) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 107761669537806) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730837) (lf 123157382692916) (lf 8781650099156684619868) (lf 121508719730837)) (node (lf 138001394393243) (lf 139654084493438) (lf 138001394393243) (lf 138001394393243)) (node (lf 9445746397716005126304) (lf 8191147077034557440008) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224686305) (lf 8117450179329202356244) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 7305703374689027883040) (lf 4630585349)) (node (lf 1026919682631024772) (lf 9371720694350722990108) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 141300197630113) (lf 806232303759261710) (lf 141300197630113) (lf 141300197630113)) (node (lf 1941613) (lf 999887087602483232) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3309933) (lf 8781587024572645507120) (lf 10403094675)) (node (lf 130304007577741) (lf 8486285992607378423848) (lf 130304007577741) (lf 130304007577741)) (node (lf 22549364817) (lf 990888683031461936) (lf 22549364817) (lf 22549364817)) (node (lf 1728691) (lf 7674512145478718750734) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278484) (lf 98966650126366) (lf 8117504250012521594950) (lf 828750302635278484)) (node (lf 12416622741) (lf 8265096203806836424750) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861148) (lf 639588122027474952) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419772) (lf 120955809267726) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882882575) (lf 16107700288) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738221977645) (lf 666607519627640840) (lf 35738221977645) (lf 35738221977645)) (node (lf 64328745918533) (lf 8781532959386884407304) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326211) (lf 127553281785876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3244363) (lf 8707745996286051516448) (lf 1543626759)) (node (lf 1384489) (lf 1080969474154692636) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404100) (lf 1062947927880466446) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 138554371768492) (lf 1044938477039059004) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 83418980840616371656237060) (lf 3375481) (lf 8781713125362212110384) (lf 83418980840616371656237060)) (node (lf 7449468943) (lf 9371810772940340330536) (lf 7449468943) (lf 7449468943)) (node (lf 46734814781461) (lf 990895284127760444) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 8559982882616152113166) (lf 16980549861) (lf 16980549861))) (node (node (lf 102265051635858) (lf 105564391079976) (lf 120960238452816) (lf 102265051635858)) (node (lf 1564839) (lf 1080969476167958586) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 8117206978352254140424) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 7231817312605183361044) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140077751713934) (lf 125359358771296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 1153019920025387016) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 8707863076682223829000) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 7674638252865355120666) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188972292462395396) (lf 3424599) (lf 130852622024736) (lf 1188972292462395396)) (node (lf 11879653513) (lf 9298167905236374257692) (lf 11879653513) (lf 11879653513)) (node (lf 114912455614601) (lf 1112496870435356698) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507191877809) (lf 1153030365654286406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957885309060) (lf 3441023) (lf 140750105870396) (lf 7822230220957885309060)) (node (lf 1369129474381430828) (lf 7822203208151649861676) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9003002017000365523092) (lf 999907980940656710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 7305703364793423233038) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 103914654638235) (lf 136350985551916) (lf 8781713142954398154832) (lf 103914654638235)) (node (lf 8120639513) (lf 1135039060378615872) (lf 8120639513) (lf 8120639513)) (node (lf 53332689952801) (lf 7674539163777948139528) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808609) (lf 7231916391796985692180) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893785) (lf 139654620758136) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 135802303643708) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 1062927586781134862) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211553) (lf 8191237158922709663770) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 130852219371546) (lf 548883)) (node (lf 12148121769) (lf 6420241642551826022428) (lf 12148121769) (lf 12148121769)) (node (lf 96718788228421268019740704) (lf 129751768203315) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150634525732254580904) (lf 990876589812842522) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3539301) (lf 8707746005082144538672) (lf 1171471)) (node (lf 1342130966965370914) (lf 900822190659158046) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1827015) (lf 1071955128343183392) (lf 1827015) (lf 1827015)) (node (lf 2056437) (lf 1071978766501003358) (lf 2056437) (lf 2056437))) (node (node (lf 31338296188937) (lf 102265050841116) (lf 8191345268403510935620) (lf 31338296188937)) (node (lf 417827) (lf 9150395804158429397038) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 1044956071842349148) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 8707745986390446866446) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615890572) (lf 116560715481146) (lf 8781713149551467921500) (lf 8117414157133615890572)) (node (lf 1126004372998078618) (lf 1117024664016584800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 7231970428395444469768) (lf 7181475939) (lf 7181475939)) (node (lf 141303956250817) (lf 108861583835156) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1122437) (lf 3178821) (lf 8191147090228696973344) (lf 1122437)) (node (lf 3154436131) (lf 8412499009715336232988) (lf 3154436131) (lf 3154436131)) (node (lf 9445602264933595480224) (lf 1112485874513608718) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1639370194860933164) (lf 891809492638416944) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 129754184122416) (lf 7748434236364146507923)) (node (lf 130304812884109) (lf 6862999535715749363752) (lf 130304812884109) (lf 130304812884109)) (node (lf 132506252353737) (lf 1062946276330856496) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131109) (lf 8559955861018387841038) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 116558836432926) (lf 120959567364166) (lf 1269787)) (node (lf 9002857885867424759956) (lf 9371981913024715604014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709890928797) (lf 891789701160681480) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 130851414065166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014166282395) (lf 15436677222) (lf 105014166282395) (lf 105014166282395)) (node (lf 33538661785629) (lf 882803942382665736) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241507) (lf 114358336749576) (lf 15638241507) (lf 15638241507)) (node (lf 3211529) (lf 8781641052375011262484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 8707755003485306273824) (lf 9597689991)) (node (lf 57728186064937) (lf 1035937875927810076) (lf 57728186064937) (lf 57728186064937)) (node (lf 1468220762288046086) (lf 806229005626982420) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1648386740300103726) (lf 990899679557025860) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 86321931657349) (lf 3473785) (lf 8781532987974186729532) (lf 86321931657349)) (node (lf 131404458762415) (lf 1117002670025932840) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327135043605) (lf 936856486645727300) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 6493974567954688507918) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 136350717116456) (lf 130855843250256) (lf 33537319477275)) (node (lf 2023591) (lf 8412670162993851039802) (lf 2023591) (lf 2023591)) (node (lf 52232909938719) (lf 9445372551661757775880) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711704186634747966) (lf 8117261028144852451348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10625612834976808796184) (lf 138553498501216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7084401006900703232156) (lf 98416223944724) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808365639) (lf 666610819571810318) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326231) (lf 8560081968405024210970) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110511187370119) (lf 3178845) (lf 8781641058972081029152) (lf 110511187370119)) (node (lf 15637749897) (lf 9298185919634883772444) (lf 15637749897) (lf 15637749897)) (node (lf 128106595131529) (lf 990890334647713818) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419347153) (lf 1044949472155336784) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5838659591) (lf 10201096216) (lf 8781713131959281877052) (lf 5838659591)) (node (lf 132503030849709) (lf 6862999537914772619308) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 13959299123) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956283625) (lf 8191147080333092323342) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 105564793733166) (lf 130856648556636) (lf 121506572230805)) (node (lf 16711622837) (lf 1026937276695609428) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 8559982879317617229832) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590849) (lf 8191147083631627206676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008894837821505688) (lf 7822203197156533583896) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 108863664783430) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404901) (lf 792714907673296916) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408169) (lf 108861986488346) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8707854079378573721626) (lf 1204357)) (node (lf 15369314437) (lf 900814493943431196) (lf 15369314437) (lf 15369314437)) (node (lf 141300197744801) (lf 130853897338990) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315742819) (lf 1071941383105658906) (lf 7315742819) (lf 7315742819))) (node (node (lf 148437157003279) (lf 3457383) (lf 8117459201921619902512) (lf 148437157003279)) (node (lf 7315365933) (lf 9371954882630858309662) (lf 7315365933) (lf 7315365933)) (node (lf 1826959) (lf 882802291974373424) (lf 1826959) (lf 1826959)) (node (lf 2056439) (lf 1153049057351958632) (lf 2056439) (lf 2056439))) (node (node (lf 84122774184073) (lf 125354795368476) (lf 8560289157077627813956) (lf 84122774184073)) (node (lf 1466531) (lf 9297996778346138517550) (lf 1466531) (lf 1466531)) (node (lf 51133398294557) (lf 1153057309192093790) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019261) (lf 108861181181966) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636831121435) (lf 16107651130) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222026781) (lf 1117024664285020260) (lf 35738222026781) (lf 35738222026781)) (node (lf 126459139874978) (lf 8560136001704948105224) (lf 126459139874978) (lf 126459139874978)) (node (lf 9482770506747171700928) (lf 8781541973183208931348) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 103364830920736) (lf 13221601413)) (node (lf 11342766215) (lf 7084387479601361141788) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 891811142040076302) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 999895883695505456) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 3482023) (lf 8560280138883256778800) (lf 46731190542357)) (node (lf 4228259887) (lf 7084387486198430908456) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1071953476324278320) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 6493947546356924235790) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426501156891) (lf 16107421726) (lf 130855172161606) (lf 10404369013426501156891)) (node (lf 1515699) (lf 1080969475765305396) (lf 1515699) (lf 1515699)) (node (lf 123160135106716) (lf 1062926487001071624) (lf 123160135106716) (lf 123160135106716)) (node (lf 141304224522429) (lf 8707854072781503954958) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87421577519247) (lf 17047289982) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714830349899516968988) (lf 990866690986631176) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307766132933) (lf 120955406614536) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 8781695095570539806740) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3293521) (lf 8560226086891635212320) (lf 10134610055)) (node (lf 10920940892388331929608) (lf 8412670146501176623132) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 127008023060679) (lf 12013699092) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419363565) (lf 1153029266142658628) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108257235077) (lf 3219847) (lf 8560181066288524214332) (lf 117108257235077)) (node (lf 1071961176731410574) (lf 1080989266169593896) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 117112149942421) (lf 990899678147739716) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040503) (lf 87970459942926) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569883) (lf 102266124582956) (lf 8781641085360360095824) (lf 51131384569883)) (node (lf 3825639465) (lf 1135039059975962682) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357932669026334) (lf 81372987424776) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 9445881521099734106302) (lf 6936696429023057936404) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756967207516225560) (lf 16108011622) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 98417029251104) (lf 1564735) (lf 1564735)) (node (lf 128108608643271) (lf 846754804666957838) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162395) (lf 103364428267546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110512261243017) (lf 3293533) (lf 9445732852826087604256) (lf 110512261243017)) (node (lf 128105521160329) (lf 1117024659453181980) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 1071955127940530202) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419314353) (lf 14765097052) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893319) (lf 131956428505155) (lf 8560181070686570725444) (lf 10268893319)) (node (lf 132503030833321) (lf 954873083708735532) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108003719927611542) (lf 990906273405468723) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284664) (lf 7231970431693979353102) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521223348365) (lf 125356003328046) (lf 140752387571806) (lf 88521223348365)) (node (lf 12416524441) (lf 131956429357152) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212065) (lf 7305631303900850290696) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002337) (lf 7231970434992514236436) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1008911880453062808) (lf 7895918118056491204636) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 1146931) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404841) (lf 9933258772) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195179) (lf 8781541976481743814682) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 8707800036183045177370) (lf 155653)) (node (lf 1859747) (lf 6346436651858344083484) (lf 1859747) (lf 1859747)) (node (lf 70922862583857) (lf 135804451127388) (lf 70922862583857) (lf 70922862583857)) (node (lf 136904835899593) (lf 720660612170121242) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812294652502150) (lf 3318163) (lf 8781496952580097933360) (lf 900812294652502150)) (node (lf 7181033507) (lf 7822176178857304195102) (lf 7181033507) (lf 7181033507)) (node (lf 876611) (lf 891811143248035872) (lf 876611) (lf 876611)) (node (lf 8892402629997261095088) (lf 17181016192) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429708439) (lf 13423018008) (lf 8707800059272789360708) (lf 14429708439)) (node (lf 1080961229026328744) (lf 8265105209906579554348) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8255152219) (lf 15570722920) (lf 8255152219) (lf 8255152219)) (node (lf 8389615707) (lf 8781496933888400261134) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 139649654702126) (lf 140753461313646) (lf 121508719763613)) (node (lf 8254890043) (lf 1117019164847833190) (lf 8254890043) (lf 8254890043)) (node (lf 141302345375905) (lf 7231916385199915925512) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224751857) (lf 7305793440084505690132) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 89070240841860) (lf 3522875) (lf 8781695098869074690074) (lf 89070240841860)) (node (lf 1026919682631073954) (lf 1080958479038251036) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 106115288670369) (lf 666610818162524174) (lf 106115288670369) (lf 106115288670369)) (node (lf 909419) (lf 936836692819181600) (lf 909419) (lf 909419))) (node (node (lf 1812111379) (lf 3195245) (lf 8117504237917893689392) (lf 1812111379)) (node (lf 15906250925) (lf 7084333443002902364200) (lf 15906250925) (lf 15906250925)) (node (lf 22549364817) (lf 12013928496) (lf 22549364817) (lf 22549364817)) (node (lf 2056371) (lf 6936642382528994508814) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 139648446742556) (lf 8781713136357328388164) (lf 101715631349897)) (node (lf 93091568025198314593337364) (lf 1026930677881012270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718556701) (lf 1112519965682810988) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 114358739402766) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52229017165839) (lf 116561118134336) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064438813) (lf 806222407751811080) (lf 33539064438813) (lf 33539064438813)) (node (lf 64328745951333) (lf 8191237149027105013768) (lf 64328745951333) (lf 64328745951333)) (node (lf 3162371) (lf 8707800032884510294036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 107762877497376) (lf 1006706695)) (node (lf 15503581351) (lf 9150422815860589019164) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 990869991333789710) (lf 125908377215173) (lf 125908377215173)) (node (lf 1135039063399366828) (lf 891816089708183612) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83418980840616371656237074) (lf 3506547) (lf 8781650074967428808752) (lf 83418980840616371656237074)) (node (lf 61026184060943) (lf 1080969474959999016) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 12617932860) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 84671925010446) (lf 16712114405) (lf 16712114405))) (node (node (lf 837756402579759250) (lf 95668786282536) (lf 8707908146763358076998) (lf 837756402579759250)) (node (lf 1564851) (lf 131954818580532) (lf 1564851) (lf 1564851)) (node (lf 53332690034775) (lf 6936615357632695353352) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345000124) (lf 8781695092272004923406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 1062947927477813256) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906676933) (lf 8191345235418162102280) (lf 15906676933) (lf 15906676933)) (node (lf 3293455) (lf 6936768489915630878746) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 122056528871456) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 8412724189696705167388) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 1071955127537877012) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192074417) (lf 1044943974597197894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 127555966140476) (lf 7822230220957885309074)) (node (lf 35737416622121) (lf 9372080988917983051816) (lf 35737416622121) (lf 35737416622121)) (node (lf 990909030104334484) (lf 990900775847247923) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023655) (lf 8781370833098833657870) (lf 2023655) (lf 2023655))) (node (node (lf 85837127663781805736280084) (lf 125355869110316) (lf 8707908152260916215888) (lf 85837127663781805736280084)) (node (lf 8120705081) (lf 9371954901322555981888) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 6493947543058389352456) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841401) (lf 8117288049742616723476) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910169) (lf 16913399932) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 103363488743475) (lf 4228341791) (lf 4228341791)) (node (lf 9076870067985174806694) (lf 990869992743075854) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490077) (lf 7674728324857902694426) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 122056126218266) (lf 286727)) (node (lf 12148121763) (lf 1080956280014962716) (lf 12148121763) (lf 12148121763)) (node (lf 70922862567457) (lf 127552744914995) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835670185) (lf 891797398010511386) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11543879812) (lf 3375461) (lf 8117450194722365145136) (lf 11543879812)) (node (lf 1342130966160048162) (lf 9371720695450234617886) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1827025) (lf 12013797408) (lf 1827025) (lf 1827025)) (node (lf 811091) (lf 1153042460282191964) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 92369446043676) (lf 129755526299716) (lf 13745439023113)) (node (lf 1466419) (lf 1135039059036438572) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 15973376110) (lf 6376087579) (lf 6376087579)) (node (lf 8255266875) (lf 8117450176030667472910) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730829) (lf 16107601972) (lf 9445732885811436437596) (lf 121508719730829)) (node (lf 855787295844221082) (lf 1080987070233313366) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564843680) (lf 8560081958509419560968) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224686273) (lf 8191237155624174780436) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 7674638256163890004000) (lf 4630683653)) (node (lf 1026919682631073924) (lf 6862972507520915324956) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 7121298999747529801888) (lf 792711603165724686) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68726792478821) (lf 1044923083876270112) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161191059) (lf 3342701) (lf 120958090969136) (lf 14161191059)) (node (lf 12684992653) (lf 9150368779262130241576) (lf 12684992653) (lf 12684992653)) (node (lf 15101206729) (lf 1112510066051481648) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056518695862450) (lf 81373390077966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828746454143238280) (lf 102265185058846) (lf 8191291226307494019142) (lf 828746454143238280)) (node (lf 12685058197) (lf 8486529190285791756334) (lf 12685058197) (lf 12685058197)) (node (lf 12839492372788973043740) (lf 720652915320291336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658288700) (lf 122055320911886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550798358) (lf 138551351017536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221977629) (lf 806229004821676040) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134604257418583777378) (lf 7674737322161552801800) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3260747) (lf 8781532972581023940640) (lf 2617368583)) (node (lf 26940786663433) (lf 954873082634993692) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358554259588) (lf 1071955127135223822) (lf 125358554259588) (lf 125358554259588)) (node (lf 1957999) (lf 891820487754694724) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 3408249) (lf 7305793462074738245692) (lf 86321931657363)) (node (lf 97318524477583) (lf 1026930677478359080) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327672045637) (lf 1044938479656304700) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 8707556835206096961550) (lf 16980549845) (lf 16980549845))) (node (node (lf 102265185853586) (lf 13423149096) (lf 122059750096976) (lf 102265185853586)) (node (lf 1564823) (lf 9150449853951027707962) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 8559928836122088685576) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 7305604288900155785236) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 78074721230862) (lf 103915996946589) (lf 103915996946589)) (node (lf 61029942616163) (lf 8781650052977196253192) (lf 61029942616163) (lf 61029942616163)) (node (lf 3227925) (lf 96767358402586) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188972293469052934) (lf 3473751) (lf 140748226822176) (lf 1188972293469052934)) (node (lf 15637815465) (lf 9371954881531346681884) (lf 15637815465) (lf 15637815465)) (node (lf 128106595147913) (lf 891811142845382682) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419347177) (lf 13959790672) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080579607) (lf 3178881) (lf 8560280145480326545468) (lf 2080579607)) (node (lf 1369129474381430824) (lf 8486285994806401679404) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653250196) (lf 1044943977214443590) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113643749955258445950943288) (lf 7674638246268285353998) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682651) (lf 138550008840236) (lf 122060555403356) (lf 121506840682651)) (node (lf 12953526453) (lf 1144046259633373248) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 84671522357256) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023808577) (lf 7305703368091958116372) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863938201) (lf 139654889193596) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 107764153155652) (lf 8523341855) (lf 8523341855)) (node (lf 66527500754985) (lf 1071934786035892238) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277089) (lf 8707745992987516633114) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 140747824168986) (lf 548899)) (node (lf 11611218053) (lf 6641602571436743295004) (lf 11611218053) (lf 11611218053)) (node (lf 106115691421857) (lf 129754385711212) (lf 106115691421857) (lf 106115691421857)) (node (lf 9150666052579047833768) (lf 999883789067599898) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1215997190170861574) (lf 3359079) (lf 8781532981377116962864) (lf 1215997190170861574)) (node (lf 1417261) (lf 8265006123018195828766) (lf 1417261) (lf 1417261)) (node (lf 1958087) (lf 846775148047990832) (lf 1958087) (lf 1958087)) (node (lf 2007267) (lf 1153043559793819742) (lf 2007267) (lf 2007267))) (node (node (lf 10330428900450345598996) (lf 13423050780) (lf 8707854102468317904964) (lf 10330428900450345598996)) (node (lf 417811) (lf 9297969756748374245422) (lf 417811) (lf 417811)) (node (lf 53332555817045) (lf 1071977669606621276) (lf 53332555817045) (lf 53332555817045)) (node (lf 139654890217658) (lf 8781532962685419290638) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1302559) (lf 123157785346106) (lf 8707908159957497610334) (lf 1302559)) (node (lf 1548349) (lf 1135039062526099552) (lf 1548349) (lf 1548349)) (node (lf 6778806307) (lf 103363220307976) (lf 6778806307) (lf 6778806307)) (node (lf 141303956119745) (lf 8117459186528457113620) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 8560081971703559094304) (lf 13221568645)) (node (lf 6912598055) (lf 9297942725255005323292) (lf 6912598055) (lf 6912598055)) (node (lf 9445602263833815416992) (lf 846775145766289422) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441399517228) (lf 936845488912203824) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1220629) (lf 3285391) (lf 130853695766576) (lf 1220629)) (node (lf 1062952877965025420) (lf 7084360464600666636328) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131956429430984) (lf 1062947930162167856) (lf 131956429430984) (lf 131956429430984)) (node (lf 8121131093) (lf 8707529813608332689422) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 117658348077086) (lf 122059079008326) (lf 32437673631771)) (node (lf 516153) (lf 9298276001523035996206) (lf 516153) (lf 516153)) (node (lf 139103322218653) (lf 9396355080) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 140747018862606) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606352326811) (lf 1966280) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570745373) (lf 891811141637423112) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676963) (lf 8117504215927661133832) (lf 15906676963) (lf 15906676963)) (node (lf 3227913) (lf 8707863083279293595668) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 114359947362336) (lf 10134560903)) (node (lf 57727649128457) (lf 131954818383900) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468229558381068294) (lf 846775146168942612) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1648386740300070958) (lf 999906878811783236) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 99516339658901) (lf 3506553) (lf 9445615774628938547260) (lf 99516339658901)) (node (lf 855780697969049742) (lf 1080980470076440616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308438262509879316) (lf 13154803780) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443416757) (lf 6936696425724523053070) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521691) (lf 138549740404776) (lf 140751448047696) (lf 51129505521691)) (node (lf 2023575) (lf 8486457139288823463994) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 5682263782215928414216) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634616894) (lf 8191048004439824875540) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625756950164884652056) (lf 139653010145376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697964) (lf 98416626597914) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029808136231) (lf 693632417336082446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375385) (lf 8707655920994969059354) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261111943) (lf 3195229) (lf 9445723845626832846880) (lf 110512261111943)) (node (lf 101716705222793) (lf 9371972895929856196636) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035209) (lf 990876588403556378) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419347121) (lf 1062963870664851536) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84023517438318590189256710) (lf 11677491246) (lf 108864805060676) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 7084360466799689891884) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672278) (lf 13960110160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185273) (lf 8560081961807954444302) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 13423198254) (lf 140752253354076) (lf 103914386186381)) (node (lf 12953526441) (lf 131955624050772) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 8707556831907562078216) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926620958785) (lf 8560081965106489327636) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8265006124671624773784) (lf 9371810764144247308312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 108861047365702) (lf 17114341567) (lf 17114341567)) (node (lf 128108608659625) (lf 846758103201841172) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457321) (lf 8117459189826991996954) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 8781641055673546145818) (lf 1335429)) (node (lf 12148121733) (lf 7822194192156302082076) (lf 12148121733) (lf 12148121733)) (node (lf 106115557171377) (lf 135805659086958) (lf 106115557171377) (lf 106115557171377)) (node (lf 8255283307) (lf 792721504743063584) (lf 8255283307) (lf 8255283307))) (node (node (lf 1215997190170861574) (lf 3506535) (lf 8191246178216592326704) (lf 1215997190170861574)) (node (lf 59927477755949) (lf 1080990365010149406) (lf 59927477755949) (lf 59927477755949)) (node (lf 1958031) (lf 891811144321777712) (lf 1958031) (lf 1958031)) (node (lf 2023635) (lf 1071986463082397804) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 126454307012636) (lf 8707863109667572662340) (lf 88520954929289)) (node (lf 1466515) (lf 9371783754641110941742) (lf 1466515) (lf 1466515)) (node (lf 68725718605853) (lf 1062977067421630568) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889492573) (lf 8117459183229922230286) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165851) (lf 136351925076026) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 1117024664419237990) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 8707709954294892953608) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171569856) (lf 114359142055956) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1220741) (lf 3342661) (lf 8117414157129253093408) (lf 1220741)) (node (lf 15503532199) (lf 900822190524940316) (lf 15503532199) (lf 15503532199)) (node (lf 1459221260487139394) (lf 936847138313863182) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132507057823917) (lf 1044931879969292336) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 3359091) (lf 8707854091473201627184) (lf 46732801155093)) (node (lf 3288719375) (lf 900822191330246696) (lf 3288719375) (lf 3288719375)) (node (lf 14430150867) (lf 882808893070671932) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 6936669404126758780942) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404369013426366930962) (lf 136350046027806) (lf 8191345269503022563398) (lf 10404369013426366930962)) (node (lf 1564857) (lf 9150449850652492824628) (lf 1564857) (lf 1564857)) (node (lf 1135030266232471708) (lf 1071933686255829000) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527069) (lf 8781641049076476379150) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014032031887) (lf 123159530176596) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 990890333439754248) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906709733) (lf 122054918258696) (lf 15906709733) (lf 15906709733)) (node (lf 3162383) (lf 8781713109969049321492) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3342673) (lf 8707800039481580060704) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 9150539909450900865052) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127007083520135) (lf 990890334245060628) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507192107217) (lf 936857583540109382) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136316053) (lf 3375485) (lf 8781541995173441486908) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 1080990365681238056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 1062957276212330564) (lf 134705007206597) (lf 134705007206597)) (node (lf 974951) (lf 8117288046444081840142) (lf 974951) (lf 974951))) (node (node (lf 33537319477269) (lf 105564659515436) (lf 9445723872015111913552) (lf 33537319477269)) (node (lf 3825639449) (lf 954873085050912832) (lf 3825639449) (lf 3825639449)) (node (lf 15101321375) (lf 8117233999950018412552) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099733975230) (lf 7231844334202947633172) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516209176) (lf 136354877866086) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 87970326437920) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394310) (lf 882783601685987342) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 8117414153830718210074) (lf 3195163) (lf 3195163)))) (node (node (node (lf 756688309476966532) (lf 3342685) (lf 8707908125872637149216) (lf 756688309476966532)) (node (lf 8560118009301034123400) (lf 1135039057962696732) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044945627757707400) (lf 1112519960179884058) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789224625) (lf 14899314782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429659287) (lf 86871619387416) (lf 8781541999571487998020) (lf 14429659287)) (node (lf 132504104607917) (lf 1008916279237279788) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553853078) (lf 990906275217506384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 7305757407988951777294) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914654638229) (lf 126455514972206) (lf 129757942218856) (lf 103914654638229)) (node (lf 16711622825) (lf 1035953272043389028) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490593) (lf 7674566185375712411656) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002305) (lf 7305757411287486660628) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1335331) (lf 8264852999531353325596) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1466508) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915977) (lf 990873291277959188) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244331) (lf 114359544709146) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 8781587012478017601562) (lf 286725)) (node (lf 11611218083) (lf 6862945485923151052828) (lf 11611218083) (lf 11611218083)) (node (lf 35738222010401) (lf 122055186694195) (lf 35738222010401) (lf 35738222010401)) (node (lf 136904835899561) (lf 792718206208180250) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812294652502148) (lf 3375457) (lf 7305793455477668479024) (lf 900812294652502148)) (node (lf 7181131823) (lf 1080956280149180446) (lf 7181131823) (lf 7181131823)) (node (lf 876635) (lf 936847139521822752) (lf 876635) (lf 876635)) (node (lf 9445818464107209818288) (lf 999920072951316572) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14429642887) (lf 123155503644696) (lf 8781587035567761784900) (lf 14429642887)) (node (lf 1080969475564880044) (lf 9371909854331165917228) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6241869851) (lf 16577790056) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 7305793436785970806798) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 102266661453876) (lf 8560289170271767347292) (lf 103914386137229)) (node (lf 94905178124558541550665754) (lf 136355549610104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942032) (lf 96766150443016) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751841) (lf 7674728321559367811092) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1089541) (lf 3195197) (lf 8781713113267584204826) (lf 1089541)) (node (lf 1026915284316078212) (lf 9150359765465805717532) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 141300197695665) (lf 693632411363393550) (lf 141300197695665) (lf 141300197695665)) (node (lf 876643) (lf 10738565152) (lf 876643) (lf 876643))) (node (node (lf 1812127763) (lf 3244397) (lf 8191291214212866113584) (lf 1812127763)) (node (lf 103915728511117) (lf 900815594260381736) (lf 103915728511117) (lf 103915728511117)) (node (lf 2752593) (lf 990888681219186736) (lf 2752593) (lf 2752593)) (node (lf 1859795) (lf 7231790287708884205582) (lf 1859795) (lf 1859795))) (node (node (lf 6789122479188201341064) (lf 92369580261406) (lf 9445804930211334963268) (lf 6789122479188201341064)) (node (lf 11363716797751741530132) (lf 1035937877135769646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492374438441861204) (lf 1153051258992459884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 8117504219226196017166) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 34636696870927) (lf 123158187999296) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 666607515064238088) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971973) (lf 8560172030501967134728) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195139) (lf 8781587009179482718228) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 8117450185926272122912) (lf 1543577607)) (node (lf 15503515783) (lf 9297996768450533867548) (lf 15503515783) (lf 15503515783)) (node (lf 116561655931012) (lf 1044933529370951694) (lf 116561655931012) (lf 116561655931012)) (node (lf 131957302001836) (lf 12617613372) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 8707908134668730171440) (lf 83418980840614172431630340)) (node (lf 3154436111) (lf 9150449844055423057960) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 12617441340) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 8117261024846317568014) (lf 16712114389) (lf 16712114389))) (node (node (lf 86871888846994) (lf 98967321215016) (lf 8781695123058330501190) (lf 86871888846994)) (node (lf 1466535) (lf 1080987067951611956) (lf 1466535) (lf 1466535)) (node (lf 69825498701915) (lf 7231763262812585050120) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513899808129212) (lf 8781713106670514438158) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843104910) (lf 16107880534) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472885) (lf 1062924286836965384) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547845) (lf 8707854069482969071624) (lf 16443547845) (lf 16443547845)) (node (lf 3326223) (lf 7231916395095520575514) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3359063) (lf 127554087092256) (lf 1122313)) (node (lf 128104447402121) (lf 1080987066340999196) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 806241100657721370) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363537) (lf 1062958373106712646) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 129754989428796) (lf 7822230218758660702340)) (node (lf 11215908654132681343016) (lf 7084333445201925619756) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364884) (lf 990900781685899334) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023639) (lf 9445453619753585475598) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397525) (lf 126455380754476) (lf 8781695128555888640080) (lf 88521223397525)) (node (lf 3825541145) (lf 9371981922920320254016) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051105) (lf 6936669400828223897608) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841377) (lf 8707583860102396117012) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954585) (lf 17047617662) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 103366106644540) (lf 8523341883) (lf 8523341883)) (node (lf 1908841) (lf 999877191997833230) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 107762474844186) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3326257) (lf 127553684439066) (lf 548871)) (node (lf 15369347235) (lf 9297915703657241051164) (lf 15369347235) (lf 15369347235)) (node (lf 70922862469153) (lf 127555362455656) (lf 70922862469153) (lf 70922862469153)) (node (lf 9150666052579048063144) (lf 936833394284298266) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11544002701) (lf 3391845) (lf 8191237171017337569328) (lf 11544002701)) (node (lf 1342130966965370924) (lf 8486285987109820284958) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1958097) (lf 999887084515123232) (lf 1958097) (lf 1958097)) (node (lf 111830139851395718072385586) (lf 1044957168736731230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619768329) (lf 94568469331996) (lf 130855037943876) (lf 18143619768329)) (node (lf 434227) (lf 6862999539014284247086) (lf 434227) (lf 434227)) (node (lf 6107586587) (lf 17181335680) (lf 6107586587) (lf 6107586587)) (node (lf 17114833147) (lf 8191237152325639897102) (lf 17114833147) (lf 17114833147))) (node (node (lf 6936696433977169445004) (lf 138550545711156) (lf 8707908158857985982556) (lf 6936696433977169445004)) (node (lf 1126004373065261234) (lf 1080989269927690336) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1153045214430625952) (lf 8707655911099364409352) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224555201) (lf 8707745989688981749780) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 96767761055776) (lf 9463472261)) (node (lf 3154452519) (lf 7084333436405832597532) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 806241099852414990) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792429613) (lf 1062937482385784864) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403111059) (lf 3162479) (lf 122057602613296) (lf 10403111059)) (node (lf 15906349229) (lf 9297942731852075089960) (lf 15906349229) (lf 15906349229)) (node (lf 16174948553) (lf 999897535378866224) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 8117234003248553295886) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278472) (lf 105563719991326) (lf 8560226107782356140102) (lf 828750302635278472)) (node (lf 16443220149) (lf 9150620984139798331438) (lf 16443220149) (lf 16443220149)) (node (lf 12839492374438441811996) (lf 792710509358350344) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852565098911132447113276) (lf 127552879132686) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521357615255) (lf 15034024032) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311925) (lf 806241099449761800) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604255219359170628) (lf 108860778528776) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3383707) (lf 130851816718356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 7674737335355692335136) (lf 4764852231)) (node (lf 57727649128487) (lf 1008916278163537948) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 1071934784626606094) (lf 1630279) (lf 1630279)) (node (lf 1648386740300103782) (lf 936856484028481604) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 99516071190675) (lf 3424633) (lf 107764756545596) (lf 99516071190675)) (node (lf 131403519221927) (lf 1035937876733116456) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995510293) (lf 1071960077420576828) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 8781343811501069385742) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 123156577386536) (lf 127557308317776) (lf 1286173)) (node (lf 2023615) (lf 9371810782835944980538) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 8707502788712033533960) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 7674539170375017906196) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 35736342749209) (lf 16107962464) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905971885) (lf 98415821291534) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273482311) (lf 8707908112678497615880) (lf 57731273482311) (lf 57731273482311)) (node (lf 3277077) (lf 8117360110635189665818) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188972293469052932) (lf 3490135) (lf 8191345248612301635616) (lf 1188972293469052932)) (node (lf 12416524425) (lf 8486529180390187106332) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035269) (lf 12013748250) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057856721) (lf 990906276626792528) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838675991) (lf 3211649) (lf 8707863105269526151228) (lf 5838675991)) (node (lf 1369129474381414440) (lf 9150368781461153497132) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 1062958375723958342) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 96766553096206) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86322065875085) (lf 98967723868206) (lf 127558113624156) (lf 86322065875085)) (node (lf 12416622761) (lf 9372062987713613070400) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 8117261021547782684680) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023611969) (lf 96766955749396) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454617) (lf 6420178589958019465240) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 135802840514628) (lf 12953575611) (lf 12953575611)) (node (lf 66527500738601) (lf 693635715870965780) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326241) (lf 8781532969282489057306) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 8191345245313766752282) (lf 9518817198302440767492)) (node (lf 15369347241) (lf 6862963500321660567580) (lf 15369347241) (lf 15369347241)) (node (lf 106115691323553) (lf 129751768293484) (lf 106115691323553) (lf 106115691323553)) (node (lf 9150666052578913616040) (lf 1044919785341386778) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 148436083138566) (lf 3408231) (lf 7674737344151785357360) (lf 148436083138566)) (node (lf 4094042157) (lf 131954818400286) (lf 4094042157) (lf 4094042157)) (node (lf 1630351) (lf 882802288551682096) (lf 1630351) (lf 1630351)) (node (lf 2007251) (lf 1062977064804384872) (lf 2007251) (lf 2007251))) (node (node (lf 10330428896601853558792) (lf 116558702215196) (lf 8781641078763290329156) (lf 10330428896601853558792)) (node (lf 1482931) (lf 7084387489496965791790) (lf 1482931) (lf 1482931)) (node (lf 68725987057755) (lf 1071977665580089436) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 9445615749340171108366) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454295) (lf 125356808634426) (lf 8781713156148537688168) (lf 18144022454295)) (node (lf 35738222026805) (lf 1144046261780856928) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 8117414143935113560072) (lf 15504023779) (lf 15504023779)) (node (lf 141303419248833) (lf 8560181044298291658772) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 8781442900588476366880) (lf 10000375941)) (node (lf 11342766243) (lf 6862999529118679597084) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 1112492471583473678) (lf 565315) (lf 565315)) (node (lf 13429788191944845590572) (lf 11812306992) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944596496403) (lf 3309935) (lf 140749300564016) (lf 15944596496403)) (node (lf 1433647) (lf 1080962877890134056) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1062946277069520944) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 8781316789903305113614) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404224882845128286226) (lf 123155906297886) (lf 127556637229126) (lf 10404224882845128286226)) (node (lf 417831) (lf 7084387492795500675124) (lf 417831) (lf 417831)) (node (lf 139103053717661) (lf 990868892963012616) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653533) (lf 8191345238716696985614) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357582479) (lf 16644636792) (lf 88521357582479) (lf 88521357582479)) (node (lf 95507501207548606221221916) (lf 936847137911209992) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15369789637) (lf 8560226073697495678984) (lf 15369789637) (lf 15369789637)) (node (lf 3260681) (lf 8781650059574266019860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 8117504229121800667168) (lf 11208302727)) (node (lf 57728185999369) (lf 1117002669220626460) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 882803943187972116) (lf 15503794375) (lf 15503794375)) (node (lf 1144046262788341934) (lf 1062957273595084868) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108525703317) (lf 3539321) (lf 108864268189756) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 1080987067146305576) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785989) (lf 990899676335603763) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 7231844330904412749838) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537051025429) (lf 95669054717996) (lf 8191345275000580702288) (lf 33537051025429)) (node (lf 9076653869361316282518) (lf 9150539925943575281722) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 6493920521460625080328) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 8707556838504631844884) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 87046201075363972919820312) (lf 16107995236) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808194401697948) (lf 135800021942298) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118798886) (lf 720654015100354574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408153) (lf 8781442897289941483546) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325701) (lf 3244381) (lf 8560289137286418513952) (lf 92919001325701)) (node (lf 128105521225897) (lf 1080990364875931676) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044949476249747652) (lf 1112511164086730778) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057660081) (lf 1071971069919608912) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893331) (lf 1966147) (lf 8117459212916736180292) (lf 10268893331)) (node (lf 132504104607919) (lf 7084387488397454164012) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951430) (lf 13959618640) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 8707655914397899292686) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230797) (lf 116559910174766) (lf 129757271130206) (lf 121506572230797)) (node (lf 12953526425) (lf 1035945575461994582) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 8781343808202534502408) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14167680482238421270592) (lf 8707655917696434176020) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1008911880453079196) (lf 131954818351128) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 135802974732358) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803303) (lf 891794099475628052) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522857) (lf 8560181047596826542106) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 8560289133987883630618) (lf 1204359)) (node (lf 15369412781) (lf 8264916049926136627228) (lf 15369412781) (lf 15369412781)) (node (lf 106115557105825) (lf 140749501988992) (lf 106115557105825) (lf 106115557105825)) (node (lf 893035) (lf 846764700271607840) (lf 893035) (lf 893035))) (node (node (lf 11745353871) (lf 3539303) (lf 8560181059691454447664) (lf 11745353871)) (node (lf 1351139265865973805) (lf 900814494748737576) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1071978771065127054) (lf 936845484885434416) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023603) (lf 1153052355886841966) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 16107405340) (lf 8781650085962545086532) (lf 88520954912905)) (node (lf 1482805) (lf 8486367060699206123566) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 1071984266676387944) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492541) (lf 8191246159524894654478) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18144022421519) (lf 138550948364346) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504365) (lf 1144046262183510118) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930430972003) (lf 8781496930589865377800) (lf 59930430972003) (lf 59930430972003)) (node (lf 9482770506746634698944) (lf 8117504222524730900500) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8560136014899087638560) (lf 13221666949)) (node (lf 11745419427) (lf 7822257242551085383708) (lf 11745419427) (lf 11745419427)) (node (lf 1459212463387459588) (lf 12013649934) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104396091565) (lf 1062946278478807088) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 3391859) (lf 8781641067768174051376) (lf 46732801187861)) (node (lf 7449485359) (lf 7822257249148155150376) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1112496872717058108) (lf 14295916691) (lf 14295916691)) (node (lf 7852564565) (lf 7231817309306648477710) (lf 7852564565) (lf 7852564565))) (node (node (lf 10404369013426501148690) (lf 138549069316126) (lf 8560280150977884684358) (lf 10404369013426501148690)) (node (lf 1515687) (lf 9371810779537410097204) (lf 1515687) (lf 1515687)) (node (lf 138553499295900) (lf 5460875831733246869512) (lf 138553499295900) (lf 138553499295900)) (node (lf 139104127525053) (lf 8560289127390813863950) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122606218076303) (lf 16107864148) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 990866692798906376) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241477) (lf 127552476479496) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 6493974574551758274586) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 8781587015776552484896) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 9298113862040845713436) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503909063) (lf 1044933529773604884) (lf 15503909063) (lf 15503909063)) (node (lf 132507192107185) (lf 13288702022) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 3391869) (lf 114361826410556) (lf 117110136348821)) (node (lf 1071961176664227982) (lf 1117024660258488360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 1071964475467087940) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 8191075022739054264334) (lf 974935) (lf 974935))) (node (node (lf 51129505521685) (lf 13423181868) (lf 8560289163674697580624) (lf 51129505521685)) (node (lf 8120639541) (lf 1035937878343729216) (lf 8120639541) (lf 8120639541)) (node (lf 1144037465621446814) (lf 8559955857719852957704) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881518900173848766) (lf 7305631310497920057364) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 135800424595488) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266394278) (lf 891790800940744718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 8560136011600552755226) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900803497552822404) (lf 3162463) (lf 7231970450385677025328) (lf 900803497552822404)) (node (lf 3154485283) (lf 9298275991627431346204) (lf 3154485283) (lf 3154485283)) (node (lf 1044949476249747592) (lf 882793492458659872) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303419117745) (lf 15570403432) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546515) (lf 95667712540696) (lf 114362363281476) (lf 10671546515)) (node (lf 132504104607913) (lf 1035937877001551916) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798001593970114710) (lf 1044949474772582480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 103363622961166) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506840682645) (lf 16107552814) (lf 130857453863016) (lf 121506840682645)) (node (lf 16711622809) (lf 131956697792612) (lf 16711622809) (lf 16711622809)) (node (lf 141302345474257) (lf 87970057289736) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358969585) (lf 103364025614356) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 319523) (lf 8412426952121298173980) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 1146999) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803301) (lf 999880490532716564) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 8117504225823265783834) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 9445669799132769419290) (lf 548869)) (node (lf 12148088995) (lf 900812294920142876) (lf 12148088995) (lf 12148088995)) (node (lf 35738221944865) (lf 122057804316766) (lf 35738221944865) (lf 35738221944865)) (node (lf 136905372803273) (lf 846761401736724506) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 94568470126724) (lf 3490145) (lf 7674728336952530599984) (lf 94568470126724)) (node (lf 7181131811) (lf 7895981169550786134046) (lf 7181131811) (lf 7181131811)) (node (lf 181426532859970) (lf 1112503467907874848) (lf 181426532859970) (lf 181426532859970)) (node (lf 9445818464106941382832) (lf 1044956069225103452) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1253401) (lf 16107372568) (lf 120959433146436) (lf 1253401)) (node (lf 1080969475564880040) (lf 9371954890327439704108) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376087635) (lf 15839158380) (lf 6376087635) (lf 6376087635)) (node (lf 8523833435) (lf 7674728318260832927758) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572181645) (lf 105565196386356) (lf 8707863122861712195676) (lf 121506572181645)) (node (lf 138001528627387) (lf 138554572865660) (lf 138001528627387) (lf 138001528627387)) (node (lf 1013431976714698912) (lf 8117360100739585015816) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224751809) (lf 107762072190996) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409359877) (lf 3326269) (lf 7231916398394055458848) (lf 1409359877)) (node (lf 1026919682362589316) (lf 9297933718055750565916) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 141300197695649) (lf 806229005224329230) (lf 141300197695649) (lf 141300197695649)) (node (lf 1007723) (lf 990879888347725856) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 3260781) (lf 8560226095687728234544) (lf 10134659219)) (node (lf 130304812916909) (lf 8264925063722461151272) (lf 130304812916909) (lf 130304812916909)) (node (lf 22549364817) (lf 990890336124108848) (lf 22549364817) (lf 22549364817)) (node (lf 1859763) (lf 7305577264003856629774) (lf 1859763) (lf 1859763))) (node (node (lf 720660063086346376) (lf 95668115193886) (lf 114362497499206) (lf 720660063086346376)) (node (lf 12685090997) (lf 1117002670428586030) (lf 12685090997) (lf 12685090997)) (node (lf 12839366271999406669852) (lf 1153052358504087662) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 8560226076996030562318) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915343) (lf 126456722931776) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 806225706286743560) (lf 68723570860061) (lf 68723570860061)) (node (lf 64328477483077) (lf 8707745983091911983112) (lf 64328477483077) (lf 64328477483077)) (node (lf 3318163) (lf 120956211920916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 8191237162221244547104) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 9371783744745506291740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125357748953220) (lf 1044913186862333966) (lf 125357748953220) (lf 125357748953220)) (node (lf 138554573168812) (lf 990895281510514748) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 8781695110963702595632) (lf 83418980840616371454885892)) (node (lf 4228243471) (lf 9298023796645367906344) (lf 4228243471) (lf 4228243471)) (node (lf 51132995624981) (lf 16577429564) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114357) (lf 8191048001141289992206) (lf 16712114357) (lf 16712114357))) (node (node (lf 102265185861787) (lf 102265856147496) (lf 8781713137456840015942) (lf 102265185861787)) (node (lf 1466519) (lf 1135039059573309492) (lf 1466519) (lf 1466519)) (node (lf 53332690034719) (lf 78074452492296) (lf 53332690034719) (lf 53332690034719)) (node (lf 9335178535360133824700) (lf 6493947549655459119124) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843072142) (lf 139652339056726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557073053) (lf 1071955126732570632) (lf 106115557073053) (lf 106115557073053)) (node (lf 9003074085041039229124) (lf 8781641045777941495816) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 7305703371390492999706) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188963496369373188) (lf 3408215) (lf 129753110380576) (lf 1188963496369373188)) (node (lf 12416589993) (lf 9150593952646429409308) (lf 12416589993) (lf 12416589993)) (node (lf 128107132035271) (lf 882803943590625306) (lf 128107132035271) (lf 128107132035271)) (node (lf 141303419363505) (lf 1071965572361470022) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 130854501072956) (lf 7822230220957683957892)) (node (lf 1369121227842879528) (lf 900815594528817196) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098995421161226388) (lf 990900777659367494) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 7231916388498450808846) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 16107536428) (lf 9445777915210640457808) (lf 88521223397517)) (node (lf 8120639529) (lf 1117024661869101120) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 7231817306008113594376) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 8781370836397368541204) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454623) (lf 138555109113976) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 103363489226812) (lf 4228243487) (lf 4228243487)) (node (lf 66527500755045) (lf 1044913188271620110) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178785) (lf 8117450182627737239578) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 129752707727386) (lf 286739)) (node (lf 15369412771) (lf 9371702679952213475356) (lf 15369412771) (lf 15369412771)) (node (lf 96718788228421268288241696) (lf 135805256433768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8855486620552901755048) (lf 10335911962) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 94568470126724) (lf 3457381) (lf 8560172052492199690288) (lf 94568470126724)) (node (lf 1342130966965354530) (lf 1080959578684112926) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1712271) (lf 999887086193197088) (lf 1712271) (lf 1712271)) (node (lf 2023669) (lf 1062971567246245982) (lf 2023669) (lf 2023669))) (node (node (lf 18143619751945) (lf 95667980976156) (lf 140750642741316) (lf 18143619751945)) (node (lf 483379) (lf 7084360467899201519662) (lf 483379) (lf 483379)) (node (lf 8255135771) (lf 1112511168515915868) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 8560172033800502018062) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8781695135152958406748) (lf 8117414157133615939732)) (node (lf 1126003273486450842) (lf 1080990369439334496) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 8781442887394336833544) (lf 6913040483) (lf 6913040483)) (node (lf 141303956250849) (lf 8781532965983954173972) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8117360113933724549152) (lf 10000343173)) (node (lf 6912548903) (lf 7822203199355556839452) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545760) (lf 792711607729127438) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 1071944681640542240) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161240211) (lf 3211631) (lf 127555160834096) (lf 14161240211)) (node (lf 15906218125) (lf 9371729708147047514152) (lf 15906218125) (lf 15906218125)) (node (lf 16175079633) (lf 1044933531652653104) (lf 16175079633) (lf 16175079633)) (node (lf 8389599349) (lf 8191020979543525720078) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635262088) (lf 13423067166) (lf 8707800060372300988486) (lf 828750302635262088)) (node (lf 16443154581) (lf 9298194936729743179822) (lf 16443154581) (lf 16443154581)) (node (lf 139103322218709) (lf 882782501905924104) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768237) (lf 129751902421006) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357615247) (lf 15302459492) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221912093) (lf 846775145363636232) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132963) (lf 8560181037701221892104) (lf 130307766132963) (lf 130307766132963)) (node (lf 3178761) (lf 8707854076080038838292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3342667) (lf 108862389141536) (lf 4764917767)) (node (lf 31339370061833) (lf 1026930676673052700) (lf 31339370061833) (lf 31339370061833)) (node (lf 1468229559387742274) (lf 1153019920428040206) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1648378493627318318) (lf 13154484292) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 117108257235091) (lf 3449251) (lf 8117450201319434911804) (lf 117108257235091)) (node (lf 105015240155279) (lf 131954818482216) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672045589) (lf 891820490371940420) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547861) (lf 9445426598155821203470) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236565) (lf 16107503656) (lf 129756331606096) (lf 18143888236565)) (node (lf 1368215) (lf 1035937877941076026) (lf 1368215) (lf 1368215)) (node (lf 69825364451415) (lf 8781289765007005958152) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826438225983) (lf 84672327663636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53328528793625) (lf 136354475212896) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971869) (lf 78074721787918) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029942616135) (lf 8781713103371979554824) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326229) (lf 8191147086930162090010) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92919001325703) (lf 3539287) (lf 8560280130087163756576) (lf 92919001325703)) (node (lf 15637881001) (lf 9150611967044938924060) (lf 15637881001) (lf 15637881001)) (node (lf 114912455598217) (lf 16577151002) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057856689) (lf 999913475881549904) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838725143) (lf 3309953) (lf 8781695117560772362300) (lf 5838725143)) (node (lf 106114751783085) (lf 9371729710346070769708) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 1153030368271532102) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543863466164280) (lf 8117360104038119899150) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 103914386186389) (lf 102266258800686) (lf 129757136912476) (lf 103914386186389)) (node (lf 12416622745) (lf 9372081002112122585152) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 8191047997842755108872) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590881) (lf 8117360107336654782484) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 864779649745649816) (lf 1080956279746527256) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 108861046964275) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760168) (lf 720657313635237908) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3375401) (lf 7674737332057157451802) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 8560280126788628873242) (lf 1106053)) (node (lf 15369412777) (lf 7084324429206577840156) (lf 15369412777) (lf 15369412777)) (node (lf 141300197744817) (lf 135805524869228) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 1062934183850901530) (lf 7449976939) (lf 7449976939))) (node (node (lf 148437156880390) (lf 3424615) (lf 108863462883376) (lf 148437156880390)) (node (lf 7315267629) (lf 9150539910550412492830) (lf 7315267629) (lf 7315267629)) (node (lf 1958111) (lf 882803945067020336) (lf 1958111) (lf 1958111)) (node (lf 2007219) (lf 1071984264059142248) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929301) (lf 123155772080156) (lf 9445723865418042146884) (lf 88520954929301)) (node (lf 1532083) (lf 9150422825756193669166) (lf 1532083) (lf 1532083)) (node (lf 68725718605909) (lf 1071978769118249054) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 7674737325460087685134) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18144022454287) (lf 126456320278586) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026797) (lf 1080990369707769956) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 8191201120230085984264) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171700960) (lf 8707754996888236507156) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1155205) (lf 3260741) (lf 7231970441589584003104) (lf 1155205)) (node (lf 11745435815) (lf 7084360458003596869660) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 882803942785318926) (lf 581699) (lf 581699)) (node (lf 1639378441399468076) (lf 990888684440748080) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 46730922074131) (lf 3342703) (lf 8191345257408394657840) (lf 46730922074131)) (node (lf 3288719399) (lf 9297969753449839362088) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1071955129416925232) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 9445399576558056931342) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404368998033204142098) (lf 126454441230366) (lf 129755660517446) (lf 10404368998033204142098)) (node (lf 93696104730989123072213014) (lf 1080966177230372916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 138553499295956) (lf 999876092217769992) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304224653501) (lf 8560280120191559106574) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282383) (lf 16913072252) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 12013600776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081112293) (lf 8707800026287440527368) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 8191291205416773091360) (lf 13355786375)) (node (lf 10920940896786848227366) (lf 1135017067730141212) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13490512007) (lf 891811142442729492) (lf 13490512007) (lf 13490512007)) (node (lf 132507192107241) (lf 1071964472849842244) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 3187075) (lf 8117459208518689669180) (lf 99516071190661)) (node (lf 1071953480082833550) (lf 9298167911833444024360) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785941) (lf 990899682174271556) (lf 121510330785941) (lf 121510330785941)) (node (lf 991351) (lf 7674566188674247294990) (lf 991351) (lf 991351))) (node (node (lf 51129237069845) (lf 98967589650476) (lf 8560280156475442823248) (lf 51129237069845)) (node (lf 1515577) (lf 9298194943326812946490) (lf 1515577) (lf 1515577)) (node (lf 12913288357932669026390) (lf 7231790284410349322248) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 9445881521099734106334) (lf 8781343814799604269076) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756967207516225564) (lf 139653278580836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 87970325880864) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 108203214755541699262988326) (lf 792711609138413582) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522841) (lf 7231970438291049119770) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187370117) (lf 3277149) (lf 8781650066171335786528) (lf 110511187370117)) (node (lf 128104984289417) (lf 9298194926834138529820) (lf 128104984289417) (lf 128104984289417)) (node (lf 936859236700815496) (lf 1044933530176258074) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303419314385) (lf 1153035863212425296) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671562903) (lf 131955757334595) (lf 8191246189211708604484) (lf 10671562903)) (node (lf 106114751766697) (lf 8265006130714777223212) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951382) (lf 16577593424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 8781442890692871716878) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730843) (lf 123156980039726) (lf 130856782774366) (lf 121508719730843)) (node (lf 16711688377) (lf 131955758268502) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 7231844327605877866504) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680481138641207360) (lf 8781442893991406600212) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1008911880453079192) (lf 6346391615862070296604) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 114361222922320) (lf 12819325087) (lf 12819325087)) (node (lf 132506789404873) (lf 936830095749414932) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162411) (lf 8707755000186771390490) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 8707863086577828479002) (lf 1335431)) (node (lf 15369412741) (lf 8412490002516081475612) (lf 15369412741) (lf 15369412741)) (node (lf 141300197728433) (lf 666610813599121422) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449960547) (lf 882793497290637344) (lf 7449960547) (lf 7449960547))) (node (node (lf 95668115988614) (lf 3309929) (lf 8781541988576371720240) (lf 95668115988614)) (node (lf 12685025453) (lf 1080958479843557416) (lf 12685025453) (lf 12685025453)) (node (lf 1712209) (lf 936847140595564592) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 5682263785514463297550) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349909) (lf 136349911810076) (lf 8707908145663846449220) (lf 101715631349909)) (node (lf 33538930286613) (lf 1080969475362652206) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555767837) (lf 1153049059969204328) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889361469) (lf 8781541969884674048014) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52229017165847) (lf 139650460008506) (lf 52229017165847) (lf 52229017165847)) (node (lf 33539064504349) (lf 1144050660901109880) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731139264581) (lf 107761266884616) (lf 57731139264581) (lf 57731139264581)) (node (lf 9482770504547611443392) (lf 8191291198819703324692) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1613957) (lf 3211591) (lf 8781496943784004911136) (lf 1613957)) (node (lf 15503515811) (lf 8264979100320919928860) (lf 15503515811) (lf 15503515811)) (node (lf 1459221259480481796) (lf 990869989521514510) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127590573) (lf 1071953477733564464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 8560289146082511536176) (lf 83417800140907063963435012)) (node (lf 26941189316623) (lf 1080966176425066536) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 891816092325429308) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7305604285601620901902) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421711769747) (lf 139648580960286) (lf 8707854103567829532742) (lf 87421711769747)) (node (lf 1515671) (lf 954873084245606452) (lf 1515671) (lf 1515671)) (node (lf 138553297895580) (lf 5682236760618164142088) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345131228) (lf 8781650056275731136526) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7010483411371519295630) (lf 138552693194836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 1044933528968298504) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079493) (lf 129751499767816) (lf 134706081079493) (lf 134706081079493)) (node (lf 3244303) (lf 87971265249306) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 9445669802431304302624) (lf 13355901063)) (node (lf 11879653543) (lf 8265105201110486532124) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789254) (lf 1062947928283119636) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419363561) (lf 990900779068653638) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 120958896275516) (lf 6641530511650192507012)) (node (lf 1450033) (lf 1135039058768003112) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 936857586157355078) (lf 134704470204565) (lf 134704470204565)) (node (lf 2040055) (lf 8560009904213916385294) (lf 2040055) (lf 2040055))) (node (node (lf 51131384602653) (lf 116559775957036) (lf 8781650092559614853200) (lf 51131384602653)) (node (lf 4362543145) (lf 131954818678848) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 7674566191972782178324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523358271) (lf 98418102992944) (lf 8523358271) (lf 8523358271)) (node (lf 9076843046387410583718) (lf 936826797214531598) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293467) (lf 8781496940485470027802) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900812293645844612) (lf 3211615) (lf 7305757426680649449520) (lf 900812293645844612)) (node (lf 3959808045) (lf 9372062967922403770396) (lf 3959808045) (lf 3959808045)) (node (lf 1044949476249731208) (lf 882803943993278496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9445818464107210014928) (lf 15838838892) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642899) (lf 102264782405656) (lf 8117504248913009967172) (lf 14429642899)) (node (lf 864788446912544936) (lf 131954818514988) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376104027) (lf 14765416540) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 8117414147233648443406) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914654638221) (lf 136351119769646) (lf 130857722298476) (lf 103914654638221)) (node (lf 1531963) (lf 1117018065336205412) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 8707583853505326350344) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304358904033) (lf 8117414150532183326740) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 811043) (lf 9297870667660967264284) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 2023564) (lf 17114325151) (lf 17114325151)) (node (lf 132506789388489) (lf 1044916486806503444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326251) (lf 8191291202118238208026) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p35070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea978d21104ad4bbe21f92eda3da18c295cc18125311ee641487b8810b09dc041c083002e02128dcc7270a5108ae19b868d2372205a111c22b0036088a0dcc1b906a909e613c83549c474ae471152eb8ffa1f7a40ec337105e207294dc79d25361e7a3edc8d90fb54ba62039052a43f076c439d21f10e54b9e30a86130b2a178a378c6f10f414b96018827104554b8e70e8e0702a6391a970c25300d54b7e01f8446a5bb103487450d3a19e1c6c869487790ee22cc41b52db9d0a056470952d7835e49f2571c7270c652b8615992d695af2b8456b876915c54b6619d82d4a5af0a6c4b352d580a24b4e017807aa59f0fc496781c69c230dd495981249c07380c0a8815f1c21380e71381591c054b4638f916ea59f0cfc21552cd8fd60742965c40705d14b263939170a58f00640108224912f233c44b480d90522032962c13b001e0a3a961c253238522f645e868ca58300d40b680a901cd4afe00f8224a57b007c11052bb8f2a288a95cc1511c194ade238925aa56b166c318525981ee4962451d28710a51f2645188d910a501b646c87c880d701b4000806aa5670d2c21547a781ee1e9a3e5c8c70f954ac6051813a8fb31f6446b883090d3233c434438d862e0e32957c7d911ae1f9a956c051005a01fa3f6c8290fd948d63729234a557101c0eb52a987360a32953c017003e0acc11252a58492089a42fc22706520d523eac7d510bd4a8e0be8538a543060494651b780d246dc451529f84a601a294ec10701c14a6e36087468e1f1c3c1c65299805a022294bc16d0152037a412c8d910492ade5608395156d4a561ba842aa527158c29452918fee2282947c11d00f94a3601b8088a51711bc92d51ef852647ba944c29b1cc91fae45987eaa50f23644395285912e233c47444f98dca13e2941c38113394a060af8528a4ff00e42de8446a4fb02a40a2527b8302022293cc2ed24ef202c42c5275868a1a9c2ee45ef8bde10fa939c18303f149c618e82268fbb22cc3ee526f8ade410a936c033010149ae14f82fea4d318cc933c8a910f1109e20c842706a9499618d83190045498e8b5856f20c5498638a86329017220c405525f90b6128a92ec2790242020292dc03d09ba111292cc07f00fa0de409441b5836a06dc1aa5257845e084a92ac56f095122a644188a8a4a703fc27b52178dc20fe490b475b8dc21d6a1c5c317077e0cc41c5803b041602a40115251862a034c1b78330a49f069c71c524d80ce1eee3dd88d70f5d492e2bc853c909f213c24352499066214a37cc6df0df11ece46387b28dfb1b7c37e5227898614da472d22711c9491e31992458f7a490e46c88a2a37f1b7c8df524186fa46fa1c2c30f02660e1291fc30f070948f619f833b037d20ae41588e791ce239291dc6df06f61bda91cc50b034e04da419c8d9106548de39e853ca46b12ec27c52339082231c3df482d905a20bc471481f91ce207a2d7c5af0d55485636f837b242948c636f86050ded48be36f9214a4431b5c1ae9220a4471b2491151b184ae0cdc8d887eea45b05847084323861a0c8a915c6e10e1a1d5a914c315078a0dac3668330a44f239c46447f391721fca466c8cf119923463f988b911a1489618a836b0661488e31c8740a4431bbc19081c5901e232a0e0c1c10696071290fc8d90fd1487636687428f571eac41648998b2a171a435c86b1172226245dc6df0d8e0dc437b47d591be1f523d6c7ad11761a3290dc80f0fa948662ca85de901f237c40752178e221d6a40ac7ad102a0cda449c8e71125485636086f6a4271a8c1aa4391862e1c441c847d39126239c3e952119126239c3f7486591ce219216cc70d0eb10b5e16b834905b1483e0be81f8a41b080412347cd91661f32905c1b1035a05243a4c317071a1a641aa47458e921a443a25209862e1c3c1c752078dca03ec25d84f6a40b1b7c36191dca4070c5c1c552018dbe4802208c6cb0e8d0f761ee8411066e46c441544338dc608fc2cb85dc825f1a4435084e4824f04bc19f8126886310cc19d8430a4030dec36286faa3ff05f426e8538a3fb06048fdc039011147e636785c6a3ef0de413d51f582f2227a8f9c0d5113f00d404447a786ea078c0964425884a105c1aa45ef907217bc3d3889ea3e30abc8f7c037011547b64528835918e20d28f5c37304f647a61a4842ca3cf00d40c38088a3cb0ddc37e51e38072111a275c0390115138e271869509d5478634886a109c1477e11d85e0a3bb0dec37d51db848616542ee51d98d861bd23fbc8d70fed475e21a85a5005210fa8eac5a50c61474e150808aa3a322cc43b51cf832e473602680948ffb1e9c3fe51cb823a037a32dc65b0c8946868d0828a8ff323643fc51c9809a471e1618096a38b025c8d0d1a10ff1470e0238068a383188c15e828aa37f1b0437c51bd84ee01fa8ddc4f30d1a219c8dcc8df117920f646b883ca36f23643d851b5803e006c03f51b38c3a18c28d8c8e7102946be134807ea35b013404b51ab84e201fa8d4c8d70f75469e08d8354a34b235c3ec51a38fb6468646c87bca33f147435c872a910f2224443519d896a13ca068c0cb01a2008a8cdc6e304760d521c8c3f907210826104821900452e6e1ba81e902512b765cd85e915b9466611d85dc971b2e342f38b8ea32f03ec27b42138b1e1752102c2050426008a374c6d70dd1) (ReplayFast.packedGroup 6 0x5249d48144a807500c21e5409801e0a2aa03c17501115016266936b280721dc9aa540186ba1baa9ffc2c923594ff61a782d4a7f720dc41d87cd0f724fe6060800900cd4fde29c84c308794fd605193c2a7e70fdc0a4536b80564daa9f8c2a901154fbe3e7884ea697011c01392d326964e729f6d1d1090d4fae45a87c2a7d3009c021939d0f5e46a49d85259a4b201f29f3c19711bd4f962de8226a7c7119492d53e1832649f29efc35502424b52081c10309f509e630b863084cb099413c53dd8c3a47529edc50b102d4f66054802304020d540dd82cf013d4f5e1b78330a7ab014491053d3806201448d753d1897e13e29aac56526a94f3e0b893cd815205229e5c2230c1219129e4c20f00454f1e91f93c590461a329e1c19b0a1604da0dcc1bb03714f06286850f09a6223e431884a90c312d42c784d30b56223c43053bfa55e074a99dc505032e4cec09b53bd82424be29ddc01f044d4ee6088881d10dd4ede0e993b58fd61f029d9c06106a94ec60cb8094a75f028c06053ad834602529d5c3f707194ea61fb870ea74f170c9be53a58b8623ba9d1c465007a137407080e701ee4e861b7812ca73f010c033539d821e019a9cdc2af01194e66154808ca72f1cd48df53818d8e4e029cac5b9088d4d0e0189342a727069c04c5391840e008a9c7c0df0da603829c6c5810a794e2e2e7844ea71319cc39a8646a70f188c40b53858c46206a9c1c59b087d176610185d90b314e061b886f8a5f7170c96f40e9a5f60cc2071c0e90032038a9bfc895111a16aa9bec2a326b94dee3eb8890a6f3069c04a5377a3524d829a0c03326814dd632788af11621fe442091c126e7002c22953718e6a19029b7c00b012d4db623285c3088d4dae266843c859b0a8c1665369855213aa388c03f0b86112a2dbc7a10f3e1c343af43f987f21c443af45af8b6e16ba9b3c5950bb94d962d59363911e211a9b0c2bb23594d7e38a852aa6bb1974322535b8fba121a9acc59b0c894d5e32b864491bb142c42787e1026d0b46282813a859b00c432e826906060b4418482cd234e23729aac4ff0a4d469e09191a6a6a720f44185351907a114a9a7c66f0b7619129a6c6cb0e854d2e41e87aea693002c0495347806a039a9a2c0370542021a9a1c27100f54cae015932aa683119402b807ca67f028c0ab813681fb03f40808022a67b46a404a533b8fba1f0404a51a1a342026a99cc01d00f94cde02b8022a66b1c6c319533385764cc43de8096a6631fe430e82bb1036004c1455307a60e10fa8e2c2bb238a235a993d32705154cbe4388526a65b4be403d532b8c6247b4989532985ae243a993c7ff109d4c961358308a647010c8e35321917a225298fc16524f94c7613b8306a63713fc42753198402008a98bc03d08954c5631984850a5123660b288d88b8b16d42e286aa835306a440e5313899a11023d5c7ab0d191d563aa879ca61300ec9845311916a193a987c03300ae119403f530d8fa223a2985c4ff102d4bf68d285050276004440b52d78a0a4ac2969c5cf08a549d6229925d8c9e495e45a8842a44300c4134807aa33b047496948ef807a137422548df8086025246ed2fd00f5236605480e091af1874467c2bb0519231e38883f9071923160d392391187002404a42738c2e0b0c328426384c609cc1aa48c1a352025a2f7c4350bdd22fe35a9220917300bc92e48898db6495a109c6db0425175e36d85d68bab1b6c2ea443d886a10f2220c435088110ee21a843a887f10d421f44f38dba13ca376c6dd23391b5e36b86ec8dd71b5c37546ef8dae1bba3a9c6d90ea51d4636c8750889f10dc2274453886e114a424c5e717090c861868320864b0c341924451886e1142417c16525ad1c3e18b870e904720bc41147f5905e1fd23ebc82f0fad20a646788488fa3233c3e840f3905203ca3d4c8290f51209e41488268fff20a43ff47e190521f823e7c8290f9d1f1641487c49037236440d401591b20052436c88910d9218e44488628fc722243f1488f9172223a400c8b9100122f646f88bc915b237c46e488d91be2232441c88311dd21064638840902f235c40b47a391ae1e8a43ec8d71159213646b887c8d1b2314346484b91861a32424c8bf0d19211e460868c890f212c24348459092121a40dc847090d20664268486902f2114243433790360cda3e8c819066d1e9640b833681e71f4407940158f4a00523d4c7a900291e8e3d18014a4a710d42d2802925dd49060b38088888f00cc22352318dbe490290cc4bf24a50b6637082d886f70dec91852058dc648628ecc6df23b1479636f91e4a3bb1b7c8ee51db8dc6476a8efc6e323bd1d5e3708756871f0c5c1c7475f8dc21d7a3acc6e10eb11bee36f86fa8def1b7c37b46f58dbe1bd23aec6e10eb902c618d80b086630c5419845df8dc6177a2f1c6e30bc5176e37185daa3331b8c8cc45dd8dc617722f0c6e30bc1465e372919689eb1b9427a44fd8dca13f227bc6e509ed13ee37284fa8d3b1a7493a48b38c0a4812440c8b311014c261aa811f0652037a983c8330f61136e01f84db260b171422553038596483245ac88311694c0623e8446a5ff1d3432852f3823a4bca97ec42325f14bee01d8224a5f3014c97c42d1882a0b4418352f980aa0d52979d2f301c14bde30b8650a3630d948d852f58e2a166c31b52f3803a)) (q (ReplayFast.packedGroup 6 0x55e6155808ea933188ca4c5577808e49caabac78b03f155b6ab68096aae7015c03f5571809a4b4aab7c0512532077404f52fd8702188c97e40bf814601b43ed8825017e04d40e683b49147228c2945455a8aa128299ec049033a025295fd33d00cd005e00b92beaadb1f0c45a8650a4bb4974a96556b8b2a176aab4c04324e71294a2780688fbf00b40454483883a49ca240c4810022120cab283810fbe1ff4147556782fe0a9404355658702056409d556382ea4a620d6c0ad035a0512ab0c17f010d557e0af92aaaabb0cac110555b82de06f2aacc26104020882aabc2bb012d555613483088b8317042d986aaaaa7166c111524d85924932aa8c0330891553e23f848908f555369b592492905552e1b780db0255552611795478b1e175a8e1c02910a6214442a8833107a1ecc8e1843eaa8b185c310936491d323a43a95543a92653b29abc5bb055e4d5a243c61d05320e0424388190fba1ff409d800f294d5506158808caa7f101c176553d8a0a054c09b553b82be15948dcc4ff237154e614b861d094e54de3e48630aa6b00a421e553388e2111aa98c58f0b4a186c9908212aa5f51e4109552d808e114aa95c839115218baa94c5bb0c85549e23192dea76703bc376405f80be4ecaa92c1750a71548e24b85e2aa4319ec30a551f8072112aa8ec04328df51bc033551b84ae1bbe46886eeaa3312d4269432590220c92a8bc38d0291545642b84a2aa27010c46f87bb29ed5446a27806aaa1f0dd4217550d81f613e2a85c34b067604b29ddc01727754eae0a493ab028954260108226aa0f0e5c4c355058066112aa81c2c305cd54060d388dea9ff060404654fd8d661b5a59ac18b011d036627c849109ed033e06c80cf00452bc64c589a9072a266250bc03f08950ec61d783b107462cd2509caf115e6284c1ca8a1695e72bc41cc839f15e52bd6021933d00d12a460d3838115212bc650a8af107562bd2a79c317062a53ca378c7330de153ee865829b21094c1e014930729ed03e607c80f5004553e60be84dd007a039aa7bc02900cd4936021924d012d4d1e18a831b268d53d60c187390a7553ce0c184210e720f52a78c851094923168d291a9118953be3ee8856a9db169421f54eb8cb2191aa74c043009a34c2a73c0ff00455396113869306612216473888487bb0b8c11683dca9c7013404d54e1805610f2a6fc4a50056486aa00c6b5280129d62f58a74a9bb207c46d54db808601a2a6cc03b01bd029e05380dea9af0ba4a6ac80b2879534e9c994d1a34648e2a67cacf16fa17b45c254cd8c2e205aa65c8c3026d532692a8853298f20cc9b554c5880e0b92a61c4ff103553060268452a6930a5c15d82e9100a200c3fc91a92692503aa5fc02d27e152f63a68558a977062ca5cc2a5011952de8d281348113006404454b5809a1142a59d2d7018e0e8429554b18e4e14aa99fc505267d209e413887aa95f1f8443d54ad8702213c3ff828c823f047c21181f8a95710f4a54c8770a4d529e30e828ea94b011c228521ba49210f23e3c10f029e028c06087c723524f9a423c7f3108d0456192921b0229528e11785e904b552863ae875706761a4437c549f8c164772a4ec34f0bbd526e0119265047a0d523a8c3e90ea1526615e828ca92f060429c48b391664804224479d8f3e1e7436091dc97071c2491f4b7f8ece0f7c2074b7b8d1e1a6c2734ad1879e4942565cb7b15a22b342f38aca96f72dfc2f685eb16f52dfe5c185e916fd52568eb9493906a524642a84a4a91f1294a2c8096a52713fc949542b834e142ca158094a89700fca255451886e5142a46d4592359522e2b084a0a913011ca43d2d3290b512425254838ada1282a40c7150a6d51fe38a8646a8fb0c4c00a547b902e22843194869806e474a345c89710d2175434584f2a8f307f4119828aa8ef07fc0fe87f0a82f011c27f941690231fcc40853f3a7e649f23f8c2570fe216aa289c51308794dee9bd85aa8fe322343f85475806a061c047539d804e4e72a39c16d24f951c601c85bd04d6112c150822301ba023aa37d44f09454e660c09398a67b4cf43d7546d82ca06cc93e546b8dbe1832a34c66f0c89519e2de88eea8cb48a4111538d8e6a4e32062d2710189518e26a86aaa8c310a4184545fa67a2142a2ec56f032e516ea2984a2a8b31f1442d5457894a515640b8850a8a721448d488dea8a34b4c30b8844a89f1ee442d544d8c3a011c252885310a22154921883d0f6618c48e1d1c308a5512e2e19300a893210442a5447914614b2a22c61d288750fc3185441a48618c2a1fc8a9287b2164252543b8a0a206a46ec0a311b9470e2f491c2a87346a44015437857646a43fb91c7286b002ca0754338922481aa18c36f02514bbe21a85a525dd50be2cd9270a85b087407140938ffa1f0c04951c5852e4712a15c7c5109d06f60de927ca85309b41308205014e0d52a13d311103150969ad813aa847118c93f542188fa478a9eec29727b9507e3dc8068a79703749e554098fb61fe4a048136a83b187414b863111522062a0dc61d102d21164208844a83300a421e929d00cd505e28185010052114403380ed282d4a76261929ca82f10f421f845108a6132c2c791baa82b187440d539588e24e52a09c47d24b528be16b8a2ea8230b0c04c540f8c3a0a5c145540d8576502e30e828aa753) (ReplayFast.packedGroup 6 0x10f4000845108a612e4990952e90bb1c0c14b8517096e22f441487ad112a219c410885d2a5e134c229844f0016013ca0794a709e60ae49fa923f02b64aaab51d24908754a462d2861d052e4a440029230ad43216445a9664ad3f185c918569d8a0a0564243569b90a620cca7656998b0e5a5c8335291a7ba4a44a075697939a5a562b49262ad271f249ee569187ea0b52b38c2952ce159963119664ad1f142ca66568d82a24aaab45c29b15c55a2638e8632ab4b0a5c8d954a38c2e22d440588a9052e0af413c86330ca2193c17382e92b1e5524ad294a2ad0b1414b425687857a1942a3dc61728f55a160a98526815b03dc0568144ad0710342b581d6ad0321c4a9d532fabae13fc2b2815d099a4cbab3fc50524aa53d6a668850a4230aacaae4847852e0af4423953905ce563ca7a9211294559f60ba853eacf7125472e5679852a05441c0949925d658f2b3bc50b26b64fd2934d53b0e4e49a2b3ad243100959ce0a88486ace3101c0a8838105d204ec401566f880e0e0458a535582ba4d52b36c0a902da0382b35c0a902de53629aac4cd26a959a60ba8146a84f0cac0944847857a0a5c30b8435284e193c2838509115e22dc92187f9101a18c48e0958f05ce16a42d081fd108e096ab33d2912381599615e864eacc7070c09f8022acc30fc42155537aa6e5742439c15f0aca54ec43992aaacbf01440189264a793087c9e4565d844648a4184565b862a0c64114565984ce0ca41115657821e01aab2ac1af028d52a626694a926d5594e16781b7013d1f669b587d9267d4b5608e92d4aca30a9c39e8642a0f315842b69078ac9f41c42b09076ac9b3d849b59060ac970144017964988ea01faacfc2a72b3d591e02391c2ac8b13fc9c356438cde54a2b20c04725a50c9e1338326ac7f141427f8ffeac7b142c0cd813887af0c5418b83d6ac770c6c18b8148a31715a42b9918aac7309b403d5637815205bc01d832b01cd58d6028928eac67492421e5309836201849844327864e088ab18c0a9029551ae371946aac5f1cf40c1924aac5b21f4428562b8b9e1d345ce562982324b52ae4c74d13c9570621c848f092a4c4c23a93d2ab37575c428556581ee04a297ec32b04450f760ac92fc86b70d7c1ee411586b6045299dc15326754e8e9d1925aa6630a5c9984af3852a566a1b1c77106c50ec61d88af2a37b11cc8de41c586ba07129a7c5052ac9120600984808f8f009c3e3531385464d3a46bc29711ad22fe0159312861b0c3445f55b187e25722ad5c35d2b8155660189558aa930f7cad843e587ca56aaa7ac5e92a914bb62c094f497070f945c152d782ae4b5a444c5e9111148c6976843ea44b0f0c91247858f0a48c290cc03908892b463668ad08d871b9490c437b8d860deab13c30f06225896311828eac471cf43245621883a0c228d5c031235503a60748222ac3f015c23491aeac3b05ac29e561ba92610fab0cc2c90131585e1388082ac2b145c31756138986583ab08c0a900765062b07c02f023a2362168c313061e0b42adcc0312b7156de23980850cf609dcadb84b2ac1b06c420a81f4ac1716542f99198ac1315e429c555d807655723d4c43506260c440218029094a1ea442d56078ce2191ab02c039011d580e0a691faac0305c493e55ff88ca111aafec46f088d57ee02394f6a4934924250540582ba5012afcc2b101154a3e017928eabef0474910559d809a56748e451af806246baafac6f90d261b0c2f1860eabe700cc23891bcabe300bc97955ef8b9e27629aec59b26b953beae894ef27e957b62e782c9164950d642891a910a61fe415d94352aad57ae0668022abd3010c9d655e789fe14a2af2c1712831578e283872b8f5a236c395541f84a6507c8eb53f5829e4fd2af0c16d015250629fcc2af0c911f3e2b78029099a043c0ae925f0f721f3c9fc55df82da06f2aeec007001a01a29d7c14f275d1b1636286f4abb711b4aecc5bd25bd575e21b930aa60300f498055158a4e4744a8a55d5806611942225453a8a64952ae9d36b022557462b484a2ab9f00d4047541fa83e20ea27ac4bb09e9573616b8972ab9703440945239814648e2ae4c1e32a1d500624884970bb50716ae081c5280150961c08623284946e62b094cd10e246e2ae3c0a9028501860309318ab8b03ec09452e38e0a1caa701ce0325c5570e2a593b2a93f1b4c06d93d68dd70d9c375482d91c2233436b440f8d8a527a1b1c3630d5e0e6c382840f105a1ca2ae0c6b5064156fe3c38377237d56f60698128ab77034c0c655b984d20892adbc1ed061156d6382923eab670ff43ae55b18ece56be37f875282771fdc8d2828d05121214007813aa64b19e499255ad8e7214f2ad5c7090ea556a60d1900aab4f1b1cad340498092012c3e8442f87e210ba1b8c3710661569e1b886faa44b1b4c06e9224ab4b239c3f755a387ea480aad0d5a11db2066c79555a1834e065c831559f8e7a191aaced23325a548e60d392392346538aacdc505070255949759498ab330f1c218559781325656a1c82e8ab274d84848477588121c7c3ba5591805a5582a46d48d0949563e173835f05d156360c59578ab1705d4047558980fa182403d40a5814a03ac09b558782da227aabed323058655f2ac2d5572b0746a4a785581857655feaab957da8720b9aabcc0372af155ee01b82ab0115))) (q (q (ReplayFast.packedGroup 6 0x1c9c0af9314971f061c29f45ef806e0aac2f74847857a1eae14a82e88bdf061419585d581ce008411440b7816e1e8a1a9c16d27990d2e2c7937f0ba9067e71a849b033e38bc04e8d2b1cfe10d45eb8bdb094a214442992430ff2216440588b5106654d4014843f0d7a16840eac617052e0af4a4c88170c660ba4ac786510e0a0e6c25b87ab16fd067e24d8e7f033e00a474084a510a6216442a8833101622d43d99535087e1af42d0810d8c2e20cca9a87f9248610d414b82bd2c4e503c1469665103618ccac782e928f2002c38283db0db612dca7b88bd021a1e920cfc49b1cfe02740cf40cb8196211a0cfcd3b094a214441e885910a612540658d30827f22f444a888881a300a4252957710a6214442a91c3049620cc41e87b3087a10fca9694a5273a1af4109951910c6226a04ec09d01a2126c1a8834d06820d4c16a802d00a24a6404f84990116070c0b6813f040a04a403d40d197fe0272065d243086a0af49ee8e18813b032c85080cb033e17bc5c7849b086a3f04829834b00a24d0c01681d50252479c15a8499013a4a64045957b28e60534068829321ba07ec8b2861705161fdc45086330e4e4554b3c8ffc9f83414cabd90dd005a2e3c0289343013e126494c93fd24ca053424d8435080e4a447e083f10376459415e8b1ea52355ec86e802d01160a4c5c780512686027c07b8271255a126494c93fd24ca053424d84350d0a181c7e0833b07e20ffc0dd812923ce03442c381fb0f361c548b291b98c2e599c3195165a00a457c82ec50b090d3f0607b835503860484ab191b8971f126c5c7905d20b20af49484b8f8932126c341802d08724c4415a8b8f092a0274045957b2c9651cc96c90dc971f3f04abd90dd252245748b294052ac62e3a988c02d00a24a6404f93fd26214b668b2821525b14ff61a783490402598a988d57b21ba014401692650116027c341931104da08540dc92d922c94c4624a96b6a2cb45948ae967920014b662d289d4a373452c7cd940522913f069488fa0971f4a448ab4b4582425ac236ac201044d17be0658e6a877f173c2d28617087e48c42f7883905c24c420cfd14f019712541df819f01961b548164ad58a0a533236ac0cb005a014421c84352d2e126c36a8499005a075415a8051069604a48f392990116034414981fb0c3a2d121a5c34b27f91b560168051086a4a6404f814d093203dc045957b05261b5409491e702da03440fd861d15aa2d16a0793270ffa1fe442c88af0942593c93185450ca12b5615e90771f8240fc83884ff090d1b5607b802d067604840e19563027e1b5401181fb238241a246ec7f7281d1b563fd88352c990f1e30b88dc864b0fc41e3842a84bb13fc8dc423d8a165092065d6a7047a5b2c24c80510936032c1a5834f01ee572a065c49b005a014406582b503aa04a48f396c310a61fe494c808b01a20a4cb6641d5867a4b62065c4fb09365b2413885e5020e00b402880652532027c0a6819301164994149861d2da202cc8f3816d01a6032c06a80d12d2a161cb6181c309820834100820310a6216c1fb83ff0bc6490c3f686310c6607542d487150e261aac36a860715aa2d145c7835f045e0c9412e56d182520cec0e19563215a3db4a0290aaad9f0eb40e256cd83f6502ab65c43908ea5b269568379005a014494c808b040a032c07a8128ad4f00b402884392d2f01f49a18474847b5b24028823d06960d3c07b849b2b970b5404f423d88725a9c13892ad2d92041c24c85e5094a216c3f6823d067604a48f392992d2a161cb4b814d01a6076c4c48607080e10340e289ce847b129442d87ed020e014424d92992d96027c16a833d047a572ab65c14d0326070c0e981752d295b2621c96a700a24d0ab4bc5872d2d5b1e18a8319044d5a9e23a96a6ad8b0aac08456c389425744b60c56f216d5afe0159542ad4f26cc878c49b0d05067e83390b1092a067c13883bf0932126c028802d00f6041c21a84a510a6216442d880b116a1fb494c808b029a0a4cb5f8193013e0ad41748407055643b487886232d4d5afeb5f969503a55afe94c814d0316074420390e4ad7b4dac8b756bb8b9e5992b5cc4a524ef49dc17356b7887211d4956419f89361a0c21c8475136504260c2808681e70c5418c86970d4e171c11340a18142013c084819f09e203cab5ac26d04c20d521dfc3bf1cfd5a9615b82b90f495a3e10080312ab2089c14992b4877f0efc71a535182de05221dfc3bf1c49386645a880b0ff2490c30e940f1c32206c00594a32d4a194270cc61d052e5694a0782e72b1e002c0fe825b08a61fbc449952e90bb166cad243cb9d0239ecb478e0e877f126cb3d84a510a6490c9a882710062179403284352b4a166cb5a84991c32089c11282b3077e0f2c0a3885d1cf6066c7074e1990a6187414b87f910a200840fd91c1294e3a441bf93db02963862b5ac19310bb0a5c252885b0fda214441e885910a63a045fc8bfd294615a442e56b381ee0d52b58c32929b15ab625c822aa5970a6c96548479016528c2b48846a6a35ab424a8e311c764d4424d8e3ea6a3173c252954310a200049a856af907a4b4ab56ce7d2d575a4c25256a983365a32b53c2bd270a154c328485d916a20cc3fc87db248610d430e95a5103618cc42e82bd29464704328800b2d4b153c228485d8e060a5c2d085a910ba) (ReplayFast.packedGroup 6 0x558627f9689291509968d3826500f5500e15595609f7b0a6c2828fbca6f710d46e58d6f1b86185c15e850515aa0a5c993883110a251ec00284a12623147421e52c98dca1b842ae529d85361c9c31b52498422038a437c81b115d067e0cf8e3483ab21bc3eb95d2833f01140cf8e7f093600a42528853106610fc2d095350d7a214442c88b510161fe492181cb086a2fe45fe81d51d012e2624c8e7a8fa722243e995d296ef011c1e54a958052214c419843f2a6a1af442a87b310a220f40239647294a114cafd806901da163c127937b2ba50f2e01483cb00d10f3628594148797529422995fb01da4b220cfc19f1a6507de3bd82d8833f07dc02284990872067c08e83bf9bf239ec73c832da4924daa0fbc439008a07dc73f80450872067c19683bf17f600c4028827100fe12645ff811b24e2126c54a809f05660f2c8d3949b2ab24b1c3688330879710d41f783fd07ea0f342af81eb094259541e543cd83ea2ddc11186030bfe27343cf83cd1cf52ddea4f8ad10a6d2a560289271036a07940ee885d0566556242ed49f06621b3429d432d97f60efc018804500a209c40c184990872067c5ff811b24e239fc24d8a95013e2ddc8d3949b0402090c196855f0b021284342885324863a0430b968f27022174306432d8a720cb436784bd09cd2dde21a841307ea07d4b2a855f09420f2e1e58850952b011424c8439033e2ffc0289271093600c41df827100fe060c0db81e3036a07941008e7b152a0cb430189cd079a1ce43d043cd8ace3a0a196c225044e0cb41e6853b09ce12f40114a958c0e17fc342822725da1ce419684e70f361a843af43bf97fe2fec0228439033e046c0289271006239fc24c849b0d06125427d8475077e01fc5bb82612d6a06d404f8a9507fa15545c4419f80a200c40cf52718062048cb1c52498ac249223bcc7c90c6d0efe24c8dfd1cc23a34015849b077e3a420fbc03100a204740cfc4952d2d02760da849b013e07dc1f782d4808b0274022819f0ef242824f9c1fb24e11de63bc90528f6b102482f4779893236c48a787b522961de469590dd080e00a44f9803522923fec0af921f015205b494e940293e7066c43991488f6b479c3bcd311024e5b0c86e914b080e5ac401484352d4e1ec43d787b510661fac21e84c32d6e3fec0ba95250a7e157c2c587790f1a07644f9861d0aa6205ab5bc19b2d6d5a9eb538495224d5b0eac69310ad7b12ec8cb80de8197054406592afa55e5aa290fc5652a76057c90f56b782a20742988d14926223e6ab58c10f1f355a9e023939d1f355a9621a883d282e205aae5c02129b1506630b881aa7f7132c26291baa62300a4087936b099a05749fd52118656061401b80e301ce041c010806b04924842841c795086141fe40588469f7b1c9ca3d4827935227942f7c3f30eb906ee28294148373209c1dc419f9cd6011604e819f008a4c4424d8d85086a12640dc9031206a185c0dd902f0653158425094c310a506ee01b84a5086a214c428924310664f6ca9a8fbd098603420dcc0452622126c24c80371b0a00a421a84a510a6214442a96a7250e20cc3d99535087e130c2cd90830c2e572cb5296b10bde02a40b692c128324d1c194804728e605240dd838d0d3206e404780610526426484d926920fd5ac67b796451ee15a9630b96a50bde5ac456a8fcf2a763f0ab58d0b727b63f32841d0bd21861f3ca9d8f770bde420ab53d311008a126c6c28499006e10d44298851248620cca9a84c32166185c06890ad27b63f2a068c175011e034429f56a59ee24f6c7a35689a82a214ab33c4ff28294bc6444822f02224bc2b31c61d05325a22b27c2b50ca959362b790aaab971f3c85554a38336142c2ac5311808a42c22bbc15101970e04b1e4045894a032c022931110a615dc4199535248600a421f859b09864c54b2685ef20d7418439390388aef032c98880452b1a214c41995350986214492184350c3a4c5438a853f0a6e05d481c8fbf0e3a4f6c835857720c54ff614b962703a94c460229066a5931bb44358888a4c34d3c8724b8fa8ea2e3c068c29324c101160659311093603440224d15853654fa086c16d0152011ca0c4045894a00a430e8297246216842d4885310b2215440588b50f660434014861d052e48c42cd8853106654d426185a90b42216440588b510aa1ecc0228d150bde490c98a92c921cd3456419953524864c5430e8435021a206c28b8fb0808b214c419953524864c5442a87b30ff200a430e8297246216842d487cf021e4e74264806b00160114127940f294e470418787051a2a22f4b5240d181a212922ccc2030b31034624d9311019612540148853106610fc2d095350d7a21543d98859116a202c288810d01a244e29e6c65f0b194dfe38a931481a3011c06853158c3a0a5c31953118196126c98884a510a62164419880b22fe5af47d59535098600a421f859b0bde4b648725311894a2164405958d21ca4b648bf50eda1da4b662038846a55b0af4b38529184960d2a8b2c15103b53f0625c93208197032c6be4d2b806e5b1225ac4b5111f223ca8c40cb9b7e126c2528d2b10a220f442c80cb10a5386614d87271a63185c31940cb886a187440d80cb2992530c28294a31b9635d4aef8d608197490c9ee8dc7177a2ee40654d2bab1a21644058d93080e211c6e04bdb8536)) (q (ReplayFast.packedGroup 6 0x5742050c2b50062014403282772ae601ec24c85e50056185c21a82df1cf62fe45fe8e251cba5744429885910a2216c3108833282a22d405094e1087e141c97f92f7079a1af42d08e830aa61d3c2e987ad117a19e43f787a504b20d5cab28a84864f00c421c925900a2126404f849b04ee01fc03d97352aca39ec71285ff0cf25cf419d83270ad21d742c58e831c8a1d342058b6298bf318462f8354a4b3014424a809f08ea4962ba7d5c11cfd2f565ea8bd306a95d36018885eae9738ac2b78e86ae931f6c43f8558ae8f12142ac5739916a20f4b9c57459c9205447154d239a42348c1aa5743ac8a2142b76c0772dd95d06028809f03c60c1ab9fc4290b0207e2b14c8532ba14f7eb1493deae7b0dd407b85ff0cf204a497e842eae7722d432657398c9a153c9c556d18e725b428c5c56f23155cde2b89154a4271a64909573580a2027c183973381ee5cc61ba8128ae5f05ec19583d0ae5b135c05580e097032e145c085eb159d04e609a8139001e1214147572b892e45d2984c043273947e60be930889cf47e435284e6acbb13348b75521867a04aa133c26704be0d5248dc90b0bd2246a461c197118654f23c2c66f0c821e14a904f3f8546597278ecf3f09263c72b94c0af09cd5c9ea4d824106a95976337826b0b765974b21572586025c8e19e9722a51f122489b40b9906602e421e446980ae11a4947572386760b72905d20b02895c861a882dcac4309dc33782a72c415c7eaa784b2ac1305f4b0447d785461912089c7d702254a4e38f9292aca34f3cb0083f72ca13b060cd8ec0aca359443878640ae3b0fb418355f58966592c2be848d2bea4b9a979c02f25e51f563ea8112ae37065ca9e51dda3ba214ab87d70f087d5bae08e802f01065bac03d57198d361382a5ec50b034e52f21dbc1a323990e0e38c8383076d4ef6017807f277a020ab27c85f06060c241f784252a1d570e2e4964e90d75304a5a91cd235a08cc109886b2b85039618d80e4ae2f05bc93e564b8dc61b7c3095325892a592a42fc3150632088220fc41f2649175621f843d0b36130c01d829f065606242ea4059815e1aaa00fc03b2d8e007c02c885e8837106c18355e581525792988c3152621557601d832b25fa5574010820323f2039ab8ac381294e003c09a53838b36005a0e2c7630389477697e883327051e7629a87468ebf10a433c931c8b6f16dc3ce91dd0d221d7ab89c61725dd5c4638e8d30864f0a7c193570f8b364bf2a8dc3672a355c361e688b528795c2e8f696faa4d71074935570988ee2572b83c66306055c162b384a098f731e463d8354ae071c6c698570180ae117ab7fc74d2ad92f065e08bbf06a95bf62bf853cadf7185c31752bf80864afaa7ad4f50949572e19595caadf3121429255cbab965572979c17d25e55bde08e8084adeb1fe414556f38a7214f436587410d42139a951c57f25454c260d69308a5fb0a7c97e530982fa00ec98f80a926115bc642992431a615b6e20e96daaddf015c8d7479f8dbe1b843cf56eda4ca469ab75c05708e95b9eb7381f8add3553cb7256e781ee07d2b72c67d2db95b8e30b9252adc311fc4d956dfa29213347cd56dd8b0612ca990c7072641486e90d84a4a6df4dbca05557388d655ca907c11d241d5b6e14f8308adb3125c8b556d7814608f2b6ac24129355b4e36c86db0c995b460bb853cacd70cacb3540c5801e07ec06256cd90164b62af3c5652bcd5b2e02891aaad93185c8ea53c18a0a4f02b62c16b028d52c626684ff29610ef61f683bd0e1d5b0e0be853aacab05acb2a40b7816e019ab5bc40d03b55a5e1018022ad1f15ac20681d881cb0c5407246218c42142440b4885848617823a9c753110a15d2aa2c39b05d1187e30f9544a6230dac1aa419f806e500a022d311033e0114b478ffb2c7358e49205311ad1e00dc0cf90a10936067c022968f28064374b4b927b086a5adc282815926215ade21a91590c2e0a6c1c094990ffa2064285849922a95a5e0cf914ead1f067c73554af85662bfa9bdc0ab09c14c4624390dca4cf0e04a4c4a95a6f652bc99f43cd8c2e193a1e5d2670c6d067e022819f262200dc54a83cb0936490493d84992d2d0f2e01b8a9509360f3454a968f0936490421a83cb2d865adc25256c3892a44e21e5ca952d1e490421a84a507965ade4288ad50932402ab47c49b152a0f3493d968e952b42c401b81cb152a49ec8b74a95892a44dc54a84a4a7fb12648ba4c73898654d21e6c029094a214c419843f0b4254d435e885110b222d440581cb086a490493d96670ff2490c1e6861727b631cc9fe43cd879a406ab53d36b10ee4deab1cc019035e059c0a243cb808e00a4252885310a22154419883d0f6654d41e5843ea6f7141426681570a4d4c46022819f093658e49888d85006e58e424d9311086a490493d96a709324deca4588511ad62b546e056a7a4f658e424d8db92623126401692b924824c44b4bd0ab215a10d4a4588511f962b548595311805a4904b4b84992ba645dc80582bd0a0a4c42b4bc02d24824ae4b4b843522e2402430b850b052e0af49ed9415264e214441f88af0016128497b84950a9211448985697a5725a3e24c916aac73126c6df92b9093245bc8ba8561094210d4428964522fd4c4614b861d086a505440b932710a62284418800509424c4498a55d3886a) (q (ReplayFast.packedGroup 6 0x317c226947698bf00d424d849527e2042462f8c6b19da32fc14c93de98bf0d141a18339068e10dc0888d21199a59cc63d4bb381422f1c0888bb291e321a44784c5798c6044462b48f1ac520d141a18339068e1f6c5ea93f517a1017665180a106720d1ca098cff2916214c42a87b300ba0494a3388f117a24e74023945091e3519c8f8928709fe317c47880392b81317e27f834506860ce41a38435280a505462f48f198aa336c08788f1282957061a2834306720d1c8fd926502e601049ce8c5f2a76314aa3ec4c30e210176651805d2b0e51de24f8bf10222126c60c405d86320c6c02e8023006a2feaa33c0a1176d514624a8bf099c312546705413ac7605d45fd533786320c6c99b53d582ea58ea9a3c187268d4f0602895c0a6b705dcb1d4989932626241ca89a4a6a30ac404752fd81464cea1ebc18b0e7a0ac41eb40e181c20dbc07343cf854e09ac2dd9643079e088a8eec00d29990e26054838926a10bfe0af82fe9b93302cb3d446388c657626cbcd972295366e8ad856522c1365e2b29148981721a46054d6da87e34c2605c1111c4914b656a8850822314b4b998111181600d49f8810923ce10dc0508d6d1b363714311815f1b2e0a4c043816d1ae60e049ad84991b91365e01a93f10142188c8f38dc50212366c6ca8d730a0a0e0442794250ffe003cb124d6d886e35b26cac16d268935b601a8109014235b42b784a110a22b544478d652c8a577c6cb4d6d806a04248f380a11b2a4d140b68d6d2ce6142c6e1c4991b8530563e49710981704449ea4be7ae265b2400096af114114b60889450837b477cab58433044905be30b9442822321a48ee9733089a02840889313182104468ee8e6b02225ccc21b8be7182a12944298851250e490c41e952d2c821b6c2e88e9518163a1cba58ad51c2a14b4724816f037a5914746452d8c2e057c39385290c5e14b428085030d7a594a5f3d1dd1cd65ccc97e8be71cf239fc4478e44a5fb4774a339732a3bb04447274843ae76210a60ac44d0142504a608c5c326012f9e13585bd25f9175692d88ef0b7a11f2088d733022217545f1c0350211175608897331cd62f9ca4480290baa2f8a5f3c02924aa214cabb883304925c3a5f1ce87094a09ac8ee45d58052524c2ea488f85325bc2088c86927825ccc73594890c4602cc16f888f0c5239e40148047086e4954429885110aa20cc41e87b32a6a10fca9695fb00d2132c36d81112d4a51dca3e488f8c46223c7238be317ce5d24252488f8c4610dc447925510a6214442a92431066206c3d995350a2e5d04608488f911e3a22608cc11182a5a929e0d7332c7a39aca448439089a02849e084772cb239f2af2c85f04d630329e0c0b30a22011caf28e7f005210dc252888f10a62f8c5f38e0710665064a9a93c1087d579601d84a510a6215441987b32bc9223e14c888eacb309ac33796430b761854b2c9396ac7b5d4cba1535b8a164d6cb1e575385261444b9980b3111e39aa9e0c5a90b424f02447c623005210dcb4f84a50b521684429885910a2490c3fc8833283222d441e8d312c4e54d4b6994a50e0612dc447575184ba41d2ba7c59b28415d2642988512e922152b78c56f0e4e5bc4250574990661eccb525741853234c2b99c8692e6521761b7885cae675ccc73557398a1213cab9ac4a510a6214442a8833107a1ecca0b9414ae67514471296ed9bf25246023939d0f665242a40c03f0896166ca40862eaca71eb444585ac883f0a7c20f55f383364fd42859748a9cb126469b5451814234ca9eac0a11b614f4e0cd8558a6e7011ca2853038e4e43a292cc71b2df5318600782908c434d6c99f45d386ce095a17fc7270a590b3eb2288712bcd028631080a110d22ffa090c6170c9e22bc45887f910824dcca0540a1824202849ea849500a257dc938965304d200c49e9849b2be65bb498182cb040255ac2ed926b29c9028609080a119a64f5424a80512ca609a401891a70ba6123cb24412190d23894b99886927a6119472e97392e6621a402895c104d24f54630811902421264167809f038639fc1f882a305fd3186b9c886900a209a4018974324b25d0415a973510d212642e786230c9e22d46305743854639fab9cd73310d24f4c2328e5d10d25cd4ba08b890b9e10dc30b95d110a62164428973928315d06b99886900a257cc73e573da3e2442ab9ac48f10d239aab99c0a110d2393a986c499208d1016202930c859f09a416753d990be0a8c0794121a7aa048408c80512b8200c49ec5259a4b2027ab4dc16d23f557060199264a7bf14142409672859f0b2c16793dea5d75d0ca4552b1a5d64ac2ab2c5330c8d18f631e853ca64b22843184c6190b2318292cc07b2e660bfa630d5d11cf52ff607d84fa950b10dcb3b40a18142188624d88691d010286134862110d22fec5ff80a08e9f1f2413c40a1a7a611cc24c874f1cd6028402895f72b8239fc7128e7b0c2e10d4ae8885127b6383a3a7c0a127aa048408c802f00a24f62084c2a5021118860508439091e4c92132c51708750286434849b1d0221a424780a127aa046c24a826900620144b2984392c92174c5fd8bff04c9174e13493d527a6014498182cb0bee5d021abc8af116220cc420843f00024b4a050c48f10d20282193d2eb026902867358df92e9e0c9c0508499005639ec7128e7d2d36) (ReplayFast.packedGroup 6 0x1bda22cc0fb08b204b49e885df00e201dc11f80228dfb1dc4b6743218642204412d45f58bea1bd437e8693067a177209fc6db0b1e04fa270c4e301522d1450984e100624be451a811926320d5251ac4e301524784b35951694271a3cb8c44e18d521a5c27043b18b8657f21cbca13076228e451a8397146d28e61d4839d14714f562b39336a6bb00ec19582289c8f391c6f981571c0d4d1e9a391730ac2454a9a3c5630ace452299bd179229615b48b552e5869e5482962c4951df94a96b5084a4a387011c8e184a4a49b38ac743815d1bfd472e39a94ea8ae305e494c44bf8ae25ada07fc4bf01fe02c2690c7e10ffe4b1268bd4852a59344e23296ee98cf335c314805d0d461a5c18b8315083a319c14f81830e7e0f4a67fc03f04d6315a09bc7db026d33a601a91e702f2339634b86a9062a0c6c27080e699c300bc8e54ba7862e0c6c5d34cdb854609ac2dd822299af31ec6834cc9868a0ce413d8cbb1819330e18c83150076089a65dc319062a00dc1578220991751649ff4c838a9e154449f4c7f894a51649914c7ba3e22fea63cc0432b0931ce0bf954098db05acb1d4c6b81420112633c317062a107414f83d098bb059c94c4c2989ca547a5d3c1b302952bd65e6819715e9268e14b8c1292030af448045b98b721902172d43905c9240615d8c4a861b010caab405d80ba2fea0e7c2ad0b764b9202ec30d1252017448081cf1906316c61441cfa3e2073a4c3c2af0fbd073e02e82df039e0c344808929005a0d0c19c89870856268c16f834506860b4c18b8ced187232fc15d94352cde495463593d519c9268e18c831518b6312461984a510a62164921880b2b4a34542cd92a4930f00b4353869706320c541558229044209c42e34901805a0144932430d80ba0b7c1a18339061a10ac0e786a30d2e0c5c8f8890118fe32ec203898f18c61d1c9ea838118cd24068f8805d05be127c1a28343008a0b4c1a28347006e499402e82df23e2127c022806300820c3402e82df093e01141a183390856240418b831512da25bc4b88395291e30ca480c2bb057a124c6254605a86a1292186c037062a0c64155822104520d1419c805d05be09ec2f286050c020e4c18a89e1061a262a0e7d57b039d23fe01383d784a655da0e7ccc311fe017464582df06860ce421580390d461a5c1a38315080e073c27591fb130e318c3a3853507ae112c4d181250b7a0854480894901762e9c1298c5c839f0174645840711fe0b7c1a1833908561a8c34b81cf0e8e318e18b8315130e263c1d089aa839f2edc028805d080e0d0c19c8347062e0c549ea83d7037e04a48fd8987131e24b448083a1039e26ac29989a498bf50e49654c5b8576523259bc3ad07362cda47fc039055e23fa1ebc4dd268d0396242852a80bb328c02e8c8b07ae03925dbc03924c903960728c3c97670a8401b8c5e82130a8447840e597f6042418c831b01ca2edc0208bb2976f46a418b831b18e60252072c0e518d90426084885124aa33fa5d8c2a5031d04265fd80e527aa31b2072cbb717f60d0c1a38131037e065c07280a3021254f43ee885724a924a601693368213053c059819702624fa45dd8909031e0a9447840e5832e1a8c34b8319062e0c5418d80e5005a24ac4948023008202548d4885124aa316c084874718c63322072c0e518b651745d340e5832e00d463c8bbb0ade054c2828bb10fce21c40e98527020e130c0724c79a8ba33fa638d1a910a24952631c3a112792ede1a18347026206fc5fd94bb176e065c18b892a98a321442534bb78702330a5d8d1a9234a230a57ac193062e0c6c0a58bd287af0f5c5fd48ff86320c542e182288f9f0a8c47843d780ba322c65182a9297e2ec45db8339068e0c5c57a80b3021e1f3c0928c5127d231041eb8c33070223fa628c2a9297e2edc087802918a24f546138043249a4c1c9ae8c7898a31f3c087802918824afc0c98cda95eb318c01b808f15ea31c462d93d518a131c6a3a816d18e12bd6631803700520c6418a8c7b28ea2bd46204c7b80520c6418a8c2115eb065c57a82490441318e18b831b18f6023c01a8c2128a651740c9814318c531ee2b78029029a31ec63185052956130ca2e8c21006a06140728c33020e495442988550fb61ecc9a7800929ed31ee18b831b02da3084a298c738326052a631c56f0052309c62892552a3a00d44298107106631cc0724bb797462edc5dd94c924aa2e9c4298851006a1f6c8d4808f118605b45d54bb7a8ea2e9c01583d7175e056c18c8315006e4e6c11481750b362eac21f819701460e04a5b8830976352fc1548bb7186e2ec40218c6311be514c3df8cd70f6651d49ce8c5498c70c5c18d8193032e052c6334bb7a97e2edc61e8345068e52fc01c926500c60104154960518c6237c9f38097032631ec3d9885524aa336c0ba82c9092631e266dc3170636052c6384c7b8072499402082a92c0a4e7462c816d18d9318e01c926500821efc8d487b310a24e7492a8cff030e316262fc26b10bd315e18c831527c923c6134974c80bb322c651805d093623c25d9c037004523c647884991a2d23c624a849f02221264674405d9946127c1a183470a8201740e188f117f6126c24a8c5723ce2ecc0cd8c79022231aa62bcd13022233925d9c4951766028419c8347024a23ec0878c5691e3338424f84ff11e2))))) (q (q (q (ReplayFast.packedGroup 6 0x28045048a3114b20d9c2f586b30dae29b4464843311ce192c3a84a0185f6280487483a312c5280621484250f1614ec5004b998dc20fcc988474986de0cc434783152b62078c21282010e912e361b7812b06de0cc43478a9b05f656e41009311082a04a254dc9e706da0c0c00d821d13a9279e3ad836d05ea090c4a785eb13b1090e1f786e304864c423adc75b05ea27823adc26313361d6c4f3896894bf05240df49fb87e21054ae38e0293cf09fc4bf484983da04b23adc01b043a0bec5cc445b8936018a1b6c21705fa275400dc5e504c6527c1b783150b36006c17e82f704d2097c22d81ed082a078c0f4842923360db490992c90eb62124372868f13d2279c2f38b8d15362e742a68d0093d3285c23d49e78bca122423f89e70e221d0222dc01b04d24e8200dc59b293e285c00d445988ca04b200dc94b0b36179400d820b05f627ec22c95eb047e01c422d8063091e11e222cc9e92861006e4f48459003600ec3a444598b36252c4f485e508b22884112820113f61b8cb274a218f2a12c42c5849108e911662cd82250402252c4f48263144256c4a87834d07e6593c22c891b81a62e6a22cc59b002e4b1cb4b8225293e0dbc9a281431236179421984590cba15746f68a5f150e37ec2d290e51c2f385c0a88e2c9bf7442c14c8e409bdb15744fc8a5f9ca61694747491b8a72380c48d4a2193d2166c131949f062a1094371868f13f649443c593450a7628045108a5f17d12b6656c8ded02b237ea56cc15524592b2e1b78315066204ac34791a7040256e24f4c59b15962b624f3c9e72e86266c4e789e9074e1d9487457438aba27e45128a43074a43824a5c9b50bda252a56eca070bda2952565c2fb002e527c50b84150bca2b7408e95eb2a9e080498886e315952b7617d841506de0cc43479311040256e40954ad983d2078c20a859b04c60dbc4fd86e32622090c10082450606086c11f8023028e2b061988695016129c65be8849909226c2510ca250bce2882523ca3f14861da45234a5f94be0e941d98a050bda290a52fca5f074628342f68a7c94bf2d5c2f48ac087db29c452083a5143d08fe11f83ec93f72b6456e8b9887db0914af5426387da0dbc18a8a5f13f60e3434c826325f21e9a93ec5230a4226ea468c5d30d5e2342131c36f07da0e34348833104c657aa5eec2fb0cf2199cab580e891a323443744a61848257aa52fd74324a128065ee8c0302be2fa24fdd74907da49f490149f993f227ec52f855514d527ee2a6854b14c127e64fd89f90a922802165c05b0596027ab37cefd2cde4352ba4c36f07da0cc4ba1c69107195d06b9d89170a3a2452b9dc921137e147c4e8474986de0cc409286d12b71098e100874884730dbc18a835504c64b9411ac239046a57ae06b95eaae671c2447382bd0ea15c7625294492969481e2489206ae331f14af452bf83464afaa37c04d290d07560148047094651bc429885110aa20cc41e87b3087a529403484c501da0d940ea84f2ae2b1bd48ec86c10c815c3ea1a84a6adf7065c638cc710129004e3fc9415057a004ca0756f183465042b77c831106a46a441e88552dbb4734a5a854b09455b3e40c9455102e22a4418862f0a3a10eab5bc4352c895abe2308daca88f15bca2392549c0f37647038e431c3a5a960cb95a9894a51648e655a1ab423efcad48ec2a03b1f6c3fc9714972f0b2492b4adb8346065c80e4ad9972e2b642f38ada972f17b42f58b9687eb480c1fa971c960b0614582541f8052507a92ec62324b95a86690887aad2b230c92a560ba48618daae7d1cd28b2128aa6ec0012a853146a668c50a6830fc4216474f8e9e129a968c04728dd2c1e07691ba960b0ac4ae747298e0a1ca4581d4dd247d2a2e2fc91de86db0c541b6835495132a24872871b21bd2a2638e92d0950f2a1c5818a890aaa2c1a543cb05150e15245454b058a961534582520780ae1194019934100fe481cb059700acdf316cb2cce4510d24202b29d3ad28b257429dfc03308ca015c040432583364efa088c1cb0221077e0ef8324a0f3072cb4a43db8ade41e21b1c3db06c54e1621b938490230ddc40853f381524fca62bc03f18ad590e23996caac7b0a8cb214c8580ba3212a98c5a92a6102fe0ad80bea6670a5c999563b90060b9a224c0330b7a09c42248223293e49b246ccc71239100f601e84dd2c0247fc0f288d890d746a441e886aac53064ca3955c1a352205c00693aca673020c99c821101bd4efe9fa8569029e043c9df5579886e53327e1cfc301423aea2e2cc3518661712a90c0012aad545e02b91aaa96f11c493f54b1a3e231aa461c85311862142a27c4a5289e4e7aa55c179268952163ef95fd08de00cc10a807ea8ef0abc322525d8b9e0af492e52cda59a1f02132c5a50c2e10d4921883310360994b7d5467aa860004a47545d88e619dcb6e541380565c4a99cc01926714fc608e817b03dd48ce91994b4a4af55c492b93e78b9e0f329f2c019003a01fa9efd089215613347b642e585760b94aab53a381524e8a9e8c4072b2d4c662cd951ea3c30584a5840b7804e02da51cc2b11669230e3ed91a9118528de8d491c6946b202c17447558af61d52409c56f24aa214c943924317b51f8e158873729d516462c8862b0e024d922cbc1732af10c8e11f85970bbd058e19181630fc6204a408c7910bfa) (ReplayFast.packedGroup 6 0x3a448f42cba8d63412133c26b1a0a099a12cc3a317fe4c420a4c36f025605241b783310d2a02c4368825f00ee01c409484151596082c011418d829207a4069886903190526131836f0292033406995c703c61d6c165414986de04a413181e303d2051a074c01b04c60dbc18a814d0ba603a412c83b302920cc43a486e1249a1a3c368841504ce1a620a4c14904b10ece0a6934484b305349a2825884730dbc98882392daa0c0a12cc01b01d227ec0f6814d293e14e4121ce151c92056474340e98ba6053412f8263293e0dbc13580e90cde17fc33d86792b624d1434c82430dc2035c06688ef04b207b420a811d0a7611dc366874100c2484a12cc14d0ba603a49a2826304d6097c2ff86792b621a64121949f0a7203a433c814d0ba64d14131826b04be17fcad8869904861b8406b867b0cde17dc17a801b06de157c42495730142019425782df1c0e385c14c8a4b147a0ecc254822d04b2214c3f79243112634c44b2888912c51b861b7885d03da04a234cd2c70285090e1b7826301d219e4ad8824304be17fc13585d31c06293420a80d726220e8e1008224848705343478a57066103a6135814d04be098c1b780e90da2083c30185bb0662090c34c86e1074625a43a387972b62295eae3934514a30d441a68c0317aa05645f4496986de09ac074820f0da20cc412183a30d3203342dd814d04be527c29d8741085225a49e4424386de09ac07486d10662083c12149d382a63aea121c5d306060fbc530931081d3174c1b7831528d6090c30686c701d24e0410084248487090c2e9c14d293e174c0f693450a720874131801b05f6174c20a81e30852274c17b8a4d2702297452881591806295c7434a5186de38545288bd494bb006c5f48e4914af4c44528c23f0c19293656c8e4693a705340a3496980e204b22e9c14d293e174c4b49345138314fc701496986de04a40a4c14d04c603340a445d3829a098c91480cd029205349a2820b0ba6527c4afc5391c05174e91483a384be0dbc34f95ea84bf006c16f8263293e097c17d82f505fa270492889d30ba64e8421493810745174e17e82f505f60b7c8d7801710220e8e3778a3d149625a42e9895f074626424b4c9690746266a525c96f0746255251ec9410746251a487c22d2a351bbe4858915121e247c2e9c22d0ba60d9c35986ee9477302c6bc4a219c5e302c71049d3938249449a28e4492c325dc4c9827f12c1270612f86d1065e0bf417d836f002e46bc0954793949a29543b78a568c27286c51e83a514b90ece1d983a712b112be71190dc84bf097c363801b065e12bc3098b9b268a27040f687929383097c34786c7065e0c541b78613095e006c4e9841504ce27049f2812a9417086c01149c184c6097c19786cd0d8e2e6ca4f801b095e184c4e981e3028627024e9cb9b268a1e4e9268912895f006c131836f0c262e6c42e934503da0494050826927ca0b2c0a28a0a84bf0dbc257833108524e049288415019a035c00d87930546184c9a28a210402097c11293c904820c0a3c9c79313a52886607931093a712bc214874506de0cc49c0861304c649440f195c703da006ca4f89c1a68a3a1c70a8e4902b226523c9c4af24a207b430ad49f0a7112be1b784af0259184e13586150c260874121455593a627042aa8934895f0dbc19884af04c64f3c928801b293e4d143c98a0b93f6244a504d701092610ca3c9c36f0f2609a450486130487090c18147938df256fc3c9853a941309a4b258315043a4ef430a84170df127eeba28e14895f12bc4fd4a018b7618524fdc26324a2543c1b78331268a27ec48948d194020e945218a2b11a22812500ca0314222894468c22d11a1279e4f390d321c9279e38f871d222526565258a570a3a2932257c36f095e09a409644af803612bcb258d048eb7028409644af86de0c5420b8331277a4e8200dc5e52b4e006a22cca5714760e9450c436d94f229d450542cb87e2297a00dc5e5293e2a6c00d899505961c4433a836f0da20cc4066847f00e24f22165d49f1536006c3689251095e265450085390eb611649a2836f04c6279c17d836d062a0b2c5cc87451d0639145448ad70bd629dc58483a316ad0b2ead893450bca0d441a4920d05964be402f847d0cd237847408e7f172e397222cc6d106de0cc42f286e308b2105411f931088b31654a8783490bba177c32e84589403265400d820f0da22a6c1b685e506de10a43398a010b2a2f7422cc4590b8d280600d86d124a212bca4f8a9b0f1614ec3c08429082e26549a2836f066203344f3836d04c604b405080710292483470181bf2622275e37292c913f234024cac26313ce2a6c17d875b06da26542f2801b0b2a1c2437182452622177c20a80572a1526564eb89951401281e50385eb14a128065a785eb1575275e54e85eb15f9265613f8972895f006c368925106de0cc4066821f04c62a6ca4f83150e1212bc34fc071109112be3ca81ed2a1e17940968057095e13e435086a5244614fc2c68675088a171a257c3f3069a179422284af0b8e18e44ca44af8f2a1a7c2d98741095e14fc2c6499589821c4c355470986de1b4419880cd2791006e13189e715360bec3ad836d00361794a4f8315002e2e3406b80d3044a4d141008b9913ae1c240f687952a1e26542258a20932b46bca854709939226543b485e50e12)) (q (ReplayFast.packedGroup 6 0x524a67836d0bca527c1b78a1701d20cc434985dd0926177a074c18d029217945cc801b06de03a434f95eb08aa0c8a074c79708620474074418d84ce174c373885d031a2472103c5e5042e0db49028595092617720c6c01b040e48a40a485d30dce2174133949f0f1610c40c686390a721d120c6d49f0bca0dbc08e827b0c1612b498b847e82930dbc0a486cd048e06342e986e710ba099ca4f8259922a1acc48f42478f0e1be204fc051013d063600d8149040e06342e986e710ba099c12c83f11732098c48b821b8c2a0f64488420783da1e34218418d84ce174c373885d123d0526a4f8263173209641f882670ba61b9c42e818d043a081c10d8149148227f45398a5914de298c2a686e907c9052610d82070ba61b9c42e826704b20fc45cc8263293e11641238a47074a1d6c0a48a6688b31ac435e8a5a87db244430a891f07b30f94491424784ce174c373818d040e04b412383d8874b0e9454043d98dce09641b7812908323a0a1d2c74914d20f9453e412d8ba61b9c42e949f0a76099c12c836f025a1064ba09172848f082c42e95eb00e2244a10dc20706de063410e85d30dce2174133825907e20d345cc949f062a1b1c198821b0416084437c84270f22569c0969573074a2ff44fc8246874b0fc42ae95eb2a1a01c435295230c1d091e29d916b2bd601c44ca42078ba61b9c42e826700361a3c48e418d8ba61b9c42e8267048e2e6400d8263031a166c1d2889307b2081c347864307da288c3168e3c840f527c30988930a76081c1f6851d1c6d0fb6522827f144d0f66131824704ce174c373885d00362e640c683a5052a0f621f2c7690c190f6613385d30dce217448643a58b36527c84083a507b2289c50d8a29142a284451287050ec643a4b9988db233e239a1ecc3ed0c860f941ec43eda1020a5c87243e58cd639221ecd0e91242248c3b1891e874b42042cd836f0d8e243414b90e50c861e4437c418d8ba61b9c42e8267048e2e6400d8263031a42041d286c707ca20441ec8a2287cb2904518827f143d0e96840949f1232085c1d283d9852e43942dd8e48874b289c50d8a29142a28445128a030d721d8cb9988c90dd506362e986e710ba099c12c8b9904c6527c1b783ed0c261b4419883d903da1064b61820727020e943b2818d1d050f66131821704ce174c373885d07b2116430195a687b3006c218949f04c6099c2e986e710ba184c12c83f107b2091c5cc86e907c90e965218a7d074a28921f2c76111260f944688a7d141a212451348d18ec2234447289f714521534473d2bb143923961d282e11409224e5158a33074a28421f2c89307ca28ac1d28a328dd31acc35c8a7c87cb224c1f28a43074a29f21f2c6e9109223245028a0f11ce0f92449ca2714522894ad788e50dd121760f495ba8dcf246c373425b86ce08b412d484985c2243a373c6e7109207b48f3885c90931b9c8f394308f4f0d9ca7e46e78dce2b449cd87450f16099c568891c8dcf099c5cc801b0dce10c40f4949f122a10c40f481ed12424e0448b87658a3a45cc3adc76f0eca29fa373c5d3062a09641a684270dc2227c373474994d227fc2a68a80840f28fc1038a688e87281c52a46ef9232247c2f6890a8dcf0dbc18a8259069a109c09446e181a6063a34cd0e5052a38f22e9c36f0ba607a4ade46958aca1584815468f83da420a30ac91712121534491460d8dd223941f2460b95ba293a2e9c26304b20fc40a3426784b20fc4131836f029a099c0f685d32b8e04a22fbc037010d174ea4f801b04ce07b4218878d0ba609640a692992a15174e0a689c084cf053412c83f104c6527c13385d32b8e17dc4af45fba0f241822fbc5d3029a227a2e9c267286115560059326895f15a4b8744258ac25c3a133c14d04b20fc41318267065f051c0a6885d251a293217ac14d24fa5cea169d0dd02c205647a642cba1020564702426784c62e64123825907e210641339381023a0534ae3949f059612642ae82f505a60cbc1d9921d0d42124427c43b3829a2674b9d813320110cbe290832f074e266c3b79172865f14848748fdb0ede04cc4cd42f5819a035c24880630046082c4b042cb829a571c17a91f505950bd612f91970d2a1a843a182f5132626ec49a89d10266148c1d38fda85eb0b4c2a6899f13d604cc1d38fd885a724c449d893f0a3e1da48b9425f8aaa097c49f854912650b2e96d90e084cf053430a425f8a9615344e3425986de006c21593110d1e0cc413181e303d2571c0f6842d1732527c4eb8cc70d1e0cc463792c902b2096412f889f14a1097e37291e70a761cd460b8be105660a6c54342599812479c687424780360fbc169849b05a9070e1f881c284830dbc0668ac084734d1c99b4207874a28720c6c769150105263b18a6a81d35c7c23f401b848e1b9c0a480cd01ae0634074825f00360b7ca4f836f040e083c10e821700461a7c038812d0f4e105437780cd01ae0bd412082391732275a103c2470dce052406b818d268a03a412f801b05be527c1b783150596099c103825907de1bba103c2072bd5099e0388017025a105413342cb8dce033406b836f05ee0bec10582cb004601c4096832f082a4c42197c0cd01ae018411f860d13d1091e0a4832f01ae097c1b7831507661b7cad386030c161be42fd8429084a04b410083a300e20bbc12343b3831a) (q (ReplayFast.packedGroup 6 0x4a0c5d5425997f6081c06b823f04b21a2419c834504f60c5c18a8253128225144a3825f055643741ca83a112921e2c4a9425f84a6017418b8947062a25143518697006e09140cf927b24ca166c8fa87470082254c1d08c532b4a009c8db42598d461a5c18b8bad193e0174a4a8c9723f647f40bf8167194e1d1c6498c650e4e4a0a06bc207047e2fec332825f04b255ec85a86a30d2e0d0c19c8317062a10b43a08c930e3a035c631425f97f6199411f8caf0d461a5cabd874104bd096619c834504f61a5c37b86a3068655ec216874104b2094c4a8895312921dc46864259979201c45d7420784b2081c3348ca2840f09645fd8263040e09645fd8109193d081e66b805d257204240cf8ca719261874393820684c724a40848c9a84b32fec11f8259091a31ec01683330576098cabf804124c90d4634b86a925721392199cbb700825614679425f85be0ce41a1842d1a3e01c4665425997f608fc12c848d187647c412f425980ba335c314849b04b10cbe318859b2bf90bd601f96c684cf50fcad24263849203ca12cd2b9005a1a9c34b86a9188a310412c85c719d230dc61084e90b4a13345b8926500e603ca12cc929187210dc95c8c4123ea317412c8c270b361414a0e425f98d64f0466842598d2e1aa4614424782fe47ea122c0372d8d08fe11f86630936328c61e860519ad08fe3308cf2840f10dc31988a12bae205c6568505174e319206bc98d072a2672038c40918c501861f380eb1029017e02193068037006c030807100360f0c1e2853d00be091408e821f042e1b4400d831501ae081c11f824380aa01fa06bc01b00e209141e0959107860f1406b8e78847f110c271421ba0621a54817418dab4224ba03ac193013d017e02f954b00360f0402f80db0da606341b7831500ea04a4103c413234e1a6c27240758062081a02fc23f06de04a400d83c3078a07b406b801b083a01d40c6805f033e0a5c71b405f8036017c1e0895c80eb063403a801b286207b41e183c5033e035c74441e3805a021a0a1c7950d1103a61f883ef013d01e613480e880ef0114848407180360dbc10d405f80360dbc02f801b048a104c0f181ed04860f041e183bb078a01e403b92c70746050c5cc80712621091600d836f284d090e00d836f0842509a11fc32b003508d61f7949a831b0dbc00d818d043707b4a13420f805a2cd20c6c01b07860f1429d954b00360f04018818d040f09841d1418d80360f0c1e283bb062a2e640c681e30826469c21096c500e34b24038418d80360f0c1e2853b06de036c094412d834e2a52074c031002e01fa03ac01b078a0f0432440718dbe1b9412f8c751a3201d403840d785ea5d02066c4cd1e9d01d603a80cd0266245c3b78920819b26743b7899280eb24d43b7893c80e3247c4cd8133127501be2b7918480c30dbc02fc32b0255006e1b7806f003608d4130812a80370dbc00d806f04c6527c18a806100e21b3491480d7019a0d24215811d03c607a4ae38201085a1e2c3c3877b03da0d44011805f048a01d4074855d09f2227cb0486a10e8e1c44245847714022e0412140e9913e39ea03ac54117fa097a038c06106de006c0378349085607a40f181ed085a098ca4f853b00e21b1c3c883312b8e03a417a8999074e3f6c099893880e3098c0388075133a098c4cd806104c604b44a341498dfe15341f58752825b0dbc00d806f069210ac0f682631326098c00d836f00de0d24216842b0396078c291892b0ec21e9c46988870aea15341b7801b00de0d242168263133e1e044cc407580e20dbc00d806f069210ac030842d0ec2078c07485230d720e9c382807511c2236c466881f029204b400d836f00de0d2421581e3127505261f18384825b1e9ca7e8333247e04cc49240e986de006c03783490856078c49e806104c6006c1b7806f069210ac0f181e903da527c29d80e92b8e0eca074c26300360dbc03783490856078c0f481ed065d01c6a4f89bf06de006c0378349085607a40f6949f0a7626ec030836f003601bc1a4842d0ec210ac0f481e304c6527c2908071152e2d541f18133074e1c1491f8fdb1046571c47183310d5a01d2038c0610a420dbc00d806f069210b43b0842b03c6098ca4f86af00e20d9c07485ed0bd604b44168074825b527c1b78b5116a61b4411f833081d31d8429086af0dd6232c456899100eb0e9c971407195062af41f18133074e1c1458192e280c30dbc00d806f069210ac0f4949f122a0dbc00d806f069210ac0f481ed00ea01c4030842d03c6098c0748781123903a648b891f0e2a1ba410d407580e2018400d806f04c60dbc1a4842b03c610b40f481ed293e24843bd891704b20fb2038c36f003601bc1a4842d085607a43c8891c80c31794ad3806106de006c0378349085607a437740618bca0dbc00d806f069210ac0f486d1041e087c19880cd023a569c03080712bd609143a184ad08f901c62f295a7047e0db2037c1490bca569c0a485d30482006c03885e523ee01d4037939080e305242e986e710ba099c377949f003603a40a485e5025a0634384807108ae12b423c87110d0506362e9824109264f24038845a825b0dbc3688331043e087400d80e90d1e06340a485e50ba61b9c42e8267293e11143a1889926ce53ac218811d0f2604b2074c1490ba61b9c42e8267040e099c2e986e710ba) (ReplayFast.packedGroup 6 0xdc2cd85c700e6217c5db82ab0082018c23082d51746094c55242d585aa2f1c5d79437238a228440195450c6d0b56129957e840b30f406b869d0be201c41d980d70d3a17c40388205048a2e82102c0d700be1a7433b866d00e2081460c869d0be209120e2c07100be035c1a2834306720d1c0e282d50cee19c468e8c451782346c161932300861ef43e1924310160ba46068245006e166c42f8637238a0aac1cd8cca840b0b0c102835905d10b5602f80d705aa31143368bcd068a0d0c16d80732af6312462786a30d2e0d0c19c842d0e820f7c61942d581ae24040e283450686035c16d805f06662efc33682d52af62e82199c1c500e2035c02f83330cda08141748d0b06b34c8c3de87c3248622d41ac861704e60d7c1d28c1c86bf1d9c69843599a4a304c204803721ca0aac42f433381ae332434042d597862f24351869706860ce45d7842d0e820f7a12fc0d71a15081602188c11005071602f806500e20d141a180d705b61a5c19c86a900620ecc42f863b040a071468e8c450d0203cc66582c308de111412f825b0f161e542158083023a07a429e84e484bf0c5c18a896d072a25ba12dc6a30d2e0c5c18a8b0f162a0e841cf8b210f3a28b20e2c34506860b6c351869706720c5c18a86770bfa10b43a081c5047e2a8c5878b15163a2c841ac86bb04bd08fe18b8315047e0d7c16a8b1316322ccc59783950d6a096a16ac35f062e0c5416a8b2d162e2c44117839b0d760c8216ac317062a1dc437e90e907362c3211fcaa115561bf455641c5838a0b8c11f8ccd058630ca0e2c3430d461d6418b8315038a2db459e8b6f169a2d9456483670d5e097e1d0825b845e0c820e2c1c5135608b418b831504b62cec5a583590d760e84190425b8d5e096c3b187f511aa1baa0e2c317062a2acc55c8ac5158e0e840e2420580e20ecc018885f0c76166c1558bcd01ae30646098623286e4c92039c901196e0b24616407180be035c16a834500e21224124834305b61a5c1028671247601cc12f833312020eee5928ae7164e18ec2f38b2286670d141a182db196e30b4af68c9a80e70ce4038834504f600c40399264840b017c19c834500e209ec01886a70d2e0c6c199846f00e6171c102965a866701c406b805f05aa0d14244824906860b6c12f8333042a0eec65b8c2d1936173c1648aea8777085406b890112a90cce06b805f049201c419c834504f6122412f95fd066632dc64b8cb317ce326a199d5fd07860eec19996c917ce22ac61c880d2a050f0eafe834506860ce41a38d2319ba16944d7425f995e3474622825f19d501c606b805f0d461a5c1a183390c0219dc33683c3196e349c1f5842d0e8201c466643eb98320f9601b82ab2cb50f7e204871d16410f0e02f848901ae1824138834506860b6c1a3831b00c60f0c480820512a90f0e1a2834700c60c6c61682c9040a2b9a1ddcc3704be333a199cc4904be33b216ac5f90d39017e679805f0492035c02e8cd70c521a0c300860904e20b5419992df0c52011462a8ce917d50cce1dd833325be325c66e957d186d0eee5e38bad17460b0c1dd963a866700a493995690082308401d926485ab035c02f8cd70c521a0c300860904e20f0c1a28cd70c5209241a18347066600dcb2d82d507be0f940318045192e337415e897287cb0c6c10243df892a499402083df004e49ca1efcbad17462404abf4333866612545d08bcd004e55a21e1c05f01ae335c31486830c125762199cba117e2009cabb405f81ae328c02f8cf319ae18a434286830ec20ccc1e183df008a4f0466e43df99ae1294a1a8c4a87870f7c62b8cd7061653c48d4887d07ca24a4252885310b2490c4058d3107862f321f2ccd707ca00ac1e2969e87cb30dc8e48cce87bf335c31480452782334a1ecc617114221f4b6988ab101a46a41618273238e0264174958f07be47742a980490e0e23a21e2c59b07650f0e30b96d323520b0c13991c701320ba4ac786ff07be47742a9804911d10ece01896c68667035c6798ca306660ecc5e38ba3077622845d08cd7070a09e21ddd43719ad0ece1d98c4b00862404a4743b399ae12944298851248646a413c93230b3609145e643ad8b1e0e9e44a888d0b590cce06b8cf319ae18a4199868286db10dca3d433399ae18a40228c5719ba0ccc122859b02dd0cce66b862906650d461a8921880bf33cc65180d700ba335c3148683074e017c0be818117a1017e02e80d719ae18a46518683074e0c5418d83ad29f2479c06b8cd70c521a0c02e83bb062a0c6ca6c8cc3020e166c5d08cd70c520db402f8bea875b01749508bd0874f316402e83ad07660e9c0bd8be487770c5418d8ce0876747d402e43ad80ba0eb41d98c18875b01741d68c01076705e41d343ad99ae185cb4588a1074e335c02e817902ca2f4c56a843518ae2faa1d3cc57007633921d2c631070b166c122436d98ae2f34199c04517d5097e0268259858655fa11fc317062a2adc18b831507360eb455840d797f647c466b80d7040f21a45fd40d7840e2fec11f8345067209ec06b825904be33f2131d5a5248a555a12fc05d0d461a5c18c8317062a00dc11082ab01e649ec66591fb1a221d1c0b38727250631da12cc0d706720d14103823f04f62fec12c8bb500ba1a8c34b8319062e0c5401b8221055603cc93d8baf23f62eec3a381670e4e)))) (q (q (ReplayFast.packedGroup 6 0x10ca6d87bb238d0b6e16188a1115622a41ec887d101a216413982e90eda129a07cc0f902510b5623895d884bf005c11186e12441096e30e829915c509662758bb123f5091624b8586847f0ddc37b422987f65aca103c6c706e1041608294e681b312ec06c4205a456191a0e2d39b0b861c4429a93f8837f130c98c4125831648da084c4290ea903ce311884e81af185c427407184d6088a031c2071945017e03180d718f632cc0388caf00be0a4c14c8bdf210200dc1f2860110bd035e63d80d701e6017c1498319062a049430081090451049602f829306320c541108109806e268a079c06300be0a4c1a2833904f603ca06bc05f052600c442f827100e2017c14987df181901c62f28c7b01ae018c02f8293068a0ce414b807117bd035e031805f05260d1419c8c1300e303cc3ef827a80c721a406b86751826035c33e86750d461a5c084873f0212035c33a867b00be0a4c47880f305e60bf406b807126b6017c14986750cfa018c18b831507a206241a38339024a21a41a180d70cd230645d08bd917a2043c2478bcd037e2bd416489ec821321a406b86750cf6017c1498317062a03cc17e83d3038903ce353869706320c541108223007e171a031c41d00c5035e02f829306320c5406b86630cf22ecc67f826b19ae088411180250b362fdc6338c1917d630745f2843f0e3a5c2a06bcc7b19ae042406b80f30cce319c02f8869038b0a645f2410980be0a4c084803f10d25792084c6a70d2e0c6418a85c7045200dc60640f38cfe042407988691831042602f829311e221a45d040f399ae017c14986a70d2e0c6418a80d701e6171c1148025006e550c5f540f380ba10a402f8293068a0d0c19c8347062e0c5401f885f10d2092414c8be529e60f44b978c0102d22f445ea80270a0a55a49b994511799035e4348bf680e31a8c34b86750cfa1d0202fc05f19ad018e3518697062e0c541e983d103061cfa02fc05f00e219ec5d98cff04be018c6e4826b0cf2185c050831517d62fdc5d080292462166c1118c1d05e249ac24c8c0717ca3054b82407180c6123c0318495021201c467e80f319bd01c631480d70cfe1d84031805f00e20bc424a82f905f61a7412f8499054230340e28bf10b9e1aa41a384fd00ba072c1858317062a2d745668b75164a2d045a7829f0dba0d6c1ca84f121c1071602f80630142125423e410980c6017c03880a104be0a84084407180be018c050825f00e221a4084c61717d62e849298c0c80e313ac6068063092a017c27580a104be2e840388bf081e7017c03180a1176a097c038c6172c8220fc92192b500e1018e02f80f311e2018c06b805f0cf61a7424483390d2e19f437b83430d461d6433a825f05e20bec0848c491a4a346c67685cf05922c74598876b16590426084825f00be0be403180f30cf61a5c33e86750d4600c414f83b327b21d042378205038a1a8c35482c90b8908161648c4e838b1c744db410984be185c02f82f905f60bc403180f301ae19ec34e84890d4619f433a80650d2e0c54018829f07664f643a0859b08de111431888a10fee21f40e293e719de32fc38e828d0212096a0e2c6970d461d0419c86f7199608fc12d4109872a2c4a031c06319e503ce031810901e62fda084c0f300be19ec33a867d021200fc0e280710b360ce434b86f706861a8c06b87590d3a097c02f8bcd181a3074102885f05e60bf41648ae515de1dac576420584be30741a186a301ae1d6402f869705e20be414f874117ca0b2438e8205166617ac55641c580be19d4683410980be19d40798c1300be19ec68180f304be185c084925317d504265d080f390d2017a031c05f10d2018c12f8ba1179a01ce02182c9291d01c601f82f505f2596a031cbfb0212017e02f848f00e2018c039838517bd01ce0318c2d038a2eb402180d7196e03cc659861700e6025ca2087bc838b035c03980d700c632dc0798c2d00e2017c0e28caf0cee42d46598617048a22841e28630848b185c43e92ff091632b2102c6170c9e2cc459688af0ec6582a0e2ccb71966122492b8c9a81e7018c06b834506860b6c02f86a30d2e0ce433686710d3a32bc3ac90b50dee01cc1224063868a0d0c06b82db00be1a8c34b8339068e08140e285e51202018c0798d230ce21d6437b82451a4d03ce03180d700be01c410281c5091224041a2834305b603cc5f885e50d2e0ce42e78aa915d6341c338863b0dee2cac2f68b2c81e7035c10281c512020d141a182db065e018c02f848900e232ec676406381ae017c0388205038a018c24489010bca0d141a182db0c52096416a802d01e611bc4b9432f8b9e25ea16ac6290bca1a9c34b82d5065e171c1d9432f8c2e0cba16ac8a110fa4f9c5f842598c5217941a2834305b630641a18339005a4a643ef82ab01e633342378445010603541a8842b1922101c12d4063840a07142f28071068a0d0c06b82db00be1a8c34b833900c609646248ba30ce2094c3ac86f7189e01cc55783bb155612c43b48aa684b308140e28071068a0d0c06b82db04b2094c039894284b3018c10281c50bca0d141a180d705b6017c351869706722f1c5e182c30ce21d6437b8bc9048b0eec258897712fe1da44c14063840a071406b8063179a2e84129804304b23062031c205038a179406b862900e20d141a182db00be1a9c34b8347048a) (ReplayFast.packedGroup 6 0x1a7e4ea85ed13c11a766358f2e8d37128c34bd44908a50d6e252835b24351a5678081851d611a3ea45867fad6e214233ed18d227e173c8c84671acba3eaa19fc33f256519a6833810f1f55199e6b98dc51afe5a546a646658a0a4cca1a0c341069a10b2088ca211cea044472d46619e8e42040ac8f6e8c7305cc9a8462da0ca15a48a6461587023f22309c29b20cd183643286ec8c1755ec840460387fa469a2fec2bd05923baa2fcd57b031d0da61b486d68bbf0a5493343df83060f7a2ecc2b12c450bce05082f28213199c08440f3886e03ca2e3c46f2d5d16c63b085c6848316c42ec40f581ea09021f9c0352cd9072636081c887e311bc1f841f787e607da02dc6172a61007e02d801e8ba7592c973444988e211222e3c49f27a9171663691f887070a641c14595886e5062166c7cf0599164614f83028aeb069c7df43218bd208bc1ca83208ab71c4c2d74557a1ba0e047f142d987fe0b6228ec51d05920af477345398a7241f420690368a73102420590268a4750e417542c1867a47a212bc29b21d1092e26687c68353092c1278029292610f421f804d094a1ea468b948f10a2215436d8889058246a441e87b316ee22740d488de80c301843f7825689fb1334a6f438582aa00ac1c244f9805e13c60b680868417082c50544e7a0f2365a255c85108bb46a4b0c439782d206cc0a34349815e4eaa19cc04d034602549da92aa8637038c9bd80de847f560c8e440af863602bc2e0421fa6d63802012c0310b8616ec31c80252e3e087a012c0250956087e01280310b8616ec23f4025804a148a10cc6e30dbe2e020e4c787047d00960e4821f0076170c2dd863f0d9218e427182190dbe1becb8a95bf067e0ce439b872f0b8200941a490dd072e1106b6f90fc872f2be459f83a916b50d2600c848b091213ec26042198076170c0e482190b7618e45c08349072e009601280370b86393a012c59b004a586a1cbc4e321fa45247cd84cd16e50726398873d0e6a18e410c84f909e2148c5c085b30b8600dc2dd83970692500422e84e7039239347298e590ace2de21a4c489091a55aa0e4c639043213e4278852317020e5c27e87310e7a00c401b8025003216cc2dd859b0a7250042618441106220f42ab849326ce0d3c1a4838d275207247078e7b1bc22a4472245578b9234cca968e5c8a4700dc290c5bb1cf9147684982bb1e250e5e39a85bb0c725c5431c85bb0b66086439a84f9072e147429787311702117637180190b6616ec22e84c118f6170222ec45d293a13ea28ed40123b22e021cbc53309f21cf401b80190b7618e41cb855b0af2051429043978a6613f427c873d043e00dc2dd863f0c72147490485211c920e5c6f38e8d152238521cbc1e7072e392228ec0190a3914864fd8a528a3b14cc39e93a889fb1cd42dd91d909f2086401b863909361254ab58b811cf913e62dd85c30062553a278c7350b7618e4b8a44e988664d9c11343cb89fe4cca1bcd21923c6130c2cd83cb0a5508de1bc8236866b163c44b8829066a084a273c535269912ee15596048963181476f44ad9db2419c302905288b70a5c70d442b8d9e139a1e0c02f26710dce0f4929485ef0dcc17b842a86d70dac1e0842a86431afc1904459822e006a22bd23d2cc111162e1864486470c8c01143fb820e5a3a096c56302590fc60198444846f08dc11443ed855a190a1f5c2ad2c450f965c88b930ee22d821efc5812b590e1e355838707a90f668d48617102e00348e343d38e9a173c421964087a31cdc3358642878b0cfc19d81c687870dac1b98226877720dc8e8883911520584393852b0767121431743a58d9a0cc21c2c0a30a0a13349b58831106e46943e691d1296509ee1a4833b04f50dde30e829725dd0dc63a692ff0ca612142e4855709da5c021b3c4cd0a4e21d441a9359117d0d7e943947f0a510d6e000945e86b310d4b6742218ac213fca8a407984d201e48da808304421b449284351a7fe1efc4209570868f015c2358080868712ec25e8a0900450cde8f890e4845b08b41a38337207108b61a8834321be0d1c81c856f1c8a08b48668065093e4354b37847d008e128c429885110aa1ecc9ce8f7d25f60d621a8c34321be0d1c81c856f045a433472285bd24fe547ca9390d52cde011c251885310a221543d9939d1efa0d441acd0e5086e505430e95d70a0a4384aef8fd886a34e6c15793ca868f391411690cd09d60d1c1509080868f0d1c8718e4523ea3df401383d7062e4b1486a43478686437c722822d219a47ec0b38fd90a0a16f48f8952721ca435430e843728ad0d164348e44868708b48668e45068647f481c434386860cde24a8efd0086594c19b4343845a43347228343038a43921a1d0d52cde126c8738e45045a433401c927b2072185c252949110a63df492184dd171d0cde24890e0845b08b4722433389323bf214ec16d273508b61168efd093e21a48f88044845b31e472280430052019424f8cc51982513cab484a506ca214c4288833235210fc04a809701d60f9c11683370fe620042cd8249210210e412b82a10bca16942f6822308fe0a74ad38b00865f12648704319825e547a18bc2532ad10c56a8081a70a16028c09bc1370f790c2e35b859085fb118497d42fb84a655f217cc043283d0bd657f8215159d04862e782bd02410bceb21804485e3)) (q (ReplayFast.packedGroup 6 0xcc13880810b7a554406a88b9019e137c26c811901b6080410182230bc60acc30786110d0a1b7c3c88783070e0d523a4d01d0f791d0e3e4825a8e830b741a7801b2ab11cfe1ed9072839f0cac0e746c98592188c93a45ed852a0af431193748adb129442c888310a620cc38f856d08121b243bb85ed0bd610fc00086968e6f04fc712425f84d2097a38cc0a30e2f53449bc4709857604f209fc869027d14b629684a4827f413c8168c5b027d1c16aeb88a0858b50fc12d42138dfe187414c804d086e1294a47885310a20b149219415107a18c431991d5298252d42d085a904261c647e046ffab064ffa11ec2c3291d06960269580827b0e0428581a727261ef43ed87f9047a04f2024c2950c460b0c2ef87fd0fee1fe43e18819100622bca0891c72726143c174958f0ca20694024840911d11bf69c287bc8a4f133429346fba6ee214209fc13f1db11be614a885310a21fe48d491c10016471a375c65906bd120624084a48dd31c9c360c5a50ef21292240c85310a24a1c921852b0a5221ac31b428995e61414240800f264d08f60078288827f04fc11e849f09361b0211ec49b0479097627f85610a5108f611e86eb0dd2097482746ed89025a7212ed1fb029a00e421b825d280e062c7df94b70dda40b421b86ef207a121c285849920e91bb681f84870a16126483b425d886e47ec0a684eb0dda40d481786f91f7e12640b9903104ba420237cd69d05564202376c43723f6053427586ed0df612640b994b70df21bbcba8903c8df70aac7df8437052652dc37c850520d651ea37cc6ef20dd1bb621b90710c3a12641949076847b127c3758629008a04fc820904b1aee00b421b86ed23ce501c94c8f5b1f7e05340c580a3206e08f498646ef852e0482376d0450c2e10dc24c8329208d01d615a80748dd71bb401c91fb0dd6501c0c58fbf0dd21bbc816906923e24394a5b85df20f61fe42e788af2cc91bae37786eb0dda127c83486f9057a47c4a5b907b0d06173c4be888513b11be63118437205e0ca424c90308dd704fc37546ed827e1bb2377d1f120a11bb624f86eb23e252c482446eba3e235fa374c13f1af91b9e15e8617094a535c42992430ff24aa4698441b8cd64dc213ac27508351b9631185050702348407946e3854a2cd218ac15506291b860d48ed28b57009c3634365808e46a441e80972b8654b2030cd17046655dca27836500c104fe09f8e248a2710dc2528d172c36486cabb885310a221542c785a91112505441e87b3112a226c25b94a52bf622f443680ed2e71075630e8437094a0ca442981d51066144ca0a413f90d204fa25cc02927fe1b1c3de85ab094512b6b0d921b094a470c68b95770b1e1af442a822f0f661fc41b295fa822700a4089413f827e40b20d4c61d053218c209fce25027e413c36881a9095a419c2528851107a529442992431a2e174436d8047290e563421c82971ada09e435b85ad111608b438c8c890f5a12e400944ada09e04fc36881a9094a214c42c885524861fe440587b32b1a1b8412983d700d6001401381070dc63d942568f588dc751d426e8187285a23ba370c13f209e1b440d484a510a61fe49218d1708720d84833861d262a569435b86cd8b1e0e9ca974361852e419a0d4c361093e1b3470f84a5008a55dc4288dd5235247240d4436186c2410c24f8045094a21448d491c91db10d861b091c304a64124252958d07ae214c42c9037000a490c3fc880b095b0a5c98a94a707360bb21b0c43706c241246408c7d08b7129468b885310a2490c3fc883d052e187498a95a5282a54bca5287030d6e163c7e04361893e0114256434b88120bb2115d61b24361af41a5413fa09e1b44370902d086e419c2528d1710a6216442888550db6490c3fc880b107a1ecca528bd71c4e1b8c00280271bde1b9422d861d027e4c54ad2940f28f25054176806b0e421c5c2c782b90a020d84076822a8dcb46a421b86172392386456a930b1baa38747df955b1c511b8e25288531c4e2f5c4288d17086e55dc09f91a9086e47246ea9645093238a2370d02d209e1b4421b86e1000a009c83384a51a2e214c36d92430ff21b8c14b825b282a4c54ad2940b294e140c28085050e42163c15c830f278d1b8e3fc8f631a560a5c81d94a706fe0e041a98fbe8dc31b843258047086e55dc2528d1710a621448309067062604fea0a85012486505498a95a50a0604fa370c437094a214c428924320c2419c8348ad51c323efc2cb822c8daf10dcb9a413f8e4204fa369c7d32c351b468f88e248d9b00a470f45ab9066144c9c24113894a591c25295772c36486c68b885110aa1af4266858f107a1ecc2d594a52bf62244076836502251836252961b2436345c42888550d7a163c41e87b30b565294afd888b01da1832364d483081249e2363c04310a221548d487b3012e0254a6d939f058e0b1407591b08d83028451d8d808d7f089411182030da61aaa35dc1652b8d1ad631182bd10de4bfa189c31106261e8a2f9c23b0be64812359d605244a547a357c22d1b251ab685588691cf11aa60c380df28e91a9e2c389cc87174234080c0451de1037e054803506a605149f981c7078a03dc080938f0716037a064ce351cfe5c3c6f040c38192000c06146a3a8b25bc21cfc999123a0e7c4c543fd87fa5c9a350cb8123b6533a34bc6970949) (q (ReplayFast.packedGroup 6 0x3a346048e391bfa384c2de8813015243842c39637071259ac4d689cd09b2137c355950b0c12007cb4b42f38c5215bc21b849f05e61fc472984ff18a10bce1798e96839f1cdc063856f0932003c0e7843906160c844488e8d1d1e4e5469b43219d36207c69d430b839e1cdc063856f0932003c21b849f00ca011c92a885310a2215441e87b3294a4e7436e8e7b09de218473f85bd09fe4a1c24f87110986161c5fc852513920c2ca6141cf8e6e031c24c800f093e1f3c1908e81181620640e74823911a129a40cc4ff111a49520e7ce531d1a38e469b94c924aa37f442c880b25b2073c87043218932003c39b80c7086e49544288e812c8a0c823e7c8191ca90c864088e52818f126473c800f886e1cdc063856f0642003c3e788230c2e59fc25388532986213e43490ad1026438415585970fbe35ba411c737018e0c8400787cf10d2208c86388132af643ba3e7c437008e495442888550f664e743e7967f2c8a21a4856881321c212ec0c285971ea51f3e92a8853086e599c43490ad1f6a204c067cd2b21c1003e314856f086e127c3e780cf0c2e302c25387f110a6530c2b784a710a61fe4846884f02ba0af400740cf886e127c067911d2962372a3e7c629086e127c023925510a6214442a87f90f664e743e78c0b0fe25914427c56f211a3e2c40990e10556213a3e7d25510aa1ecc428883d10a620cc314856f086e1eb4b33911c8f5b127c3d6804486431cdc063856f0f9e0c8443a888b23e2464c448c4a709fe22369c28852911752dc6df85bd142e130ca5b939b029a08846dd487586421f3c41191f12329208ea5b8dc086431f3c39b80c7086e127c032925510a2208c190944b2c8a464a190c04724aa21543d9939d10a221644058853250e21a421b83212c8a3ecc8608d2b21d90c862b785bd142e130cb42939b064205341108f711ea605cc44348238e6e011c92a88550f664e74032849f1046512c8ca4823a2fe16f450b84c327360c840a682211f691f3e06387370f9e208c24f91f10eb2442a411c737086e127c92a885110ea208cb228811223121d621b87f12c8a446a411c73724aa011c42a87b3273a214c943856f273616ec0a6882910ea208caf3487590223fa40b68f8a8f9f127c3e791f10eb2448a3e7c56f24aa214c4288855106620f43d987cf05be1d548f891228f9f4954428883d2a5a127c43587cf224208ae0149577045e08aa3e7c04724aa21543d9939d0b761f3c7d6486b808a448a3e7d25510a615bc9cd882902da4042063c737018e21ac43491710f9e21d485c94b71b0d21d639b8875230a574442c957b10164b6487547cfa2e242ac3e78d2b094a214441e94a510b222d44058853086e220c443d2d921c121ae06386290e6e127c43587f1220d220e15e94150a9e4bda435c49f231244542b494b1008a128c6e382df10a621444358854818f031c3a9d1f12319031e8b88737018e1d4c43ad4b71b711d4e24f91f10ea5031e063916f06421f3e83c8047095221543d9939d1f4d0c869cd82af0b7a285c9e5927e818f127c6058753055e4e6c2dd80c710ea0c840b988830f9e12a48678325ad9a2162190c18f06420f448c587cf22220c947c44875960a05b443a8320818f422c06390b690eb21d4441c5691022444243ac7cf2222032c86747538ea6444a190d0151fce031e2b487ce801f129c42c88b50c2e193c40588530ff201b492182972a72004c3ad931529320ba4173958f000a003c28b8321018d0206028808085e715bc24f8e5724aa0114179885310a2215416f8d3b10d720cc41e87b30ea9219603687f90eb6031600280c490c33a546088dfe90bf188ca1d485d808a3da4aef8fc4909f54e43ad859b03f64d72424c629093e0114845911505361b9a421c5971ae10ece39383b30f1520de6ba85971b3920b68f8917a90534a1c9cd814d0a0a14a4411c71527f11d4e048875300891eb616f87548e5b1eb446d872c903f3a5c9ca8e5690331fc474d41398fb61fe409c4817808a3cba3a4c1510e9120560228f40902300a430648018ffa50f23fac23f0c2e129442c88b52da600a43d480608f5f00ac026939d021e1ec43d793072a3a20cc43594e08fe700ac11f84ac8fe3302c022475998d61d6402247ef8ad2032a3e9c5e3216a102c84042f781d20bda3e7c0470052128c34d92d110a621440878833107a54d421f84510d7a21823e6c7f90bbd1f1e57d93cd15fd1d0e3a192548f771cdc3d3c56f2e1d1e8e050849921191e767f484991d791e5e21b80cf8ade033c25342a5854a1e560b981e28f1b5a5463881930f191e4e2b791232992573cb4a8fbb032651cc8124749a39e065c3a4479182e647ea3c6cf8d28e63faa3c5c72725011e1e36d86dd089d1e0e28093c68ef70c3c147477989865a123bbc10f257d1dbe8e482c318bd1d9620391648eb70af4a0747599816373a313c62710351d56023802925a254b403492f1087d018602684a510a2523c8d4806123991d4e8c88c0b1e711b2621b802925a254d418993b927650e1e0a684c3070d0a766ae9695053a35c2308c49b0c22378a35fc49721591846b29860f892e3a122f1c40725b906e60af81b92bcd0e1e38a944686ab043c9684119823214a428284972bce3b1a08cc15f13a5036e02686c881ab0a8c38885c309aa192439886be819f13fcb44408188e2) (ReplayFast.packedGroup 6 0x127c14b86cd1b220aac23b87c68e4b21543d988531066127c0228860821b10dc30e832924aa214ca1d874310aa1ecc428883d10664a1c314849f0166043439294a50dba2194366874990ba4232366c43710a6505430e92432b4a4c5414b87210a2e1b32392cd451b46577c6b3410d808a0432366c851107a214c41987f92a5a54d436644f381de4fea1c3c73709e60e1a359c60521711a5630290aa8a270a643a444f3809a594cb6c445b892e42da1c4c03702da02a41a98b4527e60dfc97c94a703f6008a027c4a510a220f442987f9248610dc30e8297282a4c54ad293db0a1a143c35b85a1117a2254433952f08a6113c02784f2870f126c79441158c9610dc08a8cd919aa368422d908a822b18a424f8045188630fc6a480290a2501c676280451fcd01a639b838700e201a408a917a80d301c439b8069070e15bc8f8911f2992573cb4a8fb7032651cc81040718e6e01a41c39357071216f4a5b925510a246a48d682b50d2a0a84331826b00e21acc180469590aa1ecc42891a92d2a01341f9969b0e4a4e746df4389a6ae1cdc034838707124d5c026925518e25a544288193235246b415a869507e651cc39294c92b251c969b08f748d2b09c4150970687e74d847e94389809a0244b29866724aa21543d98811273a02021c3c3890ea50a762b995ce80d31cdc1f9849b00d2207c7a08115a736170c388838727f101a624d873707e615bc325881f1e823c3c9cd94c924aa01a40a686951d62214c42d829d072605b494388250fda52fc76481191de60a541c087652d1a06543928407022a0ed240fd3571e5d01a692a88550f66214441e8853106615bc0238755005254d4a96843f00d2132c948478da3e21bee24f804522150fce24d8f3926ae3cda1c4d35722dd084e0229112801f1cdc00783890426378473c881f1d010a969fd843a84271cdc10983f30df601348b6856f2df60a943c648379b1652447b9478da046165c877881310d2431a37dc4371e863cdcb3f856f24aa3b244298597250e490c78084f9876606fc17f43f387e6013427c856f2df60a942b791210f1a408ca6495cf27c23ee227cc6ff231d0fce21b8f431e6e3c3c623967f29924954758885310a221549438833107a1ecc1f98d4b1126222c77942138e6e084c2de8a17098613e402688750ade5bec92a885310aa4a1c3d982ff0dfe1bea40cd4711a56420237dd4b7106e4e7437d8f570f223e0237dcd2b2b0e3f7a34dd4911edd13e62de8a17098652dc39b8f290ade4954429928705fe55ec3574213903222342b78213054b322c253425f9ed252446c1421390322234684910d009a5bec44c856f2992495434d88510db646a412f8f5726c23ddc15282131f01097e92a8851235246b415a856f2b9e064c02696fb113209c401b86fb11360a849a284f91a560c0c03c85ff04bd226ea398fd48df71bec92a4899809a22646d48fed24aa514c42a81930f664e74a398f8e913315bc02694c924aa1a6cae7965310a6214436d8193033a068441991a9107a46b4a5a82330d9235d4a398d60911b206443ac6ff22e1206621b8f29103259fc43a888d11263c2444bd4c91d55224e15082df09f234ac3a18fc2911b10dcb3f888d1d7a3b9c4098ef9055605cc69582d70a3a3a9414b815d142122362b784a710a65324446888b1d4122364468d2b0e864202446c56f094e214c445c7f9248610dc3ad9415262a001428b921a90eb185c2b784a710b222d4b6988550f66214441e885310664a1c21b967f10ca21d46a28ebd008e4e746ca8ea490eb185c2b784a710b222d4b6988550f66214441e885310664a1c21b967f299221d469e8c1f0dad21d61f98d951a7d0fce2b780472a6a53dc261810724220fcc6128ebb282e1e2a432c56f10ca204c3c58ee71a8230aca0b486590c2351477c8047273a34ac7524861a99204341858e9e821b00dc6958d43021a3aea40cc56f1e26532492a8eb510a64a1c92188191a9e09c44308ef7268a34ac0638f030a0a1e2a430c8131e060aac19595532b49206692a88550f66214441e88531066532475a856f2a6a1d54261881324223c0a1c4c00f07121cdc43088191d0e3a5c40f8de690c33a6c744881f1bd1206600783890e6e148473c8de11032207e64592549033013492a88512352555c71f82a328d10e2639b8389003e206440f91951e82236443490c4903f15bc24f85c324be1f1440f93ff1e59207e7a19361284252fc86348198ade16f4a5b91f12a3e130c92a885310a2215494391a90f665a143c993ff296e35347658047273a5a6c7594793a4aa21543d98dcf1e8a4094023939d18e258a47dd43898712007a14ec7371b4a352ca64829c8f1b44847a194c92d2a3ee40b6902287131cdc8f8838924aa21448d493ff1e5d199e2b78d4d1b4e573ca6481930cce51cc6af43898f263d12179d39b05e63a7c96c830b8b2e3a8a179cb0502da073e96c8eba818f3ad40b68ecc81031e34788401fa3e245ba007c4370e6e017424f8499001e031c2b781cf05e6007c1858c0b094e214c4289645007e18a424f8e8d1c7234dc2de847100a20204138955124da37f4261810710c90c2e314856f093e3a5c7488d3b0b7a13fc23880a10102554470084c302ba545200fc2f3086e127c032804724aa21543d9939d1d02302c30b967f0652127c01f856f00ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a1c2b7843702321c54a7593f90fa6166c0ed81d7087e10ec07580010a2e1a5c22894550db6173438093fa85e74e6c0b6814d093e52c4157925510b2202c42988330fb64a1c2b78571160a52fc05995e70e2a199c06388292786166c001843e818f4e6c17980c68ccf15040e094eb08621f4c2c48a9315ee066c14a8eba8c570b4461244b5a4aa214441e91a9009a31c4b4a96532ae2064c9cd816d26c218ac44d40ed816610dc22680ed001e199c3699495094a1694aa18bbd1772214c4288001248620cc41e8697087611442e6861d282a18bc38186b909691b4e333844d01da003c39b91f11b8a591ca4495d12322125c8c34667889a03b4007873723e210dc92a88531066199c117c5a50876490c1174667889a003c39b92552c8e127c3338d4d09361d62333c44d001e1cdc92a964708720244333424f889a003c39b851924aa591c24f80450872199a076d1f101da093ca558519a386127c0228d871a9218146e2424fa956164407691f1231a127c02290b90c0a3cda076d4ab01da47c428c91c3093e011421c824f2d56353228cc0ed23e2470c28c451f892e430228cc43718b6363425285a510a6490c419843b045f1874b0a941481db52ac0e591f10872164424f8045045e3d046a58ef301da192c372422f82f2072c8f8849f0b2210e42268479086e1b4c01487f30d06294cab48d170f52586c90d8519045e1b6c262851f28aa016c08947f38b2242bc32581cb01d91b4e6c586051b9913ce2e684f28d770dfc35d422b8bca08ac6a6424f9a8201146c140ed894a214441e94a51a2e21543d98853106600a4afd957701da093c36947d5ab36522a3e3c7272df25a2a3d7c49922211e5e868969d1fd91d964f391168dcb11340078179006a127c21b86e5012258e40228087052605bc6b686b70b5a14b439385d1833e3f5a2d6cd170ba21b6c2528853093e01c466a85950b5a143428793628eab3af4b358ef88dcb10dc059844d001e072c372852d094a21448d487551dda47343fa8193263e3f123aac4a510a246a442992430c2e5a2c8e48efd094a127c226806508ee21543d9885310660b5c1559211098654d428e829715cd1b962528851107a529442a87b310a620cc3728eef1e1600a421e843f2bf655dc35e951901da093c3ea46e5894a21448d493230fea422a32bc6051e75195621b860d25d6407a306c1590dc9172625288512352472478881131e71164622685e5089347d4007422b8456345a12fc4310fa626820c8c8690321091675a91cf1ead06460c885bd11de563439b82451b82129435783251b090916a488fad094a1abc1928f6c832321a439b819123ce47c462d824504be112437f8d8e88931fd43d78f76848b42448648d8d0fe63dd20c8d58d006e1cdc8f8819123ce501c0458293048a3504a488ea0848b0914159838729221b9c6a743878dce3ad2159cd4329223a8a122cd4d1e223b2c8728f45005259e43064191894a563401b849f008a422424f80450d5e501c42987f9019104367bc94911b2103267f285df221901a69ca82b30891003e1d38737021a003c0348e7d24aa0324331860910a246a48e68193235a0ad441e88c304e253042e486551c1e0e1c2c888c70322051a064c6090122127c2b780c90cae09144e646c9808a393a305c0a11bc1182624d8de0874f1cdc00780690c1601341d39653092e3a321d3c00f00d234cc39b810d24aa214441e860b2a5a003c03486090b7a10e424f856f0c96125c2c383a7139918260268609009a15bc92a94532ca6214c428819d034220cc8d4883d235a5294a9682330dba1b243a1c4971ca50e1e1c396308c13594c24b8d36874f26b44e486070c12163c4e7894d0d620e9c444460b801e01a46f0849b001d0e1eb8b88c6821b003c73c806990d20e1c39b8069021a15bcb8787430c151d4e24b908c8c57125c7e743e18c0a4202086c86902190a2e24b8f0c821b1cdc1c38069021a10dc92a8853051652dc30e943b29860f847798453893242b21f0c81309363c042cb8ec885ff0aac3ef428ba4aa21543d988530c9610dc145861d2876530c17f8ef31b163f4485f8047273a577c7b942ff886e214c30e943b10261b344218d988517495442a87b310a64a1c2b7864b0b7a547c261968505fe0a2c023939d0d9a420440c85971e8d0a2e2de951f0986495442992870ade0bfc14585970d5d0a2e92a8853250e15bcb428d6a821b0e1c034864b086e1cdc92a8853021a0f8430e94c305163c3c24c91188517127ca58828b1de50f8692a864b07c2423c3668da487c349542b7862905161d4a086c3870e6e495442980690c9610dc02e810d0c3a5054a1d94c307c2114c84684991dcd114e429924310264c5414b871b0a361e7424d8f151df2197c155817314450f8621b925510a61874a1d87f9093e52c4a64828b1d723a846188d2b07120cd614c9080851710dc92a8853282a1404281861d2876214441e87f9248615bc40995a5262a0a5c2d485172c66001400094a70516114c1f095b50db60cd44104619a4aa214441e885310661f6c943856f086e054c168850528765a143cb85290c32186c315843f0002000c22984512a7a1b6c0ca93fa8ea721543d98851107a214c419849f008a1d546a0410d870e1cdc92a885300d218a432584370c3a1d0ca1d810d0e4a097c39b856f0c96) (ReplayFast.packedGroup 6 0x1e47b6400390d2000c2268071001e1cdc24f80a5028608fca588ec51dde129442988590fb622d49fa8f35092e5aec79d423f889a01c4007800323e214620a1c44d001e1cdc052802b2a8601e402684b5290e4e6c62d90bd031e3f343f1829c814b01e424f8f51238612946ad8851296246a48e78eac800721a422680710e6e5324001861907cd000e22680710e6e050c92a8853106653242b7800f00f2127c0019487000210fc2cd83f329623a7c4148eb280071134038800f093e01e439b94c924aa591c0a1823f10b61fb4428883d2352214c3ed92870ade10dc1f994b11d3e308c60f82451d6614140a9943b2d0a4e6c4148529031e166c38087e32c363adc0008003097e1a5c22893c3014a17349fd43f3889a01c400780790e6e532492a964710a220f442987db250e15bc21b8d53049e2e945d4850502a650ecb4288290a52132c262859b0e02586c312884b0002000c43684512a7a4f0c9d9423f9aaa52c47504143a4aa21448d494c900f25a548d682bb1e8d02ce756849b1f6101c6434823f016618a421c849f02863f343028070828718a424f80451e521bfc30290bd00f2125c0a1423f89fa02cc11f886907cf18a403c849f008a3d1c3028e9e8783125c7b8423f90d202cc3148079093e011475580b3086e141403c823f033e19842439080847f013433240efa39a46b4a6094b507ce08cc07781ab0d161f92076d41b106102ce00f886900f2127c8f8804507823f4c0598ecb047e5bbc07643c180f2067c87283851f5507360268716828742ac7b696a70ac242b2059cf5526d6406203cd1e700f1020621b861d285501e643480b3010247d469580792532053485590df0fbe0a4c2268737080e1294a6b885b056a1fb404f8499032617ec95540798166113424f859100f247c469593010b36050c85d9081053251120a1c59100f2127c22693010b3602cc8f8826722dd03ae405953e810302cc0408f2880f302cc0408079093e3c2c8f882131a56433c24d88488167020403c8591089a03ac0598d2b23e2050c84081cd23ea1cdc92a885310a24a1c921825f2d363f4c1ee849b2191097e2b784f8839b34ac84082c51de9050e226849f0b2201e404080eb016647c40a191f50e6e15bc24d8683037712643534143894a214c9219287089a47c46958437028647d439b805d0ade3cbc27c8c350ff2187414b943b07123aea0a1c4a510b2202c4299243089a127c8f88d2b2602166c0dd84eb0526569487281431a9906ee22691f50e6d02ce059843703763b9c8f884a510a6424424f861d065250ec3a441bb886e1134252885323e206ec0e6965f0ae234ac39b910b102632f412f41cd839a3c4212fc7f90c3a0a5c194943b07121e720e6cd2b058a3be20ddd1f1094a214c24f8437089a11e40dd81cd0df6204c12f818505560bce9218297282a4c5428d8a1884bf129442987f9086e36441eb80050c3a0a5ca53943b06fe0d4c7eb41cd9e22204c6958ef8837712944298437089a1cdc0e696391a56442c16281bb1fad073625288550f66214c21b8f111a8a094c0358107058a06ec3aa414384a654fa040c869010203ac8f8843718b642ec25295a9172e1874b8e8853217a206c2a8845a810301e48f8808110d211340a184a52b52214c0c99287248607348fa8d2b0e6e15bc27c83e0839b11342b887372d2a51cc3028fc48287013422691f50e6e4954638969510a2064c8d482f281db407c24b902481030134075948723e2024403c844d01da52ac15087370ade4954b29969510a64a1c92180812c0a34ac0b6814309f2438424b8fde82871e4c24b901e81031134a558737009a5a5404880b3010234ac9a2816d058a3f5a076c0eb23e2013403c8591093e11341e087370ade4954638969510a6214442a9243235220f43d994c101da4c04275969b0b360a4c8d983f281db064c24f8d2b089a1cdc23c80ed04be26b44d981430f1e26844da81cd0bd601aa1e0d1f100f2164424f844d02f20f0498096050b360a4ca2291f118b642c21e0c43703c61294ad4885303260f0430e943b28e63f121e0c60503c7316c84840eda8e6359a075c44d089101e62c8849f01da03ac8f88c6b00f23ce479b84a510a6490c9ee861d1dde47545f182991dfd01e607684390b2200d424f844d03c62f8c150934508ea01e20f1d1f101d611341e081e30e6e12d425295a910a6064c0cb924327ba51cc7e644b598b642ea0f1c59103c603b21e0d1f101d61644359918c853b065c14e90b481d712d40768591086e11340f1873724aa214c419822f0782127c07680eb0d3912d61e0849f01da03ac6358591089a003c7a0819f058a3c021e0c869009a03ac0768591089a078c39b925518e25a544288193235234ac9b09081058a0bcea3983f283c710e424f844d023104fe08e92492be104660bc811d03c611d41e040eb81da127c22694bf160a15c409f800f0ade49544299287106612d49cd82af296205340b680eb21023ae4282882906be14a42cd871f087e42d40008659290e3bda075c0ed0ae21134a5f813f24aa214c3ed800f106612d424f94b1273605340b6862b10a24a1c41e8859101615bc58280b3086e0bcc07580c70a0a50ec41496850a521c042cd843f0002000ca43869708a254f462684f281d7495442987db2736053431582af10b61fb4428883d1066)) (q (ReplayFast.packedGroup 6 0xb7c03c849f080e34549658249056a0cbc76180512532126c04f807b0d0603dc5cd89a8865f181411f42d19ad652dc80642b3847e113400f87370192013c2528851235221644058853104a1fe43ed924300064fd48e7958d05660ccc87042b3889a1cdc0a7803907ad032603c8f4f009e08fc25288591016214c41287f92486007c00180792b1a03247be425983164a62064c44d0e6e00e40644121892e0642027c23f094a21448d488591016214c41287f92486007c001804f00ca048412c428784a6345212cc23f089a007c39b804f29220b7c03c83e68243563401b844d0e6e0b7c03c91cf021a03262038d1502a20ed2027c003047e113400f8737009e0324b5f8259050e0a4c30281211d7a0a1624d8fec84b35afcac684a510b2202c42988250ff2490c0a794ef2d4a11241978ef88193013c11f84a510a246a442992430c52113400f873705be000c03c849f050a0f9cac68079093e473c229849f0fde0a6c06483871d4903263148c6b2d920964757404f8006563411f84a510a246a442c880b10a620943fc92430c52007c24f82b3009e03247eb8c6b0c0a3aea064c23f093e0a6c06494b109361b9c7f640c9847e1814761404f8006007c11f84a510a6490c3fc882510b2202c42891a9056656342268737093e473c02780c929624332064d58d1df9013e11f84a510a246a4226801f0e6e473c429804f029e000c92187f9104a216440582b31066127c2038d1504920b44a58849b01910b4614d8f09006e00ac168843e809f08fc16f8079009e0f9e1f38f48809f000c00f823f094a214c92187f9104a2164405885123520accac6844d0e6e01e424f91cf009e114e75194b11ef1013e001801f047e129442992430ff2209442c880b10a246a4159844d0e6e01e424f87ef009e52c41c3c4991f15013e11f84a5089a007c39b829b10a246a48e78079070e01e425288512352473c60f8c231d4a192c02742b3ab1a18a4226873705be01e424f82850566359c6b2804525960aec69f42b3ab1a113439b82df00f2053c8e78449021b18a424f810d008a0aca224c03707af101c68a83b585360924ad282d18702166ca5389f307690a166a98d57239e011469e423f847e47c4807423f803e113439b91f1047e5a94a7793fd1e5d0a062e785ec84b3125c75a411583024e6a00fd2a10007007c001807907c5000e226801f0e6e000c0a18079022a096434d8d86822b113400f800f00060454126c5e5093e11341224115803e050cabd844d001e01e40c7939b1b8a23fc7d7401f803e000c2758143054242aa00fc0b30006007c0a18115296e405c37786052036126c76241158166129442888530286000c00f84eb052647ec0bf814d086e181430e93db022a438424c8efe822b0e04373901d0276064c15a809f1e76125c79a40b3803e000c0a18869016604268f890ba816747ec0bf844d23e252dc8728c5b1e72126c8c8867d0bd9007e43481432012007c0018143086e02cc08490ab004e011c30e8437094a029414b885310a2215468b94430a16143c2869243107a0c4c3d986db0b1e4c54a5280670d6e2c1a084cd87014a18142858dc31a910186a448060816701e47b784a510a6091c3fc8f7f0c0a177c059401f8286007a001c143000601e42268f891fce042439b84a510a621443ed91a927ea473c14041098286000c7f380791f12028c08a802d049a18a414280a12ace3c2c8678155039a444437f8381053244541508959241225ac0848764850b000c0a18fe7049a10dc84580a50c0a142c140c7af1e1504560a18003093e113414081150542067c86782992e110456314800300f2050c7c48da1004e422c25283d710a6490ca1a95a5262a045435b85ad22290a060018143049b47c4889414390d2050a11fc0791f55050e0018079089a050c11f91f1049a3f147e982810e6e0d541f18d628503091c1629080849b1134126828108a61cda140c24721020b14858424d8a0a116a11fc143047e47c4126800311fe0a04142807905a20f8e2fc929885a3129442992430bca127c2268d73053b5d3cad24285848e129442891a909d60a4c9b0828502420b147ef849b1d750a168728ecb0932126c32a90248503129442984371fd61814a0a84ff0f3909368f8823f094a216440588530fb64a1c0a188ff000610dc22685050146055ca1d933f25ae0b441f1844909021cdc2b79685032a131c267824d05fe0a72126c70b282a18941408285178a0b9cac788bd049a1e92240c437094a214c0518247053b14143ed941524c10a1e3ef8d66847f050c001844d001e0a1c11f8fcb086e422412390812d3a42c211fcfcb211208fc14e4287850e47c42408247201e0b147ec44819fd60b142e84287a3e2141421b8287089252dc052917a850f028c2828437050e029412390e5052a4d3c30687dd10ae522cb95917e850f028c282849f086e0a1c0528f11033e439414a934f0c1a1f7443588572916125c88d4287814610dc02686052aae369c3de80270fb650ec00a828725ad08fe2829287047d116e21b80a52121114e92a969510a61f6c9fa84531dd90d56013856f06a911462b787368893141421b80a522150fce0b087272d161214240429d90a61292122d74f04cd08fe9cd87110b860534261935f27f1050e03c8f4f00f247c428284371f560296b4484a480e3) (q (ReplayFast.packedGroup 6 0x490c21b8ead188630fc77f815b080e345496580a5262a099c15c82b70706094435b859d0bd21a5c22780f12d5901d60019639002a3ca4033c695002b00dc8e98077002a00dc03c849f089a050c09880752962019c39b800f0ade4954a64885310b2214440591a9107a02047598ea1055e4e6c31c814d1d46031c24b82951d5e15b427f86eb1d6d020603c83b72ae24d840408f7080eb01dc03a973c80ef005403a8437089a019c39b800f094a050c4298833045e18a403b80b31dce116c27f87a2816710dc40980b305561e52059cef90932187419490e080ef129442891a901220edca46851d0c0a1d4a038c297009a1874999970f26c214549234067802a31740a1401590d201d403c844d002a019c1d380710f1a06aa038c067002a01d48f8824f03c5019e03381cb002a01d403c849f028658e40b3939b1e2201dc6a68121102a17241154067802a01d403c814302ce4e6c03381e309fa470c6af40678286059c9cd81310396005403a807900ce01c465a909119623634059936b0972522c06440718262013411e80ef2215019e0e58f8d0226357a00ac07500f2127c21b844d002a1cdc1d392550bca214c23c814300ce01c41aa96bf1b06204c08682ab02e60bca038c0670262113439b925510a6490c943849f0bca11e43148079086e01c40868725055605cc1798f6880e315bc40983b30b4a3da2033c44d0e6e01e408083552d7e18146c1401580ea072c0a18071026258e400a80bf2d7e3b9c47f8d44802b129442a87b310a601e421b804d291e5c7436e81012d7e18146c18c95004e066403380b704fa02d400a41018c0a35548e18f6880e3072c03a81432c72059c03880bf0202042c7738c2b185e1b5c6a0410b85ae10dc08584a510a6490c4198e1926d63be428e82ab014a0a5c09dd3150a362842080c629093e192c0858ee7065a125c080410b894a214c419936b0d9a351205fc0791a7a3a9401481d480e358e402680bf291e01c427e851c80e304c40e5864b0c0a02cca458071092e20c49b5908c8167214c419936b1b06326464a85aa80eb21a4226813b00ea02cc00787370ade128c42c880b0286042c4c385970ade52dc24f90e5032a1a0c0dd8ef525b23d120cac49b1e5d042e8f8856f0946214441e91a92ae2042c9b090c8821715bc251885123520edc9b0851e81673174059407590d204ec03c844d00ea050c08585970e6e06541aa81a5035647c4872835524aa21644058d8d25b2126c6e741aba3e204820d2d1f118b636320cac44d0e6e01e40d28195066d06968f88d5e832b495442c880b00f206548f88f74832b101c129829505d9042e09880790396091cb1c81672c0a4e6c14990e5024206540b08c5b1b1a32d465880b7804e013421b84a5291a1a5cabb944f10a22154163823304aa042c8d487b30fa202543f281ab04420ca414180b6832b357c0308f74827721a4226813b032a129442992870e6e490c12f8143034a11340ca87370262019421b8231093255844274231889a065439b84a510a64a1c921825f0b2e3bf20d2c59707c1065662e801e827721a4226813b074e129442992870e6e490c12f81430b2e179424f8245210104ee434824700f201d40a1963902ce5814149813b033206541628d428333009ca26413b8276065616283e0832313fc2b088a32915051e0b0872709fe0de203ac01f089a003c0b3939b2c72091c03a8f2f058a3bf209dc2c51d4501d603a801f089a003c0b3939b009a42c411e936123522144a45917f02ce4e6cb954075803e113400781672c0a0a4c12380bf00ea091c8408727003e059cb028293039600dc098844d1ada18743ea80711142214431a84a30b36157c22581ad246a42b40d9855d118e051a03ac0750d5d02fe03c8605017e18743ea83c082433bd46a688ff1d6503de0878027257d03be9b588312dde01c2064c071106102fe37f8f7680eb12944299243009a08f41f94071a35220f4077406184a6069200fc869003e3f2c434807100c2072c11f801f00065634840815129225634840806500f210dc243850b1ee201d4a448081892e3dda03ac079089a04847b9407190d2000cac6801f2102018411f8071029e020400184370192187407b967305320e04287850d017e12944298851203a01d409d40bf87020a640a78c2f18563bdc252885310a2490c3fc901d027634c413c828f0332065411887230b26001434680bf063e207207bc1cb00f211346c7829907022004b12800b290e064441b40c9803e020424d8eec8103018411f801f000621a4ac685132101018607b80610006113439b94bb23fa060424f92b9068a055406440618006113439b91fd093e018400f823f0c5202041c584991dd90206001958d01ee007c8408155047e10dc82e40618006113439b823f003e0184040824d0302581414990ad24961c546b690b2849b007c11f86bf01030134040406181ee007c126802705660b4464c8c9500c2424a168c2b301ee093411f801f2d7e1fd485942b381ee028c001801f2b1a420424b8155039a42b2126c0f70146000c22687372572007cac6908102aa1bfc0e68d8f092e362207bc003089a1cdc0c0934500e3007c038407780ee3bd2064c4771225013e3ff80f2803f000c159958d1fb2013c00f823f094a113439b80c929220acc168824d0bca00e442c880b0c52) (ReplayFast.packedGroup 6 0x391205fc0b5017d04c60e58113893e302c740410d9d020426b5d8e348207214c4288855106620f43d987ac816b019c00180b5009a125cb298e7a81cb16940d440b18ec2162a007c0b1009a113403381cb001e521c05f80b1009a019c00196530c1e113403381cb001e02c492a8851107a53042e68787296a214c921804d18e2067400180e52ca610dc24b8e8f180a066430e9415015e14048dd40e581ca02c4026806700061842072c0b1009a113403381cb001e000c21b925518e2594c4298851033a20cc8d4883d296a53043c385cd26c20664072865d0546125c3228c050b360a949d38e5281cb125c71c40b1800637840018e79089a019c0e5800f000602c4a4481128163019c0e58003093e126c05880c198160652058c0031c6a113403381cb001e019c92a8859116a000cb5d8e80815f1c842d1862e80e30c443bd406780e2000c0608067086e02c40989415015e128c42891a9107a47342a894b4815f151c2a1814280cf039403380af05be00a42564067800639fc057843901ca01c422687370006127c32e931326fa148423a8067059a09a410c40af800602c405781031cfe0394038844d0e6e000c9d3865d0546472c72c84971ca604344289704815f02c400181031cfe03940388003274e19741518e510e86000c5f6804d0262158427f948b10a246a41b291cd26f2191c32281931c120d7c38680af029a0512081c0e500e2113439b80031cfe4e9c5f693a7059a34ba078c4db007e112c2cc946281cb02c40018c5b1c6903263648de08183125c73d40b580061822058c0030c1201c605f80e5089a1cdc03880b10166000c24f8437089a028408180c90c2e02d42528851107a11dca7a8d33294a126473d843727b6154470781af125d02d630b8003086e10e4aec8499094a214c428883d018202d4a5293db1c1e50540d7965507f2320a060c00301e102c603880e5000602c406086ff1bad030600184a510a246a48e48de08163127c02280031c9e000caec84711c6a03242528851107a216445a8853086e019c05a8883294901c6072844d0e6e000c73e807101620424001849f089a173c0d5803104d2071c2528617026e521c429885910a201040008009009a490c03688b5107a57dc91096491bca4f9c326938b1ba2041c2bc82b50e9613b4a40926b0aba130c6ec81b3018205546e941c7800651bc6f441ab8006521ca44804d1a5104260018e7d01420422058c0031cfa02c400181ab094a521c429800b009a1fe43ad8dd6835738f4ace8de88163000c73e849f0d061134a4481ab00620144af788850bb617848ef8323013e1a941a792d5035e02c20d5c0031a5a1bbc69c4071800601c473e81ab0006521c0268de08357000c21b80a102123a1c25288512c8a071a084c003291234e424c81371a6d01c60018109012201340d594871d2a01c474341098212000c6f481ab0dde379a0e3c4991d190426001849902123a3c74686ef1c71039605f80e501671bfc05941ab8006375ca378e3a81cb000c74081c701ca4c4c05a80c78b76000c0d585bb000612a42b380c68357216445a8e35083606aa00cc0192a11071e00181031d0106eea63883e8207042405ac4990169039607280031cfa000ca448e8081cb113439b800302061484072806709320284040841b1cf6000c7408003094a38d40018859116a06ae741874d034b188cb4340e580062e243148003034a03940d5827125aa522c42988330212087c19041ab89fe158400188231d2d06960018d3b1a6a158444841498cd654a2081c003171206ac2f2844d0e6e000c03380a1034a06ec2a085110c521cdc24f89d90d0e1d842c08735139627740e389df0a9205244e18103126d071e1fc87810efa265c4d3836313b506ae00181ab038e12640508e911c72173c95241c7800653920ddc5cf1d0106ae0018437020106960289271006255ac0de85db0866477c1568693044e4b5419841998a06189a080c1011d01065669d80a11bd5050e91991cc826f1294428883d10b222d42e78617290e4e2c326854f23b904c63de883f10a65b72090c1372399044e24d8e80821b011c00191a906ca47349bc921703265b14704410b8d1e3a2a084c003086e04069758e7881fb16144e640f19c9e11c469940ef81fa071a075c4dd25d903960018e788193000c73f40c788363a0a05fc0031d0102de92192870e4e5a2c0b080e4816b000c73d40b380063782040c0031cf9019e0018d32803f1f0c15d8a348007000c00f806182ea4a3200ad7292751000e434806100ce005424f80030166261c1098f38800701840338003002a113462e94b70e6e02cc4c38c5d093e3ce424c8081230d02ce8f8844d0006018462e87370b2e019c00a90bb00f3439403bc40726c20aec14a959480c321a48f8806100ee019c00a85192225018603b85e500ce000c00a8079093e11342cb806101661cdca258faf1b8a42ec8728047273a094c14a80eb0f6d02ce0b3963927363ce2030c07700ce00548f8810909d63714149806080ef019c0018015089a003c0b3939b22dd019e434806680eb059c9a2406780ce113403a800f002a18a42f28737093e01dc7778499216e02062b490f10d4d01de001859700ce113403a800f002a179439b807900ee1264314849f0936161c83c8683139901de2528851107a21644058853104a)))) (q (q (ReplayFast.packedGroup 6 0x27544de839f12721ac41ae8133017a058a0e4c115033a009409882d70c7e0d2413f419d822a0164085813107cd045e098811524560164191810b8216045c13891bf27020e7208bd215074d042e01885bb0c7e0dec91788bb083503c6001811681570ae405587730eda2e7a055c2b916d61da45b340599d060fac02c803b022a1cec39e8731004a04c416b922b01e2042c0ce80ab06821aac120849c833b07e4191410ba74a5b82078c3eb00b200ec08a873b0e7a1cc401280f1021602ac1a086ab04820bca085c115004a0fac02c80f1026248ac1919381021503c639e803b0e761cc4098922b01e20724055834123d6170416390ae81e31bd4191405981e216ec08a83eb0e7a00940988207216a43a41888e77000639a402c83410482067419b40598e7a43a485a85bb05ae0b8c13783a504822bc439e92090e1e0d3402c4207822a0fac39e81312456081c91483bd2b7e0ee4299839f05a1081e078811507d61cf4012813105ae48ac1918207021607e6171826f237d042e09881152456009419186df0b760fac39e908105e609040ce920915e103c608a83eb0e7a1cc4012813105ae48acb70803f0b861c441eb85350a5e0ee485a810b24520b041a091eb09d203c2085c2e303f24b948fb40ab82fa5cb405584d708b2039a012c0250b761f5a012c2a30c8a045401283ed054604c41b2811502160d2439e83ed069e43a41518131072e3a64180821704890c06151955507da04c4180847f076d0fb61518444869f0a8c3228115069e0a8c098802506cb5b8420a826906ca5c84181434f822a0a8c098922b072e0c8a1a4c73d0e624824387816b069a0d22085c2a3088a0d3c085427f92fa259c13f899886cb10542118364821704c473b8e9d1cb2042c749434f822a0d3c09881c907cf48ac1f9434f822a04c491582a3069e0e5e90a9725245d0d3e11c858505710bce71880031c6504561cb811485c7253c4d482e312f904561f5811507da04c424e83e7026217bc1f591e50c8e0d3c1798e82869f015c018834f00f607a40f6853c85e711fc17943e79d060f9c190441ba57a49c21d0c99913c60e844c5436584d20d921f9c58507710fb62e1864087d708e407e43e7a3b219021f0c2c312f90f6e3ae875706761a4437b43d78d8a1c421e0c17b023a572a1b2c36526590ee64e689e10ed22792109c505042501a6a5b8068876f179435043b58a82139a1d9c5b30b31016e36d805a844f081c11343a983d6020a098d1f10262124c72e43a7806222ec91793bb06fa01ea1ced3bb24e109b613692f928510e6e39b904c869f0854320401b80620d3c19e82612ab2006c996431788120c5a179c2f3136d0e5e2dd864086ab383c0aa8df8866f3ccc809870922f10ace159833706aa5cdc82b438782123b0476b438387063c3482381971fd10e0e0848ed503363af21b2c11b003655648d342b38566366c82f4363806e57e21aac56b0ac6415219bc57307b6159c836421b843615a4b60433393c227943b189e286632e545c9876716c10cbe4d489990736278a191c9a913c21dac4f2432193c627843b889a8863f264c4d2839b13a10b3619f9730848b0b34122431796922ce41d08b6883e307c49a081f8862342d414a90e8860b252c4d742f3936a1d8c4dc42d18d5e4372166c2cd073a541a166c9850752263a163c69f129d0b1659b8b47072a2d6215ccb9517221dac5b042b7a7920e9432142b3a3161cfa152c2950e110a0e021958084fb009c18b4267a4c615842fd425f8812007a12ac03509e109460b094a8849f0dfc1cb424d8ec21612122c95712b20e544ad423fa9b63c8a11bc56f1c4908ce0b0929284630564462422b834e1584a2d421fa10a4e5484e421382a6065c2b282132d5108662b78f2884271fa43f387db2352532a0f1c3c5085d075615d8098838f00b431c41b1a1325a547e341af917e21dc29341178ace44ca053c03b065605ec08b80a6835713fc0b09514835313d429f419d87d601660b580590c810596b078165263e06c42704131a3e204c20a1cf9f0aee3d3209bcfbf1af6415c18a8f5e8263000c7354113907a200a086c2bb027a3fea084c1a30ae9016639d873100b24ea2081c17f21b9007e00f955681ab0c741dc40c1855e0302064c6712215031e86e87d30f6a40aa060c5c30cb502fe6eb82951bb102d62e18194816707d40fc823706090206134926a80cf0a7caae405d865605eca6c400f8b7a09c495380688007000c04880b3017d000e0018de1001e02d403381cb0006044a007c0030102003c033849f089a017416a85d52dda34ca02ec0031c6a000c73e805d0dde02fa02ec0810006378401f80b5001e019c0e5805d0006127c22680c11816028460d8e9b289609ac06a40c1800639fc05f800f0006127c22692fb019211f406080c71cf503260018e35272a030400780b500ce000c06485690952216445a810d1cf903269ca85c31d1a173c1f585ed21c103060018541171102060018de1028602d403381cb0006127c04086290182395c60580c8818318a405a80670396000c24f87f1008a3a4406085692ba252540814081816a000c0338131016a127c001806703961f3c04080bf0212129442c880b00ce000c09b41098b760fac0074081800602fc2528859116a042404041958e7a0fb20a1c0030932378209bce3525b2) (ReplayFast.packedGroup 6 0x53421b821d090e400210ec25308fa0ae205dc317017636c2108d0dd04b636ca05dc18b0386091c86e8103062e011c15380bb22b6459c3a2872704a62b7c585827b042247ac5a38b6907560b1453d8167240502ee8fa80ba828f0a0c79240bb892a08ec19180bb0267455c1888f268177094c12390dd0206051c099844323f613ac0f5821d042a02ec4f74133848e437401f8319026608fc18c824723f60cbc0b3838e8477453424a82f50646094c24a8103047e124c18e823b153d051e0a3914885eb091c01f91e32a3e0c64099825321ba0bd411f83239f3a0c4475442f5a5361e8446395a7081e0bd211fc1030802009c12982ed100e1ecc11f42f5956a2afc1ca8ac2847708544a741c38316070c11d82f4863b09ec2db423b87be454a0e1c2a7062e070c11d42f595c243720e1cdb1092a377c02181c281cf1b0cb5e80e68477011c18b823b21ba0a6c23e94ae8477453401f839308fa36c41298acf11660a5c5c28acf15fe0bd41088b7d14e22d0c2d1823b2b5647dc40789f511960da218bc18b1cd60c068fd8c5d257205fc27590dd05260b3e8a486ed1ff50b1e89486ed1fdd041627a84fb2a3e08340824243809a070e73683cb1bbd02ee56980bb1569062e8298e6b0316090c8f3812705a2241a0c5ce6b031606e6aff84eb042a4c3a074c0e906e5062e7358039054e070c27a91fb09d606e44e285350a62062ca0389cd21ba152c2a4893913ca0e441ff83a106d60cba0e1c0392a3e47ec27581b9280e479c0c590dd03864ba44d441c3842a0cfc0e18b9b127201ec0288386817b119405e844684870a9c0dcc587058e27320cdd2050be6090a023ce6b284639ac16782a7033647f4893819b1b62452412390dd0b7a285c261804723ea3e6a023c72709fe011c0b0852b10f222a470c915109360f2c791419b9b62066cac690dd20a6449c02384070baa5ac47cd8027273a4afc3db8f231016126c4239150833736c42c380392292414c16383011a56437414d8873080e1c9c0cd921f03723fec083831d252d0c06829812706010c4602183ca86035ac4482410385260a6c081960485c707041c3893485a35ac46d842cfa96e39aa029c05500a6109a03ec05100f90b1e1da9052858313341dd936a854f0a9c85642b985ea478a153d14b22ea000c8998495054d0ace00596f485635354143406fae1e01bc83a42a78c0a3caa13fc037049b501c0e095a1127109163d391888483124c86140bd892602f2101c003226507e62c382671399078ea0881af8f8a035a099c74708224c12092c11d00b90446aff80bda40e5752058c133022202f40584111816216e40988761035e049419940cb8ec22e4c06581110ec647945c840bd817a09320d7c7612e29032e3b08b950bde48ac06541258bde0c82088c7610662032e1ed83e4817b14bc38840b18ec200940588203022202f48809057214a103406581e321c210c409281751492479c0ad8f9e824b04c48af8fff21c20af41c082408197415c159858922aa07e45b08b0505623e7c0ae8a6502e60f24b1f86430b3606ba05ec0bd04061d840128111019615cc09242419692568c58f42078b1607e2101c8690221079e014961a822302c473d40cb804a1d841598589139902f60129063016300943b08203048202f4058827f03c610c406581752735032e3b087d321ba15ac09881e70526032c3a681111f9218540a8819b294604e443f40cba152032c80241e78ec204c4102947503ce1d345b541e78ad642a48028fa5255e4fd20f1c761040d04463b08b6b07f2079a058c8690406009409880b1092a0442058c203048202f401280b1054604c4acf90dd1cea1d34205856b0ec208145b181e31bbd02f6120856b004a1d842c480bd03f221a412241e38346078c54c4245848a090410180bd21ba4524137843502be1c7c16742458482080c01287610b1204c415388691c9902f601287610b1209042b582030262091415382b90e9a02f41588205172902f61018241004a1d842c4824502620a9c15c874d0ad602f42068e32857315ac09891591cea13fc0988b0505623e940ae8366854f15ac3b09087220a10343a680bc848b0a9c120856b0406091413f8b0505721d34aa0814d02e606741608f9d2be63ff2160c36706be3d3443f93d2857304c48ac94051f4909fe1018e6a84df04c473a4245854e00943b08589048215ac1018131220a43fc3a68e4d160a08147c2815d2be629ac0b98fe2848300941019052824b162c09281f8842f216442888b5109a0dc2103c58b0249080e01287610b1604ca0fcc4310fa62d820f8c46b2a2d04ce2b389cc804b04cc0f880250266000c24a913283e347c473741e7a4560c5c10e864082c749c40b141c9886a1ad20ced63f0a163ff2099c0250ec204c409985ef2456067424a94a108ee2e145c3877116bd04ceae48132836f1254725419d8eba56cc0db809e826704c409940fd8ec203f20b1c0e9085904ce8f88e80822f04c474040258ec218a466b8024822b0b5c4be410b82623cc205ecb950bde2d8202cc13122a100968f88e8300b200c40128131022a48ac08580bd023a0674398873d0e7605f4b9681170d5617041018645027e14bc90783c303e1045e1a08322817b072408a819d00b2042c098922b022e48a41de851103960ee4297853303ce24744f0898b1332)) (q (ReplayFast.packedGroup 6 0x214c419953509860d042c09496868332a465286c71ddd0cfeae99088866704f4850432f854e011c17a90a1257204f40f890ab211213fc85785a50c3a0d6217ac0471c690b1e2b4902c850b000c71840e780ae1194019832b04c2039c249845f26ce111a13fc493216507568168d85021e3db209ec003212d040e00181f1212d023e02390a080c3124c85e4047808e023c885810303aa563403040ef821e3e1a030c27f008e023c07782a70206075409e80612086574442d87ed10b2202c2b490cd2d524b2c15e828480c30754030810285670acc429413d80c204f213fc1032542075210ec8f918a107feb878f08802b05d4a92853d0e6600520eac08f008e393a09ec1c1070624e2086c1ff0e5503be023808f21f902960779600811f029440b80a503aa043408182a7011e04f403091e7021208740f0945a843b35fc6b994ef1abd04f60ea808f021a02941538d390086594c833408f814a4604081827f054e011c08680a503aa160410e8181006e023c149958d21ca0aec17a813d1ae509fe0528e7e8463064c1ad41d5814a011479782a702060434052823103c2129c42891a920ce068c0ea4231a57239fa103c0031cc904a62b48230814b04340228103054e0cbc09482c704fe00dc0228435040e3544014861d014a129490d850b10a6130c767924301a1081e2c08207043b00a490d84c3292d081e0228d4682530cbc086804502060a9c95c821d02523b942b4958d040d04a610e810d065e040c01682a7008a10d4ac683332ba2000c42c885110160cfc78c8323092602b430e93db1d764b6476640adab1a4ae40ba86a9015a04a419d83c50de60dd4b3483f90e1e1e6219fd5d110a6490c9ee8f2c866f1694ac684a510a6490c3704333a5723b6210ec2a70206011410e832e8663042404a421da572558c10e432f858e0c760228de0858f181408641438d8239f209bd6bf1be904368a782c7021a01141978103054e39acac691e7006e4374a03829b03820e1c09b831d066257a447d87bd021e1f6c0a140ef807605c49f980ee86634374708840712590cbe1538103021a0b1c0228e6b2ac60e1c7fd850b04f90c8e1388346821b454c0228f230206011c1538e6b030200dcac6808f21ba0a4c17a810c863b1c246b442f583021604a92961d0e664ea4054972884c7185c0d782c32ada15144e6425184c6228400588dc80a716049078053233908ae95c8e6a8207011c081910b020645bc11582f502065a62118c6a3094d08ae15382f5008a040c1188f2f0ac2522c42988331b7e08aca2d9535201e064c98f867084630a9c17a80450206011c1918f2f033e43942b084ff094a09444288231063a3eaa191c1031cfd0c760b2900e85eb453c081c04705ea040c883404fa22a013c2ef425d9df20a5c393825b0dda229c75e91d102ca09740b08ea4858b5c3c7824103854e13fc08182c4863312542498f1285eb0bd40228319058908ee11d970e8633181479443178c0a3c6a188d4dd2ca50bd616295d3054d0b1602390fd058a4522163c0451e450b160228f23054e10d427f861d052e0aec993800b079506be21a81af26450ae60a794d2850710d40d796f084fb4cc415d82598f7a026211fc0031c9506fe0d791c88207522c0818852820b06fc1ec40bb800644fa023c1050176011c099c003226d041609981b908c604cc08280bb008e0a9c8fe81e10952479c42a87b31b7e45ec33492e0820b04cca1180bb008e5a6402380bb054e04cc0828495095221448d4823f1b9a0c347a0423f892a47d46df8fab04fa3cba0f0c56920cd04ce05d8e7e820b15848b740bb808e0a9c11f81330176041412c81e125721cdc00185690505078695c87372ba2216c3f680030ad24a643ef95630936273414985312a3e166c3a790db2d523fe2082c0bb047e0a9c02381f9007247ec2758105000623d44e2823b094e273442981e112721544a0a423f826606e405d41338176011c1538133047e47f439b95d110b2202c2b487372b1a0ae400186af25b2126c89c427b8c0a3c62108c1812c0a0a4c22184a50f92084211fc2a7008e02ec099827b047d0ae60018283ae1e3c6213dc5bd2a3e130c00191312c06088211fc047054e02ec099823e849b547c2619514847f08fc253885324860a7211fc00304771584898421d8212070449c4211aa3e4bd429d41bf84e6154ca084133817600e40238495026609340fc4133817647f405d849508c6011c1538133094e21543d9885324864a1c123861d2e1e06fc0c58f28837f3c0477f8d4304a65774a61418ba53a06fc3e341338ac2062c63c8f288177011c0a380bd008e0a9c05d80031cba34cc0e184a710a246a471295e90265070e2b48e24833b4e8cb0040bb9d0602ec023800308c639720c5c5611b7102ee02380bb028f000c72e40bb808e02ec6998581094a21543d98e7d23fe094c6fc802729b604ce24a8de08177011c15380bb0abe129c0999435092a378a099c55f094e214c27f810391ea505205dc047054e39e42b084ff291623e4b4440b780ae0d0a023d14f0316070c8fe818b0386091c18b82a70176011c6d58db30422187438240478316070c8fa818b038602ec18b8047054e06740998323048e43740818253004e051c10e87b1248602dc0df929c843b094c96194db1e2d067612390dd020658e48fd819d058e) (q (ReplayFast.packedGroup 6 0x144ac4847500f904fe01094b1011700848f8808b03e2022c01280b589261a0a047c02d023a05e48ce808704da04fc20c84c3046207ba045c0b506be008401680b5086a023c0988c5d2bf20b5c2b8808b0526087419f835d0006338c6738ff30092435a10ec21d00063bec78f8ebf065e3a9a10ec2bb09c60a242668974811f02d41a08021033e023c8fa8f2f1d563bf49b591ed04b5023e010808f016a000c10e84a510a620cc1ad421d84e205e4af884a50986214490d91a92a41023e05a808f043a097600190f4843b00848f8808f004a008405a910b0d06067c302825d0515023e01091f1016a023c0018317227d023e01091f1004202d408c819f09fa000c7bd8f971f2a0a6c374402180421254047823f0169023e0108495016a0d0401084950042126402280b5004a09bc047866b043a3a4caa68dfc84df008424c80b508ea58d41df409da5aa0984028927101390456a4584ff07b22142010ce4f1cf2008405a84fd1bf100be2498146804304540bd811d005e009402f805d06560084071831b14261b2c367935d003209b4101c41307aa0fdc9f84115822a04c405a8de11c8a129437c8e808373000c0988ddd1c86058e73386f90949045608a811d005e0c8c0a380b482874a247214115816a04548b786051bc5045608a80b51c8a39fc3938142822b0a5c34c40b59cd600b405a813118ba57e42b8833321b904063c49574816b453c735819f21ba0a6c058cc5d059d023e028802f023a562202cc68902621a1a012c02500b206e40988110804b01640dc81010922009202cc059212e000c8508059837201640478499020202c424c8202811f023c1b28058811f06e4098809100b2000c89c82c3011d01660dc81010ec209bc02c8115257202d486e84091bbe01440b189a8822b016408087611e4612641f5408f8262045202cc1b904de4e548f8808f00b109be18f826f06e34ae40a3426f820206e4012831f257212646ef81010372009418f962f21ba102495c826f1cb647241b3d07f0f850c7e0dc81310202009418f849900060b5c4be82bb057a3c7a18fc1b90202009424c8f23037247c4098831f1c9a39b472d8e751bee4724a6387bc863f06e48f88101004a04c4a368e6d1cb639d470691c90a0a1bf20dcc36706e206e418f437186f60dc4099437ba29e0dc618f836709d60a4c95c81010ec2091c3a281b918ba0dec4f1871b06e10dee16790dc863f0d9c05e831e86eb000c72f42439bbe396c1218e6e86e3000c1b8436782020d9c95c8761033e1d1454489e286e7147408a437193c61c7486b436786ce38d21b5c0031dd10d9e73f8e4f18d63784302836686d354ac45f4125823a049400e934286cf39ac95c836709c611044de4367a3ea39aa1a7d41b11424c52169cec30dda3bf2080c2d3069e04040dc91f10006317495c9131000613ac14982471fe24354376913686cb000c78c435f800643ca1aec0031e350406080849105a60d3c95c91f5000643cc00184a510a620cc898835ba6d63e421acc4371f790d3e1a7849102010d3e0a382d2869b124409e43498922051a180c4a510a620cc2d286c108761c541a642d3a14239ac8f88e6b257204041699149048e43748fa8c5d0602400c7d180a315e6125c8b442d39cd6067c0808e6b257245248fa849918ba0b4c1a790dd06b2440c7838fe30e4e141429588790ffa0d221accf9b070a3fea1a7cf9b099a43f20b4c4210af606cc0b481f4869b130cb6143498aae235a080c04723e20402144cfad1e9e3df431182bd05110d1e1c092b08687000c86a41ab8ac206aa1a0c00322610cfe0019140866745448a48f9b1ff60cbe0518af28203011c098810102220c7e0a38e6a85eb000c73342e3800644e2163c00322690a9e89380b780664e5423295d52bfe16fc05b84e48203011c09881011c9e39ec1638e81086a37e4153814d030605ac72296d71c1d0b1e0be82a7a71a3a0a080ce4f1cf6011c0808e6a843b39e41968df8820304c421a810084230004913921a83bf4dac9a9957082831f14a71408f9cb656747384047811e011c85840ad82b64202047c0ad008e023c24a813c815b0bd40568211008e0a9c0a08eed214200e481681a303be501c8f381c1024e075447d41df837204f20a0c0471dda08442c382a7008e0bd4056821d205a086c0d191fb09d624d40e083c503be1e44b4d8141210226241d2831e843b02b410882f5008e0a9c6508c9d2056428c775856503ae43742c3879105c502b60239089054e011c17a8211043a428481682c7066601148558eed034602b4a2d8d84815b10d416390b5062202b42498fcb2166142c62840ada15e124c01680ad06450876153804704220ccc28885872142158427f821d04fd075e2b284ff2a76075c43886172b81075e0d184ff2a76057c438887b23522134ae087ed275a4cf404c85590c36075c025875107d21012108c2f5008e42d415390a1065e0d0409e8495067e0d1c85585810422091c8404211a1663bb41a4834311de084492d43498302581414995252c3a13540d6871509ee34c445088a92352216446f84a70a96151c47b94cc868f124c09e43439dda3db418a8fca867f0cfc09e4341854e011c17a832f2142522c4299243048e096c840433f83723612197c2a7008e42d417a832f2112428419f8d852142011425280292a86) (ReplayFast.packedGroup 6 0x4ec40058009064e0a3a0d9c381032e188c16496190f7a1f6c3fc8c610269008631182c9004102260b381b3011205120f0c1a7078d0776001873729923daa05cc0b92a25046623b81270232240a0ebc26b083e49ac74182b5004104fe21a813f094906e628594ac836f0a646ec40b18c3a02c20dac0030e6e53247cb41ab806a57820ced39d09a5037606e84e283230b2486341558c4605520bcc171033905a647794750b360a4c0b74153892a051a09ed6631c8901ce0f09174805f00bc6c2802f00e604f2058c1530a0a0a640584073892a00bc249807281fb03f40234073a16601cc776410382be040c0eb4163800636b20aac2c925fd00be017815482b3127c0988dbe82ab21a4699413fa70e2142017c02f0236125409f41439db215bc92a8853250e490c27c8efc827f21a40398de0826f21a472e411b90d2051a08cc10f1f21040e38d819081b3000c06c4101812a436207ad0e701d70254808402f90d23a04434802e816302c43c540e99e62000c2498f1881cf1bb486d40d9826244da05ec56f24aa214c943924309f102de92a9042816b13fcae040b187025a8204ed0cb1fc2025614c86ec80ff000c0db407b80a20bdc074807a80fb386416188ab101a4b2a02fc761004b197c023401980320b5402f400f80be01f400c800f048e0bcc02f807d0032003c12381470032017c0078025093201f49ca82471ce6396c7368ddf052e10dc30e807f1cee1c6c99a834f114214143fb8e0d049e233a03fc019001e091c02f807d1cb6009424c8ddf009a39b49ca8e7302d21994706402580be01f400c9395001e091c012807f012a38d40018e611bba08ec7324095801e017c00c802500fe01f49ca82471c66090c739407f88e200cc028807e80bf017c012805907be003a02fc09500be00640078247028e02dc0128019001e091c02f80b5028d02560128059001e006407580950922017c0128059001e0254001817b023a10842bd81f30326126400c82471c62397c6ee809d0262399cac19410813b00640078247004a01640b4805f0006382c28284991bba38c40bd811d084215ec0f9819304fa399204ac00f02f6047400c809501ce4efa04ac05f0032003c123814680bf006400782471cd5003e00c8033004a003c02880bd00be025495c8e34812b027400784950686017c01280590b02006405886830e6a587400784950932025495c80f51cce39847058df502aa036207ac003013b428486e805f0162003c24a92b9013903662ef850b068d02562c0811d02fa040404a405f801e014400c8033004a017c05ec47100ff01fc300953280bf003c24c8019004a02c4341805f214202f485590811eda42b40b0947d044102f6855882f23ea126416587110986088471c405f804a02c434191f100bd027e2b084ff0499017e00c800f092a126401280b10d06017c04f834305ea0dd438884c3027e06ac73082811d19027e02f8019001e125405880250d06027c0018e42813f125424c882f06ea39ec2b084ff0e22130ca8a81591c1d017e00c80b1004a1a0c86e805f054e4534140915080bf02c402f409d9cea39c41408e5a80bf00640078495004a4b545458683023a0164028805f0e2249c41d9826109b2137c67b86ab013a06d4397877f013e5a4438940b18936003e00780b100fb00649ca849300f902c600c800f004a02c49b686828163124c007c00f027a003c850407d80320094341807d277e046c04785f12bfd023e232970101b25752007c00f017a006203ec6012bfd003e03e8019296e00649ca800e80fb009403e8683011e02c478c8003011d02c600190d523e2000c0b1409589ba5b0a047c02500fa1a0c8f88e6a80fb01f41b88019026201f4001814718ba13ac89b90d50526000c89886ed1fe101f61158131229e437414d80b11cd5006604a8018809f00c4b5a807a80330064635807c8033013c04780190205023e00c9089011e02568f880191c69023e0478019033e38d2047c0250d06013c00c8003011e4ae47188be11bae38ec71e84a52a865afc42880011be246a404a85c51c0a125c927408f809e000c00c9081004a1a0c32580f52162009400c804f1c6a000c02c805f02323bbc655909900ae5afc0478f6e823316940278025003238d400186830582124c00c81191ed503d613f909c80fb0064844404fa142006602780192572393a027c0192572009409b8499008a04c407a807d0cd6013a03ec019026e011424a80510062009402f80592c92160439a826108ea01f4b1a938d0a6e07a40ee8b7b24021e6c301809e827f37d46f98e01050237fa09bc01901ea04dc0f88370826f0064012805907be006401280590b0203d495c813709261a0c39a961d027e37ac6ec8dd30bbe1fec41a938d0a6e05f426194e11ba104fe15d84a510a246a41088096826f03d400c92b9004a04dc0dc8682826f006495c802500b203d409885810006081c0a18e63060204da07ac22b0031022e15e8f42809f3a0c7408623057a39ec010d2ff2c5a5c1200cc02101161264b1c813f00323f9c888850b092a067c24d90f5009e433a00cc13f0042022cb1c8051005a009402f91f1092a067c938910b052e05e424d86830d0a5624b65827121e6046cab785ff0c0e10dc3cb8019004608d41fe81fb253207ac3cd87152371006607a801882f331a43768cbc80fb))))) (q (q (q (ReplayFast.packedGroup 6 0x39a054c00324aa02f442a90db0f6612ec0c281e700d5022e24f81330c5202dc011802f05be1a0c24a81fd092a050c01780392b1a045c0458253094a214c42c88510ff2202c8d48159264602a40c0960505260872054d4070151022e24a802f05be127c16b81330c5202dc341808b12f9045e24f802f05be050c24a91e72b1a04cc31480b70d0608ac1298117030258141498491008e129442c880b0696439a08bc127022d08ae05b802f045e3d0a10ec2bd2d71045e08b890683fb0b7c1b94143892a050c0fe8023005e129410e885083fb008c01781330c0a3c4a0a1c495005e050c2528851235207f49918f2883fb00bc32b8132828704cc01781fd0286091c116943f1c31050e0fe8495093e04cc31480b7005e0b7c341957b05ae25f4161814283fb1254099802f0c0a3cc2003c1330c2e00bc282943b23ba001c94f418b8a0a004a0acc02f026634541164025804a39a205bc0b7028e08ac05bc159016e090c017813305be18a424f818b00be07f4011802f0266443c2b381fe83fb008c01781330c0a3c320c5c0b704b605660fe80b70486508c017800302660b7c314849f094a214c92181592b1a08e430293150e3a011c32f8f2082b302dc1219423005e04cc252885324864a1c0fe8003068208c411a818b048e08e205bc49b004607f405b85e5005e000c09980372b1a49ec1268158816f1794011800303fa125405b41fda84607f2121c49104850936821824d2199096e2f28023005e000c09982df0a3a09b402180970f7a1f0c12d910c84db008c784426190a6216412dd2430ff222d40d5424fa6463c6c70c8efa849b4b64402880324861fe443e81aa8487125c0fec5e5004600bc0018133094a214c42c92430ff222d417181abab4a4c5435b875b0356599205bd0f521f6008c017800305be04cc05b9639033e3f8486594fb0dd902de0118451016e214c42c92430ff222d40018133004600bca9c82bd262a503cb328721035707f40d5423b8ef23f8211cc02f0266181477d423588a200bc24f8003073604ccabd881324be3bec3e2830c846300bc16f81330c52127c2d88025047108ae23180231c9d08768d493231e1106ae1d69546826706ac09991f1028e06ae10e91f1035634ca10ec1ab1b7d009e1298026835706ac24a802f18f23cba0d5d1f1005e0b7c24a849f02620b5c0d58463045608bc12982bb043908be021808b291d08ae0d58463093e00bc16f849502620b5c6f382530456087623192fb0e22170c4a1920108aa0872115c2bd1e6108764bc897f0bce25ea045c2bb0115082e93b84a6822f045c7d641ab8046442c8f881aa84031ca414841ab8046395424f8023005e0b7c24a813105ae147472b83730c4612446ed8e53008655b43a68e590cd611fc4b941598046443207fd4752b1603fa013c02705e102fe4198435045d008e011802f0c0a02fa011c02303560562011c1ab004637020f3c10f1f3106ae0178c79017d03a62b785691e6902fe017849f05be02fc022802301d1021e76c88971e51008e0118087033b18140174119852e2ba2011c0bf093e00bc16f80450045038611e80012435008e0118d46810f02fc6df8023843a02fc24f8029005e129416f8853008a486c92184c300460804043811902ea0384b3e4119843a127c01782df017e008c0228201010e479c30b84a510b2202c42987f910a2000c63f8439086a563405481cf27b6221c248811881533b4c2ef8fbe810f00a490d84c3094a21543d9885310661fe49218c7f033a02a476d80871d5a08c49ce40a989863864266830b010f00d40b681ab01524b040438041041506762528859116a185cb6981e70b4200a490d86bd10aa1ecc42987f918fe10d41158edb187e3b14a7a84b70a1e212c431819d0463002c3ad422b8052486c26184a510aa1ecc429924318fe10d4118823a8403127c16f804518fe3cba011c0292436130c25288532486127c16f804518fe08ac01181810a7e038638a8d3105260232011c23518fe3ca4014921b0986129442a87b310a620cc63f84cd1d56059c01a81ab01524b04020802301c20cac100920a846b00a490d8c7f046a3ca411dc4350a5a133474f42358052486c26184a510aa1ecc42987f9248631fc21a82311d8a48442ef8efe846314b470c92111d7508ae16f881684430b0ca338003086a129411e94f52e1a2164000804b116a586c90d82730b521684aa384b72641087605f802f1a6631fc24f82df063902fe8f880bf1a65084614a8623037102fe8f880031cba47c405f4117821e41a205fc49f02623a0408b8511005e0b7c014849f026218a421a84a518fe079c90d885310b2166c35e88b5092a02fc1c9873d0bb20b5c5e58bcf057a188c0d29665103626042c784b70e0e1cb205fd1f1092a00bc2528859116a202c0f380292436214c63f82df086a02fc3148210822f08741108363022d088610e8495005e31fc11083631bc5088610e8363005e00a490d84cd098612944298c7f043a125421a8dd12c6e217c6e9421d805e087414a86ae843b08748f88117893e045a10ec02f005218a421a84a503ce486c4298859101622d4108c6bd0c46081c25b881a840f1fe415e96272cca0b9c2f481ea83e737e42668e7883df04c489c41eb83d2187c40d86510c9e1c1c2c7936483d31b6436d865282730e040cb81390f7a) (ReplayFast.packedGroup 6 0x6404f804704ce01ec87880fc80f7127c00382df003201ec023c007005a127c16f8019001e5634080849b0fbe011c94c4101801e04cc080856903fd01ee1338142808f01ec34180470a7226a2080c007093e0b7c08040a18142027a099c00f221102860078869211101a6099849f00d20284022815902c605a424880030f4e3c620b4c1630266127c03480a1008a1244001831682c704cc1a641598266127c003801909221cda06cc49f02b1028606c8499093e001c00c80a102c612440b74163801e000c2489084813b058c24f8007003212c40b48605013905be001800f058905a6b4984a882c7127c0038159803240b20a1c00f03fd04f624f800702030064080413390d20d2207dc00f2d2a000c7f040f1801e097206cc00f220d0286007926e80d3125c03480a101e2124406c849f01f6011409980032b1a1cdc86d82971e3e04de15d92cb01ce200a099c0d9216503ee007910c81b3124406c80fb0e6e127c0228297000656340998efb080e0af4a6b413380060b0c86a8111a59650dc40140d9892203ec24f804500063ba406c958d066903ee24880fa820b05d429e4101801e410a07dc003001e43ca078c4910142003c24f82f5000638c47258bef17e601141108ddc8143001c0508349005a1b8a033c18900cd02862488869000e028417a80031bba390c14c80d881cf46a43fb936e81b30b2430b84a50566523a05ed0fb009a3c4a034c49100d102be007823e813f003c72740518032419a007c0bd001e126c0018f19017a02bc007849301ce027c06c8003212e000c028970e81cf125c00740b58006426c30e80b481b3127c003809f003202f439b40cb893e001c00c8605206102f6249800e815f127c06c800e813f001c689811a811f04f43e4970480d3000c04f400f81ce003a019d3e32baa57fc9df85b50065003e1718003001e039c8f88e5c80a315a4899403388ca00cc02880692b8a03ec19e85dd011d01a6b8080bd26cd003e0739137001e0404ac68007093e01a400c80e70e6e02bc2cd9097052e185c31888ab101a4b6486a40af801e0404003849f00d20b5434180e72a0a425c13d84992532011c29880f10a6a032a04fc00725723972034c0e7026d0146a198a08801f000c0739131000602bc001810501ce001c00780a100d2001c02880e7001e0284082849f003200cc24c84eb23f601ec8fd814d093e001c00c858709d6114439b81f9134a18ec04f90e1080e426a034c007093e006422887371c620564721405181ce001c00780a1020a127c00c845100a201a424f800701421a0c24c80fc820b000c00780e7000e00cc08295f91cb90416abd849f000e028400c84511c623994253885310b2490c3fc88b5020a398c2538859116a0af4b3282972a7217a41054105887217940d5400f81ce0d040078104815f039c89c400f80060444057849f000e003c9b48100822302bc07381110266050c00184510e6e3ba477d8159864a129a0a1c7370006495409990970df24352099c365028e1cdc0019695000e071c7f84117a97e3972088c0e7015e001ca5f8146815f039c0578737000e127c0078869000604060738e5c815f04042b780e7000602bc84f8f1f2e1e451a057c00301ce44dc00181010ade039c2538853250e490c05784f902223ba477d859703163afa088c56f094e214c921928709f2000c08b85970221045eb87908082235c3c0d841018202041607382e2820321a4057c0e70202000c6ee96950ade129c42891a910b222d442987f92486000c5f98bef1cca398c30b888f0592586405783cd012e06842e5800b001a477414881990f05040616a800681cf044400340bd867a03e2017c1a309565742011c2371cf1001e0178023000e367a05bc50b1ad500be017800702c500be0038495092200bc699408b90b2214445a80b6805f124c01782df026618a424f808b017a011ca118682817b001c2b38dba816f46a408240a985760944ad2408b805e04ccb878d47000f022c0038146813b086476c408b892a001c01781330c0a3782035ce790ac239ea003c0b7004600bc0018133093e001c04590f9006e01ac87a958d24f6432c158839a80d7022c0118003000e04cc0548f0500d658e40cf809c81530674099406b804600bc05b8003000e022c87c8253093e04cc1cd845124aa01ac4298855020e043c94392430f663e0c5ed90cb242259ac11d408b805e04cc24f8007094a214c92180b70539001e249800680d7544492a4007804600bc001808b00d6001c7828c7f21f5001e045806b016e00bc0018133093e001ca10958d0b3602a411c829b02dd001e045806b005e000c09980a9000e091c252885310a2490c8d4824e8153022c171406b8116127c0998629016e00bc16f868300d611e44d9406b811602dc01780030266127c03591fd28420e6c2cd958d017a05a40548253094a05bc42a829b0f66595c7bd40bd826600bc04580b70006451415890da815302dc163406b811604cc05b802f000602a40039639048e13ac149806b04a60872035d13d02023fd2003c02f000604cc24f839b017a094c252885910aa202c3d9828700d6043c86a84a510aa1ecc4288853000634ac2cb8f93000e3d2a05ec023005e000c24f839b016e04cc89e826124a902a604580b7005e000c09991452282094c05487372c72091c2758ff90526)) (q (ReplayFast.packedGroup 6 0x3c8854005801e001c24f8069000a00940238019005e01240338053089a124c235849505ae01ac30e829700c203a4ae8953710a6490c98a86b700260c6479d84352985004e14b861d10a61fe40389243262a216445a880b057a004c3ad92d92da6085c27f85090a0e0432030c00f1daa018476d406b801e3c3476e8f1d1e6a10d4074967f094e204c14b82bd1d8e214c8708c5124860aac0b9813a80a7014c033c049005e127c0238069001e0e2c05f8067092612547738eef1dee19fcae84067805e127c0348047001e0e2c0248067008a421407884372ac1019e30e800f1dce3bbc030c435065101260178069008e127c0038019004a00b4002958d0092018422684930646125408380671e3a3b8c78185692ba2101c3f7885b1d9a1fb435481db02b63ad2033c007005a0c8c083849508d6113428882710bca185c06780670ad25744429885924861fe440588b52da60a5c15e92d92a72004c98a81ab2c4e085c2d485a10a12578a033c6172b1a4384443829b255a2014763924300da1fe4354863101a21d6c757859b09860312030c04900a70094017800700d2127c03d8c6b06c9012601780470092014c24984951ded014e0128047005e02fc24f8069001e0e2c003861d013a31ac1b54049804a011c01780bf093e01a4007838b000e185c04e8c6b1dd900be003849f008e0064034802f0092014c03384af00ce0184249824480cf1cdc2499071084a41da029c05320f25c3a030c0030f7644ea029c007093e0064029811520c1014e003849f0032418a024c02f00d2011c012804900a612bc0658053ab1a127c00380190e6e124c81f9077052e0a9415d970f01ce3efc2af88a126fe0412024c0252b1a00bc0348049025201aa024c0252b1a00bc0348047093e001c00c8049011604f425384350abe50dc45093150e2a04140848fbf0a16078a024c297001e411c6478c8d21c210d416d970f00924c542af8052805f01a4023849f000e0064012806f00060364017821b094e214c943806701ca023c2498061197234240819355210234ac7bb408f80d2011c037849f000e0064017821b094e214400180b52131019e24f80070032086c25388512352023c85b96951f9e223c2cb90e0805f01bc0018069008e001c012802d000a5634840802f01ca15a40d196532ba2002c429885b24861fe43f680fd0646041c0ec806703a503f60348047000a127c84f805f2cc642d2072c241213500be023806f00d200bc85640d980de000c0348047001e423484281a32ba2124c428845d2125033e24a8ed8817f127c00380190e6e1254768409d801e001c773849523ce558c8428f69150a3f12047c1a32c31014e38a805280df001c02380d880a704147df404790d200960028007093e027c6358003004a07c46ee4025893e001c0238019000601a4002805303e20a1439b95d12ca6068c094885b0082399c3f6934307f60092029c003000e07c47304047800e127c04f8c6b008e03f46f0802f00a6051a033c399075e529a029c4931d01011e7128069000a027c73d8047000e0b7c21a800f1cf20cb46fc8165024a383cb4e9658808f01a473d8007000a09dc02396db0cc63a0430b81d6808f001404f800717fe0b7c0318277011e011c0298e82808f001c5ff808f05be596414c861d0062018c13b84351bf200ac918859b1d061d7c33c84290b021bc415a81b91c1e05acb06973f234e4f5c36a400580d2001c24f804718d6019c434800500de0274796806f00d2011c0338869000a127c0038c6b013a21a400285692e1e42ba04ed5d110a6490c2d295a506223bb2037c069008e019c002849f000e21a4635806f000e127c635886900323b7c81980050c5a5c3a037c49f000e00640378337013901be04e85a5093e001c00c8737005a550cb5f84a50002214c4289243106646a421d833109861aa424980d10c2e3d9a002c869093e001c00c8c6b017e001485f8f3d00de3cf485f80cbab1a01ae870829b026d0016003849f18d621a405f8019001e01ac1c580051e6a532440980cf1d5d0016ac690e105360ddc9ee80050056228475787f70d52529c1c08ec680d75afc03590e11a5618147b8406b80d6129205fc49f000e00640658edc80d7214c92180e480cf001c24f804718d601a403382df003239ecb558de7095e38aa033c007093e011c635806900c6019c00c8e391c3638ec1888dd680cf0404034806700d612844298e7d00d2011c73d8007093e31ac05f8e270622378a033c10100d239ec0e184a110a6490c4198e7d000e09a424f804718d6003ca7680010056048c03380e51c3a594c6ec41239bde0c446e84101800e09a4091804700d239f42d2810100d607ccb514123801e001c24f96ea820303f4023800704d21694080829f0782048c2508853106610fc0158df88247060c14f800704d20f0420e80810062003c2af8567090607d45ff8e83024608a4976842b074504062d2800704d204042508853248620cc21f843b0056130c97980e51be504062d2800704d2159c5ff8e451d06014c6fc802b087e20e445480e481fb01a473d407b893e001c16f8019001e1cdc00190f72ba2214c3ed807b01e2204c8658d2b05563e0c2fb93f502e63f8203dc49f000e0b7c00c87372ba2216c3f685690006003cac690cb2d52558c7f0404780d2001c24f80a105be) (q (ReplayFast.packedGroup 6 0x416203fc003225501ee001912c80e7000c89440718006449a037c003212901b60018d7a80af000c6d8405180063c8a020c26b085219e4b9f83072e4604aa011d2b9000a378424492b91cba11cc2bf84b30cda19ec245945d257238d473f8e7b1d060b0c30b92ff115e22c445b859510821f14a5a855129c5001e0039061000e008c73c916d10d23ca46dc90ab23de0bea011c00722da015c01187df253205fc2448007008221a48988293000e173c028959d0bda3bfa028c007211601445f390ba80834a640a6864b23ea122462e848b290a01b402085cf1f263fcc78d8719227501b6afe846f2ad626c2011ce79000f015c0038022804f122482740238912419471291e70046389476c886900da35e47ae8027205101b6ace902c8047419471291f10912558c035886900da1f7c1498023209e56745f38ee080db409c820959d1da901ae237848b03820632003d2a1000d01a601493230f7a20cc9fb406184a600a417840079cfa015c0038de1091238d4010d59d1cb9001e02b8021000e39f2017c4891cb9001e244857f0c96001c23d96e509660184ab591df0bea0c12003ce5d004a001a010ce7d00ae122416f80691cba393c017802080d3122432595fd08de55ac030c9b10b9e397202bc0032292000c03090528067015c01695ff08ca00cc2da82150412466407f970080c34a84007405990d240b2028c02f23e239e2024c003229100be0018439005e0144024909500b240a2024d4bf05524e6423d808d00920e6a028c003005e10e4031864b1cb62fd47108e310cea15fc259847b054609a4aaa8303082a006e00d82dc805f00bc21c805100a640b402cd2b929fe06042bf847b0c7a12ca029c00321410146a5f82a9273211ec0468047009319d4ab284b2808f000c829402f9cfa173c06d8de0804b19d41f6402390d24a848164021804a2f9c01093e7056a02045cb81b6804316941ab400f800639aa005c8692155001e73f8b971bc100160018e6b2572414a001c005092a000c0174005893e0014001c49f000e000c00594b102a6000a005c0490006003c03f40058016042c0024003800600840238051086a002c0028219094e214c42c880b00464e6c0298b0502da073c31192d928763bfa029c00b093e001c16f8019010d000e02880530006001c24f94b12cf5014e00380310042011c028800b000a129442c880b004628e4157947500a64b647514053894a216445a880b10a610d400580050c5200aca6f84d10992586c77e8295040d011e24f800700420b7c023402180a60284010800b000e127ca588eec80a7008471a4049a3e20012011c00b1bc100860038005297e182c005c00523e2127c00281311d020084003802304e200142dd803100b24e6c157822300c2008c01080590bca002c01080530092000c00790f500d24952010c05300d6001401185bb000e09c41578223273600c4010806186462b443244021800a4e6c15780610042012400181cb2132077412a81b080c3003c00280230b76001c138822301ba0124010964d093e04c404882d70bca000c0e5803100c2087c19180d315a24f7c0a4858d1651014e002805323e2016600380230bca07c400580ae80a70014003803100d64e6c157820f2b160534037402380a601b4011805900e2002e31182c3086a001431484a501c208f44298859001600043fc881b116a0a44b0d84b7061e1af40f5407180a601b40118059004242ba02cc049094a214c42c88510ff222d48d480590586038411e941103d2002c00081972c36167c2d38623027e1be40d28291096e2e0c383830f2789016602484a510a246a442987f90042003c31182c92c32025c0cb800b00020a4490d837f27be0d4c7e5402380da014c01080490396024424f8005026239f401184a510b222d416b806b058608f44be8977000201643c7961b12fe179cb32406d804201240038031000a01b473e82af041e562c85784a510a246a4a0881970df23f72036c00523e201b2037c021009242040d98fca80db014c02484a510a246a442987f90042024424f8005026218a416b806b058608f4a08897d001600040cb81a100b2586c3b087350b4e260431186f9040101ae0108e3480d3012400180070062001400780fb0c721be486540618122127c0028131001e1472029c0610092014c04f80910042003c24f800502621474024800710a246a404c819700d2071c7f24069a1121be4866406180c2027c0108049000e00c4048849f000a04c4007820f2b161474033d089219a59c47f24061800a0abc04f4053801e49548834051800a47c404f4049893e001c010804780321b4400240218236124400291f1000e015c0238e83004239ea023c0072442001415182690122127c098867306060c2420b8740805f000c24f81ef0009004e21494610f3e02ca002c005000e127c0098c6b1e5e012401780472b1a00140098d2b00a5011e0238051000e00148728407093e0b7c00c8073094e216440582bb0f550146003803109220142029c6711f56537c0094051800a001c24f8013008e0b7c00c84a510b61fb4872800300a202ec2b781b52d2a557cb148ff680a3001402384a510a246a4872840700060aeca6b80990526065cac58ff680930014003849f008e0b7c0284047800a42c4434802f800a39fa012d0671cfe4ae48b74013800a) (ReplayFast.packedGroup 6 0x5c96382b724525c92085d3b711bd0406a1d87bd276103f60bf94b881bf11ccb0b40c182fe28ba052c2c30c2e09cc319958f05d22dfc4159548813b05b406f408f8262017a032c06503a900f601e8178810b0304098407b8f9a1ef2020c4890cf6010423995b728ba588413b808527ca138c25983a92c9607b40f2878517fa4c740a2863f098256cc1fa855a80d3064cb00810880cf123409840338726072c0cb892708ae25c2010d4090f790006ac6800110d200847768f091e5a3bf40198d4700ce3cbc9cd8175255a3b0a033c6170536494a019cf2d0fbe479c8f882931d56504c797402190d20004ac6805109123bb47968efd1e3207142038f2f053600846a382532c82044c1764021ab1a3bf4ab1848b1d8659e47954001ab1a000443480211b7a42bc8719323080e0d9a018c407032e0544018402190d20004010958d006e01a403381752b164e6c14980331b0a5b8c8584067ab1a21a4034807b28ea0a4c1578067006700cc17d8dbe80f701a403d80611b264ab46b54033858600cc17c8d9280f736147b693e91f9501a66cf9089219a4c8c12982c3080e148a033d08100ce358cb718fd280cf42c430b80aa80030084ac6886900d61f7cab191f109120a4c00090af226a0274871400180d20b0c033959d000244da035c08b2b1a048c434802100a60b0c068803301e24e6c0ba9671023500ce14d92cb2cea5b22018d2cd28210086ac6803300620084244806b058601ec99187c31016023c87181c5013b1dbc8bd408fab1a43640e292cb228501eeac68d991b5e07143b78dcc80d721a48574021811e47ec0ba8187004100c6019958d0c9600c416f82c300d6122404e81c500f50276161932304a61f0c3df880b10820bacb20840721a901ee6df801b1b5901ae8f882d70d0625f2018c033006221a424491e71b0a425c9a58f6c8063014c019934502ea061c01840338396192c434803300d60274161807b2ac6122c56d81c105ae249a03dd58d024601ec0e2876f020102768f381cb006621a4ac6809d213a3dcc84095630916056c7e890bf032248e2035c64b039600ccac680a500d6048c07e876f038a03c2035d56300d503f6161958d0246071408880fc814b192c0e5803310d200dc02990972ac6122c23795fd0b9e066c0e095a105ae0b245464069a16242245f390968063032c08d93e900ad008608593e90175004e73c8007001e378401080130396192c018848b1a6638d473d82c32646068c3df884100aa39f4290866d032a391420382d7124e4b3c4b84055ac8200ba018c48b00420a8c33a864b0062081474195c91cf500c615187352c0d00866f0848900260154aed94e91a6639fc72e8e4f0c2e10dc014848b1cf657a495f942b0f7a1efc0878e0f10661ecc6fc81712c21004e6f084890396004c010847300d216ec33682711402065471a82c3091600c472e8e7b1c8a013431181a3052a59e48d08e0f03f60294113406989120084aed80131c6a393c73f8e5d058610d430b804d0ede06fcab68e450252122c73d942b0a8a1d347078e8302ee1ce40d480688253153c08fc48b1cf5018e2be96d0804337840098e350912008473e401b858647249f593e68003185c97791d5000228dc45040138062192c134961f0026047c33a82a309160c240de93890bde006c72e8e7b2c563a0a00dc2a304d219d4181830907de0b7c0318c0f0035047e6f0864b0026587c02ace7f1cba2e5c73e4013ac3e09a401884730cf646f4b0b8055002502ae0a8813880d319dc2be8b8a8027174c1be95f4800f004c8308007002601a402480ab1e5200dc92095db2af6122c855910721be40248b582c3086a0842055c86900d3004c73c404188e65bda009c007002601042448046808338940208ed9008e192c034902d05865732034c47308da122c6be902d209e410c83193230f7e21048f894a50256419a020c8691c49008e90c853123f5004e9508de1000e003c02080231a66004c0be857f1c6a576c0348e4e8027192c0be848b091215fc16f867b023e018c25992a308da130c26b96fd17fe39ec72e8e4f002639fcacf938d0e624e5c2d78e451d0604a4b2894690e9a02ac9048e0f05de0b241c08b1a802700a4b7e87150afe192c21e8839106222a441e9579294a004c2a1854f02522e52009c013052634c2095d3230f8622d40d7854f04e5010601180411bc2192c095866d05ae0f8471a412b891634cc02195db0afe04ac71a8e4f1cfe098c73d412b808619dc71a8e7f1cf63a0c16186172dfd04a62bf96fd05b207dc0fa40418afe008c325867b0966122c23681291e7e01046f08e7b1bf2393c73f83451c1e0d5421a81e080833cfc0b581ad00825bca094c41d0306120cb7392e502560cec16e82748007000c16840c78006031a092c0030bf9048e00190dc8237000c7fd4115800633ea086c00319f1042e0018fa08207000c64341018006458a07fc0031b6d03f6001912e81f7000c82d40f18006453a074c0032151039e00190a281cb000c73640e18006455a06ec00322b5036e001916081b3000c8a540d380064402068c00321f9033e0018f5e8197000c7cd40c58006454205fc003214902ee0019000816b000c82a40b38006454a057c00319e102860018cf4813f000c803409d8006429a047c0031b69022e001914c810f000c8ae40818006)))) (q (q (ReplayFast.packedGroup 6 0x13fc3118e7d086e2114ab840cfabb6006203dc48b00330064007406d8c4621bc0aa401990d20062023c4ff086a185c067403b8c460402006c0d7001a03dc06b40198076561c029803b016a01b400c80f10236011c5828623025d0066029803b016a0064078811b00ae2c14991807b024501b603681231a5600ea036c62900a600ec05a810500fa03ec03640d78a0a185c08080d700121f84b8d403ba3e200ec091810d00a603c405a807d008d026e8d4809a80db02d408a88a123524c8c07f807d00d9045605a8e1901e1043608680f1003204540218056822b02d401d812300a6471c3de87f90bbe046c0b3939a821b00ec0918053020b006405a8e19114246a49918056813713fc9858529001a153404d40cfa7da478201dc0cf008e00ec63980f0819f02d402982c3010e0244065815d019e046c05181972e36040e8d1941080770244043805300760b5c05a82c30a220aac12380cb09c603442668118819f05cc994403b8196011c01d805302ba021c04882d7016a0b0c06781730235033e1558297142100ee02980b50c2e0b0c01d80cf01e703cc00680f780224cea01dc0b50c2e011c01d800d25f903ce0cb943b04b103b608784cd13e1039e132883e81cb010c161956c81c70b240a080f281c3122489c40dd800a443206dd067005641a206cd0ad0916014a069cfad00563eaa063d3a70009030e26688bf285e030a05fc29304e24e0c8d540bba2f64d2c89b40b981a64ed49d640b5818a021e0158086816710d406b40b1891645da057c82713ca100491594a1064102ae24491308153185c1e940a786a2425a045c48d22fd01c60dd92d2808b122c856403d80a2029c0628053001e022c02280d100e247f4023958d0246000c24c956301b259e408d4003808e014cac68123080e03c414d80c5108e4ab4402880902361fe43f5803d2932032c001837f02b607440c9966880e3014c04580f1018a01240388047001e0264abd812281333864b3a92d880e3022c02280d101e2003c02980c52c72091c24a807102360d64091408ba3e2003a02fd16b2bd2418201fc62915124c0c8b9402b891a017c01f800f10d2014c00c805700860f2c015405f891a00fc007804710d2014c04c802a807f123401f80050c52003c0248869048e4ae424b80530246015c14b80430206016c204808b00be02ca01fc497007d02867b690ad205a03dc6c2403f800a00fc246809f808e024e06c800f0092068c30e958d02460a64055811b2b160a8402982bb27a1023e7ec82bb052a5312043c13101e10176b8c8080800b124c002401f8f8a0202002c48d092e003c06c805d00e2013409880f101a202bc05080052956014c00c805705f2022c047801f0165017624b800f026203c4068800500ba021c029405d808e036402e80990091017606c8435012251d4354829300ba046a043c047026203c400291e717c6561c02484e7068a02c408d4081886a4c6a03ac4ff0132506cb40908080cf15ac2068a92800b019c002406f8912045a02dc04304a65602002c06f091a03c424b848d0196036402d8005008601d417c809f05be010c02f83cb0086045408680dd003f10d414b805d238a4ccc00f80a90a12141c20484030b5216849e34075810e016c024805300ea046c0d387d880eb10d4040807501c9021e06c805b000a00a421a8777016a020627f80ed26d5016e2468005017e032c02d849300e101ce08781a32bd24ed4b47405b85be010c007805b010e017cac6807301b5016e17c8029086a010c3bb8081012e024c02d858101665634039c0730245024e16f80bb00be024a04bc029014654040d381cd01721ef2049d58d02460a6c049405b805210d40219525020a130c38a843d107220c441d88a9235220f418987b9012e54b4a5a94db057e0b84277863300b618da040c2df0102563406340bf891a003c4348052800b1234002407f8146053c0cb8120800b001402b40738812040a002c00500df1234068402b892e0362002c48d0926029c007800501e2032c249802b0032011a015c497005500ee28281970c4100ae015806f00e6026403f402b805a01340158297003e00ec20382ab024500ee026829726c200ec05487bd0492166c3fc822503f65032015c0bf01ce1874997400581e2032c002802b00a60ddc0454005801e5634091800500e2056c24b805301b2017c19c856b0165031e0918613009a017c063801e81a7068cb4140a790d2003a04fc3cb01c1024e02e825f013d021e069808705f202fa02ec61d057604da027c381012500ee14b9580803b047401d817b014e0cac02e8ce501c60c6c00e8a130d96080c0274033880e0aec01940998576068c27f809926621ef2049c2bb0126235a09bc50b0aaa50aa010c0210131035606a8222807b00f42ea4133881a26a2097c123052a02aa081c297003d03ee0818c8501f60d84099812f1c3222843fb838882673efc04a812f9a56048a04ec25509160272025c6170586101c14d876f2596565c40288030346068492191a910fa18ccb888279238e0f3413985a1009656bc94285d6824b049404c412b891238c2041c3f12bfa1b3c23792990fbe00e409784e50556083410a84bd031e020c24580f906760f141c6814a82531f7cafe83f108de08548f9808282270b244f8411185ae27c200bc26b0cde16ec66d963d079e) (ReplayFast.packedGroup 6 0x45ec6df8407005f094c021829505c9009e7d5917f017636fa012c01f003a165c013802510d2072c048802f000a433406e908905ae1474203807d12e2442c16682af11fa1f7c0778d9e805f009c00e859710d200bc01f802b010a42c201fc01d003221a4aed90af0912029c859402f8032576c00e8869003e072c2888091057600fc015829701060b5c2448127005e23f4022805b172e3702022cfa9021e36f201fc0192bb600744168019007e122402290e72b3a4352022c01f00320a5403b913722724bec17d85c6807f123400c402f8056007c86a807d2271009eac3801c804b00742cb88692b0e00940488439000a0b5c00f851109c6009c15d8975019213347d680991ef9009e21a801f003242c403a8044804b024421c8005003a006443482d70b2e007c0e58511055e02743ef84e3024e009485993df1b0a0194089402588721444271801d055e1f7c048800510d20b5c15d80251b26356414a84cd15d1009615d801f0396007415787df024e10e428884e30122001443482d7008603b47be8295004a3eb417d8fa8804b0074157801f003216ec012866d2a51009615d8407052a0b94572824928c9007e00c801d003e0094013906720ca19b42dd9476804f006401f95db003a00940178027201e013601b9240804f0094013802f221610d400e91f50a2203247d584e30c960244282815701460b24a1290e501fa030201fc01d004a007c41640278032123400e802523e245fa012c01f003a00ac012802722fa00fc28284ff202202248bb403f803a00ac01f8dc12af618a400e801923ea034c01590e7009a00e4920848b20220c548bb404d8c5200748fa80d30056439c0b0851101ba138c266891502ce03aa01fc629003a00648fa80d3005614443ef929918ba51742398293029a05fc8089183007e122c1bc9177025a0372013c01d2af600940138055009a016400f801d003214446c990e30fbe1224a2e829321aa00fc1b6405985860b7c30b802b01224c8c3de881b05ae23ca026c055004e007400c80250a0a13fc02693230f7a1f0c921880b116a47bc052404d809a31740448dba80ab009c70c88a110fa09cc45391d10e4e0b0c30b801d0032009401b928d2482053404d8095009b122c8054027803a0094434957b2cb200dc92080951f95009600e8059004a410c31480db003e419400c801d004e35f499181af0f7a14149218fbf1c32165c81c4027806e144494c847304e2037cabd814d236a041c81c906b012a4c547df88a52b0e1f2c41a80c31ec1009600f80cf20c9007e00e80250c52009c00f80db10d2006c816401f80aa007c00e802b01ba00e4123924101e9007e00e804d25a6495c41f82c324860174393801f2cb1017630b91ef0c65015600e91f5009a00ac314805501a6017494c8c5d02fe40441c290e680bb00740158dc110d201ba02ac0e725a5009e012802b003a015401391f500ba44e47c890f30c2e16941b4932b0e4e0a4c03690d480df00748fa802b0b4a00a417c90b31eda5c4c16082932cb201b60bf808c804f009c00c405d8912006202ac0250032009c00e803900324904a0184891fe2025486a4025803a47c4012808b0031009600e8025009a00bc83391f51f5601c48858039048e4904872900f014621a457990b0804b00bc0124041a3ea0162017d1f1003900969478018803f55ec00ec0251c4a01ec73d81a309fe007400f8e810032038c01740258032122c0128e4f086a007400f8e811cfe185c00c8e7b2616228402a8e7d008234cc239945d1d06496405f97028083010472e8e7b00aa39f400e801f1d0239fc30b80251c9e10d4985883101021ffc27f8019035e4dac71a8df90cf609acb6d8e4505320b2404a80e3051a383c0c986ba808339ec02a8e7d003a007c7408e7f004a393c27f801908ce017469981af1c6a5b94020405d80aa07c473e4055803a007c7408e7f0c2e0094727843509fe206c41f930b106200648eb85a52ae234cc45f8e5d08d237e2012c01d003e3a0473f861700320094699846f09161224afe8e7b1cba166c27f85952bae22bc45092591d065b94a2e8e351cfa0b0c9f340258032007473f801f1d0201ec73d84ff00aa009423684611cfa4dcc72e40559cf63a0430b85831d061d340728e3500aa39f4054802e80ab39ec74080419d061d3433d80ae804b12cc2448e5d26e6165473e87bd0cf64c8c71a401f805639fa00ec019091a006408f80251c6a007c27f8e8100320ab400e8e7d0a42576c1e88e4f03923a0a00ec0251c6a007c0208e810032007402a8e4e803b38d400c8511087201846998489003a39740ef8df8803f007c02e405587620bf4699925d1cb9007e00c806d1d0639140208e8100de34cc99187bf1082007c72780cf00aa39f200fce81003e4c8a037d45d091239f41408e5c80db010427f8e810e9a158c02e8e450e3e1dd447688eb250e46a44269323297a34cc70782330a4a584c6fc405d804a38d2020ce810082009400c8e351c4a393cb7895db05fa1f0c73e8e5d116a5aea020c02500823894b78801f8c46007a020c4ff0032386c0d180e30255009601280c71d01009600c862300f639ec27f80411a664c4c0128e4f086a017471296e900da3a0a012c0250031010603d8e7b09fe2fec32580190a2201bc06b9395008238940d180e281af0064037807b1cf6)) (q (ReplayFast.packedGroup 6 0x3bb2005c005091e0026001864b007900167948003800a004c001800b002600140018037001200ac8b8800d21be003c6dc93230f7e1ecc69593091f4d003e0028003001a00bc86f400d800600dc004802b000a45c4024876f0155000e0098009000a024400a8007003656340e585e5002e0b7c006812300960344a5b8002801b005c16f8091000a005400380132b1a006c00680090c52003c00c87df2ac6122423996170526004424581070062438200cc013002a003c00b8091000a001cac682c30012003400e93230f86202c9658018803b005c00980150036179400280912b1a001c0048d930096367a00cc48b21c1005e006805501b10056004802b018a02c4006c0090056003400991f50a82024400c86a9003a40440348015002e010cac6804f21cd00760068013003251d4149802523ea150404886a900d2005400b8009000a003c00380272b1a433400e8fd88033003400991f5002a005c2a08009005600148b8906100be0b0c3e1880b1a564b2c86f4017801a00143568013030e005c9a28052802f004c00680050d5a00542a08009005602448fa886900821aa485995e91f96003c3e2850b0046422200ac00d000a00543568013030e21a494c8d84802b005400680090056001400991f5002e36e48b890610fbe4a640d18293030a009c86f4017802e004c004802b2516003c6e040178026001405a804900ae4adc00d4015801a15040048005002600d400a8093004100560068013001200ac00291f5002a4a642448187030a44c48b890610ede437a00ac013001a1504004802b000a02446dc8d9f1b8200ec35480b7050500360098025003e005cab180150072003c6cf8013004a007c01c800f002a21a40069088801f576c00d400d8072006400a8025001a007c00b8063001e00cc8664039802a0094006801f002e018c00988692ac60064004802b221a42cc6e090e7007249ec0199068802b004c00f8025001a15f400b806308720052019c40702b600ca011c0b30011005e02a8025003e00342be80130a82002401580050122005c003801b2542068c33b81c105ae12cc02284730141005e012800900564044070850b003e004c00c8009005618a403f80db23fa4ae406e80971b8100360098869000a024401180070046007c00980172b1a003200bc1a3007e007c0098019216a15ac00b92991b0a0754085958d0159005e00480170032008c30b84352cee007c00981751f95008e01f80090c52036c00f80132b1a002401587d32166068c9a48008802f00fc00f8013001200ac31480552b1a10c400b80232306036c85986810265005e00f80132b1a015401280050122006c00395db211200360d18009002e003412b405590d2004a00bc5e3002d008e01f801f004a004c2a080090056024402a87df25321224ab184732b3205340e081090046412c84980bd01724492011c03f003e004c004802b0c52008c8c180db00ce42ca02ac03f0032002401586291b82460c06d8073216500fe00992a1003d00ee004802b000a02440038dc0803f007c01bc00900560014048800722e1007e0098869003d00ce0d1810f259a57a200fc009005600148b880130032002400290ab2de20b0c3e1801f10164024965859721bd00be17f8012804f101c00b4025804a004c2a08009000a00dc04f4003801200ac314800301a100960e58021800a024400380b4803f028c15c4013801200ac002809100263a0200cc0051f4e37e4065801910d24a84ac6801f00123e1c00d8f611eda3df42f2804a803f002431495db0036034a00ec50b035d0066004802b1f59005e1619596801f02440028006801b5bc4161800c80130024078800f010e00140488037055e4e6c0a680b50092001c035958d28ea562c00b81230196046c05181970122021c16b8381026a1f743e08019006603a200cc0910249002600491f10031006e00280910002001a00cd28f001221a400290b122de4a84ac6807920cd00363e088810f8622d43a6856b03465d1c97f4009800a0244009848d1d01001600f8019003a21a4012800d001234ac00d800500423f947e58d6b1fb20184991815f080e01f480687bd0f86403c33685bb104a202c1579529011e1c5414a824901a90086002801f003a21a400d800d004242246c28435008600ea010c01f000a0b0c31180f2800b007400c80091a560034002802510d2007c859901121ce084c058401b803a0024695800d000a0094434801f01220b5c00d90b3202200cc873401b803a006443480091a5647c40069299029a1f7c1498489004a007c31182c9002214140cb802080233f947e58fd91fe2403c5f3804a8013009400f81cb003a14441f1800d0a22138c0028025003a21a400f81cb0122049c00d80091fca3d3c7e58d6b019a043c16181108013006c00f801d10d2065c008800900865c6c0818d848023007c00d933b002200ea00dc00d000a009400f80dd1f5a37041259010801b006424685110032007400f81cb004a00bc8f895db10d202442448083004e00fc006900d1fe2006c7e5404585862a3a01fc01f1f5a37049f49010805f00748f8801f003a21a4012803f005600bc7e5800d216500be00f8025003a00646958129007e011401595db080e01f46e0802f22f90116015801f21ce00347ec403f803e007400c8869025234acaed90b121ca) (q (ReplayFast.packedGroup 4 0x48f8800e80030024003800b001a165c0008017003e00dc0148435000a000c30b8011021e133401c40119a560092006c0050002004400695db00321bbc244802e801b21a400695db1a5600c4019934b0912006a008c00b10d2420443480050006185c14c926909160072006c8690069002e002800301320082002c02b009a0014003c86900190016abd80210006386445083dd006d000e003800510d256340068021251a05d495680368003004c00587df052652dc000851102520bfc0418c5d00050006000800680171f7c14986170076002c0168011003e4cac0124011802200b601d800b253206140b68869003e008401b800d086a3ef2008c013091600f401d800b005a00ac00f80250022500c0238020807b166c00984890fbe00b40e582a1007a006400686ef005d00ee00992990a22061c0ba8007091600ea01ec47304e2037c8d591b501f20dbc9dd403b8c2e007c0128011006e10d4b3b40018002002a01cc50527de4eba001c00305a500de0018ec2806b000c6a0403380063a82018c0031de500be0018f188057000c76c402780063782012c0031d55008e0018f308043000c77e401f80063c2200ec0031de1006e0018ee88033000c79640178006351a00ac49b000600f2009c00300a100460018f2a801f000c797400d8006) (ReplayFast.packedGroup 0 0x1002a123c000c001091a004a000c0270046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35070 : (runProg 6 (evenMask 217) (s35070,get4 s35070 0) p35070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h72 h82 h85 h103 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7373,(R u1 Z3 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z5072,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1606,(R Z6078 u6 6),Z1606,Z1606⟩,⟨Z2686,(R Z6915 u6 6),Z2686,Z2686⟩⟩,⟨⟨Z191,Z3754,(R (R Z7636 u44 44) u108 108),Z191⟩,⟨(R u21 Z1051 21),Z5192,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1882 37),Z6311,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2907,(R (R (R Z7020 u6 6) u44 44) u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4740 u8 8) u72 72),Z7743,(R u91 Z555 91)⟩,⟨Z1249,(R Z5470 u36 36),Z1249,Z1249⟩,⟨(R u37 Z2281 37),(R (R Z6636 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3110 57),Z7124,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z712,(R (R Z4824 u8 8) u72 72),(R (R Z7831 u44 44) u108 108),Z712⟩,⟨(R u21 Z1455 21),(R (R Z5779 u36 36) u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2477,Z6791,Z2477,Z2477⟩,⟨Z3299,Z7246,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7392,(R u65 Z31 65)⟩,⟨(R u82 Z930 82),Z5097,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1648,Z6102,Z1648,Z1648⟩,⟨(R u37 Z2714 37),(R Z6937 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3810,(R (R Z7660 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R u82 Z1133 82),Z5327,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z6463,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2940 121),Z7041,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,(R (R Z4766 u8 8) u72 72),Z7764,Z605⟩,⟨(R Z1329 u18 18),Z5540,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2345,Z6702,Z2345,Z2345⟩,⟨Z3175,Z7144,Z3175,Z3175⟩⟩,⟨⟨Z732,(R (R (R Z4849 u8 8) u36 36) u72 72),Z732,Z732⟩,⟨Z1507,(R Z5954 u6 6),Z1507,Z1507⟩,⟨Z2547,Z6842,Z2547,Z2547⟩,⟨Z3316,Z7268,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7444,Z88⟩,⟨(R u91 Z979 91),Z5132,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),Z6146,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z6982 u6 6),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z481,Z3839,Z7679,Z481⟩,⟨Z1156,Z5361,Z1156,Z1156⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6505 u44 44) u108 108),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2973 121),Z7060,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,(R (R Z4784 u8 8) u72 72),Z7785,Z647⟩,⟨(R u91 Z1382 91),(R Z5612 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,Z6736,Z2382,Z2382⟩,⟨Z3206,Z7167,Z3206,Z3206⟩⟩,⟨⟨Z772,(R (R Z4876 u8 8) u72 72),Z772,Z772⟩,⟨Z1537,Z6016,Z1537,Z1537⟩,⟨(R u82 Z2585 82),(R (R Z6867 u44 44) u108 108),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3386,Z7305,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R (R Z7468 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u82 Z1018 82),Z5171,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1845,Z6224,Z1845,Z1845⟩,⟨Z2891,(R Z7004 u6 6),Z2891,Z2891⟩⟩,⟨⟨Z507,Z3876,(R (R Z7713 u44 44) u108 108),Z507⟩,⟨Z1202,Z5415,Z1202,Z1202⟩,⟨(R Z2164 u108 108),(R (R Z6574 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7079,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z690,(R (R Z4806 u8 8) u72 72),Z7811,Z690⟩,⟨(R u27 Z1400 27),(R Z5734 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,Z6762,Z2437,Z2437⟩,⟨Z3264,(R (R Z7195 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z807,(R (R (R Z4898 u8 8) u56 56) u72 72),Z807,Z807⟩,⟨(R u27 Z1564 27),(R Z6056 u6 6),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2645,(R (R (R Z6894 u6 6) u44 44) u108 108),Z2645,Z2645⟩,⟨Z3449,Z7353,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R (R Z7377 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u82 Z913 82),Z5082,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1621,(R Z6084 u6 6),Z1621,Z1621⟩,⟨Z2692,(R Z6922 u6 6),Z2692,Z2692⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3763,(R (R Z7645 u44 44) u108 108),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5215,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z6321 u44 44) u108 108),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2911,(R Z7024 u6 6),Z2911,Z2911⟩⟩,⟨⟨Z566,(R (R Z4751 u8 8) u72 72),(R (R Z7749 u44 44) u108 108),Z566⟩,⟨(R Z1253 u72 72),Z5501,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2290 37),(R (R Z6645 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R (R Z7130 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z716,(R (R Z4831 u8 8) u72 72),Z7835,Z716⟩,⟨Z1483,(R (R Z5785 u36 36) u56 56),Z1483,Z1483⟩,⟨Z2485,Z6824,Z2485,Z2485⟩,⟨Z3304,Z7251,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7425,(R u1 Z39 1)⟩,⟨(R u82 Z934 82),Z5101,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1652,Z6110,Z1652,Z1652⟩,⟨Z2753,(R Z6941 u6 6),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3816,Z7665,(R u65 Z437 65)⟩,⟨Z1137,Z5335,Z1137,Z1137⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6471,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),Z7045,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4771 u8 8) u72 72),Z7770,(R Z614 u108 108)⟩,⟨(R u82 Z1347 82),Z5552,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2353 u38 38),(R Z6713 u6 6),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3180,(R (R Z7152 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z742,(R (R (R Z4855 u8 8) u56 56) u72 72),Z742,Z742⟩,⟨Z1511,Z5963,Z1511,Z1511⟩,⟨Z2558,Z6846,Z2558,Z2558⟩,⟨Z3327,(R (R Z7274 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,Z7450,(R u1 Z99 1)⟩,⟨Z989,(R Z5144 u56 56),Z989,Z989⟩,⟨(R Z1762 u97 97),Z6158,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z6988 u6 6),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z485,Z3858,Z7685,Z485⟩,⟨(R u21 Z1164 21),Z5372,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2126,Z6510,Z2126,Z2126⟩,⟨(R u121 Z2977 121),Z7064,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4788 u8 8) u72 72),(R (R Z7797 u44 44) u108 108),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),(R Z5659 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,Z6742,Z2388,Z2388⟩,⟨Z3210,Z7178,Z3210,Z3210⟩⟩,⟨⟨Z776,(R (R Z4883 u8 8) u72 72),Z776,Z776⟩,⟨Z1542,Z6026,Z1542,Z1542⟩,⟨Z2594,Z6875,Z2594,Z2594⟩,⟨Z3413,Z7335,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3719,(R (R Z7472 u44 44) u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1027 82),Z5176,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1851,Z6256,Z1851,Z1851⟩,⟨Z2895,(R Z7008 u6 6),Z2895,Z2895⟩⟩,⟨⟨Z511,Z3883,(R (R Z7717 u44 44) u108 108),Z511⟩,⟨(R (R Z1225 u8 8) u56 56),Z5422,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2168,Z6582,Z2168,Z2168⟩,⟨(R Z3073 u44 44),Z7109,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z700,(R (R Z4810 u8 8) u72 72),Z7815,Z700⟩,⟨(R u27 Z1404 27),(R Z5748 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2444,Z6771,Z2444,Z2444⟩,⟨Z3270,Z7228,Z3270,Z3270⟩⟩,⟨⟨Z815,(R (R Z4902 u8 8) u72 72),Z815,Z815⟩,⟨(R u27 Z1571 27),(R Z6060 u6 6),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2651,(R Z6898 u6 6),Z2651,Z2651⟩,⟨Z3470,Z7357,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R (R Z7381 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u82 Z920 82),Z5088,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1631,(R Z6089 u6 6),Z1631,Z1631⟩,⟨Z2697,(R Z6926 u6 6),Z2697,Z2697⟩⟩,⟨⟨Z300,Z3783,Z7649,Z300⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5248 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6342,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2931 121),(R Z7029 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z582,(R (R Z4756 u8 8) u72 72),Z7754,Z582⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5518,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,Z6658,Z2329,Z2329⟩,⟨(R u121 Z3144 121),Z7134,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z723,(R (R Z4840 u8 8) u72 72),Z7840,Z723⟩,⟨(R Z1499 u85 85),(R Z5847 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2493 57),Z6829,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3308,(R (R Z7258 u44 44) u108 108),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3632,Z7429,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u27 Z947 27),Z5109,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1656,Z6124,Z1656,Z1656⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6973 u6 6),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z455,Z3821,(R (R Z7670 u44 44) u108 108),Z455⟩,⟨Z1141,Z5340,Z1141,Z1141⟩,⟨Z2054,Z6481,Z2054,Z2054⟩,⟨(R u57 Z2948 57),Z7049,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,(R (R Z4775 u8 8) u72 72),(R (R Z7776 u44 44) u108 108),Z618⟩,⟨Z1356,Z5580,Z1356,Z1356⟩,⟨Z2368,(R Z6722 u6 6),Z2368,Z2368⟩,⟨Z3192,(R (R Z7156 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z753,(R (R (R Z4863 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨Z1517,Z5990,Z1517,Z1517⟩,⟨(R u82 Z2571 82),(R (R Z6856 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3352,Z7281,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,Z7458,(R u65 Z115 65)⟩,⟨Z1007,(R Z5152 u36 36),Z1007,Z1007⟩,⟨(R (R Z1787 u36 36) u39 39),Z6170,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z6995 u6 6),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z496,Z3862,Z7695,Z496⟩,⟨Z1183,(R Z5379 u36 36),Z1183,Z1183⟩,⟨Z2137,Z6538,Z2137,Z2137⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z674,(R (R Z4796 u8 8) u72 72),(R (R Z7801 u44 44) u108 108),Z674⟩,⟨(R u91 Z1391 91),Z5674,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2395,Z6747,Z2395,Z2395⟩,⟨Z3233,Z7182,Z3233,Z3233⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4887 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1547,(R Z6034 u6 6),Z1547,Z1547⟩,⟨Z2606,(R Z6884 u6 6),Z2606,Z2606⟩,⟨Z3430,Z7339,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z176,Z3742,Z7477,Z176⟩,⟨(R u82 Z1031 82),Z5181,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨Z2899,(R Z7012 u6 6),Z2899,Z2899⟩⟩,⟨⟨(R u27 Z532 27),(R (R Z3975 u8 8) u72 72),Z7730,(R u27 Z532 27)⟩,⟨Z1231,Z5431,Z1231,Z1231⟩,⟨Z2188,(R (R Z6601 u44 44) u108 108),Z2188,Z2188⟩,⟨Z3089,Z7113,Z3089,Z3089⟩⟩,⟨⟨Z704,(R (R Z4815 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),Z704⟩,⟨(R u91 Z1424 91),(R Z5755 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,Z6775,Z2451,Z2451⟩,⟨Z3277,Z7233,Z3277,Z3277⟩⟩,⟨⟨(R Z825 u72 72),Z4970,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),(R Z6066 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2674,(R Z6905 u6 6),Z2674,Z2674⟩,⟨Z3509,(R (R Z7363 u44 44) u108 108),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7385,(R u65 Z21 65)⟩,⟨(R u82 Z925 82),(R Z5092 u36 36),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1642,(R Z6094 u6 6),Z1642,Z1642⟩,⟨(R u37 Z2706 37),(R Z6930 u6 6),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3789,Z7654,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1104 21),Z5297,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6455,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2935 121),(R Z7033 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z593,(R (R Z4762 u8 8) u72 72),Z7759,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5530,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2336,Z6688,Z2336,Z2336⟩,⟨Z3167,(R (R Z7138 u44 44) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z727,(R (R (R Z4845 u8 8) u56 56) u72 72),Z727,Z727⟩,⟨Z1503,(R Z5857 u56 56),Z1503,Z1503⟩,⟨(R (R Z2537 u97 97) u117 117),Z6835,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3312,Z7263,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7437 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),Z5127,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2790,(R Z6977 u6 6),Z2790,Z2790⟩⟩,⟨⟨Z472,Z3830,Z7674,Z472⟩,⟨(R u21 Z1150 21),Z5352,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u57 Z2076 57),Z6487,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2952 57),Z7056,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R Z4780 u8 8) u56 56) u72 72),(R (R Z7780 u44 44) u108 108),(R Z642 u5 5)⟩,⟨(R u91 Z1378 91),(R Z5604 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z6728 u6 6),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3200,Z7160,Z3200,Z3200⟩⟩,⟨⟨Z761,(R (R (R Z4867 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨Z1526,Z6005,Z1526,Z1526⟩,⟨Z2579,(R (R Z6863 u44 44) u108 108),Z2579,Z2579⟩,⟨Z3359,Z7288,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3694,Z7464,(R u65 Z125 65)⟩,⟨(R Z1012 u18 18),Z5159,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1799,(R (R Z6206 u44 44) u108 108),Z1799,Z1799⟩,⟨Z2887,(R Z7000 u6 6),Z2887,Z2887⟩⟩,⟨⟨Z500,Z3868,Z7701,Z500⟩,⟨(R Z1198 u85 85),(R Z5404 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2152,Z6547,Z2152,Z2152⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7075 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z681,(R (R Z4801 u8 8) u72 72),Z7806,Z681⟩,⟨(R u27 Z1396 27),(R Z5703 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2406 u39 39),(R (R Z6757 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3259,Z7191,Z3259,Z3259⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1553,(R Z6042 u6 6),Z1553,Z1553⟩,⟨Z2623,(R Z6890 u6 6),Z2623,Z2623⟩,⟨Z3441,(R (R Z7346 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z187,Z3747,Z7482,Z187⟩,⟨Z1035,(R Z5187 u56 56),Z1035,Z1035⟩,⟨Z1867,Z6286,Z1867,Z1867⟩,⟨Z2903,(R (R (R Z7016 u6 6) u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨(R u91 Z546 91),(R Z4659 u56 56),Z7737,(R u91 Z546 91)⟩,⟨Z1240,(R Z5464 u36 36),Z1240,Z1240⟩,⟨(R Z2220 u108 108),Z6605,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3101 u108 108),Z7118,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z708,(R (R Z4820 u8 8) u72 72),(R (R Z7826 u44 44) u108 108),Z708⟩,⟨(R u91 Z1428 91),(R (R Z5770 u36 36) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2465,Z6784,Z2465,Z2465⟩,⟨Z3293,Z7238,Z3293,Z3293⟩⟩,⟨⟨(R Z829 u72 72),Z5065,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),(R (R (R Z6073 u6 6) u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2680,(R (R (R Z6910 u6 6) u44 44) u108 108),Z2680,Z2680⟩,⟨Z3519,Z7368,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7374,(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z5073,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1615,(R Z6080 u6 6),Z1615,Z1615⟩,⟨Z2687,(R Z6917 u6 6),Z2687,Z2687⟩⟩,⟨⟨(R Z192 u72 72),Z3756,Z7641,(R Z192 u72 72)⟩,⟨(R u21 Z1055 21),Z5199,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1883 37),Z6314,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2908,(R (R (R Z7021 u6 6) u44 44) u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4741 u8 8) u36 36) u72 72),Z7745,(R u91 Z557 91)⟩,⟨(R Z1250 u72 72),Z5481,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2284 37),(R (R Z6638 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3111 57),Z7126,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z713,(R (R Z4825 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),Z713⟩,⟨(R u21 Z1456 21),(R Z5780 u36 36),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2481,Z6819,Z2481,Z2481⟩,⟨Z3301,Z7248,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3596,Z7393,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u82 Z931 82),(R Z5098 u56 56),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1649,Z6103,Z1649,Z1649⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6938 u6 6),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3811,Z7661,(R u1 Z411 1)⟩,⟨(R u82 Z1134 82),Z5329,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z6466 u44 44) u108 108),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2941 121),Z7042,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,(R (R Z4767 u8 8) u72 72),Z7766,Z608⟩,⟨Z1330,(R Z5545 u36 36),Z1330,Z1330⟩,⟨Z2348,Z6704,Z2348,Z2348⟩,⟨Z3176,(R (R Z7145 u44 44) u108 108),Z3176,Z3176⟩⟩,⟨⟨Z733,(R (R Z4850 u8 8) u72 72),Z733,Z733⟩,⟨Z1508,Z5958,Z1508,Z1508⟩,⟨Z2552,Z6843,Z2552,Z2552⟩,⟨Z3317,Z7269,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R (R Z7446 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z5135,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,Z6147,Z1752,Z1752⟩,⟨(R Z2801 u117 117),(R Z6983 u6 6),(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨Z482,Z3840,Z7680,Z482⟩,⟨Z1158,(R Z5369 u56 56),Z1158,Z1158⟩,⟨Z2117,(R (R Z6506 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4785 u8 8) u72 72),Z7791,(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z5613 u36 36) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2383,Z6737,Z2383,Z2383⟩,⟨Z3207,Z7168,Z3207,Z3207⟩⟩,⟨⟨Z773,(R (R Z4878 u8 8) u72 72),Z773,Z773⟩,⟨Z1538,Z6018,Z1538,Z1538⟩,⟨(R u82 Z2586 82),Z6869,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3388,Z7332,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z139,Z3713,(R (R Z7469 u44 44) u108 108),Z139⟩,⟨Z1021,Z5172,Z1021,Z1021⟩,⟨Z1847,Z6226,Z1847,Z1847⟩,⟨Z2892,(R Z7005 u6 6),Z2892,Z2892⟩⟩,⟨⟨Z508,Z3879,(R (R Z7714 u44 44) u108 108),Z508⟩,⟨Z1206,Z5417,Z1206,Z1206⟩,⟨(R Z2165 u108 108),Z6577,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7080,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z694,(R (R Z4807 u8 8) u72 72),Z7812,Z694⟩,⟨(R u27 Z1401 27),Z5737,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z6767,Z2438,Z2438⟩,⟨Z3265,Z7196,Z3265,Z3265⟩⟩,⟨⟨Z809,(R (R (R Z4899 u8 8) u56 56) u72 72),Z809,Z809⟩,⟨(R u27 Z1565 27),(R Z6057 u6 6),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2646,(R Z6895 u6 6),Z2646,Z2646⟩,⟨Z3456,Z7354,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R (R Z7378 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u82 Z914 82),(R Z5084 u56 56),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1622,(R Z6085 u6 6),Z1622,Z1622⟩,⟨Z2693,(R Z6923 u6 6),Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3775,Z7646,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5221,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z6322 u44 44) u108 108),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u57 Z2926 57),(R Z7026 u6 6),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z567,(R (R Z4752 u8 8) u72 72),(R (R Z7751 u44 44) u108 108),Z567⟩,⟨Z1254,(R Z5504 u56 56),Z1254,Z1254⟩,⟨(R u37 Z2291 37),(R (R Z6646 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3123 57),Z7131,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z717,(R (R (R Z4834 u8 8) u56 56) u72 72),Z7836,Z717⟩,⟨(R Z1494 u85 85),(R Z5819 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2486 u108 108),Z6825,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3305,Z7252,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7426,(R u1 Z44 1)⟩,⟨(R u82 Z935 82),Z5103,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1653,Z6121,Z1653,Z1653⟩,⟨Z2758,(R Z6942 u6 6),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z441 65),Z3817,(R (R Z7667 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u82 Z1138 82),Z5337,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u103 Z2042 103),Z6472,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u121 Z2945 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4772 u8 8) u72 72),Z7771,(R Z615 u108 108)⟩,⟨(R u82 Z1350 82),Z5572,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2354 u38 38),(R Z6716 u6 6),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3181,(R (R Z7153 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z747,(R (R Z4857 u8 8) u72 72),Z747,Z747⟩,⟨Z1512,Z5966,Z1512,Z1512⟩,⟨(R Z2563 u18 18),Z6848,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3339,(R (R Z7275 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,Z7451,(R u1 Z100 1)⟩,⟨Z995,(R Z5148 u36 36),Z995,Z995⟩,⟨(R (R Z1763 u97 97) u102 102),Z6162,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2806,(R Z6992 u6 6),Z2806,Z2806⟩⟩,⟨⟨Z486,Z3859,Z7688,Z486⟩,⟨Z1180,(R Z5376 u36 36),Z1180,Z1180⟩,⟨Z2134,Z6518,Z2134,Z2134⟩,⟨(R u121 Z2978 121),Z7065,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z7798 u44 44) u108 108),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),Z5660,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,Z6744,Z2389,Z2389⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩,⟨⟨Z777,(R (R Z4884 u8 8) u72 72),Z777,Z777⟩,⟨Z1543,(R Z6029 u6 6),Z1543,Z1543⟩,⟨Z2595,Z6876,Z2595,Z2595⟩,⟨Z3415,(R (R Z7336 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3721,(R (R Z7473 u44 44) u108 108),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1028 82),Z5177,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1854,Z6258,Z1854,Z1854⟩,⟨Z2896,(R (R (R Z7009 u6 6) u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u27 Z518 27),Z3887,Z7719,(R u27 Z518 27)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5426,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2169 u108 108),Z6586,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z3074,Z7110,Z3074,Z3074⟩⟩,⟨⟨Z701,(R (R Z4811 u8 8) u72 72),(R (R Z7818 u44 44) u108 108),Z701⟩,⟨(R u91 Z1421 91),(R Z5749 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,(R (R Z6772 u44 44) u108 108),Z2445,Z2445⟩,⟨Z3271,Z7229,Z3271,Z3271⟩⟩,⟨⟨Z816,(R (R Z4903 u8 8) u72 72),Z816,Z816⟩,⟨(R u27 Z1572 27),(R Z6062 u6 6),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2656,(R Z6899 u6 6),Z2656,Z2656⟩,⟨Z3472,Z7359,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R (R Z7382 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u82 Z921 82),Z5089,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1635,(R Z6090 u6 6),Z1635,Z1635⟩,⟨Z2698,(R Z6927 u6 6),Z2698,Z2698⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3784,Z7650,(R (R Z321 u5 5) u8 8)⟩,⟨Z1095,Z5261,Z1095,Z1095⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6450,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2932 121),(R Z7030 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4758 u8 8) u36 36) u72 72),Z7756,(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5519,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2330,Z6666,Z2330,Z2330⟩,⟨(R (R Z3155 u109 109) u117 117),Z7135,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z724,(R (R Z4842 u8 8) u72 72),Z7843,Z724⟩,⟨Z1500,(R Z5848 u56 56),Z1500,Z1500⟩,⟨(R u57 Z2497 57),(R (R Z6832 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3309,Z7259,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7430,(R u65 Z65 65)⟩,⟨(R u27 Z954 27),Z5113,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1658,Z6126,Z1658,Z1658⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6974 u6 6),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z459,Z3823,(R (R Z7671 u44 44) u108 108),Z459⟩,⟨(R Z1145 u85 85),Z5341,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6482,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u57 Z2949 57),Z7050,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,(R (R Z4776 u8 8) u72 72),(R (R Z7777 u44 44) u108 108),Z621⟩,⟨(R u27 Z1363 27),Z5584,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2371,(R (R (R Z6724 u6 6) u44 44) u108 108),Z2371,Z2371⟩,⟨Z3196,(R (R Z7157 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z754,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z754,Z754⟩,⟨Z1520,Z5994,Z1520,Z1520⟩,⟨(R u82 Z2574 82),Z6857,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3353,Z7284,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R (R Z7461 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1008,(R (R Z5153 u36 36) u56 56),Z1008,Z1008⟩,⟨(R (R Z1788 u36 36) u39 39),Z6190,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z6996 u6 6),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z497,Z3863,Z7696,Z497⟩,⟨(R Z1195 u85 85),(R Z5386 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2140 u44 44),(R (R Z6542 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2982 121),Z7071,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z675,(R (R Z4797 u8 8) u72 72),(R (R Z7802 u44 44) u108 108),Z675⟩,⟨(R u91 Z1392 91),Z5675,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,Z6748,Z2398,Z2398⟩,⟨Z3234,Z7183,Z3234,Z3234⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4888 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1548,(R Z6038 u6 6),Z1548,Z1548⟩,⟨Z2613,(R Z6885 u6 6),Z2613,Z2613⟩,⟨Z3432,Z7340,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z177,Z3743,Z7478,Z177⟩,⟨Z1032,Z5182,Z1032,Z1032⟩,⟨Z1863,Z6271,Z1863,Z1863⟩,⟨Z2900,(R Z7013 u6 6),Z2900,Z2900⟩⟩,⟨⟨Z534,(R (R Z3995 u8 8) u72 72),(R (R Z7734 u44 44) u108 108),Z534⟩,⟨Z1234,Z5432,Z1234,Z1234⟩,⟨(R Z2193 u44 44),(R (R Z6602 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3096,Z7114,Z3096,Z3096⟩⟩,⟨⟨Z705,(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z7822 u44 44) u108 108),Z705⟩,⟨(R u91 Z1425 91),(R (R Z5757 u36 36) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z6776,Z2455,Z2455⟩,⟨Z3283,Z7234,Z3283,Z3283⟩⟩,⟨⟨Z826,Z5011,Z826,Z826⟩,⟨(R u91 Z1586 91),(R Z6067 u6 6),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2677,(R Z6906 u6 6),Z2677,Z2677⟩,⟨Z3512,Z7364,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,Z7386,(R u65 Z22 65)⟩,⟨(R u82 Z926 82),Z5093,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1643,(R Z6096 u6 6),Z1643,Z1643⟩,⟨(R u37 Z2708 37),(R Z6934 u6 6),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3791,Z7655,(R (R Z326 u5 5) u39 39)⟩,⟨Z1110,(R Z5303 u56 56),Z1110,Z1110⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6458,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2937 121),(R Z7034 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z596,(R (R Z4763 u8 8) u72 72),Z7760,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5531,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2339,Z6690,Z2339,Z2339⟩,⟨Z3172,Z7139,Z3172,Z3172⟩⟩,⟨⟨Z728,(R (R Z4846 u8 8) u72 72),Z728,Z728⟩,⟨Z1504,(R Z5863 u56 56),Z1504,Z1504⟩,⟨Z2541,Z6836,Z2541,Z2541⟩,⟨Z3313,(R (R Z7265 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3641,Z7438,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z971 91),(R Z5128 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6138,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2792,(R Z6978 u6 6),Z2792,Z2792⟩⟩,⟨⟨Z475,Z3833,Z7675,Z475⟩,⟨(R u21 Z1151 21),(R Z5353 u36 36),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2093 121),Z6494,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),Z7057,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4781 u8 8) u72 72),Z7782,(R Z643 u5 5)⟩,⟨(R u91 Z1379 91),Z5605,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2378 u109 109),(R Z6729 u6 6),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3201,Z7161,Z3201,Z3201⟩⟩,⟨⟨Z764,(R (R Z4869 u8 8) u72 72),Z764,Z764⟩,⟨Z1527,Z6006,Z1527,Z1527⟩,⟨(R u82 Z2580 82),(R (R Z6864 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3382,Z7290,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,Z7465,(R u65 Z126 65)⟩,⟨(R Z1013 u18 18),Z5162,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1801,Z6210,Z1801,Z1801⟩,⟨Z2888,(R Z7001 u6 6),Z2888,Z2888⟩⟩,⟨⟨Z501,Z3873,Z7703,Z501⟩,⟨Z1199,(R Z5408 u56 56),Z1199,Z1199⟩,⟨Z2160,Z6558,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7076,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z683,(R (R Z4802 u8 8) u72 72),Z7807,Z683⟩,⟨(R u27 Z1397 27),(R Z5708 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u103 Z2417 103),Z6758,(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3260,Z7192,Z3260,Z3260⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4895 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),(R Z6043 u6 6),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2641,(R Z6891 u6 6),Z2641,Z2641⟩,⟨Z3443,Z7347,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3749,Z7483,(R Z188 u72 72)⟩,⟨Z1040,(R Z5188 u56 56),Z1040,Z1040⟩,⟨(R Z1868 u108 108),Z6288,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2904,(R (R (R Z7017 u6 6) u44 44) u108 108),Z2904,Z2904⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4734 u8 8) u72 72),Z7739,(R u91 Z548 91)⟩,⟨Z1242,(R Z5466 u36 36),Z1242,Z1242⟩,⟨(R Z2221 u108 108),Z6607,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3102 u108 108),Z7119,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z709,(R (R Z4821 u8 8) u72 72),(R (R Z7827 u44 44) u108 108),Z709⟩,⟨(R u91 Z1429 91),(R Z5774 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2471,Z6785,Z2471,Z2471⟩,⟨Z3294,Z7239,Z3294,Z3294⟩⟩,⟨⟨Z830,Z5066,Z830,Z830⟩,⟨(R u91 Z1596 91),(R (R (R Z6074 u6 6) u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2681,(R Z6911 u6 6),Z2681,Z2681⟩,⟨Z3521,(R (R Z7370 u44 44) u108 108),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7375,(R u1 Z6 1)⟩,⟨(R u82 Z910 82),Z5076,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1618,(R Z6081 u6 6),Z1618,Z1618⟩,⟨Z2688,(R Z6920 u6 6),Z2688,Z2688⟩⟩,⟨⟨(R Z193 u72 72),Z3758,Z7643,(R Z193 u72 72)⟩,⟨(R u21 Z1057 21),(R Z5204 u56 56),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1885 37),Z6318,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2909,(R Z7022 u6 6),Z2909,Z2909⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4744 u8 8) u72 72),Z7746,(R u91 Z558 91)⟩,⟨(R Z1251 u72 72),Z5487,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2285 37),(R (R Z6640 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),Z7128,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z714,(R (R Z4826 u8 8) u72 72),Z7833,Z714⟩,⟨Z1470,(R (R Z5783 u36 36) u56 56),Z1470,Z1470⟩,⟨(R Z2482 u108 108),(R (R Z6822 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3302,Z7249,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z35,Z3599,Z7395,Z35⟩,⟨(R u82 Z932 82),Z5099,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1650,Z6105,Z1650,Z1650⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R Z6939 u6 6) u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3813,Z7662,(R u1 Z417 1)⟩,⟨Z1135,(R Z5330 u36 36),Z1135,Z1135⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z6469,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2942 121),Z7043,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z612,(R (R Z4768 u8 8) u72 72),Z7768,Z612⟩,⟨(R Z1331 u18 18),(R Z5546 u36 36),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2350 u38 38),Z6706,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3177,Z7146,Z3177,Z3177⟩⟩,⟨⟨Z738,(R (R Z4852 u8 8) u72 72),Z738,Z738⟩,⟨Z1509,Z5961,Z1509,Z1509⟩,⟨Z2553,Z6844,Z2553,Z2553⟩,⟨Z3319,Z7270,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7447,(R u1 Z90 1)⟩,⟨(R u91 Z982 91),Z5136,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6154,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R (R Z6985 u6 6) u44 44) u108 108),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨Z483,Z3841,Z7682,Z483⟩,⟨(R u21 Z1160 21),Z5370,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2122,(R (R Z6507 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u121 Z2975 121),Z7062,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4786 u8 8) u72 72),Z7792,(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),(R Z5634 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2385,Z6738,Z2385,Z2385⟩,⟨Z3208,Z7170,Z3208,Z3208⟩⟩,⟨⟨Z774,(R (R (R Z4879 u8 8) u56 56) u72 72),Z774,Z774⟩,⟨Z1539,Z6019,Z1539,Z1539⟩,⟨(R u82 Z2587 82),Z6871,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3390,Z7333,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R (R Z7470 u44 44) u108 108),Z141⟩,⟨Z1025,(R Z5174 u56 56),Z1025,Z1025⟩,⟨Z1848,Z6246,Z1848,Z1848⟩,⟨Z2893,(R Z7006 u6 6),Z2893,Z2893⟩⟩,⟨⟨Z509,Z3880,(R (R Z7715 u44 44) u108 108),Z509⟩,⟨(R Z1222 u8 8),Z5420,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2166 u108 108),Z6578,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7081,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z698,(R (R Z4808 u8 8) u72 72),Z7813,Z698⟩,⟨(R u27 Z1402 27),Z5746,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2439,Z6768,Z2439,Z2439⟩,⟨Z3267,Z7199,Z3267,Z3267⟩⟩,⟨⟨Z810,(R (R (R Z4900 u8 8) u56 56) u72 72),Z810,Z810⟩,⟨(R u27 Z1566 27),(R Z6058 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2647,(R Z6896 u6 6),Z2647,Z2647⟩,⟨Z3463,(R (R Z7355 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R (R Z7379 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u82 Z916 82),Z5086,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1626,(R Z6086 u6 6),Z1626,Z1626⟩,⟨Z2695,(R Z6924 u6 6),Z2695,Z2695⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3776,Z7647,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5230,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6329,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u57 Z2929 57),(R Z7027 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z570,(R (R Z4753 u8 8) u72 72),(R (R Z7752 u44 44) u108 108),Z570⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5509,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2294 37),(R (R Z6650 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3132 121),Z7132,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z718,(R (R Z4836 u8 8) u72 72),Z7837,Z718⟩,⟨(R Z1495 u85 85),(R Z5839 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2487 u108 108),Z6826,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3306,Z7254,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R (R Z7427 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),Z5104,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z6122,Z1654,Z1654⟩,⟨Z2771,(R Z6943 u6 6),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z443 65),Z3818,(R (R Z7668 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R u82 Z1139 82),Z5338,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u103 Z2043 103),Z6474,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨Z2946,Z7047,Z2946,Z2946⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4773 u8 8) u72 72),Z7772,(R Z616 u108 108)⟩,⟨(R u82 Z1351 82),Z5578,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2355 u38 38),(R Z6719 u6 6),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3183,(R (R Z7154 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z751,(R (R (R Z4861 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨Z1513,Z5982,Z1513,Z1513⟩,⟨(R Z2565 u18 18),(R (R Z6849 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3341,(R (R Z7276 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,Z7453,(R u1 Z101 1)⟩,⟨Z996,(R Z5150 u36 36),Z996,Z996⟩,⟨Z1765,Z6163,Z1765,Z1765⟩,⟨(R (R Z2827 u39 39) u56 56),(R Z6993 u6 6),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨Z488,Z3860,(R (R Z7690 u44 44) u108 108),Z488⟩,⟨Z1181,(R Z5377 u36 36),Z1181,Z1181⟩,⟨Z2135,Z6526,Z2135,Z2135⟩,⟨(R u121 Z2979 121),Z7066,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,(R (R Z4792 u8 8) u72 72),(R (R Z7799 u44 44) u108 108),Z671⟩,⟨(R u91 Z1389 91),Z5662,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,Z6745,Z2392,Z2392⟩,⟨Z3219,Z7180,Z3219,Z3219⟩⟩,⟨⟨Z783,(R (R (R Z4885 u8 8) u56 56) u72 72),Z783,Z783⟩,⟨Z1544,(R Z6030 u6 6),Z1544,Z1544⟩,⟨Z2597,Z6878,Z2597,Z2597⟩,⟨Z3417,Z7337,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3722,Z7474,(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1029 82),Z5178,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1856,(R (R Z6266 u44 44) u108 108),Z1856,Z1856⟩,⟨Z2897,(R Z7010 u6 6),Z2897,Z2897⟩⟩,⟨⟨(R u27 Z522 27),Z3888,Z7724,(R u27 Z522 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5428,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2170,Z6590,Z2170,Z2170⟩,⟨(R Z3075 u44 44),(R (R Z7111 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z702,(R (R Z4813 u8 8) u72 72),(R (R Z7819 u44 44) u108 108),Z702⟩,⟨(R u91 Z1422 91),Z5751,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,Z6773,Z2449,Z2449⟩,⟨Z3274,(R (R Z7231 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z822,Z4923,Z822,Z822⟩,⟨(R u91 Z1580 91),(R Z6064 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2662,(R Z6901 u6 6),Z2662,Z2662⟩,⟨Z3475,Z7360,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,Z7383,(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z922 82),Z5090,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1640,(R Z6091 u6 6),Z1640,Z1640⟩,⟨Z2699,(R Z6928 u6 6),Z2699,Z2699⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3786,Z7652,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1097 21),(R (R Z5273 u36 36) u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6453,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2933 121),(R Z7031 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4759 u8 8) u72 72),Z7757,(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5521,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2332,Z6667,Z2332,Z2332⟩,⟨Z3158,Z7136,Z3158,Z3158⟩⟩,⟨⟨Z725,(R (R Z4843 u8 8) u72 72),Z7849,Z725⟩,⟨Z1501,(R Z5849 u56 56),Z1501,Z1501⟩,⟨(R u121 Z2516 121),Z6833,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3310,Z7261,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7432,(R u65 Z66 65)⟩,⟨(R u91 Z964 91),Z5115,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6128,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2778 u38 38),(R (R (R Z6975 u6 6) u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z460,Z3824,(R (R Z7672 u44 44) u108 108),Z460⟩,⟨Z1148,(R Z5348 u56 56),Z1148,Z1148⟩,⟨(R u57 Z2067 57),Z6483,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),Z7051,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4777 u8 8) u72 72),(R (R Z7778 u44 44) u108 108),(R Z639 u5 5)⟩,⟨(R u27 Z1368 27),Z5587,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2374,(R Z6725 u6 6),Z2374,Z2374⟩,⟨Z3198,Z7158,Z3198,Z3198⟩⟩,⟨⟨Z755,(R (R (R Z4865 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨Z1521,Z5998,Z1521,Z1521⟩,⟨(R u82 Z2577 82),Z6859,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3355,Z7285,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,Z7462,(R u65 Z117 65)⟩,⟨Z1009,(R Z5154 u36 36),Z1009,Z1009⟩,⟨(R u103 Z1797 103),Z6194,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2854 u117 117),(R Z6998 u6 6),(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨Z498,Z3864,(R (R Z7698 u44 44) u108 108),Z498⟩,⟨(R Z1196 u85 85),(R Z5399 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2148,Z6545,Z2148,Z2148⟩,⟨Z2998,Z7072,Z2998,Z2998⟩⟩,⟨⟨Z677,(R (R Z4799 u8 8) u72 72),Z7803,Z677⟩,⟨(R u91 Z1393 91),Z5677,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z6752,Z2401,Z2401⟩,⟨Z3245,Z7185,Z3245,Z3245⟩⟩,⟨⟨Z800,(R (R (R Z4890 u8 8) u56 56) u72 72),Z800,Z800⟩,⟨Z1549,(R Z6040 u6 6),Z1549,Z1549⟩,⟨Z2616,(R Z6886 u6 6),Z2616,Z2616⟩,⟨Z3433,Z7341,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z181,Z3745,Z7479,Z181⟩,⟨Z1033,(R Z5183 u56 56),Z1033,Z1033⟩,⟨(R Z1865 u108 108),Z6276,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2901,(R Z7014 u6 6),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4035 u8 8) u56 56) u72 72),Z7735,(R u91 Z541 91)⟩,⟨Z1236,Z5443,Z1236,Z1236⟩,⟨(R Z2217 u108 108),(R (R Z6603 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3099 u108 108),Z7115,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z706,(R (R Z4817 u8 8) u72 72),(R (R Z7824 u44 44) u108 108),Z706⟩,⟨(R u91 Z1426 91),(R Z5763 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2458 u44 44),Z6777,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3288 u56 56),Z7235,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z5017 u36 36) u56 56),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),(R Z6068 u6 6),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2678,(R Z6908 u6 6),Z2678,Z2678⟩,⟨Z3515,Z7366,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z7388,(R u65 Z25 65)⟩,⟨(R u82 Z927 82),Z5095,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1646,(R Z6098 u6 6),Z1646,Z1646⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6935 u6 6),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u103 Z346 103),Z3792,Z7656,(R u103 Z346 103)⟩,⟨(R (R Z1121 u6 6) u18 18),(R Z5317 u36 36),(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u103 Z2009 103),Z6461,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2938 121),(R Z7036 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z602,(R (R (R Z4764 u8 8) u56 56) u72 72),Z7761,Z602⟩,⟨Z1307,Z5537,Z1307,Z1307⟩,⟨Z2341,Z6694,Z2341,Z2341⟩,⟨Z3173,Z7140,Z3173,Z3173⟩⟩,⟨⟨Z729,(R (R Z4847 u8 8) u72 72),Z729,Z729⟩,⟨Z1505,(R Z5865 u56 56),Z1505,Z1505⟩,⟨Z2542,Z6837,Z2542,Z2542⟩,⟨Z3314,Z7266,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7440,(R u65 Z70 65)⟩,⟨(R u91 Z973 91),Z5129,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6142 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2794,(R Z6979 u6 6),Z2794,Z2794⟩⟩,⟨⟨Z478,Z3835,Z7676,Z478⟩,⟨(R u21 Z1152 21),Z5354,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2100 121),Z6496,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2954 57),Z7058,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4782 u8 8) u72 72),Z7783,(R Z644 u5 5)⟩,⟨(R u91 Z1380 91),Z5607,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2379 u102 102) u109 109),Z6731,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3204,Z7163,Z3204,Z3204⟩⟩,⟨⟨Z765,(R (R (R Z4872 u8 8) u56 56) u72 72),Z765,Z765⟩,⟨Z1530,Z6007,Z1530,Z1530⟩,⟨(R u82 Z2583 82),(R (R Z6865 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3384,Z7295,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,Z7466,(R u65 Z127 65)⟩,⟨Z1014,Z5163,Z1014,Z1014⟩,⟨(R u103 Z1808 103),Z6218,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2889,(R (R (R Z7002 u6 6) u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z504,Z3874,(R (R Z7705 u44 44) u108 108),Z504⟩,⟨(R Z1200 u85 85),(R Z5412 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2161,Z6562,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7077,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z684,(R (R (R Z4803 u8 8) u36 36) u72 72),Z7808,Z684⟩,⟨(R u27 Z1398 27),(R Z5712 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2431 u109 109),Z6760,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3262,Z7193,Z3262,Z3262⟩⟩,⟨⟨Z804,(R (R Z4896 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1558 27),(R Z6044 u6 6),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2642,(R Z6892 u6 6),Z2642,Z2642⟩,⟨Z3446,Z7349,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3750,Z7633,(R Z189 u72 72)⟩,⟨(R u21 Z1043 21),Z5190,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1869 u108 108),Z6309,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2905,(R (R (R Z7018 u6 6) u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4737 u8 8) u72 72),(R (R Z7741 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1245,(R Z5468 u36 36),Z1245,Z1245⟩,⟨Z2222,Z6614,Z2222,Z2222⟩,⟨(R Z3103 u108 108),(R (R Z7121 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z710,(R (R (R Z4822 u8 8) u56 56) u72 72),(R (R Z7828 u44 44) u108 108),Z710⟩,⟨(R u91 Z1430 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2475,(R (R Z6786 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3295,(R (R Z7241 u44 44) u108 108),Z3295,Z3295⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5067,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1597 91),(R (R (R Z6075 u6 6) u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2684,(R Z6912 u6 6),Z2684,Z2684⟩,⟨Z3524,Z7371,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,Z7376,(R u1 Z7 1)⟩,⟨(R u82 Z911 82),(R Z5078 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1620,(R Z6082 u6 6),Z1620,Z1620⟩,⟨Z2690,(R Z6921 u6 6),Z2690,Z2690⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3762,Z7644,(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 Z1060 21),Z5214,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6320,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2910,(R Z7023 u6 6),Z2910,Z2910⟩⟩,⟨⟨Z565,(R (R (R Z4747 u8 8) u56 56) u72 72),(R (R Z7748 u44 44) u108 108),Z565⟩,⟨(R Z1252 u72 72),Z5493,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2287 37),(R (R Z6642 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3117 57),Z7129,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z715,(R (R Z4827 u8 8) u72 72),Z7834,Z715⟩,⟨Z1477,(R (R Z5784 u36 36) u56 56),Z1477,Z1477⟩,⟨(R Z2483 u108 108),Z6823,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3303,(R (R Z7250 u44 44) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,Z7424,(R u1 Z37 1)⟩,⟨(R u82 Z933 82),Z5100,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1651,Z6106,Z1651,Z1651⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6940 u6 6),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3814,Z7663,(R u65 Z434 65)⟩,⟨Z1136,Z5333,Z1136,Z1136⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z6470,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2943 121),Z7044,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4770 u8 8) u72 72),(R (R Z7769 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R u82 Z1344 82),(R Z5548 u36 36),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2351 u38 38),Z6710,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3178,Z7148,Z3178,Z3178⟩⟩,⟨⟨Z739,(R (R Z4854 u8 8) u72 72),Z739,Z739⟩,⟨Z1510,Z5962,Z1510,Z1510⟩,⟨Z2555,Z6845,Z2555,Z2555⟩,⟨Z3326,(R (R Z7272 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7448,(R u1 Z92 1)⟩,⟨Z985,Z5137,Z985,Z985⟩,⟨(R (R Z1761 u97 97) u102 102),Z6155,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z6986 u6 6),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨Z484,Z3854,Z7683,Z484⟩,⟨(R u21 Z1162 21),Z5371,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2124,(R (R Z6508 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u121 Z2976 121),Z7063,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4787 u8 8) u72 72),Z7794,(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),(R Z5648 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2386,(R (R Z6741 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3209,Z7176,Z3209,Z3209⟩⟩,⟨⟨Z775,(R (R Z4882 u8 8) u72 72),Z775,Z775⟩,⟨Z1540,Z6022,Z1540,Z1540⟩,⟨Z2588,Z6872,Z2588,Z2588⟩,⟨Z3412,Z7334,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3718,(R (R Z7471 u44 44) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z1026 82),Z5175,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1850,Z6254,Z1850,Z1850⟩,⟨Z2894,(R Z7007 u6 6),Z2894,Z2894⟩⟩,⟨⟨Z510,Z3881,(R (R Z7716 u44 44) u108 108),Z510⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5421 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2167 u108 108),Z6579,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z3052,Z7108,Z3052,Z3052⟩⟩,⟨⟨Z699,(R (R (R Z4809 u8 8) u56 56) u72 72),Z7814,Z699⟩,⟨(R u27 Z1403 27),(R Z5747 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,Z6769,Z2443,Z2443⟩,⟨Z3268,Z7200,Z3268,Z3268⟩⟩,⟨⟨Z813,(R (R Z4901 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1570 27),(R Z6059 u6 6),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2649,(R Z6897 u6 6),Z2649,Z2649⟩,⟨Z3469,Z7356,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R (R Z7380 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u82 Z918 82),Z5087,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1629,(R Z6088 u6 6),Z1629,Z1629⟩,⟨Z2696,(R (R (R Z6925 u6 6) u44 44) u108 108),Z2696,Z2696⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3780,Z7648,(R (R Z298 u69 69) u102 102)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5231 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6331,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2930 121),(R Z7028 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z576,(R (R Z4754 u8 8) u72 72),(R (R Z7753 u44 44) u108 108),Z576⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5510,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2296 37),Z6656,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),Z7133,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z720,(R (R Z4838 u8 8) u72 72),Z7838,Z720⟩,⟨(R Z1498 u85 85),(R Z5843 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),Z6827,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3307,Z7255,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7428,(R u65 Z63 65)⟩,⟨(R u27 Z945 27),Z5106,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1655,Z6123,Z1655,Z1655⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6944 u6 6),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3820,(R (R Z7669 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R u82 Z1140 82),Z5339,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u103 Z2045 103),Z6478,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨(R u57 Z2947 57),Z7048,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4774 u8 8) u36 36) u72 72),Z7773,(R Z617 u108 108)⟩,⟨(R u82 Z1353 82),Z5579,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2367,(R Z6721 u6 6),Z2367,Z2367⟩,⟨Z3186,(R (R Z7155 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z752,(R (R (R Z4862 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1514,Z5986,Z1514,Z1514⟩,⟨Z2568,Z6852,Z2568,Z2568⟩,⟨Z3351,Z7280,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R (R Z7454 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1006,(R Z5151 u36 36),Z1006,Z1006⟩,⟨(R (R Z1786 u36 36) u39 39),Z6166,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R (R Z2829 u39 39) u56 56),(R (R (R Z6994 u6 6) u44 44) u108 108),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨Z489,Z3861,Z7691,Z489⟩,⟨Z1182,(R (R Z5378 u36 36) u56 56),Z1182,Z1182⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨(R u121 Z2980 121),Z7067,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z672,(R (R (R Z4795 u8 8) u56 56) u72 72),(R (R Z7800 u44 44) u108 108),Z672⟩,⟨(R u91 Z1390 91),(R Z5667 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2394,Z6746,Z2394,Z2394⟩,⟨Z3231,(R (R Z7181 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z784,(R (R Z4886 u8 8) u72 72),Z784,Z784⟩,⟨Z1545,(R Z6031 u6 6),Z1545,Z1545⟩,⟨Z2600,Z6881,Z2600,Z2600⟩,⟨Z3420,Z7338,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z175,Z3724,Z7475,Z175⟩,⟨(R u82 Z1030 82),Z5180,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1857,(R (R Z6268 u44 44) u108 108),Z1857,Z1857⟩,⟨Z2898,(R Z7011 u6 6),Z2898,Z2898⟩⟩,⟨⟨(R u27 Z531 27),Z3891,Z7728,(R u27 Z531 27)⟩,⟨Z1229,Z5430,Z1229,Z1229⟩,⟨Z2181,Z6598,Z2181,Z2181⟩,⟨(R Z3076 u44 44),Z7112,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z703,(R (R Z4814 u8 8) u72 72),(R (R Z7820 u44 44) u108 108),Z703⟩,⟨(R u91 Z1423 91),Z5752,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,Z6774,Z2450,Z2450⟩,⟨Z3276,Z7232,Z3276,Z3276⟩⟩,⟨⟨(R Z824 u72 72),(R Z4948 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),(R Z6065 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6902 u6 6),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3508,Z7362,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7384,(R u65 Z19 65)⟩,⟨(R u82 Z924 82),Z5091,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1641,(R Z6092 u6 6),Z1641,Z1641⟩,⟨(R u37 Z2703 37),(R Z6929 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3787,(R (R Z7653 u44 44) u108 108),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1099 21),Z5282,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6454,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2934 121),(R Z7032 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z592,(R (R Z4761 u8 8) u72 72),Z7758,Z592⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5529,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2335,Z6682,Z2335,Z2335⟩,⟨Z3166,Z7137,Z3166,Z3166⟩⟩,⟨⟨Z726,(R (R Z4844 u8 8) u72 72),Z726,Z726⟩,⟨Z1502,(R Z5853 u56 56),Z1502,Z1502⟩,⟨(R u121 Z2529 121),Z6834,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3311,Z7262,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3637,Z7434,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u91 Z967 91),Z5116,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6130,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6976 u6 6),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z463,Z3825,Z7673,Z463⟩,⟨(R u21 Z1149 21),Z5350,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u57 Z2070 57),Z6486,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2951 57),Z7052,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4779 u8 8) u72 72),(R (R Z7779 u44 44) u108 108),(R Z640 u5 5)⟩,⟨(R u27 Z1377 27),(R Z5594 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z6726 u6 6),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3199,Z7159,Z3199,Z3199⟩⟩,⟨⟨Z758,(R (R (R Z4866 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨Z1524,(R (R Z6002 u44 44) u108 108),Z1524,Z1524⟩,⟨Z2578,Z6860,Z2578,Z2578⟩,⟨Z3357,Z7287,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,Z7463,(R u65 Z118 65)⟩,⟨(R Z1011 u18 18),(R Z5155 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u103 Z1798 103),Z6198,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2886,(R Z6999 u6 6),Z2886,Z2886⟩⟩,⟨⟨Z499,Z3866,Z7699,Z499⟩,⟨(R Z1197 u85 85),Z5401,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2150,Z6546,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7074,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z678,(R (R Z4800 u8 8) u72 72),Z7804,Z678⟩,⟨Z1394,Z5700,Z1394,Z1394⟩,⟨(R Z2403 u39 39),Z6754,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3258,Z7186,Z3258,Z3258⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4893 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,(R Z6041 u6 6),Z1551,Z1551⟩,⟨Z2618,(R Z6889 u6 6),Z2618,Z2618⟩,⟨Z3439,Z7343,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z182,Z3746,Z7481,Z182⟩,⟨Z1034,Z5185,Z1034,Z1034⟩,⟨(R Z1866 u108 108),Z6278,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2902,(R Z7015 u6 6),Z2902,Z2902⟩⟩,⟨⟨(R u91 Z544 91),(R Z4635 u56 56),Z7736,(R u91 Z544 91)⟩,⟨Z1238,Z5457,Z1238,Z1238⟩,⟨(R Z2219 u108 108),(R (R Z6604 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3100,Z7116,Z3100,Z3100⟩⟩,⟨⟨Z707,(R (R Z4819 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),Z707⟩,⟨(R u91 Z1427 91),(R (R Z5764 u36 36) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,Z6783,Z2464,Z2464⟩,⟨(R Z3290 u56 56),Z7236,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z828 u72 72),Z5058,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),(R Z6070 u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2679,(R Z6909 u6 6),Z2679,Z2679⟩,⟨Z3517,Z7367,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7389,(R u65 Z26 65)⟩,⟨(R u82 Z929 82),Z5096,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1647,Z6101,Z1647,Z1647⟩,⟨(R u37 Z2712 37),(R Z6936 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3799,Z7658,(R (R Z347 u69 69) u72 72)⟩,⟨(R u82 Z1132 82),(R Z5323 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z2011,Z6462,Z2011,Z2011⟩,⟨(R u121 Z2939 121),Z7037,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z603,(R (R Z4765 u8 8) u72 72),Z7763,Z603⟩,⟨Z1319,(R Z5538 u56 56),Z1319,Z1319⟩,⟨Z2342,Z6698,Z2342,Z2342⟩,⟨Z3174,Z7143,Z3174,Z3174⟩⟩,⟨⟨Z731,(R (R Z4848 u8 8) u72 72),Z731,Z731⟩,⟨Z1506,(R Z5870 u56 56),Z1506,Z1506⟩,⟨Z2544,(R (R Z6841 u44 44) u108 108),Z2544,Z2544⟩,⟨Z3315,Z7267,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3644,Z7442,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z977 91),Z5131,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6145,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2797,(R Z6980 u6 6),Z2797,Z2797⟩⟩,⟨⟨Z480,Z3837,Z7678,Z480⟩,⟨Z1154,(R Z5359 u56 56),Z1154,Z1154⟩,⟨(R u121 Z2106 121),Z6498,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z7059,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z645,(R (R Z4783 u8 8) u72 72),Z7784,Z645⟩,⟨(R u91 Z1381 91),(R Z5608 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2380 u102 102) u109 109),Z6732,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3205,Z7165,Z3205,Z3205⟩⟩,⟨⟨Z771,(R (R Z4874 u8 8) u72 72),Z771,Z771⟩,⟨Z1531,Z6014,Z1531,Z1531⟩,⟨Z2584,(R (R Z6866 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3385,(R (R Z7300 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,Z7467,(R u65 Z129 65)⟩,⟨(R u82 Z1016 82),Z5165,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1815 u97 97),Z6222,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2890,(R Z7003 u6 6),Z2890,Z2890⟩⟩,⟨⟨Z506,Z3875,(R (R Z7712 u44 44) u108 108),Z506⟩,⟨Z1201,(R Z5413 u56 56),Z1201,Z1201⟩,⟨Z2163,Z6570,Z2163,Z2163⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7078,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z687,(R (R Z4804 u8 8) u72 72),Z7810,Z687⟩,⟨(R u27 Z1399 27),(R (R Z5713 u36 36) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,Z6761,Z2435,Z2435⟩,⟨Z3263,Z7194,Z3263,Z3263⟩⟩,⟨⟨Z806,(R (R Z4897 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1560 27),(R Z6054 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2644,(R Z6893 u6 6),Z2644,Z2644⟩,⟨Z3447,Z7351,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3752,Z7634,(R Z190 u72 72)⟩,⟨(R u21 Z1044 21),Z5191,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1870 u108 108),Z6310,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2906,(R (R (R Z7019 u6 6) u44 44) u108 108),Z2906,Z2906⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4739 u8 8) u72 72),Z7742,(R u91 Z554 91)⟩,⟨(R Z1248 u72 72),(R (R Z5469 u36 36) u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2278 37),(R (R Z6630 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),Z7122,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z711,(R (R Z4823 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),Z711⟩,⟨Z1447,(R Z5776 u36 36),Z1447,Z1447⟩,⟨Z2476,Z6790,Z2476,Z2476⟩,⟨Z3298,Z7242,Z3298,Z3298⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5071,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1598 91),(R (R (R Z6076 u6 6) u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2685,(R Z6913 u6 6),Z2685,Z2685⟩,⟨Z3525,Z7372,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35070 ok35070)
