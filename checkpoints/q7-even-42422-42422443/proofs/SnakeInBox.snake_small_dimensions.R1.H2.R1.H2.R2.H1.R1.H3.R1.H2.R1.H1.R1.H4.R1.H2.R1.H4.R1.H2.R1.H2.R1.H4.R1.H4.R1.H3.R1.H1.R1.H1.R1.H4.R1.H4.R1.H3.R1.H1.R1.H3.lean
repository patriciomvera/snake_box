import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s31403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 1135023663994601556) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 936856486645727300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131956832010408) (lf 990899681972748336) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 110510650499205) (lf 138551552508028) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524477583) (lf 9371729701549977747484) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 8707601867903835865096) (lf 15906611405) (lf 15906611405)) (node (lf 2023651) (lf 129757271130206) (lf 2023651) (lf 2023651))) (node (node (lf 1728659) (lf 125357412614188) (lf 1728659) (lf 1728659)) (node (lf 1564857) (lf 1080980466318344236) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 7674728317161321299980) (lf 1761367) (lf 1761367)) (lf 16980484317)) (node (node (lf 14832345243) (lf 123158389522528) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899516968988) (lf 120955808931854) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8265145767599913156766) (lf 990882088310046746) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3260781) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 864774695634173976) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 1062958375723958342) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 129754184122416) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1206980094170578948) (lf 107212853051420) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11215908654132681343016) (lf 963856090218020892) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 999913480378695822) (lf 8191237149027105013768) (lf 999913480378695822) (lf 999913480378695822)) (lf 7852564565)) (node (node (lf 954862087250788484) (lf 878307492533633076) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 3825639449) (lf 8486403099391829803072) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 8707863078881247084556) (lf 14430052505) (lf 14430052505)) (lf 17114833137)) (node (node (lf 52228882915343) (lf 756688309945958424) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 1062947928685772826) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 8707755000186771390490) (lf 15101305041) (lf 15101305041)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 711654505984540700) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 1802291) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399366860) (lf 7674737355146901635140) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 96216999387271) (lf 878297595452440606) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855301943827497287824) (lf 9372080982320913285148) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8265082710607389065360) (lf 129751499767816) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023639)) (node (node (lf 1253401) (lf 107214866939962) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091634) (lf 1112496869227397128) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853203) (lf 7231916388498450808846) (lf 14832853203) (lf 14832853203)) (lf 3227907)) (node (node (lf 4362330137) (lf 900806796556959774) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 120957285883940) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 990888686051000356) (lf 15369789605) (lf 15369789605)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 107212853870620) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350157) (lf 9371702679952213475356) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794253) (lf 76974940848136) (lf 1794253) (lf 1794253)) (node (lf 1007733) (lf 114362497499206) (lf 1007733) (lf 1007733))) (node (node (lf 114910844559503) (lf 900827139132686376) (lf 114910844559503) (lf 114910844559503)) (node (lf 103916265447589) (lf 8855337967672552390696) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685304900) (lf 8191093036038052151308) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16846119099)) (node (node (lf 85232590957988797898440714) (lf 1035937878545055816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 1112497969007476748) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976408625308) (lf 7674737325460087685134) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326221)) (node (node (lf 1859747) (lf 139647641436204) (lf 1859747) (lf 1859747)) (node (lf 565315) (lf 120958091190320) (lf 565315) (lf 565315)) (node (lf 127008828350631) (lf 990906278237306916) (lf 127008828350631) (lf 127008828350631)) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3539297) (lf 286727) (lf 286727)) (node (lf 1026919682161262724) (lf 125353990226020) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848834) (lf 135804451586116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 7674737344151785357360) (lf 8255283307) (lf 8255283307))) (node (node (lf 110512261177481) (lf 107212584615960) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780697969049742) (lf 8855274910680699322396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465223) (lf 7305703361494888349704) (lf 5436465223) (lf 5436465223)) (lf 2056371)) (node (node (lf 10537345171) (lf 138551552344108) (lf 10537345171) (lf 10537345171)) (node (lf 1564851) (lf 8855247898978539700270) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 107761535320076) (lf 14967038163) (lf 14967038163)) (lf 139104664527037)) (node (node (lf 12684861581) (lf 125357412778084) (lf 12684861581) (lf 12684861581)) (node (lf 103916399665309) (lf 9529876494) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 7674638252865355120666) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3424553))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 8855220865286147522584) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 16577511494) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314407980) (lf 107764756545596) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 85771571798148) (lf 878307490923020316) (lf 85771571798148) (lf 85771571798148)) (node (lf 106114751783081) (lf 1008892086491807772) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473473078771784) (lf 8191246156226359771144) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549845)) (node (node (lf 2080579607) (lf 1026927929504596020) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 1080973869785677896) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 6936669404126758780942) (lf 15101141145) (lf 15101141145)) (lf 17114734785)) (node (node (lf 122606218076303) (lf 83572548370456) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 792723697793630244) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 8707800036183045177370) (lf 15369789603) (lf 15369789603)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 7895918118056491204636) (lf 12416589993) (lf 12416589993)) (node (lf 1712329) (lf 1062971569863491678) (lf 1712329) (lf 1712329)) (node (lf 202317723467824) (lf 108864805060676) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 96217938911367) (lf 96217938911367)) (node (lf 483379) (lf 7379562407478526738462) (lf 483379) (lf 483379)) (node (lf 8855446076609772716176) (lf 78074720927756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2056315)) (node (node (lf 10268893321) (lf 954870336271843392) (lf 10268893321) (lf 10268893321)) (node (lf 16845873339) (lf 1112503466297262088) (lf 16845873339) (lf 16845873339)) (node (lf 16846151899) (lf 8191147080333092323342) (lf 16846151899) (lf 16846151899)) (lf 3547567)) (node (node (lf 6509797401) (lf 864783497096069160) (lf 6509797401) (lf 6509797401)) (node (lf 35738222010417) (lf 1062947929356861476) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 7305757420083579682852) (lf 15906676901) (lf 15906676901)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 107214061830190) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 1008892084880769052) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925327) (lf 990869992474001416) (lf 1925327) (lf 1925327)) (node (lf 1007699) (lf 8707863110767084290118) (lf 1007699) (lf 1007699))) (node (node (lf 114910844559497) (lf 1080971124227833896) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443220149) (lf 1008901980485435436) (lf 16443220149) (lf 16443220149)) (node (lf 1745107) (lf 7231916387398939181068) (lf 1745107) (lf 1745107)) (lf 14020088513050675347516)) (node (node (lf 837756402579759250) (lf 1144024269602144328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221977629) (lf 9395658764) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 108861181181966) (lf 53332690001951) (lf 53332690001951)) (lf 3260687)) (node (node (lf 55528357437477) (lf 1008905282241953844) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 11811577904) (lf 1728707) (lf 1728707)) (node (lf 15504023721) (lf 999920074561929252) (lf 15504023721) (lf 15504023721)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 6198817661073102192664) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 13153894451) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925347) (lf 990906279042613296) (lf 1925347) (lf 1925347))) (node (node (lf 7379454317793297612932) (lf 954870333587488792) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688749) (lf 8855337961075482624028) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302181903) (lf 7231970428395444469768) (lf 5302181903) (lf 5302181903)) (lf 2007157)) (node (node (lf 12147990681) (lf 878307492130979886) (lf 12147990681) (lf 12147990681)) (node (lf 1564823) (lf 8855446057362144362542) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 8707754992490189996044) (lf 14430036119) (lf 14430036119)) (lf 1720444884832141406)) (node (node (lf 990895282651873420) (lf 126456924405862) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 806234503587856410) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 7231970438291049119770) (lf 15101321437) (lf 15101321437)) (lf 3359023))) (node (node (node (lf 4630618117) (lf 3506547) (lf 4630618117) (lf 4630618117)) (node (lf 10920688686960707141640) (lf 7379562404179991855128) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14027399367) (lf 13959299123) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639781) (lf 108864268189756) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 112160656171140) (lf 1008913529384468508) (lf 112160656171140) (lf 112160656171140)) (node (lf 132504104607919) (lf 9298185919634883772444) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756680) (lf 8191291192222633558024) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443416757)) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 806221308240166920) (lf 12953526453) (lf 12953526453)) (node (lf 117661972889752) (lf 8707556835206096961550) (lf 117661972889752) (lf 117661972889752)) (lf 16980385985)) (node (node (lf 855771350710796430) (lf 900805697045331996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 1112496871106445348) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918533) (lf 14765211674) (lf 64328745918533) (lf 64328745918533)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 12483674274) (lf 711654511084814364) (lf 12483674274) (lf 12483674274)) (node (lf 647235) (lf 15838576691) (lf 647235) (lf 647235)) (node (lf 16175177905) (lf 999920076709412932) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837190414786694) (lf 1035935127282958366) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1532083) (lf 1008893186003435550) (lf 1532083) (lf 1532083)) (node (lf 14698586323) (lf 990876589812301836) (lf 14698586323) (lf 14698586323)) (lf 8255266875)) (node (node (lf 1253513) (lf 1080971125838446656) (lf 1253513) (lf 1253513)) (node (lf 9224227824150620029082) (lf 999897532694511624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 7305757407988951777294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529)) (node (node (lf 1297089471254331416) (lf 105562780467244) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 106115691421873) (lf 12013830180) (lf 106115691421873) (lf 106115691421873)) (node (lf 134706081079461) (lf 990899681167441956) (lf 134706081079461) (lf 134706081079461)) (lf 3342661))) (node (node (node (lf 40134925950983) (lf 109964250185800) (lf 40134925950983) (lf 40134925950983)) (node (lf 26941189316623) (lf 1134992876326191132) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053962173398220994) (lf 6936669400828223897608) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 679987) (lf 1062970472298020944) (lf 679987) (lf 679987))) (node (node (lf 936845489248256140) (lf 107214061027372) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 516153) (lf 1080962874132037676) (lf 516153) (lf 516153)) (node (lf 16443482325) (lf 8191147079233580695564) (lf 16443482325) (lf 16443482325)) (lf 16980599021)) (node (node (lf 981886983952621714) (lf 116561319755860) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661785629) (lf 693632411363393550) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 1062970467868835854) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490073)) (node (node (lf 88255274414894044227608610) (lf 963880281084444744) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565910847266882) (lf 120958896013363) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175112393) (lf 122056797306916) (lf 16175112393) (lf 16175112393)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 711652312061558808) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 1112503470458011718) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722712109) (lf 1062970470150537264) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 122891) (lf 107212585238552) (lf 122891) (lf 122891)) (node (lf 35737416605737) (lf 954848890963263516) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448463) (lf 8707709954294892953608) (lf 14027448463) (lf 14027448463)) (lf 8121131061)) (node (node (lf 14295670941) (lf 1080971124630487086) (lf 14295670941) (lf 14295670941)) (node (lf 2023575) (lf 8855337974269622157364) (lf 2023575) (lf 2023575)) (node (lf 15101255893) (lf 114358605185036) (lf 15101255893) (lf 15101255893)) (lf 17114816735)) (node (node (lf 2080563215) (lf 1135039060579942512) (lf 2080563215) (lf 2080563215)) (node (lf 1135011022429913244) (lf 1112492472388780058) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1843423) (lf 103364428267546) (lf 1843423) (lf 1843423)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 8855446045267516456984) (lf 11342766245) (lf 11342766245)) (node (lf 13490512009) (lf 122060556099678) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 14765490236) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9961593097067773902854) (lf 1135014318951071772) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132504104607889) (lf 9298239962830412316700) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 1062970467466182664) (lf 123709085524113) (lf 123709085524113)) (lf 974951)) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 792708304630841352) (lf 12953526425) (lf 12953526425)) (node (lf 6376087579) (lf 7674584203072756809742) (lf 6376087579) (lf 6376087579)) (lf 139654889996480)) (node (node (lf 999903581552427150) (lf 1080949682140479516) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325087) (lf 936847139790258212) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426148) (lf 6936768495413189017636) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3277117))) (node (node (node (lf 79187223900077411688054791) (lf 3473791) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 128655344124066) (lf 7379454319987958022172) (lf 128655344124066) (lf 128655344124066)) (node (lf 876635) (lf 6493884492663606050824) (lf 876635) (lf 876635)) (node (lf 1974481) (lf 129755526299716) (lf 1974481) (lf 1974481))) (node (node (lf 97316511015053) (lf 878297596123529256) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337380) (lf 7379481348182792060968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8043744303020015894674) (lf 7231862344203410636812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980598971)) (node (node (lf 32437673631771) (lf 954873085252239432) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 12013600776) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 7305793436785970806798) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195149)) (node (node (lf 1351843) (lf 125353990062124) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 891809487940640816) (lf 12953559225) (lf 12953559225)) (node (lf 1612353544697692198) (lf 990900780679086116) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3342663))) (node (node (node (lf 9740205152082650513412) (lf 125357412974692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1360121175480778766) (lf 8264925057125391384604) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14027432077) (lf 84671522357256) (lf 14027432077) (lf 14027432077)) (node (lf 2007267) (lf 129756331606096) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 109964249595948) (lf 1812127763) (lf 1812127763)) (node (lf 417815) (lf 963880277192015916) (lf 417815) (lf 417815)) (node (lf 2007253) (lf 7305757406889440149516) (lf 2007253) (lf 2007253)) (lf 139105067180221)) (node (node (lf 33537051025421) (lf 117660831383638) (lf 33537051025421) (lf 33537051025421)) (node (lf 95507501207548606221221916) (lf 1112492471583473678) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025162911) (lf 129751902421006) (lf 123710025162911) (lf 123710025162911)) (lf 3211553)) (node (node (lf 88255274414894044227608580) (lf 109960827437128) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940565910645915652) (lf 12616958003) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131956832239816) (lf 8707709976285125509168) (lf 131956832239816) (lf 131956832239816)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 810740302977712260) (lf 1026943870007279712) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8412670172895966150788) (lf 1112503470323793988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131956697792680) (lf 8191237171017337569328) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 92919001325701) (lf 139651064135806) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015240155279) (lf 7822257242551085383708) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738445) (lf 90169080578056) (lf 14832738445) (lf 14832738445)) (lf 2023603)) (node (node (lf 10403111059) (lf 126456924258348) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 1080987063388209196) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248672278) (lf 990899679556829196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980484285)) (node (node (lf 103914386186381) (lf 1135030264486920288) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 120958292705294) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 8707601877799440515098) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309861))) (node (node (node (lf 1597603) (lf 3309933) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 1080947480969183256) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 1112518863621029958) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792429613) (lf 7305793462074738245692) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1206988890263601156) (lf 878297595318222876) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11216124826914795126824) (lf 9371909845535072895004) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1712209) (lf 107761266884616) (lf 1712209) (lf 1712209)) (lf 7852564533)) (node (node (lf 954862087519223940) (lf 900827139937992756) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639541) (lf 8855337980866691924032) (lf 8120639541) (lf 8120639541)) (node (lf 15101239497) (lf 122055186694156) (lf 15101239497) (lf 15101239497)) (lf 17114833121)) (node (node (lf 87421577519247) (lf 810731505474502680) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 10335182874) (lf 4228341807) (lf 4228341807)) (node (lf 1843409) (lf 108861986488346) (lf 1843409) (lf 1843409)) (lf 3522869))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 6862900449926877265948) (lf 11879653541) (lf 11879653541)) (node (lf 1646789) (lf 1802419) (lf 1646789) (lf 1646789)) (node (lf 1974385) (lf 990900782826569796) (lf 1974385) (lf 1974385))) (node (node (lf 96217938927759) (lf 878300893987373086) (lf 96217938927759) (lf 96217938927759)) (node (lf 1080969475564830864) (lf 7379454321087469649950) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8855378520966094717072) (lf 6493893502061884063756) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 206716307161204)) (node (node (lf 1677910025) (lf 1135014320964337722) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550665754) (lf 891811141637423112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 7305703364793423233038) (lf 16846135515) (lf 16846135515)) (lf 3252619)) (node (node (lf 6509813785) (lf 1026907586123563038) (lf 6509813785) (lf 6509813785)) (node (lf 1581121) (lf 135804451323940) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 8707655926492527198244) (lf 130307497681061) (lf 130307497681061)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 107212988088350) (lf 10134610055) (lf 10134610055)) (node (lf 59927477755949) (lf 783712100156801052) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925325) (lf 6493893499862860808200) (lf 1925325) (lf 1925325)) (node (lf 958563) (lf 999920076843630662) (lf 958563) (lf 958563))) (node (node (lf 97316510998665) (lf 1008913530189774888) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685090997) (lf 810743593928343596) (lf 12685090997) (lf 12685090997)) (node (lf 186924762046532) (lf 8707601870102859120652) (lf 186924762046532) (lf 186924762046532)) (lf 9372081034554964132026)) (node (node (lf 102815008792731) (lf 1080973874818842696) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860077) (lf 936847138179645452) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 990900779202691086) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 1351717) (lf 864786795630952494) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 135804451422256) (lf 581699) (lf 581699)) (node (lf 1108012517094375590) (lf 8191291207615796346916) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1135032460087623780) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 999906881429028932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726115) (lf 990900781484392496) (lf 15906726115) (lf 15906726115))) (node (node (lf 6198790635083801870468) (lf 878300893584719896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1450033) (lf 837755300651417628) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 7674638242969750470664) (lf 6376005711) (lf 6376005711)) (lf 1859795)) (node (node (lf 12147957907) (lf 139651063988268) (lf 12147957907) (lf 12147957907)) (node (lf 1466535) (lf 7379562416274619760686) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 7674737324360576057356) (lf 14430134471) (lf 14430134471)) (lf 139104127525053)) (node (node (lf 14832345229) (lf 1135032463510175844) (lf 14832345229) (lf 14832345229)) (node (lf 139100906021045) (lf 12013649934) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 990888685379911706) (lf 1843297) (lf 1843297)) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 783709906099617816) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 120960238354483) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 990900782289698876) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918820095555379332) (lf 900827138327379996) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318524493969) (lf 9298167905236374257692) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513262256791076936) (lf 8707754990291166740488) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549813)) (node (node (lf 5838675991) (lf 1080971125033140276) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 135800021213210) (lf 3825541145) (lf 3825541145)) (node (lf 123159665344712) (lf 7231817309306648477710) (lf 123159665344712) (lf 123159665344712)) (lf 17114603713)) (node (node (lf 122608365592731) (lf 756690508969213980) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341871) (lf 846766893926080548) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 114359544709146) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 11879653513) (lf 8264852999531353325596) (lf 11879653513) (lf 11879653513)) (node (lf 14027399305) (lf 14898937907) (lf 14027399305) (lf 14027399305)) (node (lf 1657386792527724592) (lf 990906280384790596) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 113811198828687) (lf 954870333990141982) (lf 113811198828687) (lf 113811198828687)) (node (lf 417827) (lf 8265042151815214858270) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 7231817308207136849932) (lf 5839167571) (lf 5839167571)) (lf 8523849851)) (node (node (lf 1253527) (lf 1008913531800387648) (lf 1253527) (lf 1253527)) (node (lf 138001394393243) (lf 120955406278664) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 8707655914397899292686) (lf 14967070875) (lf 14967070875)) (lf 3358983)) (node (node (lf 6510092317) (lf 1008898685172187176) (lf 6510092317) (lf 6510092317)) (node (lf 4362575929) (lf 1062939679999754276) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 990895283120865316) (lf 16443547845) (lf 16443547845)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 107214464483380) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 1026906483658686492) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794243) (lf 8707502788712033533960) (lf 1794243) (lf 1794243)) (node (lf 1007667) (lf 122059079008326) (lf 1007667) (lf 1007667))) (node (node (lf 792713258540826760) (lf 107213658980392) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443154597) (lf 1080959575597105196) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 7305703363693911605260) (lf 121510330785989) (lf 121510330785989)) (lf 1711436586065756220)) (node (node (lf 981871590655615122) (lf 1008922877850550356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311925) (lf 12013633548) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 990906276760911886) (lf 69825498701855) (lf 69825498701855)) (lf 3326223)) (node (node (lf 55528894308389) (lf 1026922979286351930) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 12013928496) (lf 1859779) (lf 1859779)) (node (lf 16175128777) (lf 1062970469345230884) (lf 16175128777) (lf 16175128777)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 6641539518842936737816) (lf 11342766243) (lf 11342766243)) (node (lf 127008023060679) (lf 13154803780) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056427) (lf 8707800048277673082928) (lf 2056427) (lf 2056427))) (node (node (lf 7379454317793767399558) (lf 1008913529116033048) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622121) (lf 9371846795140289593372) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 7305757404690416893960) (lf 6375989263) (lf 6375989263)) (lf 8389599349)) (node (node (lf 14295474329) (lf 900827139535339566) (lf 14295474329) (lf 14295474329)) (node (lf 2023615) (lf 1008901982096457774) (lf 2023615) (lf 2023615)) (node (lf 122609976631495) (lf 108861046964236) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884832141374)) (node (node (lf 1302559) (lf 1135033563021803622) (lf 1302559) (lf 1302559)) (node (lf 139101174472861) (lf 792718200235491354) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212113) (lf 7305757414586021543962) (lf 123710025212113) (lf 123710025212113)) (lf 3440943))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 8265006119719660945432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399367) (lf 13960110160) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091621) (lf 114361826410556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 1026927927893983260) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 9371972895929856196636) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912724066449) (lf 8707800026287440527368) (lf 114912724066449) (lf 114912724066449)) (lf 1135041811574325428)) (node (node (lf 14429659287) (lf 878307492936286266) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 806222407751811080) (lf 12416622761) (lf 12416622761)) (node (lf 123159665246360) (lf 84671925010446) (lf 123159665246360) (lf 123159665246360)) (lf 16175079617)) (node (node (lf 999886538786652302) (lf 954848892573876252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 891802890870874148) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 8707863086577828479002) (lf 59930162274341) (lf 59930162274341)) (lf 3522875))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 15704899746) (lf 9297870667660967264284) (lf 15704899746) (lf 15704899746)) (node (lf 745551) (lf 15839158380) (lf 745551) (lf 745551)) (node (lf 16175177937) (lf 1062970471492714564) (lf 16175177937) (lf 16175177937))) (node (node (lf 927837191354318991) (lf 107212987891742) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466531) (lf 783718697226567720) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 84671790792716) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 1515673) (lf 107215269593152) (lf 1515673) (lf 1515673)) (node (lf 1548349) (lf 1062947927477813256) (lf 1548349) (lf 1548349)) (node (lf 123709890863261) (lf 990895281644470286) (lf 123709890863261) (lf 123709890863261)) (lf 3227913)) (node (node (lf 1297089473536049180) (lf 109960827043884) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575613) (lf 16577232932) (lf 12953575613) (lf 12953575613)) (node (lf 130307497435301) (lf 8707745998485074772004) (lf 130307497435301) (lf 130307497435301)) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 116561319952468) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637904994319) (lf 1144000075715149852) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432133) (lf 7674539163777948139528) (lf 14027432133) (lf 14027432133)) (node (lf 111830139851395718072385586) (lf 14765654096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 936845489248256136) (lf 107214463729708) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 466983) (lf 900822184887795756) (lf 466983) (lf 466983)) (node (lf 1810645) (lf 8707655913298387664908) (lf 1810645) (lf 1810645)) (lf 16980599005)) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 792711603165724686) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 14765113358) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162395)) (node (node (lf 88255274378863047984037892) (lf 1008916277358231624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 135804451520572) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175112361) (lf 129753378816036) (lf 16175112361) (lf 16175112361)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 756688303235072024) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 120959568076870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930565189677) (lf 14765391920) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 221195) (lf 1135014318682636312) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 9298113862040845713436) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 103363220307976) (lf 14966972615) (lf 14966972615)) (lf 8389566565)) (node (node (lf 810733705035399300) (lf 107214061633582) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076653869361316282518) (lf 8855337977568157040698) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150857) (lf 999920072951316492) (lf 14430150857) (lf 14430150857)) (lf 17114816703)) (node (node (lf 6375596055) (lf 1144046259834699888) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 891811142845382682) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 990899680496353306) (lf 15101321425) (lf 15101321425)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 11879653543) (lf 1008889887468552216) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 135804586000478) (lf 13490512009) (lf 13490512009)) (node (lf 1080994218402152652) (lf 8707863105269526151228) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961593105863866925062) (lf 1144021518205829148) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1080969475564880040) (lf 9372026939125384740892) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 132505178546321) (lf 14765064200) (lf 132505178546321) (lf 132505178546321)) (lf 974935)) (node (node (lf 14429708439) (lf 1026927929907249210) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 846775145363636232) (lf 12416524441) (lf 12416524441)) (node (lf 6107586587) (lf 990882087504740366) (lf 6107586587) (lf 6107586587)) (lf 139654084690112)) (node (node (lf 2080612377) (lf 756691608480841758) (lf 2080612377) (lf 2080612377)) (node (lf 17114325179) (lf 1112503468176310308) (lf 17114325179) (lf 17114325179)) (node (lf 13134604253569890156580) (lf 7231916400593078714404) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309885))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 7822176177757792567324) (lf 33538393350181) (lf 33538393350181)) (node (lf 12175328519692063621130) (lf 7305541231908302716936) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1974449) (lf 990906280519008326) (lf 1974449) (lf 1974449))) (node (node (lf 114908697059469) (lf 878300894658461736) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950966136882) (lf 8855220874082240544808) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 7305649320498383061004) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 85231410240267290920763402) (lf 963880284506996808) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723839311931) (lf 9127780360) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 990899679691046926) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3244301)) (node (node (lf 15235063971) (lf 131951059927084) (lf 15235063971) (lf 15235063971)) (node (lf 12953559217) (lf 936845484885434416) (lf 12953559217) (lf 12953559217)) (node (lf 13208400238163494748198) (lf 8191246171619522560036) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162443))) (node (node (node (lf 9740205152083657170950) (lf 126456924602470) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702695) (lf 8855220867485170778140) (lf 11879702695) (lf 11879702695)) (node (lf 14832738501) (lf 6493992579054663139336) (lf 14832738501) (lf 14832738501)) (node (lf 2007251) (lf 1062971572614955102) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 116561319460908) (lf 5570256915) (lf 5570256915)) (node (lf 516135) (lf 1080973869248479276) (lf 516135) (lf 516135)) (node (lf 134705007206597) (lf 990895281510252556) (lf 134705007206597) (lf 134705007206597)) (lf 16980549869)) (node (node (lf 4093878285) (lf 1135024766928781398) (lf 4093878285) (lf 4093878285)) (node (lf 95509714830349899919687724) (lf 882803942785318926) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202699612319) (lf 7231862351899992031258) (lf 140202699612319) (lf 140202699612319)) (lf 3277089)) (node (node (lf 99517145063587) (lf 1135017066924834888) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172896167502018) (lf 16577429564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131956832239784) (lf 103365904662576) (lf 131956832239784) (lf 131956832239784)) (lf 3473751))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 1026913085091496068) (lf 1080987065535823968) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 120959432949811) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8707746005082144538672) (lf 1925227) (lf 1925227))) (node (node (lf 92919001391241) (lf 878287699444989976) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745419407) (lf 8264979100320919928860) (lf 11745419407) (lf 11745419407)) (node (lf 15906480269) (lf 6936768480020026228744) (lf 15906480269) (lf 15906480269)) (lf 2056419)) (node (node (lf 14161207443) (lf 131954482479148) (lf 14161207443) (lf 14161207443)) (node (lf 1515671) (lf 131949449314348) (lf 1515671) (lf 1515671)) (node (lf 12618104419007622332438) (lf 8191237151226128269324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980353213)) (node (node (lf 121506572230797) (lf 1035953271707844708) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187741) (lf 135804451143694) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 90170288537626) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375401))) (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 6641611576436974796824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 13288128563) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408036) (lf 990899682778054716) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206988891270258698) (lf 878300893853155356) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11216124835161333678124) (lf 8412724189696705167388) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750412361) (lf 7674737322161552801800) (lf 53331750412361) (lf 53331750412361)) (lf 7852433461)) (node (node (lf 954862087519273092) (lf 954870335466537012) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4362543145) (lf 900825486644019264) (lf 4362543145) (lf 4362543145)) (node (lf 15101239449) (lf 129751768203276) (lf 15101239449) (lf 15101239449)) (lf 17114833089)) (node (node (lf 122606218076311) (lf 864774701003046936) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341791) (lf 12013748250) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 990906277566218266) (lf 6913040483) (lf 6913040483)) (lf 3359031))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 7379409283991684235292) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 1802359) (lf 13490495625) (lf 13490495625)) (node (lf 62129722499121) (lf 8191246189211708604484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113810124972175) (lf 878304192522305566) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 7305550241306580729868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1693419988264583224)) (node (node (lf 3825410057) (lf 1144021520219095098) (lf 3825410057) (lf 3825410057)) (node (lf 12819341499) (lf 1112497968739041288) (lf 12819341499) (lf 12819341499)) (node (lf 14832853147) (lf 7674638246268285353998) (lf 14832853147) (lf 14832853147)) (lf 3326211)) (node (node (lf 6510092319) (lf 1080950781652107294) (lf 6510092319) (lf 6510092319)) (node (lf 35738356260913) (lf 999889283538378788) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 96768029491236) (lf 16443613413) (lf 16443613413)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 107213659177000) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 837755296490553372) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695939) (lf 7231763262812585050120) (lf 1695939) (lf 1695939)) (node (lf 958515) (lf 1062970471626932294) (lf 958515) (lf 958515))) (node (node (lf 114908697043081) (lf 1026927928699289640) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622757) (lf 864786790262095916) (lf 12416622757) (lf 12416622757)) (node (lf 14832804051) (lf 90169349013516) (lf 14832804051) (lf 14832804051)) (lf 2072701)) (node (node (lf 102815008776339) (lf 109964249989192) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860061) (lf 1112503466565697548) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034775) (lf 8191246159524894654478) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 55528357404707) (lf 1080959577745129518) (lf 55528357404707) (lf 55528357404707)) (node (lf 1614019) (lf 999895880608145456) (lf 1614019) (lf 1614019)) (node (lf 16175128805) (lf 8707800041680603316260) (lf 16175128805) (lf 16175128805)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 138548129792120) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 1062957276212330564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 8707755012281399296048) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379382255801213173892) (lf 878307490654584856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189365801) (lf 9297996768450533867548) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465167) (lf 990888684171952136) (lf 5436465167) (lf 5436465167)) (lf 1859763)) (node (node (lf 12147990675) (lf 878300895061114926) (lf 12147990675) (lf 12147990675)) (node (lf 1466519) (lf 8265042160611307880494) (lf 1466519) (lf 1466519)) (node (lf 14967038151) (lf 990900779068473356) (lf 14967038151) (lf 14967038151)) (lf 9335178535360133824700)) (node (node (lf 14832607389) (lf 1144039662764933220) (lf 14832607389) (lf 14832607389)) (node (lf 139100906021021) (lf 16577052686) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510338129) (lf 8707655920994969059354) (lf 6510338129) (lf 6510338129)) (lf 3506473))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 8264952076524132401176) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512069) (lf 120960239165520) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314358828) (lf 8191246184813662093372) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 112159850864772) (lf 954870333855924252) (lf 112159850864772) (lf 112159850864772)) (node (lf 132503030849705) (lf 9371954881531346681884) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271052884099144) (lf 108860778528776) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16443547861)) (node (node (lf 5838659603) (lf 107214464286772) (lf 5838659603) (lf 5838659603)) (node (lf 8120639529) (lf 135802302988339) (lf 8120639529) (lf 8120639529)) (node (lf 1008923978503880856) (lf 7674539167076483022862) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980517089)) (node (node (lf 122606218043535) (lf 85771571003420) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 846775147242684452) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 999920073890840602) (lf 1876069) (lf 1876069)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 12416524425) (lf 8412426952121298173980) (lf 12416524425) (lf 12416524425)) (node (lf 14027399305) (lf 14899634270) (lf 14027399305) (lf 14027399305)) (node (lf 1974509) (lf 8707800059272789360708) (lf 1974509) (lf 1974509))) (node (node (lf 783713206245908614) (lf 1008913529518686238) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 417811) (lf 8855337962174994251806) (lf 417811) (lf 417811)) (node (lf 6107603027) (lf 7305604284502109274124) (lf 6107603027) (lf 6107603027)) (lf 8389615675)) (node (node (lf 10268893321) (lf 1026927930309902400) (lf 10268893321) (lf 10268893321)) (node (lf 12819325083) (lf 120958292656136) (lf 12819325083) (lf 12819325083)) (node (lf 14698569883) (lf 96766553096206) (lf 14698569883) (lf 14698569883)) (lf 3383707)) (node (node (lf 6510092313) (lf 1080956279210246184) (lf 6510092313) (lf 6510092313)) (node (lf 4362575921) (lf 1112518861339328548) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 8707709969688055742500) (lf 16443547813) (lf 16443547813)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 107214867136570) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 1080949679992438812) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925315) (lf 78074452492296) (lf 1925315) (lf 1925315)) (node (lf 811091) (lf 129755660517446) (lf 811091) (lf 811091))) (node (node (lf 936828446616682632) (lf 1135014319756378152) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 95665565057068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804051) (lf 7674638245168773726220) (lf 14832804051) (lf 14832804051)) (lf 1711436586065690684)) (node (node (lf 981886983952629915) (lf 1035944475614822484) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738221912093) (lf 9396215820) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 114358739402766) (lf 69825364418591) (lf 69825364418591)) (lf 3375385)) (node (node (lf 55528894341157) (lf 1080969473349779520) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 16577331248) (lf 1613893) (lf 1613893)) (node (lf 16175128745) (lf 14765293604) (lf 16175128745) (lf 16175128745)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 7379409281792660979736) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 16577495108) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 114361021104176) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399556) (lf 1026927927625547800) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62125695688745) (lf 8265096193911231774748) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448519) (lf 990895281241817096) (lf 14027448519) (lf 14027448519)) (lf 8121131109)) (node (node (lf 12147957893) (lf 954870335063883822) (lf 12147957893) (lf 12147957893)) (node (lf 1368215) (lf 1080959576134516782) (lf 1368215) (lf 1368215)) (node (lf 122609976631447) (lf 990906276626694156) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884563509310)) (node (node (lf 2080595983) (lf 1144040762276560998) (lf 2080595983) (lf 2080595983)) (node (lf 139100905971869) (lf 846761396367941658) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321437) (lf 990895282449776666) (lf 15101321437) (lf 15101321437)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 8265042148516679974936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614601) (lf 13959618640) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 999920076172542012) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43433863667727) (lf 1035935127148740636) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751733905) (lf 1035913684256079900) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 114358336749576) (lf 123709085556881) (lf 123709085556881)) (lf 991351)) (node (node (lf 10671546515) (lf 900827140340645946) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 806229004821676040) (lf 12416622745) (lf 12416622745)) (node (lf 123159531028632) (lf 6936714440123032567822) (lf 123159531028632) (lf 123159531028632)) (lf 139654890127584)) (node (node (lf 999903581552459926) (lf 1008892088102420508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 891811143516471332) (lf 17114341567) (lf 17114341567)) (node (lf 64328208785445) (lf 122056126218266) (lf 64328208785445) (lf 64328208785445)) (lf 3178813))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 15704998062) (lf 9371657643955939688476) (lf 15704998062) (lf 15704998062)) (node (lf 876623) (lf 16577822828) (lf 876623) (lf 876623)) (node (lf 16175177905) (lf 14765555780) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837191354310790) (lf 1135014319085289502) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1466515) (lf 864783491727196200) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 6493992581253686394892) (lf 14698602707) (lf 14698602707)) (lf 16980599019)) (node (node (lf 12416393353) (lf 1135014321366990912) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 1112518859460280328) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 8707709957593427836942) (lf 139103322218653) (lf 139103322218653)) (lf 3326217)) (node (node (lf 1297089473536049176) (lf 117657408553004) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953575601) (lf 846773490995847216) (lf 12953575601) (lf 12953575601)) (node (lf 9003074083391570215076) (lf 107763145932836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591))) (node (node (node (lf 9740061028098481635332) (lf 117660831580246) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1360121175547961382) (lf 6862972507520915324956) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14832771277) (lf 990876589543866376) (lf 14832771277) (lf 14832771277)) (node (lf 2023669) (lf 8707863116264642429008) (lf 2023669) (lf 2023669))) (node (node (lf 936845489248239752) (lf 107214866432044) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 516147) (lf 900825483422728236) (lf 516147) (lf 516147)) (node (lf 16443416773) (lf 96766418878476) (lf 16443416773) (lf 16443416773)) (lf 16980598973)) (node (node (lf 1946378253) (lf 1144030866671910996) (lf 1946378253) (lf 1946378253)) (node (lf 68723570810909) (lf 846754799298174990) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424395685918) (lf 8707863079980758712334) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195163)) (node (node (lf 88255274414891845003001860) (lf 1026930675867746376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 1062952873400696883) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369576617) (lf 7231970450385677025328) (lf 15369576617) (lf 15369576617)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 8264898033328603856920) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 135804451602502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 8707863098672456384560) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155085) (lf 1144021517937393688) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 9371900838335818137628) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893165199) (lf 7674728314962298044424) (lf 13893165199) (lf 13893165199)) (lf 8389566549)) (node (node (lf 954848893111255172) (lf 1135014320159031342) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543157) (lf 8265042170506912530496) (lf 4362543157) (lf 4362543157)) (node (lf 14430150809) (lf 1062970467734618124) (lf 14430150809) (lf 14430150809)) (lf 17114587327)) (node (node (lf 4228112399) (lf 138551552344184) (lf 4228112399) (lf 4228112399)) (node (lf 4362592315) (lf 120956614238234) (lf 4362592315) (lf 4362592315)) (node (lf 15101305041) (lf 107762474844186) (lf 15101305041) (lf 15101305041)) (lf 3391797))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 11342766217) (lf 1080947481506611224) (lf 11342766217) (lf 11342766217)) (node (lf 14027399365) (lf 129757137494124) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399416012) (lf 122058407919676) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9961593105864873598986) (lf 878294296917508126) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1080961229026295952) (lf 1134992876326813724) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353681) (lf 8707863076682223829000) (lf 132506252353681) (lf 132506252353681)) (lf 2089207)) (node (node (lf 14429642887) (lf 1035935129162006586) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1112492471180820488) (lf 1531963) (lf 1531963)) (node (lf 8255135771) (lf 8707601871202370748430) (lf 8255135771) (lf 8255135771)) (lf 138554573062336)) (node (node (lf 4362330141) (lf 86871082631198) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 120957285326884) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 7305703376888051138596) (lf 15906676963) (lf 15906676963)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 8264898035527627112476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695949) (lf 7674476113383164837896) (lf 1695949) (lf 1695949)) (node (lf 16174948529) (lf 8191291226307494019142) (lf 16174948529) (lf 16174948529))) (node (node (lf 97316511015049) (lf 878304193193394216) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363716797751741530148) (lf 7379562412976084877352) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1531287650685304900) (lf 7674584201973245181964) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 17114816731)) (node (node (lf 85232590831888008332066826) (lf 1008916280780783688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 16577003528) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 8707745986390446866446) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260685)) (node (node (lf 1368227) (lf 9664659500) (lf 1368227) (lf 1368227)) (node (lf 12953526449) (lf 1112503468981616688) (lf 12953526449) (lf 12953526449)) (node (lf 15504007367) (lf 8707755005684329529380) (lf 15504007367) (lf 15504007367)) (lf 3195211))) (node (node (node (lf 9740205152083657170948) (lf 131954482741360) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819243183) (lf 783712105122873372) (lf 12819243183) (lf 12819243183)) (node (lf 15906480325) (lf 7674584199774221926408) (lf 15906480325) (lf 15906480325)) (node (lf 2007219) (lf 14899970142) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 117660831105068) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123072213014) (lf 109959216431148) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832804037) (lf 103363488743436) (lf 14832804037) (lf 14832804037)) (lf 16980549853)) (node (node (lf 10537361549) (lf 1026943873429831776) (lf 10537361549) (lf 10537361549)) (node (lf 95509714830349899919622172) (lf 1112496869630050318) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699579551) (lf 7305649328194964455450) (lf 140202699579551) (lf 140202699579551)) (lf 3326241)) (node (node (lf 125906229436579) (lf 1008922874427998292) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 891820490371940420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080990369708572840) (lf 7305793455477668479024) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3490135))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 123154966970464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 120959433859140) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742819) (lf 107763951239216) (lf 7315742819) (lf 7315742819))) (node (node (lf 110511187435657) (lf 878288798956634136) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226767) (lf 8412553052910864777244) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 7231916385199915925512) (lf 1695823) (lf 1695823)) (lf 2056403)) (node (node (lf 14161240211) (lf 13087211564) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 8264952088618760306734) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248573974) (lf 8707745985290935238668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104664527069)) (node (node (lf 121508719730843) (lf 1080989267981631588) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 999877188910473230) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 7231916395095520575514) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3408169))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 7379481339386699038744) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 13289021510) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429734148749317144620) (lf 8707746011679214305340) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997285959254020) (lf 878304192388087836) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124835161333661736) (lf 8855446047466539712540) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192777) (lf 990900778800037896) (lf 62128917192777) (lf 62128917192777)) (lf 16980549861)) (node (node (lf 1237015) (lf 1008913530995081268) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 8855446071655795523656) (lf 4362543129) (lf 4362543129)) (node (lf 14295834777) (lf 6051225688587089690638) (lf 14295834777) (lf 14295834777)) (lf 17114734817)) (node (node (lf 105014032031887) (lf 1080947483117223960) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 16577151002) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 8191291202118238208026) (lf 15504023779) (lf 15504023779)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 7822131141761518780444) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 2023644) (lf 13490495625) (lf 13490495625)) (node (lf 202317723697200) (lf 8707755023276515573828) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 113811198713999) (lf 878307491057238046) (lf 113811198713999) (lf 113811198713999)) (node (lf 434227) (lf 8264952079822667284510) (lf 434227) (lf 434227)) (node (lf 8855446076609906933904) (lf 8707502790911056789516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 206716307161144)) (node (node (lf 1261038683667218440) (lf 900827140743299136) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12685107355) (lf 936847137911209992) (lf 12685107355) (lf 12685107355)) (node (lf 14967070931) (lf 990888684574605326) (lf 14967070931) (lf 14967070931)) (lf 3514795)) (node (node (lf 4362313753) (lf 783718703803252776) (lf 4362313753) (lf 4362313753)) (node (lf 4362592317) (lf 1062939679261089828) (lf 4362592317) (lf 4362592317)) (node (lf 15906676933) (lf 7231970443788607258660) (lf 15906676933) (lf 15906676933)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 13087408172) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 954848888547016732) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794255) (lf 7674485120582419595272) (lf 1794255) (lf 1794255)) (node (lf 1007715) (lf 14765572166) (lf 1007715) (lf 1007715))) (node (node (lf 114910844559501) (lf 1035935127954047016) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685058213) (lf 900815587817930796) (lf 12685058213) (lf 12685058213)) (node (lf 14295916741) (lf 6936768482219049484300) (lf 14295916741) (lf 14295916741)) (lf 68727732019261)) (node (node (lf 120409073901723) (lf 1135017070347386952) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221977645) (lf 135804451127308) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 8707754993589701623822) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 29140078370853) (lf 900818891184865332) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 1062947930162167856) (lf 1630403) (lf 1630403)) (node (lf 15504023753) (lf 114360215797796) (lf 15504023753) (lf 15504023753)) (lf 3293521)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 1144052853481914492) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821732469624815622) (lf 1112518863486812228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941739) (lf 108863462883376) (lf 1941739) (lf 1941739))) (node (node (lf 7379454313395251101828) (lf 900827138058944536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622125) (lf 9371783744745506291740) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 96766150443016) (lf 6375989319) (lf 6375989319)) (lf 9224480056518695862450)) (node (node (lf 10537345157) (lf 878304193596047406) (lf 10537345157) (lf 10537345157)) (node (lf 1564839) (lf 8855337970971087274030) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 8191246158425383026700) (lf 14967038103) (lf 14967038103)) (lf 2089087)) (node (node (lf 121508719730829) (lf 1080990367493259366) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 738675004706947098) (lf 106115557138589) (lf 106115557138589)) (node (lf 193520556818512) (lf 96767358402586) (lf 193520556818512) (lf 193520556818512)) (lf 3522857))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 8855247886883911794712) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 110514274869385) (lf 135804451684432) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 8707755018878469062716) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112160656195725) (lf 963877533110681628) (lf 112160656195725) (lf 112160656195725)) (node (lf 106114751783057) (lf 1026906485001322524) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271053890756686) (lf 990906276358258696) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547829)) (node (node (lf 5838725143) (lf 1135014320561684532) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 2023475) (lf 8120639513) (lf 8120639513)) (node (lf 123159665344664) (lf 990876589946519566) (lf 123159665344664) (lf 123159665344664)) (lf 16980517057)) (node (node (lf 122608365592719) (lf 864776900026302492) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 882803944261713956) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520133) (lf 1062970468674142234) (lf 59930162520133) (lf 59930162520133)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 8855148809891132719132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646729) (lf 16577708126) (lf 1646729) (lf 1646729)) (node (lf 16175177937) (lf 114362363281476) (lf 16175177937) (lf 16175177937))) (node (node (lf 927828394321764486) (lf 1026927928028200990) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482931) (lf 8855446048566051340318) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 7674539165976971395084) (lf 14430150867) (lf 14430150867)) (lf 8523833403)) (node (node (lf 12416393353) (lf 1035935129564659776) (lf 12416393353) (lf 12416393353)) (node (lf 16845856923) (lf 135804451094536) (lf 16845856923) (lf 16845856923)) (node (lf 16846119067) (lf 7231970431693979353102) (lf 16846119067) (lf 16846119067)) (lf 3178761)) (node (node (lf 1297071879068287000) (lf 102264245534764) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 11806208975238779568176) (lf 11006271524) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 103365099356196) (lf 15369543845) (lf 15369543845)) (lf 3293509))) (node (node (node (lf 1122313) (lf 107215269789760) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 85769960390684) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 6493947543058389352456) (lf 1925339) (lf 1925339)) (node (lf 811059) (lf 999920077514719312) (lf 811059) (lf 811059))) (node (node (lf 7674638247921714299016) (lf 1144021519011135528) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 466995) (lf 1008905279020367916) (lf 466995) (lf 466995)) (node (lf 14832804037) (lf 990888684440387596) (lf 14832804037) (lf 14832804037)) (lf 1711436585663037500)) (node (node (lf 981886983818403986) (lf 1080980471888609364) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311917) (lf 16577036300) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664186958) (lf 999920073085534222) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3408153)) (node (node (lf 88253503491431971867082756) (lf 1135012668878323776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 1112496872717058108) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503794345) (lf 8707863092075386617892) (lf 15503794345) (lf 15503794345)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 8855148807692109463576) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489772093634) (lf 936857586157355078) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722712165) (lf 999920075367235632) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 106507) (lf 1080971123154092056) (lf 106507) (lf 106507)) (node (lf 62126769446959) (lf 8855392004271011168284) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 8191201120230085984264) (lf 14966989007) (lf 14966989007)) (lf 8121131093)) (node (node (lf 14295670937) (lf 1026927929101942830) (lf 14295670937) (lf 14295670937)) (node (lf 2023591) (lf 8412580087702768582708) (lf 2023591) (lf 2023591)) (node (lf 9076798001593970114710) (lf 8707800028486463782924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902398014)) (node (node (lf 6375596059) (lf 131954482544752) (lf 6375596059) (lf 6375596059)) (node (lf 1135012671898730676) (lf 846775146571595802) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15101321425) (lf 8707709964190497603610) (lf 15101321425) (lf 15101321425)) (lf 3211569))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 8855337958876459368472) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646791) (lf 16577593424) (lf 1646791) (lf 1646791)) (node (lf 9298240007368016167116) (lf 1062970470955843644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 107212853674012) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030800529) (lf 1080949680529866780) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178579089) (lf 999920072682881032) (lf 132505178579089) (lf 132505178579089)) (lf 1040503)) (node (node (lf 14429642899) (lf 954870335869190202) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 806234502379896840) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 7305649321597894688782) (lf 1794139) (lf 1794139)) (lf 139654890127552)) (node (node (lf 999903581552459918) (lf 1026906486611935260) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325103) (lf 936838887815667748) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426180) (lf 129752707727386) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195197))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 15704998050) (lf 6862945485923151052828) (lf 15704998050) (lf 15704998050)) (node (lf 647179) (lf 6051162634893771505672) (lf 647179) (lf 647179)) (node (lf 132507057660081) (lf 122058944790596) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 79724190736521) (lf 107213658357800) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 1080956277062205480) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 6936714439023520940044) (lf 14698569875) (lf 14698569875)) (lf 16980599003)) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 9127223304) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 103363622961166) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178765)) (node (node (lf 11208532131) (lf 123154966773804) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 1112496871911751728) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 7674737337554715590692) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 9740205143286557491204) (lf 123158389719136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142112670088899641358) (lf 7822203199355556839452) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15906513101) (lf 8707556831907562078216) (lf 15906513101) (lf 15906513101)) (node (lf 2056437) (lf 122059750096976) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 107215269134380) (lf 1204243) (lf 1204243)) (node (lf 417831) (lf 1080969471201902636) (lf 417831) (lf 417831)) (node (lf 1745093) (lf 7231970430594467725324) (lf 1745093) (lf 1745093)) (lf 139105067180253)) (node (node (lf 4093878299) (lf 1026938375871692886) (lf 4093878299) (lf 4093878299)) (node (lf 68723570745373) (lf 846775145766289422) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025195679) (lf 122055320911886) (lf 123710025195679) (lf 123710025195679)) (lf 3178785)) (node (node (lf 88255274414894044026257412) (lf 1080973871396290632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 1062952874139287612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16174882985) (lf 7305757426680649449520) (lf 16174882985) (lf 16174882985)) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 783709901133545496) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 999907980940656710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722662957) (lf 122057602613296) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 24740957888517) (lf 878294296783290396) (lf 24740957888517) (lf 24740957888517)) (node (lf 62126769446953) (lf 8265105201110486532124) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972559) (lf 990899679288393736) (lf 14966972559) (lf 14966972559)) (lf 8389566517)) (node (node (lf 954862087519273106) (lf 878304193998700596) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825639465) (lf 8412616123096857378880) (lf 3825639465) (lf 3825639465)) (node (lf 15101255833) (lf 14765096972) (lf 15101255833) (lf 15101255833)) (lf 1148555360443547838)) (node (node (lf 6375596047) (lf 139651063988344) (lf 6375596047) (lf 6375596047)) (node (lf 4362592303) (lf 120958292803610) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 7674737332057157451802) (lf 1843421) (lf 1843421)) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222821) (lf 6198817663272125448220) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399365) (lf 135805525524588) (lf 14027399365) (lf 14027399365)) (node (lf 1135037413930598604) (lf 129754989428796) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87420906365063) (lf 107212987269150) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564880016) (lf 1144000075715772444) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8855446076609906966728) (lf 122054918258696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2023655)) (node (node (lf 7895918115861830975622) (lf 1080971125435793466) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638710399003) (lf 882803942382665736) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967087323) (lf 90169483231246) (lf 14967087323) (lf 14967087323)) (lf 3162371)) (node (node (lf 6509813789) (lf 864777999537930270) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 120958292885540) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 7674638258362913259556) (lf 15369789637) (lf 15369789637)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 107212585435160) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 756690507358601244) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679555) (lf 990868892962357256) (lf 1679555) (lf 1679555)) (node (lf 16174948529) (lf 8707800060372300988486) (lf 16174948529) (lf 16174948529))) (node (node (lf 114908697059465) (lf 878307491728326696) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716799950764785700) (lf 8265042157312772997160) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 186924762046546) (lf 990882087370522636) (lf 186924762046546) (lf 186924762046546)) (lf 17114816699)) (node (node (lf 85232590957989897477251082) (lf 1026930679290298440) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570860085) (lf 891811141905858572) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 107761669537806) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293453)) (node (node (lf 15235080355) (lf 138548129792044) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118384) (lf 120958090633264) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959)) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 13087408248) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879702671) (lf 9297942725255005323292) (lf 11879702671) (lf 11879702671)) (node (lf 13758931085) (lf 990882087102087176) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 15839494252) (lf 2056439) (lf 2056439))) (node (node (lf 1269907) (lf 123158389325868) (lf 1269907) (lf 1269907)) (node (lf 1515699) (lf 1144024264971190316) (lf 1515699) (lf 1515699)) (node (lf 16443482325) (lf 7305793435686459179020) (lf 16443482325) (lf 16443482325)) (lf 16980549821)) (node (node (lf 12684861595) (lf 1080987068958376032) (lf 12684861595) (lf 12684861595)) (node (lf 95509714816837451367415836) (lf 936826793187762190) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194702) (lf 7674584209669826576410) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195173)) (node (node (lf 125906229469349) (lf 1026937272937513044) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 1112497972765573188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 126459139653800) (lf 7674728336952530599984) (lf 126459139653800) (lf 126459139653800)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p31403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x359c6a88629091a358c41188030ebe33e4662848b1f32359267cc4571f39206e7d981931f5a122c22a881b1c5a38bc0d486291b2633e422b845302ea3cca67cccf9091638b47158f998a7e120c0c585951f45206e7d6848b090e115c40d8f99079a2074411884510061e5c3af82a504de3ef4654805b01a2035c7ce8d0e9f7b206c2458f991042209c73183cd1f5a20744228797054e1ee43bc8e691f66064c7d0822b1a1e376c241803f1f7a3efe0b980b09f7b073c1c0814105ae062c27981248ef7209c3bd4fbb82f605dc666481b9f5a3ecc0c981a910353e8e27985589037115c22a84531cda399c6d18629079a05dc799881b103a344c42188450ee61de40ae81cf01ee05040c5803d1f453ece2468d691f6638c27dcc8151076215a7dace6d1f42344a7d9cfad090e3ecc7d48cad1f6a3ede2458e6a9f6b399c7d684870a7e3e441e684551f261c747368c270c5220744228797054a0a9c1378227045603546ef801100360194031831b05ca080a7d9c4a30516121c1e68f9f108a1e5c152826f1f63034c7d7c0d500b603d27cfc455103a18a47cf4f938a7e3e4a7d6ce311f57098c7364fa980b6035c0674fa787ca11fc02085cf07fd3e9607f8ef09f4713cc08e4fa180523d8a7cfcd1108ae1d647cec17b01493e6e07f854b02d53e6622a8e691c5a098c3144f978eb2207422a8629195634447cac02901453e4e2c885849ec711547b14f918d821af42c44f8f894a115c228858b0aba156c7af84db1e553e36230845d1f171b0435e857e9f13118c14281dd04a53e1e7c28f8704c238827c3ce3f1f0b09941368dfa9f07115c229845f02ba03dc7c0c1d900493dee05087570eb2210c42287730ea2057400380789eef00a403c416d868e05b27afcf5f1ef63dda7bfc27f1de53df608e838f02413dee23d8f798912399a7bbcf5f1eeb12247244f738e0a3dc6279818d0ab53db60ec82589ebf3d7c2468f6c8dff00ec04846f58dea1bfc3474f6f80c210bc20d4f6d88be11747b68067086e3b927b6cd5f08f635ca7b5c1d904093cce40d88231086200c3b9875f1e653d8e7b180a29ebf3d7c7ab4f6989ee0472751c6291d4602927b3c45f1ecb0b5416980249ec73a8c3144f61845607ba7afc48b08f639f27aec141039a024411382a69eb713cc2974f5990061e6a7abc48b1cad3cae0188f2a9eab004c7a9c48501613d46126814f01213cbe022847b1e5d3b2e2408eca9d07083c7414f4f9006208a7a6c47f0161161e02384008b07161c23385829e9711a423785809e9300ec22284009e8f1b2c389c6b70e253d16279855e8ec71d8c421874e8fbf1f7c22d4f438f961f8a7a0c031014612ac79fc7610f7a1fa23a9c8330ea53c5626d855690a33c5442847a5908a20721a1c7a505b50566164815906853cf616483429e771efc79cc85310a13cde29c81a102b93cd679380a29e670284001815c9e631d943e5c8450f953cbe27783fc9e5b3a9c3ab4f2b81423ca61f98f278ec21ef43e84f25862a06c2791c7d710661d9a790c6b91d053c7e0a8808c8f5f214c3d74f1d8b7a1a3a784cf0905b53c6e22484be9e3314342c04f0b89ca1a3a758c6b506463c2a3d1c22f05fa3ac43c247498e921e8a16dc2c705b53c5e42587ec8e8f1d1c0a34f1590a620d2788c6b51e2108d678782348f1720b43c54f138f8620e641d88388e8f1d1c41f4f11846a1b14787c78b105a20f2786c32d0d6a0b1c34c81e71e171b1416c8f098f3a20da783c3c1036106de2798122836706cc18881b68f8b1d243e24f058b3a1562781c59d0aad1fee3fd8817905a205a3b7c84b0edd1db63fa876c8f4b1f043cec84b0f391d363a687a505f91e2641d87889023214c408482b905a20aa344c68906351dc62118b428e8f1d1c3b84f0185a21af436f868e85db0b3c1764eff82a2024277ec3a30d9a0d0616483409df7113c0484ef983d208ba77bc81110a61e123fac8530fe93bd63078ef383b2094a112c1d704493bc62a2816a9ddf13f42ac4eed81fe05aa775c03f1d413ba601e80aa9dcf0f741ea831a9dcb143420c4ee3890a3b8601f80ac9dbf207c76ec8330f99141e35d85069db7120c01e818b01553a560208e949db31e4c41d87a888370f9c20d4795808211fc05642778d6e0eac38a827710b220b43ca4ed7805e097405182a31dab1d6442287969da7033c068808f011a04ec1de8ed186763a6a3a1c0a30eb61d0c3e683f49d9f0f842d983f49d9b0f842d9803307e93b2e30784709d9307843474ec78f9e3b1640187829d8712642614781805e1e04051c09701453b06327863a9d7f00cc11584251d7b013c03c4ebb813202ea75cc27f01a13ade00d80151d6b092c0474eb3909620ba3e9c8430fa53ac642987a49d5f015405d4ead848e023a755c7571d53210c3b14ea790861dca752c775108a1d92751c82310061d7a750c47901591e060f9875b10661e02264c49901a1131e263845d09913a7e34e86ea900b201c4024e9d873a0b241ab8340821f132c28141098212043c0124e9b8d7e086418d4e9987761b7c1a84e978d42187c7454e9588fe0ffa749c6bd1d2308842f14e8f842209d258bc32306522c5a746c517026614d2745c5a50b713a2618e82c703da0d9c16c4e87849208ec18d4e85863a0d541e74e838b4a176258ac29d051e2c52361c6b50d85) (ReplayFast.packedGroup 6 0x1a3a685c07d04c6115468586291046200c3af8fd1891233e468c4d0b9fa21b9403e8d0b1faf123c2448e769fa301f47e886e5091e122473b853f0aa53f462448d1908f6122413184551c9e0f340bd8cf90ebe200c411879b0f76189c15282a70b5a16cc13782271fa2379a7eac81d108a1f8a05ac4db0abd01f605a8e3080f701f4000807a816b02d47334fd38892131a7e7c65908e63f3a7e8c1d9008626d2794c03108ae11442ae855702e6136c79480a6816b02d42ce8fcd01693f3e21e84be880713f41f2804508053f3623a84871f77196478d4fad81ca3f323fcc83b0ff1146e28d85809f5707641034f9b87d618442384f838c263e0a7c7c05b01be033a7c1c6110d1d342e241853f1c59129602d80d701a102d673384a51a1602d27aec05b006a035c0474d0b89061b940c5859f1a15391e3f4877d8f7a1df2720c53f09061654716c18b0ab912962528e669b3f0f340e94d0b89e615824dac463040e0b5c1bc833d04b1129625287ec8edf0cc41ef44a5816a1294372853f0b2a154e2798556894b12942468e60894b1fb43b7847b1c5a121c22b84550aa6129460c8e5f1a1639046b080a5079a1d7c40188230f36189c15282a70b5a16cc13782271bae034c06881af035a004400d80651c8e081a252c553094a39b22a9cf9b02f63312252c0b508c21b942a989b9090e0f344d787330e52156c4da857f094a146c4d845539ad2154c7c6847b1c5a0f346cf4e47859e0c6c19889d09b3f121c22b84551a26309c72480a50ebe200c411879b0c4e0a9415385ad0b6609bc1138ddf01a603440d781ad0022006c032820705cb0b9418d476f88f638b414580f101ea1dbc6cf8e5f1a1605ec7234d9f9c5a122c6878e6902f63d723b7c28b01e211ec7168f9b0ede367c72f476f851603c47cd876f01ea016c2308e2d016a1b9424384571f0634441e680a51f1e1d7c3ac8803108a1e6c3bc82a503a609bc0c980d49f070a2c0788f9b1f051dbe23d8e2d02e61dbc7238e5f091639a2723c28b01e203d402d848708ae11547ae8d0b1c8202941e6875f0eb2200c42288230f361de431382a50b6609bc7238dd69ebb016c243845708aa122c6878e45079a02943af875910062114411879b0ef2189c15285b304de376c723c0d50072064c7ae47ed9f6e39823b7c173051603c407a805b00de11ec71680b5090e115c22984511f56397c6888e47079a02943af87570eb2200c42188450f361dcc3bc82a5054e09bc06a81930352073c0e98da1065612940ae8f2b01f203ec34e84df028e1dbc3f64fab82e63e0e23d8e2d1b3d3d760e781d3089e3d726cfc28b01e203d402d848708aa344c72483cd19f21d7c3ab88031086208c3cd87730c4e0a942d9826f1bbe035401c819303523e0c6d140b5816a38c2666c18b1d45206e0f0825886f7113426340b590363eb405a817306f6096c1318e5f1bba11e4751437b816a05cc7d6881b06f63f2c6cf437b816a0f340b98fad103611541bd847901ca3a8c6668fd1054d3a8e01f80b086f70f341bd4c5b88e203de1f5868e816b3eac22a8c5b1f5a3eec40d80f71d460f347e780b51cc211e4243877903a6162c260844d10363eb47dd83cd1cc21e5c1538eeb1fa332b41158dde9f9f3b6c6b14fcd889613027ddcfad1036115473080e51d4609bc62d83cd08aa1e5c1538e6d0c52208441387b91f760df27e0c01f02353eee19e8cad0456377c7dac1d904a13a8e1e684551d453eb67d6817b1a253eb6716845708aa39b4314882310061d7c0528d128f6f21143db4f9786720f7a6cfcedb1cb503de71880f710363f047cb8173079a3f341bdc17308aa397c6cf8e5b0c5200f407f8545104205bc413833d0f720dec16b81b69f3f004c0b74f9781ee206c7e084551f5a3f42751c2a5199b1e5c62dc845103a3f4207bce3108aa38b407b8173079a3eec0bd8d111a1a18a407f8545103a20840b78845104e0cf43cb87b906f60a9c16b81b7006e010c62d822b19b503de7168455079a3e7c0c98ea301ee3f441e68487103a21143bc8797039e0a94153826f199a016c06840f7879a3e7c0c9815701ee344a751c81b1c5a3a8c1e68f9f032611547e780df1f2e21143bc8797039e0a9c66686291f6a32aa666c141079a115c4108823104e200c3dc875f0702029416b8ccd18b608ac6868cdb008603fc0c0811a9d47115c22a8e5f1d46342a7e7ce2d103611540ab8fd3032603dc6858d1101be3f3c3144fd3879a3e7e716848708aa3e7c4228797054a09bc06a805b1f9e3f463148e6c9f9f115c41188030ebe02947da8c5a9f9b036c7e5c4791dd1367e0bb8d9e9f93033c00880aa9f4711e406d84871f453f1e01a8ea09f5b0f34243881d1042211441387970f720a94153838104de089c16b8fad04563f1c068805b1db6329a7e3c0d701b632927d6c4871f8e036c7d680d09f8f375c7e2c03f1f8707641014fc184b6098c6ee8e5f1f7b036c7754fb38a9605c27d6c0111d413e8e32c859b09893e6e7cd81a91f753e6e0b98f9b1f7503de71683cd1036115c22a8453014a1d7c3ab87591006210c42288230f361eec3b987790c520a941538381039e397c6d0826f05ae057407b8fa31956016c06f84c89f4705041158ddd0086046c7cec12109e60642799c8270f7138b613182611a21364e3de8760903711542468fad1036)) (q (ReplayFast.packedGroup 6 0x1e8e7bb807706561e8a3d4c2fd0f5220ec3c982748f4f3bdc117479b9dbe189a3c1c42300621e0c25647558f7a1d523c1c7e31d32028204ac4270959024e049801101291dce1f2847b09de011c1fe4761809e3dda040c4490a6501f6040807d1c65110617e86731d661e9a03ec07d09121914717408180fa020422084508eb3091418d451b83460c6a22bc5410d1d11463f6848f1ced1106244848b0c8a39a2207c44f0119020622080811ce50cfe126831a82d705ec7eb40819f221104040807d090e39e419f817302ee05ac6d5433f84c60f342ca8563081e064c0d48dab0a361ed419f8edb079a121c22b84531fa21d7c3ab87591006210c422879b0ee61d443bc815d039e074c00180f90282114465a805b104e3e1c068451b881e06a46d5819304c616542b1861d1db60f3422b84531fa21d7c3ab87591006210c42287830ee61d443bc815f02ba073c0e9835f067e002c00180f9028207dc6f38451196a091c4134451986230d40a288230b1e08a440482fd0f8e1eb2207c263079a165429f8643090e034c067858104de0044024850108a2103c7e884830159103e3af876110061ef43cd8f1b081d11462438f9301a60efc0678063186630dc032831b00b632d42ca853f0c861144372861d1c821cf468c833700522094210851b0e86155c23d8e4e9f47010c7d5444180fa12242204775908a1dd27cdc33707bd02067c88489010239ca40dc61110353b4629a86031da217e2412c6030c02169c2f1440f88aa114441287d9081d3e46220807c9f0f09bc78dc2270541103e31585ad0c0617ec210840e9047013c03c8075084210940a08e4f09de14d2040c08100fa11042448c3718661654241853f090e390437e86f303163f6a040c28b01ea01f422084891a3209841e6817b1a16165472784891cf2346407a845708aa02943af876110061ef441187bb0fa2020478d83810c560b5c2d685b31bce00e41238faa9e3700c432184510dca18741fc84db0e7a1cd429a871d02aa0f7a040c4571a3202943b087bd0fa21d7c40187bb006239e42288421011202041fa85ad0c3a16cc1c08de705ae3eaa220ce6d0c8a398213cc3e508e60ff203ec27900fa12446ab827900fa123c71e844102e609e467c84871e363f2c7c3416b8a9606a40b54f8782e633f471c817508ea14fc2c985591b3213040d4851a9e3709e478d8e389ef733ec794c1751b293c6e67c80df01b611040b9827908ea14fc2c9855d0dca0a2c71f8cfd19363e1c7d0444184f201f424784411c793b663a88e99908a1d622d0c5a1097d110667c8fa3088138b61f484708883110413c8e389a67165c25f4c4587ca011c1ff444180fa33e413c853f0b2611d424384551c7e33f41328ed90ebe200c41186290dca311464d80df098210842208f291c5131162ab8d33084a3112699c5571e52311627e8e28971b0b4474c416b82d6006406749b580523dea40ec287063509e603e848f04f2207473e482780b600dc045481f8aba156436c86a91fb1207667c859d1039133e1d984cf03710d4616883b906a120767e68cf884f333e403e8491090e09e42cd881d103d20860bd817719a1207e0b9881f104235cc23c80db03523f22410c1771b61207e0bd8d1e903b05cc23a853f0aba1564354853f08ea05cc0bd8177103a2e2c5c68d3301fe13b40b786d91f35207629f881f103a334a40fc0db1db520760d48eec881f175c20747b985a20d42267c30507bd09e667c807d099e1ee4248827908f2121c2cd8fba84f3064c13c81a91ae509e66228c411a3e09e46d847b999f2164c7e644cf99f201f424884cf0f723e8c6b947cd879a0a923dcc4cf00fa12446b984cf1cfe133c67c859b04c6121c7c7845708aa347c65d83cd014a1d7c40188230f361eec31382a5054e16b41378227045603546f68011003619644da8f1a899f33e403e8491090e115423a853f0b26161426787b91af20f3413188210c52207c41987cd103a124423a848708a219647e784bf15ee357c2108725005a3c541f948218a7e164c23a86e51c5920767d68c6c8f7314fc2c9858508ea036c26284c10a361c842ab44cf890e14fc7c88cf90b2616142c0847500fa124422b84550f722e2c6648d7904ca02943af8803104618a43728557099e1c647cd84f10aad1ee6243853f19f2164c23a807d08ae11447c787b91a4a33041e68261005202943af876110061ef43cd87bb0fa20a94153826f044e08ac06a8df30022006c40e86e507020b5c10385ad0b9e3fac72c481d8aae13bc72c84251e511ee62438cf91f1e01f422a845104c63f9c314881d103e20844228833104e1e5c3e687b91fd231841e68381054a0a9c16b826f044e08ac06a8ce50022006c10385ad0b9e34240168feb884a0fd27f4c4550c52208c401875f1db13f9e67c85930a7e11d437285529fcb184c3474fe383b2095a40ac83b10293f86267868e99f301f467c84891c6520be41786728f6b115c22987b49fbf00f40be80ff02453f7600d820499f301f42448e730b3e33e27ebc177199d1ed61be815f1d4e1ed276cc4570149342e1f284471e5d33e603e84891a1639e213cc177079a115c229826119f21d7c3ab87591006210c422879b0ee61de415282a702ba057c0e7820d074603e419582fd1db209e2685c07d1a163e647eb4fdb8ab23f662768f9b9f36) (ReplayFast.packedGroup 6 0x43161dc816ea187143429550c18fb61ba285fc5ad03ed42f63098470a17706547db50b989de42de21583fca16b038c05650b3885e3cba858c03709fa100c08e81230d5e053c17650af8b22155a856c0ff030241ca851c05b21450cfe11e833ea0fb055483e4c5b8dee412c62d50ab8a7e3b2a140c0cf05020342854c3ef12993bfe1238efea14f13b4825481d850a2072852c1ad035e0c6a140c3bd0501428e06e8eb8a143060407f816ea13f1d4484ece991f75145628a84d8a13707f4012458789ee173c2c35099832e14e40ae50978b3e155a84ac5e30bf5424e03180650635146e0d3851a8a7714ec29e84df0ce71fc433950918996169426f85b90fdf1ffc3f7508f841e1e9c405508d8996140c26f8f170fed422e23e8ff2a10f02348438090a11311f47fa5087849603c2842c01b040d1da60a9814b0635074683c81d10ef61da2841c5c707f54206125907f806e3bfa772c1811dc941f60a4831aa0f701ac18d50798926067c05c507781fe41d601b907389e6054408e50718a121362837c055092206540ba906d81723aac050506b8bae17fa834c4ed09b113fe240870709fe157a833c04b00ed419682780a08c5716b4315506384a6095c10a83b7051141862428ea2a0bf177c20e505d84ba028a82dc1e10b554166380855ca0af4134757505582361ac408e50538db20d42828c0a3209f3c9c1fa504d8eca3a64051504b8c1a182c34750498236047435882eca08f1954822c7010c79410e306860b09cd410622b868f0c1a11c281fc5ad07e940f62a7834f02dd3da60228f68a04f11f481350238926408a0edc1db0bba16aa81dc10109b1409e2e98c44824b097411590270ec1047e0928013023d40e62a185450f7140de12e822b206b3e5476c8f76a067183c12950318a9a1a3a817c04f00521d5c3ad87d30ea63b74206876107ea0fcc816c5a5041e1764350881390261f5c2dc4e2d8e0e1bdc22b8e2d0d1d40ae24085c50b7a115c2ae85590dee3c2a812d025014140a612e8ebf204f3b647ca500da01a3e52812c75b0ea601da811c1a10171402e0ec8247201540863079002a00300ec800501f8df61a3a80ec4810e0218da80dc7651d32029280cc73d0e76405e369871ea02b0eec809c6df0e3d3c762e28f1ca0231174234863aa01f193431d44f584fe3bd2273c4e709ea1a3a6c9c7d11b260282806c031084a1d840f483f4a01700e42e48204a01319442e4863aa00f0edc3dc4ff3807613dc7f950059d320282801c47d0ca2171c31d5001885e01840464fff8dc20d427fec135027200927fdcea9017118ae372862a9ff300640464ff787fe0ff427386ad0b7e1a3a7fac4f707f93fce22283fc9fe301840124fef8a3a10627f6c50d082d3fae2d9822b03e53eae7d583f49fd310941f94fe7807e02a27edc65b04860b0a3e0c5010a551ec63d887c09fb3075c012485d84de3bca3d9c7b310b93f5e00a82529fa3175c2fc4fbb80520282201c47b08053ede02580b89f0309947ca4f5180963aea79bc46904a53cae24e806701a93b9607f811c9da7028c0008eba9d63091c0484e8d83422034742c00701713a0e21b841a90a7127403380ce9097012c424c7571d523aea421c49b1085211603083e71f01210e29f8f188f4700a43d1481f85a2207a41dc05b1da520ce04b8f2a8e8700c43a148318d823a3204ac489012920be34c8eb08fdb0f843f6482d8b463eea407c0371ea1203604d8f3690171ae4741480789363b922edc6b90bb5176635c85d887e70f841f943f787c20fda1fcc3e107f10fc61f083f087eb0f841fa45038d76140a087c6bb021d1b1e35a86c68d8b1ad436245058d76141238ac6b70e291c4635b87108e2f1adc38b441187c610420adc09b02b5058604d816082bf026c0af440987c61022206c3e30819057604d815c817b026405e42df858e0b7a16cc2c705b10b7616382dc816f026405b40b9813202e2205c3e30815200e1ce8e848143025c05040a5812e0292053c097014d114622887c789123eda3d9c7c70f651e3e3e3878e8f7b20ec406400f8f7a003a3b5c7bd0ed5116e422845a8eff21143bf47fd900e1ff23f8c8070fe11ffe416880e8fbb212c41747db909621223ebc84b10151ec642587b080b3214c02c479190a61e423ddc8030f751d0641987408f5720cc3eb474590861d1239fc8430e7d1d2e42187fe8ce720c4339445b8fba116a3a2c7db08b50bf63d582fc80b31d2c02c400f8e8a003a3a0c741001d1cfe39f800e9d5f124404c8eae9f9f00ec1ff4f4987ca3d227e6c3ab1e8d161e1f28586883f0f9c20f441787ce105a38fc6bd0e3d13661f484d887fb0f941fe4e918d7e3a422f1c6bf0bc53a263518e88883b0f9c20e441987ce10622d5c3eb0b550fee1f283fa88030f9420043ff87ca0ffa28bc6c10a2d3cbe1f28f2e9f1f12647c74e9587ca3a527e5c4691de53f2626d85589f5b019c24e8eb89f571f2c3a84f938bba1a3a7c8c2430409115e2a184569f0f0f9c2158f2e9f0300e47c04f1b8496022a777c47b1ddd3bde24d8f189dbf1174233855885030a0418d4eb3828214ba720c5bf0b961a3a61ac3e508863cba413c5ad10470764404c043040902ee02a809907c61d443b287d500ee01e405c80bb081604ac1d4820d0f451fb6018826b0b661d0a3dac6d904ad1eb602e805f0635))) (q (q (ReplayFast.packedGroup 6 0x2e2925c1510125448689080769fbb00447ee524980723daa923c495086a4916030841aa4870944920c01f02dd48fe246804b095a48f688a8078a477109c04a91150ec148e61738202a46f183c91152358ba2170c34752338c7e0e2c7d15231893e033a917c48b095d3d7e7af84aca26b122489a513388c244ca916c03b080148ae0cf91bea05716b481581731bf1462e1a38254a1d712448c54fd78c9e11dc2614f3781b209fc7eb80ad0022005479b80d09faf09fc22e84631fae43aa914c3cd054d489e23c80e71dc1474e2cb91d29fab3f5431350db805a10a41f9408f894a436c047522580620fca8c5c7d31d5201548c380b90a02462a2d0c4750b41488e0ec834704ad18be240846f0c5e157a910c4950b3a10c4260521f809e1032312c6e50c49487613280a2a437115413586269f9305cc7e44f6384ca3d8a90cc4751059485e2d184c6a42b172431c52138b4614d2861c597218548462a58513020e1362907c4770b36194c25f520d87ce10ac403520b9e5a02821ebc3d7057548263818638a40f0f5c11f82c2a40b14fc901c481222531162168c44a40304bc08744e38d3a138a388c6cb0e21417e035905ea0f701a483d51ff88fe0ff2898c18522613ace2808eb2a35f190c8d751fd886232aa8fdc53f093615fa8fcc1791d19448e8918076a3ef112c8fac1510a69430e21890c2a3e720c429551f1809e109403b51ef84863e8a8f6c22f23d73c3c36251e983b208228f3c4cb09bd47960f38dd2a3c70abc12951e1809612347db87632371477e0ba9174a3bb019c24e8418a3b71f5c41b51d983d207ac1c051d788560fea8eac4290955474e24b84c0a3a310dc3014efb8242006477d51cf8086048400f8206a39b12448c351cb891a12aa8e4c1a11f6d280e23d83fa936726c44d983ef136d27f64f989fd07de280a8e3c18d023d471634b86c4a387120c0c780b0a383275c25389d2a37f012c8908078836f0b3c16a81b6a37b373467951bb805a3eac8dcc429005a01da8dbc031014546d62468ebaa3671c142ad51b18fc212b2746cea71d52124c74651af9d321f8c25650658b7a115a6fcc03120c904de09b80249b7309b41358db89b9b37346fc82671b853736130825d1b9946b612d8ce2a357012c05b51a989e2115a8d3c48d0179469624684ac99af099412f826319ad434634c90d0a34720e441451a18f5e211a8cfc44f0a6546760188f3507e5466e24484aca333012c03c519788de1184058801504ad46560bc80a4a327010c08d474387c21d0a886c2a519f23d648864ea59d523aba406cea5101946463d680908827145c2098534a31f1914257518d80963fee7fd8756a317064c2c04e8580ce201a3c8ce8502b909d611782750f221e122b0c0550819156e2ad84610ac146260ba8265014945fe74c8ea922fe0282047c08d011e085483e50b5806a42d28c3c0550815435601d842f21a9461630782569dd3121477451839e7e12ba3d1c02900963d4405c8f7700ee0ea4094828d041a1e8a8c0c14f05c6046a8bfc001017145f6231846122f70d1c0b7801f04ad45e6027840aa2ef3d0c1f95175806202828b9c011030a02c28b8c0ff22df0d1c0b750b5890a42d28b6c6950d8518e631c84630c8145ae0128f6504360c6a36bc6d50dae11c2844c045085642228b4c3ab0e25459e21184aaa2cb0f9423d8470a2c70f842148742a2c30ebc3dc515f80ce1274068515d8d3a0c9c1b582daa2b7018420c851f0119456635586d90f720c041db8ef505d9455e34b912aa2ab058c1a8515388aa1f9425651518c8a02528a7c48d095a1dac75d514d8c9e44de23b84be8fbf02640d085390fbe02e2767c75b1d323b74767913707e9452e02381d90b9e3e428a4c02f228f09ac0515145a22202528a1c1d908de15142a18ef304ae09f43dc514187821c7a889c59f222544fe02a80b8a27b1b942ab513b8c8e20a489cc8150ff217643368502a26f013c3a887d500ee01e4206832b211d1e7e3c5879ea18b43147764787845e1e1c2dc5135809e00b41f087510faa1f8c03b840b0956050c2c681c9014220cc3ad908d1dba1a841fa513388de18ea898c5450ab11e1e3eb8786a25f11bc2ac512d8c3e0fd2895c6c51e260f3a894c03d031602c2893c4e509e2412a892c54b02fa3bb2891d115095544867fd874ea23f173c201511d8b8e100a88dc7410eb544667fd87e08ed71dac3f45117832a02e288ac7550fd1444e3808556a2231eac3f2510f9e7e0282886c7e70959442e79f80a2a0ab415434751098bbe0c6a883cea921c5441600c8090a207152c0dc510188fe3fca3efc76b0fbd43fe0168491084a3edc798cf3107e93d360208f4ca1fb054c08e47cf87ea1f3c3e88ec50eaa07cc87dc00900f1103e0a8840ea1f31b643dc50f78b8e110c74a50f5890a02b2763cec703e543ce012810d041143ae06c90eaa1e3089c15e50ef8eaa01e2876c5990a5d43ae13f80ad01a2118c00d8252a17b152485e50e9807a11fc86e50e78a9211c2872c0330b660fe2871c055092202e2870c5110831437e2cc8532a1bb110c7fa50b789ee42da86dcfa9077a129286cc46904ad435e21c90d5893a018420d883b0831434e03083e70872201a868c3230d89433e0aa881ca19b035c02d8035081d432e2ae85590d521b5434750c980ce431e1f38437100d) (ReplayFast.packedGroup 6 0x27e754848d013e42ec5ab409f95de304462082ef25ca2da404c82cd059642cc4008c25013e0f8c02a873e95df31049728b6901320b3416583e100621cfc0258b5715de2bcc57cc17517452bce0b9907695df4b945b4803101320b3416583e10e7e012c5ab8037188220048568ba290033a9c16682c90cdf06540ad466ba2e20d1c31e863b207a153412b86a71d91174e21c907e8b0f010c91c44dd808a090426e8bf905ce3f0a26ec26d18a2174c7b542efa5ca2da41778e9901463e540188b571822342c62042f58dca18b2177c64117d20bd421082ef182210a42118b57184a018484042ef85ea10849728b6905de309493f802f0b0e2f3a177c64117d219ac1f6867105de199432d8b050d8e20dc6208f1709de1374580466b85ea1084400848d058e129c1dd8c4b0cd614043378537188213bc2cf8eef15de044429a466f833e15c2335cc4109de167c29543bb8b32143427b852a85eb1f54246867105f20bbc33582f705ea19bc16490271822110c5798afd0d8e20d44088f390fea1764389856115fe309428283bb2026143457c50278fc6409c628848d25ca2da425686430c822fa401887ed0e8649fc5e785ad184a090c8e850278c1e444c3208be925ca2da481390bf2055444e320865117d142fe2408c40a0571d7c762863b0b5a3b4c8048bce9da70b2c163802f03ed19067698c5105164b945b4848d0c8240ac3af87571d323b1475487e3095e12ac3218421217e09748898bcea17f0a2c9728b6905960b1c8898bcf25be089c301802f217d444e30785c924da117431d502b9da631449728b690166409c9328bcf051609845fc860f1dea3f8c1db8289042a310424085c92465409e9728b6901463e540188b57211630427e4d2251f9245d27fac3e1106519067fa858b1da631449728b69165e0b1462084810e02409c3f191a50c8619042e3902b1821409e3ba87cb204e136c27792251821409e3808481059a0b24889855b0a6e15140b9816117453fd625392ed1fea10847698c5125ca2da49778c1107ca409c23e83fd179e0044013825d100e4b8a976ced325da3142977c00f08462d5c8698c24a5db2cbc1628c4109024ba627284f10e02412c973c64d0c793b4e246864525ce3a643f191a5095e3b4c608800f08462d5c61290d31feb16346254ed38c8a4b9c74c87e3234a108476980451fe94b9e9728b691da609947ca921d16ae00c47f98c109da74b945b4864508c64b9c8d28421091a1174132828b05960b1c97487651da61d7c762926d179e00bc0fb8f6125be49fc2d685b316ae089c6128c1100c21064975c03b245a1474048526d81663bcc0ec826f04ae3aec75783b700923094936841a9da712349728ed316d14ba674c921d006230447978c40a5cf4b945b48265091a1f8c3f08e991d523b4e9328ed310ba2f3a007c48d07c2026416682cb009610a401684ad001e1fa2750c0e7007a3a82972c03d25ca02c42418c40a5cb062c6204fa583023e92971d27f18493f3e2178fcea5c3011c85c4f6185960b1c7b0527f80aa0f8c04c82cd059649fa96fc2cb058e00bc0f752dd85920b1c0bd83cd06f14b6e02791b8a5b31224213921ea48b125492250af8a7e42ba96bc545030e157a96ac60f068a095240fc475092e164c40f522188ea4882969c4770cae130a839c15120e54b460118252a59f126c23852cd88463b32965c10b00494076307901ca56b122c95a42e59fb20b92964c04b20f14b1e2ce881e9f23010c7c852c58b5a202207bc3e901ed44a624191289f4f110c7d352c380ea00240f952c18c260d4295fc067241943c613790f0a57b146420c52bb88fa10fc2e383fea57311f42159082a56f00ec21783fca17311ec85c51318f921f4476e8ea90eaa1f9475d8079052a12b27ffc4832261059e0b38ffe9d8f3b1c1fa52b58b1a12aa959c65d0b41461e2129186a56303fc0b852af887a3cba956c65d01d543be87787d0a557125c26241d1833e07423d9c3a70d9e0d043d98712a55303fc0b44fd987ce01ac7ec52a78a1e1602952c6cd0dd54a6634d92989ef720847bd52a38ad24802950c2111e414a7e34a929d865a1b1294dc37303da0b6294cc6230d9a0d8c3745297865e471294ac32d0d8d49de1d392768aa7167c2a952939056191a948c69922554a3e34986c4a51b0834117528b8d3e0b6a944c69905b14a1e19892858d560bb2941c6cb0e2d4a06246918da31a3eea3dfc7bf1e721c4a8a3c7db106d3c9e01891471e4e439293fd11b014549f6382855ca4f71b3c38b509f8052012c84f8078a4f316b46fc52778d9e15ac38b415da4ee0572799cf330eb949de22980b8a4eb1e2411752738e1618f27e3c877004903960728fc6a4e313cc296526f806e3c7a936c221051141ce01b910520e5389e0ca8175017a1d9474c87750142000c0ad4d079c4e0984683526b84b61f32934c18f1d45499e01a805b01ae103a77fc0391dfd4996017905ca2df15148b752518dfa4942931c4f30a69495e29f849724ad05b62a2818702d94986115825d054d45c60bf9170a4bf0b9c0218fc2a4bb019c012525b841217cc101525985c2091410152578b26161292ac25b2451472624991c8a4a70cec12752518de61a3a91ec04f084e48f404a4fed89363fb2927c50d23f5493623182569d0b11b4012419987ce3a12028c0510332)) (q (ReplayFast.packedGroup 6 0x14e43a245378282089c03d44358a72065c0af43998c1e09fc12a437f859e0b441cc42c585aa0b440b741f5884612b20b0c4232335056e3078636813307d4719405986fe026402c8b7303ea2dd45c0848102c21c2c5bf82c516e2056c0cb8b870b2614fc0c6855c858b026402c837f16e607d45ba809f170107d601891e882c3120404c8059059a0b24018870b013e2dc40ba815b0142065c3ab875b1d322e1c7538edd0fc614fc0b084530c1e49cc31f86430b5a12bc1fc858b1e2901c60538f3306f1016602c803100e207d429b8665058a02843af87bb086a16b44038b00858b05d40b985ad100e11dc24c82c502f62cb43078bab172a17442a280ff08e205bc1a780f68ccb07d402c8653203914de038805906fe183c40080b483eb01c402c847709322f3c0fa85ad1bf2108432982c78b4612fa0fac4770c1e3b02065c5970b0902d623b8ec080e3016423b849906fe00c405a85ad01961c2c0388807013e07d42e885c3058e02843ab875b1d4e3b741fc84db0a6e1c2c23b82c51656115c781453789b60b3416481610a6e3c0a163c4770b5a1c2c403809f03ea05d42e185d1058a2cac22b8fc31d960d241f48eb483eb00c45c7817502b602840cb875b178a3b742c9853f1e2a0fe204fc54522e101c638585ad08ee2ea416582c700620f8404b8bd5172605d40ad80a1013e37e40c9875f1f1e3b1459c807103e9032e05a85ad06fe2f7c40391ba816b016405a870b019502d605a8b8917790be6372928685ef03fc0bf804305ce048a05ac0b500b20974932875f1d8a3d845a580df1fad032e23b9286816b0dfc5f44059a4f601642d6837f0062200440391e9160101665ce927b0b5a0dfc02c8bdb100e17245db40598e1612042d6837f013219c417c82cd05ee1994165803107c2025c5ec80b501961d5c3ad873f1dba0fe41fa8429084601643f584de819716b44038031014205d42e48b8e816b16b4403870b090200c404b81870a8a4b5c05a855d09b601242c583f91dba1f945f284210846183c91b816d23162ecc06592bc97cb12c4321874097b30f8404b8bd5172605d40ad809f1bf2065c024842108462f645f24bd589e64b5a5cec37f173a2fc2400c5ad17aa20045d4c5c917512e7693d92af173a30ac2d6803101421d6c76e83f91bf2025c1f0809f01320be417b8429084601643f586710cca137a957d27b0b5a0dfc5ef8807246e2ef294dc4810c1e1c0431f500784ae401c1294bd985de2f62944c1a91f4948be2c6922ea50f183c31f527b8c9a49ea93fc46108de18fa93dc37f241240745f8c03117e22f7c8f4c261086a3ccc0514b8980860b9c8f4437f86fe2e22939c0990c1e312c5c0526d82fe46568be9194a4d3460c0505245802e008c101415b859a0b2401881752416056a91cc49f01a948ce35782eca4571b0409d831a97f31afc2fd4bcf82f62fc25cec17517390dfe32884f524562f3c1bf8bf8a45719443078c4b18813f5e24c844d1fad483e0bd8df886ff05ec1bf51ff8062108c618919aa37717245de519581fe05fc335c60f0cd50dfe01880a10ebe1eec16482c704ce20041bf85ad0dca18e28c3c2e71f453b1e0198ec68fbf124c3ef51578652455a7fbc4431fed4606249922aa2e7120c8b9515b885246ea8acc43922b5137622684dc9ec300ac7b0513f8922461a88dc69b2535444e34a86c4a1bb09b48ca4db984ca36e2865c037230120be163882e8cdf113433750bf86464a2285bc3a1250515862488560a1670e9c93d50ad892e483a838c04521b941761c59158a0b7151c838502b808a42da3cdc79b07e9409e2419268a0270e449434fc38c1e3f8a7a1c04123fd3b4e308905a971302645c44ec988d218f205ac03107c20b34165873f013e1f240b980b507f13ad61628b8f165648d2403c031100d314661884ac989712049394c319e860fd257ec43315f9309624086510c1e4112608c44f0c05200601882671002028a5d1c4770ca2092c074844d1fae0b0c26384690e6218f2597c18120ed2c062e48baa8ba701842e94aff89360f9c8554afd892a3f5a57cc0e925a52bce24a85a095df0ec41444807a0ba0974400c75f1d8a3b4a3a0c4810e16183c31e466f81d23ada207c037081d13760748eb4886b098496e42ef87ce201a04fc2cd059600c488d917481334b945b482cd05920bbc60884dd22ea1d5c75380990cde2e8a04cc09f18620bbc60883e125ca2da40188099059a0b2c26e91750eae1cfc02a8c2500962d5c0248c41030210d49228495165e0b1432044dda5ca2da41778c1100620f8404f8c3101320b34165817310021cfc3a087570ece028c5778ba315e6064c05c8493189605ec6208bf908ea164c26e4af395de2e8c07f81731de23102577d2e502ea2da2400c17325ca2da459782c5009201540258c2516ae125421a924518822be4320c419006e0f9c07f85451de205bc012813b07720874407831a89bb15142ae870b18a2156459782c504d62f3c9118611068e432c269816e85df310404f92af1861027e62082ef0c822fa49728b69091a027c3ab87e110022e8c0ba80a122ea3eec0178c1116ae13745e748018a8a0604400858b09e63bbc2ad8c110e0a45d40bd8bf8900312ac2108f2f182245d48ea8af316ad027e620848d1d522bbc6088f2f013e2e8c0c085451dda064c89f842b1849) (q (ReplayFast.packedGroup 6 0x3ea492c91bb24461f8c3e58ecd1b8949660fa8ccd1c35488e95a8e1ea3773e6470d50f3a56a385a813c02d0fc61f2c1fa87e50ea61f843e9804f243e4b6c03c87a79016083c0a287a69f5307d47104fa3891247540278489005a1f8c3f087e50f961f4c3a990db07ea487c81680789847167c2974bd38202416a5e6c5ad1f4507d67d490f316ea07d42548bd31f5243cc5ba81f5199a2f348a88c1c979b2dd401687e30f960fd42d68645237630720fac6810cea0c5c18386bf005a0fb461181f5049e17545e6822b247a190c2fd41f5987e1af41898307204e07d41ef86430b3e1cea879d0f32252488c73f5251831202c2911c4a91bd947a68648df0972b062c5ca51c7a56a465e03390c71d0107be87d81eea1e73ea48cb8ccd21e6454495a8e67219239f2879c02d0fc61f2c1fa85ad007e471c1f380671eca07647b38209004a43cc19980fd016220742318252a38f00b43f187cb07ea16b432291bb1ccd3ace2cf91791d664b6a8ddcfa3247946a62808be883eb12240fa5197999a39fa5cac4f30b3e2e52866c22910253ea67d48cc10952320a339c4cb0ce6479a7d4cccd19753e8e1138f67807e3daa67ec123003e0822409c5a510261762170ccf505c234942b784a919c92ef694f8819902e20f2254c64517790b86692808f01ea15bc40c8fa304de0a1c14286451ece019c24e885305c212a48638d2285c33d9c5b581d90c8a1f8c3f387cb1eb21f3467e82e1086e48ac20c4fa39032349404780f50ade457c7b3c1d9005a3d9c3f187cb07ea16b43228d13247a089c4044f67a2a2344a40cc08f18c10b8612282e124b23e8c013903e8ce3026c338479b808600920fac02d012a48f43f187e104521f2c3e983f307ea487c8bc86a11e42479c0aac7f11031023e0478c37011e15bc0aa8bed18aa191433f81f51ece11543cd8bd29ecf191425687e30f963b345e941f5806a035c7f380ad08ba118c7d48fe3031245520aacb6f011d0536911846f22e1023e0fa856f02aa3d9c0a690cd089e023a866c03501ae1174056408f806a016c1f6808f0cfa1a347b2919717713d9e0fa8d189d6313cc77244a58072113c758415583ea499c68b414da19a129402d80d7006a05540a682871ecd12967e584a49ecf0a147b3831a8f3700cc2d9825f0f35465e2ea85b312bd454e16a82cf02413d9e7b380ac83eb499c0fa5109889e023a850c4891cd9426e0c480a8a0833c3c3634fff806e052407e811c83eb07d4692475982a214c20faccf50ade1d64244864503ea1f8c3e58ecd1f6233927ebc17f02dd3f56098831a8eb319143ac856f1f622ef466d47cd84c61f327d8c05b1f3f091c7c7c44f20fd3d8601280fd103904fe0a480fd027d2ea609a8ba89727065c781475980b60f9c3ac80d7006a3d9486b47599a4a3bfc2b7875919aa3b348698b92977b3b3401985b304be3b748a9879a8eb310ec3ac8bbc87e3136c1f84f5d8876203c884841a8953122c2c684a89e6715f439c4f29803e080a78fc1a902d93c5617391c69e0705dc6cf42e583023e9407f81230346069c1724eff88722eda5b0cb491e560ecc1e0873896930efc1d887388adf15bc5b08b75168b2d145a4842518312d16214842316892dd624e8b7496c315bc210805b16c23bfc5b24b618d821afc210805b083a108c5b080d7081d2e4e67a8edd0fca19149178d22968f10845db456f8ade2e4c5b18f03168e109460b83e700ce00f47b24f038842016c77fc0d7006a3c7a5c9c4210852108c5ac868d0cfa0fb402d875916be308406b80351eba3d941238bb50baa16cc43c475980b60f9c7b2803516d515be2b78b930eb23ad22c4c5890a3e1612764c0fd0202145a760cec50ea64b0a666c48319993ad6730842519692f165e2859f0de61bf47858ffe820704c40818ef08eb3499c5c98d18847308e43ac4c318b1647d2615c46d04b12e4e21184290ade32b49338b9297e3016c2074b938846344c2b7c56f172634625cacb950ab12fa60cb85390ae12e4e24e842100ce106c2ee84190a162e4a5f2c347030645f48cb8f9f01612e4e73992510b3e120c0c58b9297b703fc0bf9192978b120c0c2859f1725199604d86649757152c958456f88522f146308c8f085210846608067218e019c24e8419083617743228501093a019c65f85110a16122c2c6922f0fc61f9c3f087a51eb21d2c5d584590c0a15c42b78193032e035463c826f103a2f6c641825f24d60a9464d81bd03060d1c3d98a6497b700fc0ec8fe3048a0d3c1028bd98b9a1a3a5d5c06707ce2f3c641803f03b200945d5881d048a081410185ad05c2189c1318c9a97ab0ee40da4bcf8b66097c3134bc5893a10840478cf5177b12740478d2500ce431c322849d011e019c20c85011a46122c2c68511245e1f8c3f087a50e962edc67285b304be189c22c857103263ec4407881c976f019c77f4bb387660f7a5d5cf2b04a22ea61dc81650369023e02d80d7006a023a5cecfd5245d2e565c986fd08ad2e4e2ae91a90ab52e3e0bd81d2970f15148504b818402426a410c09d10423ca25bfc46108de18f2140c06505012dd635f86c100ce107a317c4810c7218bc31f4b73891639f25b8c48919592d2e3858638967300c4596d10b09592cae307863a960312048204807890218dc23785569003117476447eb98624ad2338c48b0ccb) (ReplayFast.packedGroup 6 0xb9613682e48883091c01c843b108a042c04844138302156a1bcc18d0ab5023e0c691b28107113c756407d810638540478083186201f404e80f522be214c1de849d00ce30cc61190c9086e177c20c85110a1648ac0a98e7309e6167c209407d811e2d84618808300fa3ad404cc7ed1bcd01f6618808f16c2020c65a8e61006248743ad87530eae1f4c3af87bb1eb20994212804f1bba1d0c8ce8077045a08a42d685b10b5e136c5c491bb1c6601f404c82d7243e45e435c84cb025605ec1e687cd07020de437383a308811f36132817b079a31ec3e64ddd884a1d826edc51b1e5532160ba920b08a930c65b08c3102a2023c018921d0eb63b743ab8ea70ebe3b14132805b0106129464283f909b6379c01b8f8f044e07e43c082d70016048422a80ff1b55360e28b8530990b16cc6f34c7b8c3a0e02618c08f01062d840a8844f006248743ad8edd00b6129473b8de721ca136c2cc8534976f1664287919e96c3020c73c47f38a8a05c222ac1752131020e041842908aa323c041845508422d8424e805b0832142c288841b21a6386c2cf87f296c3115404184231c1d1156041842908aa19146608c310106108422a86450c86023c5db875b1dba3c7c24e805b08361064285851121a62d840a8841298df1a9c2ea4b61893a016c20d85dd18a61064285851116ea00c426d83f90b5a39fc30184f1067e1a3c3798b60976f49945db8df298631154322808317cf108c7364b478d8e186e428871288ab023c04184290062186c90e8e990fc611545a3922f1f452d1e22a808308521e362118cac88ab023c30d80830f1a2d1c8698031243a3a643f1875f1e9e48bc5f38455179e37c25f3c031243a3a643f1922f08421d6c76e875f1e9e0994257858b093a016c20d85df21a62dd46f88c4d0b66439431684db0a6a1b945b0907c968f1e345a3808293cf054478a478d9f621e3404780310c36487474c87e30eb63b743af8f4f0106108c210922f1bb616cc872921b09b630c4257478d811e00c430d921d1d321f8c3ad8edd0ebe3d3c3c685b321ca486c26d84af0b16020c21091f48f1b158c04184231f623d8a320c15124c5186e04184291982023c0418423084200c402d861b04ba1e3424e8b7521a6106420d8501176e2f246f7858d245e1f8c3f08e990e9602846f581730c82122c5f48d828f1b097402d8f9f1bb9186e047803101463a643f1878d0c351fce0a884f308251e3691791968c37023c04184230062028c74c87e3245e39a48508e650ebe12bc7ac805b0f1a38bc30d92288f1b14fc2c58f728c37089c7c745378a6a14dc30142df8fda025c1f0848923fe466c2d882df0c361f8c3f087e5244a116c3e98753099a1e3217bd10b23350b7e3e487d10fa61d5496c876125b60cac0f4908e81072f9c041808f0062388416f8c8f05ee432470f848b0b1a1fac30f8f4085ef00c49118e0f226a3b3c3e5912d01450b7e047808317ce388417b8fa9011e020c5f3809d01ea388417b87ed0062025c1f084ad16721f8c13687cb244a0fd42d8861b0c46116c26684df0fe61d2416f8b75093a019c61184370bba10644fd89e70a160b3c37a8dfa85ef1fb4018809707c20bdc91184ad16721f8c3f087e504da1f2c3e98753244a0fd42d685b10c36116c266878d1b7a2e246fb478da4764b6496d832b041e08bc26f87f10f190bde04b8b71191231ec3c1817b02ea321463782f719193dc62448ece9ec747a46ef4be7811e2f9c3228031243a3a643f184b104ca12b47b186e50b16466c041809d01ea3dc4817c43713a53e8e8648cbe9ee301f43e38f711ccd3de6309825297cf023c041803117ce3de47d180a31d321f8c8e34fa384ba37ca7bccdf31cda40a46604be78106023c04e80f517ce432421b8e810b1a27cc78fc59f1cfd3bfe198831a85ef13cc17b4be783c6023c01890a11cda33047d1902f1f2a39fc2c680a104c23a040ba8e3f1e3e36da041c08f01062f9c01890d31ef21fb477f8dc49ef33874939910f25692f9e041805b21a6023c0188be70c8a1fb490e8e990fc612b42458f9f1be12f9e047808321a610e40188be70c863a04245858d0fd63d042d6825d0c06091c6f94be7811e020c8698439093a016c20d8b7500622f9c3f18e9924ca02840b98eff179205d46f586411b053bfe77f808297cf12b441dc48b1d01020e02d808f1ef2020c3f68f9f1b89020e018809707c238345f3848924e602844198df90f063a6426d85ad0c861f8c25592b50b163874227849f0c0617e429a852b0106021441d527382e605d46c690771c313de6047803124e6191490e8e990fc612b42588f6300fa162c37287c71ef23dc629f8f70a4e74284047805b089e3e7c6f9825d233a3d0426d8c309d5b00e475645798af214c2171c2e3023d49ae27c82eb0241488e2448e0e9d071b0435e858282ab479c0aa880a98471274741471f8a02308a2b7c7050e7907d6343871e811f15bc04781f52446385465a926b1d8e49cc8948de0a4e73334739526ba25239c287dc141023d3b360c482e70b0e007c8c94ec7805a3b342d9825f04561f44763875521f549661738189007e047c0918141003e01ec1138586a44707d468c51bb80ee01e40a08227239d2f4e2748bd29e2b13cc78a42e5a4be38ca170c04305c907d6047856f03ea0b827d4c0670916431c70f41f583ea))))) (q (q (q (ReplayFast.packedGroup 6 0x19749114d7f830e45ba69bc3c10afd2dc624a8b70903f010c173818d19f904e609c881e95e705ec64a481f9f9234d209cc81f15e634d4121826d027234da579c057027234d413682431de611a42378af303b209440b9847524be2cf4963481f9a6a09b409c8243103e34de92f8c9495e7209c6fc481f9a6a015c32e827d04de04e4018881f01421d5c7548c6d1d5e11245798cac904711242d0481f848609b40b98175238e2cf459d914318e23bb45c3882301fe207c1a785cd0b8206e4347813b20d134d609c908e9a530d1c8c5825108de4902652c04b20ce06ec05b4c7d9d0e180a63dc44918f5319e2248597098d2fee095908c97730b3c77f413980ae04e4429c03101461d6c3a9919d09b61d0c2d681458892214a09cc05702720512261c031230e0b9c2c385ad003e0fd48c987d102821d5483341398cba090c09c80e1244504e612181d902724b146fc42bf892e0afa09cc24304da05cc0ba8139009605d40b981d90062010c2c38f6b0b5a0fd43e487d11d521d5483c9067037646ac1378bfb1b3238e471e82510a8a207a09cc24303b2010c2c3882316ee354c6948b790b9a450c07f8fa5170e40f407b8025077204e440f81b8828b015c0a2849901c209fc264801b04a6118c1d1c65d0892130a15fc59304eb10cc25f41458cba09b43f68bb91b9e0a2c02587ed00620afc84f80a10eae1d6c7548ea70ea641e4833814504ea36148b8854b1be109d685d819508a6057c8d5820d074609d25dcc7ed006234d45dc8df90b5a187c633804f1a6e10cc548818d1a75319e5dc80a10eb61d4c7bb8c31844e2eee2248c30977305d4693809f1a752dc621985a0936b028c74c87e30eae3aa4246910f1f6e070c8e540999a721f8a02bc09900ae32d23fbc34b0d1d026604c8fc90fda015c6f340998fda015c04c803104da38cc3fb8227048608ec124827f136a3cac6eb8ddd0ea23a6429e80a102ea35fa4dacbbb1772025c0c9851b214a35fc6f181750a7226d23fbc09900ae09b4719827f05c91f763e9875685cb196c172453da2e211bc8c541658cb617ea087c27f1e55015e04c816518ce31f401880a31d321f8c95a87570fa61d0c2d785b10b5a46743f6809707c22dc46418cad16b62d5c65f8f41165a090c32d849f0b16185c65d87450a7e17ec26685d70812103428080570b02043c0d487f718f214f43ee4c979e721c5a63ec26b1906090c136925f1935319e0b280990062319c0518e990fc64ad47d14c678fda320c121826d0062208c2d68df90fd605d413f925f1e56325c0d48c7090973b9c16fc59f203105960b282df22c616b40d643518cb6180a16fc03102ca028c74c87e3256a02641458f1f0fda3d8a0d6c24310450596145826d035a090c0b282df24be38c20b2c1ad013209fc795806707ce471c77981d90c2609441a881650f3506b604c827f0fda0a2c0d68ddf05bf1fb4244804f204e3c7c16f91d51f76187c0e4915a835b09b43f681ad1b9d0b961ed82ba835b02647958b750fda49241728e990fc64ad46f8865b07b606b40d78e8705750b967dd82bf82ea37b404f8d8481330afc04c809d01da0b943f68c6718f9026615f809d01da0b9465280990062012c7ca875b0ea601e4113884a9a731f2c81f4ca598ce34e215fc2e5013a03b415f8ca50fda00c46418243057a190c8d287e30f96209c1fa4ca598da0afe15f82e5013a03b46524d5785824692652c48d0062196c15e8227213e46fc16081bf23950b0624687e30fc21f9474c8ea90ea63eec7db81bb20cd0afe172809d01da0a2c01882bf01463c7c6b48031057e028c74c87e322c616b47b982430cb62fe416083dd07aa2e2c95a907b218e35da15fcc671a6a196c1ed82be98cf090c425c65b05790b9604e80ed006209bc798884b1aae319c652849100aa3aec3f6876518fa3a6412182e50145355e1378d6d01323e543ab8ea91d5e3982425cf3104de02740768031109631b493180a30eae3aa47578cac90973cc4137809d01da0a2c018884b1aae028c78f8d689aaf1fb4137884b04da34fc7ed83db1aad3cc67988cb51e62196c04e80ed006249cc025927b1f2a1d0c3ad85ad0ea601e411391d0a4f702740768f31013349ec04c52738cb634e4121927324f709b47ed83db1c653cc632d809d01da3cc43f68c830486498c939c7430b5a4742931c7ed190609b47ed83db19353cc632d826f10963cc412184370c0616b43a1826d21313cc63f6826f1a7e212e018848d1e62212c05152498fda2f42914c2d105a609628f6c32d23d9488e13f82bc9eff18147bf521b861e178a5d3cba5174e0c6a905c5d50bfd47fe030841ca3d30e2c12b4ed38bba3b4a8e3c24324bd46ee1209248a243012c8904d3584d609b469a51b38ea21d943d151978b16472a8bbc46708c2130a896c43713ed443e7ca8ed920cd41462d69050a2171af439d50a1891a2cb269cc7ed1a71426692f8d56a11f1fb4641462b8c56180a7f2d17709593f2612188270e853ea62d386a70c053dce3f68d3e9e63012c018848d229e3d4430f8f309ee315f48a045a78c0618042d385d49e3f00c47b84f0b9d321f2c7e44ecf88ca117c2624eb58b9a17043474df789e23c2a63dc659242d30c632c860297b70b9c5ed4b618e3a1cea429c6590b4614da422c2eb09f21aca3e6cb7518391b9e12c881b1fc9) (ReplayFast.packedGroup 6 0x11dc32e8149006211dc32e860f165618f42d683f50f921f447548755194a09bc6f182ba8987137424340078132015c0038b9700860b9c77f8587230e007c2d485ad0b9a37e40b981750986048c63b8cb916aa13b43fb8b86972f026402b8b971aae37e45f8c5ad17752e5e02b80990cba001c5e58b4b1bf2427c0f48df29697015c0b981751b5e30f461f8b4b172d2f2e0c68b99889213cc2ce8edf0b412e5e65c803122e22e5c3ad87531dba46641fa81e91bd52e5e01880a114b305d46d7400780ae00c463591d11bf202842d6875b230e1d4c69e81e900f21d8402480071ace11248638a591aea05fc6428d30827304e48cc4b7787ea16b45954b4b8a7a0d1c07f846f0a9a153c2a5827d2552095c0dc8015104307840989054890f11dc32e8149a4f22caa09cc7511a722caa04cc4871696015c01883e104960524719848d0272194404c8173106637e405086a10b5a1d5c74c86391d521f4c3f18051256a42348e687011c56434c71a40998ca200c404c882101421d6c74c8edd0fc62ddc95a8d951c6a41bc5cb4821806220845bb87c91dba3aa43f292b5239638d40df90e3172f434c7154b7781fe00dc1fa83f30b5a136c31c8123023a0cd480592848133194401883e109022ddc04c8175106637e405084db0b5a3a6489987e3232e15625bbc4810ca2151459585ad07ea3b743f291cb0b16416204cc4810ca200c45cc8b97013104e60188e37027205cc0c080a11b2e1d5c8378e8d1c5e434c71d4139806241dc6cb906f027238ba0a4c24b006e0f840a4865116ee05cc4198df909b616b431c83951df52dde328803700620f845e5910f17e220cc6fc80a109b616b43ad86391dba2fd45bb4bf182ea36925e5c651179600c45f84bf581fe0fd41f985ad09b644cc31c816f07170e2c0914bf1891a092c3288bf10f923b7475487e5239606fc69a80bc97e30fd41f985ad09b644cc31c917116ef05447b9414980ae00c41f0814902e605fc41980a109b61d5c74c87e316f236a48378e8d1cbe434c73a41498496015c92f8bf1029237e45bb8dea829300dc0ba8daf187a30fc07f91710a7a0d1c81e90cb08de153413e827b04ae0c6c0f0814920a92fc6125844f20e52f1e2a5917096f32fc48e54b7783d2113c52c4b4b96ee2d2c7194b77a11e19445e584dd82e619443078c4b1a5d121e02b84dd1c66121c0f1804304862ddc7b5848d00622fdc64c8bf516f240148d94b778486010c7b58d54890f1374719809d01da00c45a5848d16ee19442438df9014216b43ab875b0c723aa43a990f10e023252243c651006205cc5bc8b3b167a121c5794b79891a00c4160920723a92dde7198057178e32625a5c0571aaa19445a58df90b5a2cac2408d529697015c6aa865116ee2de401881731aa6121e2408099890e026459544dd813a03b426e809d01da015c7d18b4b1e8a194485d860f189632ba85dc65100620f8485d8df9014220cc84f85ad0eb6136c11386390ea60b0c8338393072243ea85dc65102e605d48878da59b4a30bc61691949e8b3d1485d8df89e8b05d46d4809f1ce12d2e920865116962f2c328817302ea3d1463a8b4d169e46527a2c6510e1612045bf8f4496970164328848d00620b048d591cb07ea481c2d680a1213e2d2c74c81e91781490602b803107c22f1c6ab80a110663a6426d87e3239632e42c5808e9aaf05d463b809f19712f1e24680570062355c1608643239646ac1fa92070142427c74c81e9178d481e0df81c922413e8e04e80ed00ae3e8c9038c6b0ca2183c6258c689f47015c0b9818d1bf216b47d18d70a40f015c90386510c1e312c6978bcb979637e2697c1751a5e2e145c19194a40f00c469e91d11bf202844d881e90eb61d4c3b084371acd47460ba8d31013e35c27b5c5c91ed5471e378868ea3571f243e88ea90eaa43c2243c65109022cac2de85c5090d3aee7548ebaa32716b48b7c6512039121e307848108ae18f437b868f01ee13b47658559090e162c2555163a34a190c87851438e16120431f50f1a33243c47a84bc79bca12345e3510f8ca21d025e5c5ad24112f1e5e58bc72366320285dcde5196607a484f50a38ca24042847c0571af1417602591ab00f240fe13782270575409e7548f509f932f4c3474bc198fe2f048d94fa38ca248227b9c60f023e417412b801f002a04725a5c65116953d8e0cf90e29baf3aa46eb47fb8ac247348718eaf04223c843fd92a2819b113c92540579ee6015c227826d00ae092c0668f631bf205cc8398e389ee71d0c7b1c5ad1ec6015a77dc1511df52fc62c5844f23e9037606e8bf0819b015c06687430b5a3d8e125865b18213c6e12585d29dff0b3c169820289bb0f6c7ed40cd80ae137402d80dd214609fc234849f019a462c1298255002a0d140da81311e35375e7d2819321c519be225924a89bb015c6eb8eff048200e4074865d089a19bc26e82c3240e080c02f805d07a20b3c18d8f318d7e180277fc0571bae03a430a83ed0cba11341258fa91dfd3c7e074844d0496492a77fc9f70c4227ea2b7c3db0add3aee13780bc9baf015c6eb824124bd378e1c382549baf375c1358dec9baf375c1358031014237e474c861f0fc634fc8d28de69baf027c13581751b0934d613782e4827310ec83940579a6a015c6eb8138903f0fd41f985ad09b6207a6ebc0e10486)) (q (ReplayFast.packedGroup 6 0x2fac07d80f907ca0b4c16a86d100ce1dc602280248da31b447d18427184d1b467d183e5008a3d940248b6b0ccb011416782d5005213dc0908123028205cc81245738ae62cfc2138bfc8ae710a43b8437f8e160dfa07cc0fb01f22fac60982d118862e1c2b98b6b01ba1fe433286d08ff3396c3b880568da330845a98ba1084605d484e91348ae72dac2b982d321922d2c624466585a62d2a2b9c0dd1cb62d6207dcf3717d503e65f58f7301f2036476d8c4281f33f047d18b6b001b14e40cb858d091600a46428175001a03ec07c8fbb0eae1d7474c8ea70e9619943bd87e3086a2fa42b986d103a64ad41ce8713084e215c3fc85049f830c2c18482ff061a2e9a7b9cf7318853e8e06e8b589ee70b445c34f6b85a60b541f38ff09da306147684f4587ce0b4c16a80371fe13c562798f149e3f016c5e54343863a0d541a188029e33064c7d94f15806e05448a94f0580c22f2a178c2f106813bee34f83429da315141624b018b8a2c0273ac71d1da1396e2148056869703fc1a58fd68c4b11ec27790af0c4a280a71dc6af0d1d38de7438824890f09fc24341078a16041a71ac51b06360a0c06a484b8c86212a717c47d20e1378e27a8cb887e316b41f84da58f961bda6cbc807136a36562e290648c171724305820503ae42526bac42300ad316e24f8c5a9ad7011427b84430801355e0ba8d9a803f010c12182e7003d35560e68074803f048c00f85868ec300a41738043009e1d8403b822702823f042c34d53807a426a69cc02d084a013c03b81411e29316e29f85911f1614fc240870789e62f4c857870718b534d627989b50b3e150429f91f29a6300b421280a31d3244d2083c10720d12be657c875a9a5f19544034d2d88ae44f22b7c65b0add33f602784230fc61f843f287cb0fa61d4c1fa92d900f216b465ec5d7044e17ea403c59f0e02120440391270c6d32ce82584e5240504b6096908c8c4b16b43124c7198e2410c8014caf8cb6171c9044cab81aa0aac0674ca5907245b264cc49f215531de37a873c98e311f42219082987b03fc7eb4bf7865a08ba243c545030e121a5fad04b22852f2e1f2803b1ec92f0613f853c974711a422e9046972f41f40464b7991e607ac4804b5583d620ba5a5c27f20652cf601c8efe95f33b741fc49f198a6315418d49d3831a41d2317c0311d321f2c05083f507e605cc31749b589e6480a429c131036920ce8e089da90031afc33a868124151a2633f86888ff7460c05146f785ce010c37b47f782ea05ec6cb423fa20605ba11bc23f046e0c6a3e8c17b1c6d1bde1fa83f30b5a136c67e466f89e63c121bdc59d01d20dea317c5ad09b618ba26ec48922cd130e0f085e28273120431c8b7f02721572243c347248509d632e8b70835b1ed48034099892a09d2003c1ad0132001c26141ad800e00c4828809909ba02640d68007013a121c076866f195e19bc0188f950eb61d4c3ab8ea90ca243c44e98491086e396a337c2bf0cde40bc653466f806226d2335c5ad0c7106b604c8007098606b22d4cf3100be2092261c03101461d6c76e83f50b5a092c3288c10835b026400384c30359164e22490ac8987194423b84c2835b001c04c81ad0b2635ac01880a31d3231a489a8d628b270274076902e898700c4261455f832e34b226ec65108ee2caa261c0a30eb63b745bb44878062001c051875b1dba0fd42d6916f01310b0e237855e835b00c4051875b1dba464c1fa4099800e02640d6908e855b0ab412941ad849606b412580570062028c8ce87570eb63a6426d87d31dba1f8c1fa85ad16f2113c7c780611cbe41ac2b042bf8062028c3ad8edd07ea3a643f187570fa63aa48ce87fb239506ee75487d30ff506b6074866e8133001c847809910a6197402b803101461d5c65c81ad173232f40b981811d1a31da0d6c475092e164c29f90eb23fa12fa0a4c597092a3c6204cd08f000e015c018809d01da026465980a3091a3d043ab875b233a163475487d31dba32f402883f50d4242348e68cab028b10dc28689f08133015c01889b51cf1001e04c800702922e8c805865104ce00c41f0814502f620cc6fc80a10d4216b43ab8e991d521f4c3f1901d1bc2123495a8051211a37a48e690d31bb105160bd81448293026415f8007013219440a48477035905260038267013205240bd803101423a646fc85ad0ca2016459584811bc212345e041ad965616b490741498ca205ec15f81459bf2183c2d6863b090234ea04cc00704ce015c0bd8df90b5a06b46f940078132051432b800701d2092c22682c315f2131c3988800800f051404c8007090e195c0b9814903760afe02182431ed506ee0ba84770cae00c43078b2b0c7a16b42de85c507ea1f243e88ea90eaa06ec59d8b3d15e631c422b86f71f4a03dc0c98ecb21c6125464941bb82e6419c6528141037609bc82e90332026007c00a811a82932e646a94145800e015c71f4007800e3c7c04c413982e649e2003c0990cba001c113814508ee130c0a484770cba00c409c41458132197402b8031028a137465c8d5701421d5c23a809f18ee41bc7468cab057e32f226ec099000e089c12181450cba427c5e58b4a828b015c01883e118d647444198df90142136c2d6875b0ea60512003c0990cba001c23b84c309ba05260a4817302ea1d0463a8b4f169a03fc33544dd8132) (ReplayFast.packedGroup 6 0x41ae196928e8177124405d50698c2a4432832c0e918cd41762ce9270a0b3125c41650559de64b041285051887249ba823c48d009644648ea4f5d80c23d721a6c431033106ae0d5834d1755410e12085d2857f108c15f42f78062108c17b4fef885e018412385cf0dfe3f3c916845d1fdd40ae0308eaca04b03e406b8ee2a03b113c3004b018b7a2c02809c643203940162e485faa007036403e4ff9895a44548334fb38bae089c7d1c4430c013e86244842722453dae02092ba9ec314048cf4f45892a20b221fc43f242d09e602282789e4707640d64f0589324862264c0e109913b5e2ce847509e6153a75dc5170a653aae0098ff89beb3c8c8e64dcd870a095a6dccd871c0606846a04d939b7237326aac25d04ca37aa605cc0b1cb133f61db825698430ef41444c1f877a48aa57cc3a122ad029e0188af9014d302e13582651b752ff60188d9307f12f2e72c8ce904be336213cc43d09ee09e22a7c545030215621a5c54f06950e2e01d80ff030213f4858838b25ad03be03e80ee9793152c1f392ce976b00f47a94bada41a004485c4ba78052029a5d0c05b24712e7e0ca90e28717063407f838b170d2d4e0ec8f608f3f0374003423385b21e7c1194b5196a2098412e8dc696a337d41338dba967f03441de80ce966f00e484280908d9f1b3c1a049f185320f3a4e6c479255527262cf927c938f27344e48297138d27060138c008fe7451496c4773888614d2341c067093a106a332c48d1ea118964e08ddc8ae70b4c1678043040d12c61158ed6836f0b4c16a83e724b903ee7b9868281f3037403e40bd8c0a48a2013c4a3017a0a2c7b98b9f00fa009c60683e501f63dcc0138b9f017a0a2c251807d181a3c7c5a989f10092019c61084270cc9009e05e828b1ee6128c5cf807d174e02f44f8826505163dcc2518b9f00fa0b3c16a80f90fc63a640528f95014605cc59f802709ee048a07cc7f3017a0a2c25180f513e209943228f73173e01f407c84b1233612b47af858b091606dc2b98b43183e3e8460d86e50a7e13bc2ab41b784ca06da07cc7f3017a0a2c25180f513e209943228f73173e01f407c81b787ce019c8af8f6504de009c051875f1eb20a8c0db8047182503e621080bd01f219142b98625176a1dcc60d462581f202f48a88b370ee62d3207cc0bd0c8a27c45cf87f30516128c932875f1d323d3c3f18ba1175a03d48af85731792108407c9151245e2d345a8853f0c4a127c302916481f32e845cf87f3017a0a2c2518bad01ea457c17f81e30616093c4f892651d321f8c3ad87530ebe3d6401782650c8a03e45a1922f054e307c24f859901a2272c0248d5497932e845cf87f3017a0a2c2518bad01ea457c4f892651d321f8c322919b184d15ce05e828b1ee6128c5cf807d0ae6466c5fe4bad817a0a2c7b984a3173e01f45d34ba1817a0a2c7b984a3173e01f45d08ba79e3e304a5d0c0bd13e219141378ed703c606da5cfc0bd17230a2c3b84b3d9d26180259dc02d19f927c63f98b6a9383433496c47f39ee643a43f98c128953108c2544849885212a23f9c0bd0516128c03e877186160c2416982d105120942341c30b06120bfc18689f0836f2d641158bd081f32d0c1158bb4817b2fac07c8f73171612340db8683032a05d494088491382108459d80bd0fe645d459f8f2f169902f616982d10ee22cf40308b9104a22f2c1378baf017a3aac8ba4b9185a60b4401780a10eae3aec1284b3d984209ac5da4b3b836e1a0c0ca8309061a055c0d8809d0946101483787f91675270624681b70d0606540ba8b9125020c241868157036202742518007138210148378b3b804e00bc59d8771175e342c5df4b3b86160c34076806d167527062518b3d01da2d0c59f842b13812e463f1917f0fc12cf695a8b3d17fa434c6054b3d9e0a342c60d4849836e1a0c0ba80a50fe612340ca87571d5202e40248309061a055c0d8803710912cee4318f64909322fc7b247f38d0606540db81750eae123475480b90092438c74692811686431c5a84683836e2cec34180550fe62e923fcc423000d1fce24682c502e602943ab8ea9017241e40c987f3173d1a0e59d8055080a06dc24682d305a20b043418ba116a60b143b8817317920944017826f10920282341c26d04d61a0c3b88b91175a05fc162468386160c2417f82d30d060c3416882d500da1fe459b8b3f04a2011c1f2916a8583027424684a300de00a421380ed05822cf45cdc4ab240e3eea59dc30b06120bfc1868ba7173606dc2468309061a0b140b98b3b0eae3aa47a28b431ed601247d190c703713e8e3f98b4c9ed70b4416a8fa29e8b0b4416a804b250241e40c981710a96313259dc1731f7602945a9817f04da2cea5cdc1b717361d5c7a282c502e60284013802f1ed61dc45da4f45974245243b88b908fe70b4416a87f297373aa424682d105aa3ecc05c907903263d145cd4fb3836e3d140248c2117962ff402b842121012e6e5cd8fb3183d3fc623f902a836f06dc6214fd7806a3daa0dbcb6b007a06da1bfc18d06fd0b16184830d05a20b540b4910305893f0688387569f4741e405c8f199e322d425cfc2d105aa2e7c7d98c38836f062c0db4f7385a60b448c24c498b9e35aa59ec029091a1d5c3ad8e991d521d4c3f191628ee3090459e46d19d321f2c3aa900c81f70b4c16a877081f3))) (q (q (ReplayFast.packedGroup 6 0x5442614559810a17fa261c55902e6045c261855b017e0ac41d992a9022a03b47df848508fe15a403e80f30151198e32687348ad338940bb8d9a8ab3130c55886590e69130e19a9285199a05cc19a928520c21aac05f870d0daa3f8a175c45d08c2161215ecf6d25090ac6076833507bd0886076833503af0ec41ef4165876606d2097c36314d103b6076833505da19d41678ee707aa48cc05f8e8702ca088410e8c2b0c2103b6158812f03c60444076828b017e045c15e81d703b2441a15ec2a91f690ac654d852905d6044405f8117066a3e441d882b1043e2ac434487351fc63f0c52a41d7913e22b40eb8697044247b410788b483af228c44f9119115904be08880ed153602fc08b85290a422aa45508a99151604bc5588abf0ace075c33186a1155e07fc52f8fc917721afc8598ab510ae083c40a85d883af03b405f811115362a2c0978ab1157e14a455485211542159c08b8a992166215478b91e6825f03b405f811115362a2c45b81171532148455085291552042c0eb910700ca2fcc528812f254615a43fe885b21662afc3928abd0d3a423211fcfb5246503b632d823f066a03b435792330b920af433f86bd224e130c386873489870cd411f80ed24660af42e785c91536108405f8b8722522dbc3fb805702f62fba15ec335047e03b435792330b8207f40b98a9b022e0b3c26184570dde0af41d88bb9043e441c22f85290ab11bbe19a823f01da1bbc91944c3847e0cd4076923309861bbe05f8c3a8987042c0b980bf066a0b3c15e83b11dda2ee211fc173153602fc08b8335059e0ad412186ef05da14a408a86750ab602a411f8e8681db17ec5fc8173153602fc11082bd010e112421b8115101203b405880d908be184403684c3220d03b60858173066a0b3c7bd80ed255205bc28d846b0c21202619a8a9b0a5205cc08b82cf0ab64a1440481d71dcd449e2948a9aa24708348f65119841a2fdc196869723d53c3e2f185fe9537196c78742c388c60b0a541ca6715060d8c54d416b82d638ca886c56d24013c3e78786af0cea0b3c30183d51d0d3e4605f8fb49e1f3c3c2cf8f909f930ec47da4f91822e04447878335017e0bb43cc8fe29ef31af439a441585da0b3c3018601104a44342e0841517913c3e19a82ed04863cc405f8335021604447bc82ed022a0b3c7738f0f03ae0af4102821f10c244327bcc33505da0b3c77383d50216044405f8eed017e3c3e19a8c3b05d93bb67f38f7b02de05a4233828098770abc7da4bf3876629aa5e4c4d90dc61a3a558c6bd076a2ee2110c3b10d7e08845dc4aa3932e2e02535c169036108fe1d992a91ef505a611f81688f372ac4543836314d5184610e8610817f0ebc19a80bf07bd18461119106817f0ebc05f833505da19d45dc81dd04f648cc11d865b0bf6088c883846d04a507465fb86931e1e1b0a05fc335075e0f7c0ec80bf0d1209ec7bc40bf866a0ebc1ef81d90222074455181ff0c222f24399879b037209fc9118ef3017e11b4883479b8c2216645e44611866a0ebc1ef82eb022207441678bb901ee09ec3cd8ef30c223f225e4c3af066a0f7c08881d102ce1af418b81d9154645845f986551696183c39a81b90c6a3e2c5e48465220e05440364bf3822e0ebc19a83df022207440b38bf31dbe1e647c58ef304fe06e25f9c6bd05d61c3432d873495473e441ef4a558f321c320e8c1d1066a0ebc1ef81d904f63de452a916083a30cd41d783df03b205045dc868922c204447d28eed08d61184237854b1de6441c75182b104fe012454f8aa30b1630ec0e88b8495471af433a873520121c3254fcb6702f62fca52aceed08d611bc883821f1de529265248a55153e15b45564a558ad615a45514a49949629242b38a54a22b381c3228e4e9a0f341c131826519ed443e290841b0a2d1e6e1d781d903722ea4032879aa21b2e049195107822a4b2a109c2170425308610a80c318411ec61cf87b0a2070cf437350fb88f220b2826c031209a41e2878c50120b9439e24b9218a09f00b48278f949d3b0d4c3744213842600923d8c28f1d3a1ec41e750d787561b144288714a1ab120429f8701240a157426d81731fe9433627b91f4814f16cc05350c58c9a07c2860c21505110bbe2c8853f0a1a0bbc77b91fb00d23c1a3ccc463225d1e5e34c90d10b8b430441b41ef80561e5c3cc877f0ea607ba0fcc60f04a907c60f8904b0df6171431c41f18c7618f42e285bd238d00160fc800503e1401e3709006a177065c4e146858cee1a142ea508fa11e1b12858c7130c92273641588588b37166c4e650ad83122ed2855c30f0602093a84dcff51bf23a6484d90aa8ed7438c3b584dca1571f8c26e41b781ae06da84fc1751d1a1d5c8ef46cf8f5e1b3a84ec473087a474a7d0c04f1f41029e13580a6a13706ec3ab509588c20f948738ff6a11f468c3244ef9841a0a3477c4c1f8d0a1a1c28b83150bc51bbe19992848ddb085460f46618dda19843775085877e405a55dca81052a2aea841c69919cf3c248684cd79c7e335c6c98ce6a1034ad43b590789dd701f48018eeaa0fb41e43b5922e9d7b00ac1158ebca0ef00ec217806101210e2e23d838a836f06dc86b50758892484a422c5cd108941ce021926aa007036c8014f1f81fe4312367c3a70d9d041e2a68106827f3c7c86a405d80ba04fa611c0671845) (ReplayFast.packedGroup 6 0x6fe0df89fd0b2e42ec68d42f19a2a054462f842913e90af606f80f880ff021c08a8401017e0b9c08580ed0b060af41c7838307860cd417880a90162117c230846308f230f418b8e5318123744725807f193e00ac1e880f31c02097c322822b054e48f47ac8e430fce019c863922f1ca10f4604380bf07a20ad415c8bb90c2217f203fcc0900fd0c5e058847908c6117c054814120060c5c6f58c3f1ce236bc6b88033032a148403f8cb88a4312342904317828216cc6f08d811a7612340ca831718fe00b4290c42922410c5e5e1807f80fe1a22178cd1d1a0616cc66f41bf938606fc4db4217a28e4a920fcc0f501f203c2076c0ed03df021c15e80bf07060cd408a810b05ce07bc04282b5042d07be200838304a220041e98bb883bf109402b40ed817e0e0c1c883531146021c2c182bd017e0e0c07681f904d6045420081df03dd07e6729840107f6005492640ed810e160c15e80bf071e0e0c1c8835313661adc07683b3062e188c50489ff13d61a4c36681f9109a211c41c87af05e2471218bc583057a02fc1c18c3f1772056608a815881db0e3c1c1835301da188c9548a5881db28244f589c30d261b3407691a103f107be72982651c01021e043811503de148429481df017e042c1c780a907a2160c15e838307220d4c1288ab1177209dc61f826b16cd077e05f82e702160f442c183831786077a0f7c087022a02fc085838307a20ad415c8bf903bf09445dc415982160942043c0bf10aa021c17482e7022a227c29085290842160c15e838f07060e440f781df0e52056422480f482b3042c058845f02b218442fd41df862e042c04382cf0e6a04bc25d80b101e6117c230846300ca2f240ef910683df0e441e98ab107860b5c5dc8b4f187e2f0c39a825f0456190c0f782a684ef27544e789d70dde2784423856704ed215605f8391071e227c2c182bd07060d4c08a80a910aa1ecc451c9d913be2774377869b109a20e4361489f8b06386a42ac2e7017d202623c80b08fef12347fc478980fa3812128c78903ba087c1284217849e085c3c447b39aaa347412f8cde8f3730f41a590308f13077474282568ddf277c4e789dd0d264a9236ac46b004918e631c86028d6f280450583ef13f51a2612a83b122d5198e01a91c28b07167c2c146399d3617e22c1c0bf071e0e4408b855a882b00d47a94281862e0a021d2c06505d70c3c18b82ea8737346c0ba8dac85d745ac06842bd817e0e44158c64d0c71084e2148b3882b3117c10940ed874a056205fc0ed066a02fc11fc30f07bd08862b583ad250507e61b292a4833722ac012412f810e12ec07a40bf817e088409783351f6a4a12097c19b02220af415883b304422ac407680bf047e16b420a82eb073604bc399863903f229c455c861f0b0507e60fc86230b073ed48de41f994e629b47e6861d139a191a097c11715061a842ad812f0b0607e45208a7314ca15ac2618a6e83f3188c0fc8e188b072a34560880909862af21cdc0bf04420af40cd811101da2ac420a82eb022e0e6c13182610522160c399855b03f234722c1cab906c62a221cdc23f017e0af40cd811101da2ac4110841505d629c4539839b1f9a329442b4415822e10545388a6714e6299436686cf108e3a7a20ac1f91f6a335a11fc111057a088455880bf082a0cd411f8a870f662aca20ac111057a088405f8335047e1e6a1cdca8b157a0d8c53742eb94ea29fc1b18a6284ef3ce4859423190a21b0a0fdc28d2245066e89482bd05620ecc1cd8221156203b405f8117066a066c3558111250a078c830870d0e621cbc364823104ee10540fd8a4714ee2a7454c8a9714b649dc106832d052a49d442b4277955a2a545548a5d0d2e186c94e4231866a4a1401f811105d602a20fdc19b0d56044419a928520c21c3436486870e5e1cc415881e3057a0ecc1cd8221156203b405f81fb082a0bac331858314a22afc53e8ab714be49dc106829510ae42c413b8789094602cc118806f01e5160e34b85828cc7158c524851702a23cac07984790131160e3618835107a3ce43c590b31502298455d820d17ed0bae3558111066a4a14830870d0d0e00fc7a68085016211e417580f31e563bac28b8a491ca110565218a8f151615ac38b8857107245b494a8a8703fe295a0fdc335250a04447f3419b82a20cd411080ed017e066c12781fb04a1066e1588313022a044408582bd07660e6c1108ab101da02fc20a86890336160c290850d10363c3a164ce331922109c711419b822e04447a686630e6a2eec3fb8a490a42066c55686ef0da9066e35b885515522a145258aa514f229748b6832d0592083441a819b0e9921562b58a47148a29341f786d490132aac529856b15811fde32187f7196e3944737807d085203cc4d847f78282108421b8451196e3944737802d00fa3fe46b746ef953a2a4c1f78ab28d131ccc3444415866a045c7a686af2466418405880a908be1184231847901e63bac37787330a521052377c47905d6394471486d5025f2a140978aaa8dab163472544c38d86214485942bd85620ecc05f817325520af43988173044202fc08b84c30daa11b423180b10022005488346d5817e088412a46898a52180a33fc151049d130e0b98f7b0586095215ec17305620ecc11080bf022e0cd495484c31ef6156c3cc82bc8ad338fc0bb8dae8987)) (q (ReplayFast.packedGroup 6 0xc7416c4a9596a233dc674825b19b12a4e1f28c9f12970f941f38e4b084e390a466c017003a421a2c4c46b08ca1622463c94b119a07344634a8f80aa413210cc2190bc52a36355820695170a7414c89630bea23a2544c92106be24ca543d0a912912a16542835706b62422542c8f706c62552541ca8311ee0d744904a8386ae0d54479494b838607044a544d988da1362540ca8111ea0dcc4a14a8186ba0d7c4844a7f88be005c0564a7d977a202a53cc45f002e02c253bc7b501ed29d6211849100620fcc8ce8fe50f920a447524a738846426c8ba4a71806209847fd80a2915322a4499836512a9057600580091d4e3aa40ae4a6f88f613bc8eb44d98046095a0aec19502b9106600880130a16136423384188dc70cec3714a098d261b2c3754711818628242b1871094d33c4c52a4a6787620abc7cb4a658786190c14f89c68e1b1b643864a618656444a4d7c2a9135d297e14f83ce94b71ac429a4a5986521b1a52bc3291e110e360b183b9071929561cf83ce8ffb3e5c1a9882e8a0f0a34946441fa0f6107a17ec6bb05fa1ff42834a53865e444a528c33f089e4642526d09301a908ce35181eb0465292e0198fe4846f00bc13380a2844b0c6c11b8225043a080a0b2c13102c919be23a866e8ec71d8c8cc46558c9a1bc431b45d18e02120432a8d2f0c7a2dfc2e88cb294931b0429942ef83320bba523c5c917111b8e10a86e289ff00c490e42358e1608d2047c4f30b3e023a11acc4b09fe08d23fdc48d0ff529168c192649487487479f918e94831b0429544178d821afc20b4a018c1e3b2c50091428867193c24a8433226d282e32280fa8b57390420143fb88f615042a18e4107f613ec233846f08ae17742d5801b08350ac638182b094130c1418081b88c6b04c41e08e9a8c6318c431a8470940315042338b008df311b422f86f90c7927fe1c4825693fb04544a949fb91461a3a4fac45f08ca20b2384c7b50d1d1bee37886fb01ed1be637c870901ed1f3e01687ce850b0774142903293e342ac7cd49eb890a183c31f90611dea3f0c143817d071913ae21684eb14052786099910e93bf0ecc0dc49dd88e60fea4ecc2ef22e6431a4eac061087602424e7cba31d95273606c90f49387097c6fd4125884e04924dcc04b091a00b42149130936f05f45da49b38c1e121423849b1864a27c24d7c337042a093a4d5c80d239122ae234882c9147184c1a48fe289db0404021818d05ce13b409144ff88de13fc853489f8b2a435242dc1891d45215659f81b4909f00b47d59198909b30c41c848478b923d9a400c0eb18f51fde23b8f448fe311dc41647df8c9a41123d0c26b1f2913265a5827f003613223cac24b01c603323b6c9ab13720a7c4d7474980862d4a377c27f00f91b8e1de8fd485b31a7c1b582d88a9315242bf45058ada0eb488692830ffa216a09ec0c3036504de09e8136828f04ac26585050eda051a1c6c38d21f11b5634e82db0f421d243f8884f09be19a437546b7831e3ba20c8c11d02420b9c0c8468d8b061a261698c1287a31094003430d884a487a169c2d301f50b56218841a85a705645f582d301ce0e94224921685a72fac169805716d50b4e0ac817117d60e9416982d108421a2434686b716860b5492683d085ab00c4184830d05a20b54599906f00aa2cd40b4817322ea1d5c75490791e32438a35bc425074a0b4c1688c1b21b2208a346cb31084a2d7a344cb6b02b210841d28309061a0b4416a8689069a1434290859708c205240d881690102044c861468982b20e945b88c390c2a160c5f5868d0cfa0b4c16786890baa090c02182028d1305641d28b7102e22fac16791ef169a00c45df85b304d6276405180e10eae2e0c33fcea92591184602587de82e305c45f583a520ca05620b8cc4d004e18440b886890cfe2faa344cb631fae305a0b8c02718662fac2c18c13089603a418680dd061206e41d282d105aa45dc0b88b8b213e2e92308cc4d17d6009c3088c330cff3a845b5461197d603745c58583059e0b5402a90790eca3a6401b8f1502a2046c0b99175180d160e13c81588a43125c699451b8a461cf21e8c0e11d85042e025810a875303643ca439180520e4405143a58cb205621c8ced91bb90cd6214923e82b3009c619412f90721b1a08ac3232105042e75491b481db10a4016804b091a187c256914f0fee48fc3f0820d06563aa477c80b90f0a0ea4094874c817f10a43fb40a98096456a03fc0bf07220e3c03f86af02b202a408a811702160b9c1d283350d821a0435e852b01da04bc39a43a587b602fa054c0bf07b602a213bc65d1fa502a605f838f022a02a4173810b0b06056403f838307220d4c13b83358d5e0e0c167825117720ec496a881b04aa175418bc4630c263fda13bc6c10d7a2f8c5b38bc304ba09da178c3e507d611b42ea864d058508060188f3507f107f610081fd0d5e0b3c5c08e850daa0bae37180f685870f9422f863d0ba908d61618c4a83df41ac196823482b31ccc05f83d307b60cd40ac8bb905ce19fc2948f3082b302fc1c18158837f1a5c36140eda15a3d342ea40879aae340a03fc117010e045420080bf021603b42c1838f07060cd4167807f03de02a468182f101522d9c0df92a9187a2fcc28d846708d60e920dfc0a916ce10046818cd1037e05945f990a523a6125c032845f05d5) (q (ReplayFast.packedGroup 6 0x79e44082f110ca0e0c0118017003a0084326887f065a1b1c41a883710823ce43ed87c51706074453f8fc703ce1ca4441822110c61b8c43690b310eb158c2b3813b10e91b8e44083830e52220c50481e305e20ab41f283530dc62ac45a5868522a91b8e1d9876e83cf008c0108017003a3f1c178886510fe0cb444082ad10de2d3443686e31bf6072c430838903cd29fe44083830e661c9c437888307420f3c371c36f10cd0e0e17883eb07d22e1c5cb838310ca220443e886f064a1cdc43f86c7107a210441587c514be21b478086af1556191a1c1c45f08da2e1c5d1863d07060084235838f02de29fc5cb82ad11021b8c4308cf302ea36325d1caa9170e0cc415681d6970f2e1c5cbc2f110ca21f414d8866970f0bc45c3886503cf21ac0f38866970f0bc4432888110fe21ac86888351e722e0c0e84b518846322a5a5c88110d60dd44304b31931624a41b5894c9563219443581eb10f12aae55588808ad715ac43147d7920a0dcc495439b91e620bc48342f18736220417886e3974621f2193c3eb07ca2ac2178c39b08da117c31e82f085e70fac1f482cf1c750bc61798b3107360c9c178826f055a11b422f83e50046005c1f380ad10fa21bc433829d04ae0d1c7068e0519e6384c6c6833d00fa12247138d4a85e71f5c71f832705e62204156845f002e0ccc05686e3156b23dc1b588f28faf03ec3eb4a8996a22a223ebc01d05e2085415682f3049e0e6c193869b002e1cdc1df844f172d0c9e15682f311020e6c236845f0c7a29fc236802310ce095c371838310d60c9c43f46e39c7e364c8d691bc864f0dcc08a42f39102078c17981ff10fe219c4358373105d0bce44082f107360fac1f386e305e60c9c74987368d371af439b432783c6217c437887910f60c9c34d8e8b0fae20dc889887e94a701f472c42f385e20ec419b86e303c6220415683eb07ce217c43c869b05e63a4c43f88830d96294c41b83df0fb63a72371c46d0736117c31b82f1042a0ab400e8465156a1b8c0678aee85e71a6c43d8e8b10fe204c3eb82f3106e1b1a371c0fb18aa1b8a55ac39b01f60bc400e84650e6e1af437180cf07361cdc1568ab505e12cc61cd8b4a955721e430e887c902b01f488a8e0485e32aac10c8881110621a443d8fcd10ae205441c92a110f221fc868886b03fe1abc1784aab87362204555872b003a008c00b802110d221f47e3887f0d260864598887b0ac61b0c41a883f1022201495088790b1e129c2fa887096631a4c80a886d0d8620d43d78b3110cd08661f583e704312aae440839b10de2aac434887d052e0e7c43f83290d264054436835b22552aae2cc839b0e7904ee1f483e70276145a4bdc32f0d8923f634f869312591c5e1db8fc28ddb085457743af8046005c00e802110de3f1c0e6885e87372e1c1cd872911050e6e5c388810e2e0ebc2f985ed055a1b2c1cd90c110f621e443492a11f7245a21cdc64d170e1c5c1d783370cb20e94156845f002e007423280d1019e01f437680ad07be1ccc23584650e5215fc326845f15560e141a388fd11fe22842ae856707351c5e5c383370be617b41d287330e52220c38b8993133a262c4a1898322da20d44088f39254242cc93b891d0ace2354376897a8e2f17cc5c383370e661ca438b8882977b0f941f38d4f0846354238bc6cb0bda0e940118017003a008443d887f10f221b47e383a722da20d44088f3925421c5c11088690ace218c3768874970f0ab422f80170cb219345c380ad10ce11b41f28023154a01f483143418d9a0e741ad834097732674889898a976b0fa41f3813b0a2e16647994b8b87ca0f9c6df8dbd084636ea5c3c1e30be617b4440887b10fe21e443788670d260ca431185a50d8a476c2dc4aad930e24245568904930f261c310861f13150ab65c38881055a21f45c58ba38c42219a5c5cb8705162204156887f0d261b0c41e882b0c8e21f2156c46d00460ab25c1c2fb17063d1c4414b8791022194145865b10fa21fc835883d1056219c310864697070fac1f3820d041e21a4749887a96f30fac1f286910d361a4c2ea898896d704c44ef456d8d264a7436583ad0ada325c41a4b5f83c618542ea4b5390821f1452f4b5186d60d6c48f4a5f864a0e741ad8a5e969b0e741ad83ce9697168c76743ab875642c2559c1e315652d0e21291348f07025c3c142eb876a0baa0aec17502b92cfe307917a8cab00b48f8460d8c1a195231ac33b0c692ce635282da966b11148664b3380620fd20edc5c103b5173e2e78c4485ab125416a4b3186c63bf2421c59110852b061558c20957f005487a40bb805202ea55ec4a320d10d7e1af8efa858302cc1604abb8c9a365a55bcf3110491e0e2448782888301842204a9d9da22f12453c07d01e507b654e88e511b607b446b4377956e25aa1b2c37711420d9447a437786ee0d8c45341fd870607f2175c46d08d60c4c1d782ea92eb25cc1f7898a922f25a44c683ef12e9245648b83ef12292ae646783ef11952ade1f7897c956b0efc8604ab387d60f940f381e9125e262c558c6af0ba92a3601180170d4e2a32557c4490a412ab630e890095570f942368023002e2a947f1838324b52aa623692d0954b302c5e54987930e188c4cc4aa18706095a54ecb7903ce07a44944a9b9e02095a1c3c38704ad2a661d78258952f1af436980f685b3) (ReplayFast.packedGroup 6 0x14aa178c95d075e251a11fc94712ba259439c823f05e20ebe0e6888e85e325744b48023002e007401082f112b20da608981cb03350bc61948023002e007401091c5039620d40cd81c511920e343678934847f25a44b28329074a11ac1f4846507ce08fc1788959238a20d43fa83690222248c1aa8935071a16144648831221a256a1b4c023002e0074010819b06da23e2178c023002e00740108113022e066c1b48922847f0fac011801707d2007401085350d52292434786d9126a0d541ac89230232066a106c1d707061cec10681d707061cf2106c20d03ae251c4b28a970d4e1aac4af892321a220dc3ce8e8911f108360eb894712c6219c16941d7841a1cbc1c3820d0706117c23284bf0e220bc44b1823f03ae244c14888f883af08341c384650706117c25f8711075e0cdc0eb47118156117c00b83930e06186e05881f8875f08341c1846508be12fc1c380ab07d6005c1f4801d1e621bec37a807d14ce0244079423f841a0e0c232845f097e0e1c1f583e507d22fb437d86f500fa353411f8227043217e42d686a7109e17541238c8e847f0f9c55b8303047d0e1e1c380aa841b02ac1068387855e2aa2106c383070e119422f8729097e083448983e707d63a4c1d78505842a18021d7c46d08be186c577420d870e1ca41da820d07be0cdc30083eb07ce0c0c2f1420d92ce0e1c4b286930e52258c1a9820d111e25ec41b88f90fb61884330420d875e259c1c389650e52258c232838308be12fc1da846b07ce050428e81330a0a155c03f88e112460a541068e0b1c221ff40f581ef009e456a1d7c38707d60f9c1d789611d262aa21d7c38707061ca4232845f097e0ebc299850581560ad4236845f010a1f0a1d7c5d7070e1ca430043878706259c4b486cb12ba02ac4b287350d260ae43618835106e3ce43ed91690442244c4648b490e220f7c1a98a0887070e0c1c38965107225a41d78329065e0c8c4a3888f12461cc4292807f12ce2564099813112b6141446443af92ca258c4b480ab075e251c15a8731066e259c34986cb0d8a20d441b8f390fb63f3448983b107be0d4c43543af92ca258c4b483c30e6e1b1c42087c510e60d4c43a893505a21b641d7892307d60fa43558333250a1a3c0ff8319062618e243ac35711f121ce1d083cf10cf0a7447c48398706258c4b2872312ce1cac4a3869306521b1441b88670fb623e41b78660870f25941c1860311c20e1c4a387310e56259c4b4869320d61b2c41a88371e721f6c7e689130b460ec405582af12ce0e0c4b1883910d71ba4433c62111f120e6055838308da117c00b801d06a63e5c04887c381e6186e31e807c870f2384196838312c60fac1f4829f05a60e1c4b386a70e4625a41d086c710821f141e78f310df61a3c37983530d4e1c3447c835712690ebe1b388f8870f0f0c196896307d60fa4372906b0d361cdc41b88410f3a1f1452f89350dbe3c0417986ad124625641b58b3887072594399872d0e4e251c4b3896906521a4c36583a10c361b121aec97103cf25941f7898881570d7405581e707d60fa4391838310fe0ca443382cf0d560ebc44183a10f860f3c1a988390d1e1b641c34839860e2fb47ed92848f871f0c41c838314b221fa1d7c38303ce0d7439683ae90cf0d740f3872311060e0c1ae81e70e5a0ebc4358383074221fc1948867252121c61948355252121be16786ab0d1d219e1b3886690db0d9c47a48698d562a5c39d48638e1a095a430c11321a21b1434b892490bf25141ab890a8c930e841ce894486bb0d7443f43af90ce0a7443e438790ce0d5c436435d86ba02ac1d78113022221dc43781e706520714439886b238a218c34b8837071a1e74436835505b50e0e055886e86bb02ac0118017003a0084437886103963f1a154c8410d8d02ae0f382a910e61aa41ae88610706117c00b80ab08da008c1c383eb07d219242b5868f05e30bfc178456b860e0c4c1ef438388be005c1ae80ab0552079c23583eb00460fa400e846500420a2c392873107b61a344398fc71106218435483830c9215ac347464988d6008436c86f302de3dea1aec35d03ce1cc443b435d90e221d443481190c9221fc42f886b10da219c197835d210519260f388690d520fa4387858b07d60b4436c86490d1d21d6154811310e521c60f38725110521a6154887290cb1aa454b46ef884a32c2154c2a9044e079c22f83eb07ca008c00b83e9003a008439787250e6221f44418ecf1f8e21fc19686970706435c261886910da0b4436c80ad10ce192414d86fb0d1e1a9c3558a8d10f22ac430f8dd31b86338c1f786ef000d192644180230042005c00e8fc7070611ac232856b9f16313a1c1c8750ad50aa626d81e70046005c00e802110ca0cdc10c838310fa1cc47678fc710fe1a5c3618835107a204479c882b055221e42fa81e70046008400b801d0e623f1c39283eb07d2119443884a7186e30cc324852b0a6a1bd414589e117661622154c21910f6079c3928883003a11949508f2110d20bec15483b121821c5443a80ce87071cbc0f342f186120f7a156c32d041e3c420f3c2f110ca079c156886f0532219a156c87f11021a4c1788865065a1b1441a8f3907060ab40118017003a0084394873311063f1c110886310ce29fc1a9837317660cc44354a7f8d260cb436288370fb62822371c42516a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1194089845f02ae1cac25f86bd015611b400b82f30e32045c19886af07ce0bb40ff81b1156e307c18a807f0a65055e09881130d7a075c0f3892105e61b7c49981b1150a055a0f3c13103ce1af417986df0226075c0d8815706de0d6c47a41ef86060ccc55b41e78262079c089892b08da117c31e88f30c420dbc71f41e7826207bc4908113125624b447e83290d8a20dc78b83eb07d2079c366891f1e021ab4492866909bd079e1a981e70c4223ca0f7c3530226075c0ab81b083cf1a4c19485c50d89055e1f583e71d2608640f38951132e2464474829302ad079e35e82f304320f9c1f58e930dbe079c488891b121e23645a9906a83cf08640f38297052a237a0f3c3e707d61af417985e30416086436f86c903ce254c46f8693065a07bc214908e83cf055c4a088eb064a1ec448341578d260ca453486c48263044c1f583e713322674497813112aa0ca40ab835303623a4c10c891d11da0a5c52a8f132529055e0ab81b18d5e11b41f582c303fe18020abc6bd05e6255436f894313320fac1f38e930432247414b82bb150a37ea098c6bd05e61b7c4a186af022626644ce83eb07ce0cc4098835305da078c0ff890911da18041b0829b1d2622e448e8119223225ca098c1131332075c055846d08be005c232872b130612fc2538e33022f0f6c1c7863d0c35044e39487270362044c1e681308227055c0d8811711fa044c1ce832903ce339c49341e78362045c08981e7039622920f3c1b102ae045c089839d06521b1c41b879d11fa0b6a089c1b103ce085c4c081cd0226226210bc157022e23f40d883290d8a079c0ab8117074a06c435e83eb07ca0fa441b879d042e1ab434782ad03c60b641d78926842f20dc3ed883d0ffe06c40ab811711fa04c4055837714ae24a410b86e90cce16e40f688f3051e243456081c51185085e2d98216875f0734089888a86ef1e744be89271d1223fa10bc6230735079e0ab811711fa075c0d8872107d60fa41bb83ef075e1acc0f38b171e021b1c10b8382875f06c408b81310be60ebc46d829911e50ebe08a88eb0532241a1bbc8fd12e224941948ce6855b1934342411782ae075c0d882ad022e04641bb840712e20ca434986c5106a1ebc1a083830dbe0eba203c1d703ce1a5c19486c5106a20dc3d787db06823a7c1c186c9075f0e248aa81c515710e0e49b83ef1275045e0d8839d03621c841568157022e296c1d286bd07d60fa434786c9075d045e0eb8117080e06f41c14407915a0fbc45942ad82ae06c435e82f30d920ab41ce83af8d260ca436388370fb61baa1cec981039622da156c1b102ae04c414582ad022226040e68898855b1af417986c90d5e02ac1f583e5002e0074194869302221b1441b87db0dd218542ea81ff0cb20244453415783621c8435e899d13060ca436388350f5e0ab41ce83af1286071446a83c1022a24bc17986c90e32055a1d7c7210d7a1b7c1798115125d0e7639086bd150a250c36f82f306b324bc1b38908855b075c1d28721133a260c19486c7106e1e7441a87af0d7a0fac1f4898b07de25cc156892f0d623c0434789430d921c6438d815706b2046445c4157873a3cf40ab81c5039a2354429889a855b1c84744890883630e940eb81b112aa21941b48a868363075c4a981310dca1a4c156894d07de45b44a488370f3a1f6c1d789330362163c95243af929a0fbc4a483eb07d23c0435883ae855b1a4c37286bd0d8620dc3ce87db0d9e1b7c1798921055a0dcc47b42ada17e198412f88f682630e940eb846b08be0fac1f483e70262254c20385e5129e0da44aa86930d8620dc3ed86cf1e021ab42ab85f30cb6237c705842505591b3e4aa869312662a1495244078262075c4a9894d07de25248b688370fb61b3c1d283ef129221948b688370f3a101a367c3a510ca25541f583e90d623c04499929911ed163e08c88a8880f25541d7c9210646446c47b41b1924224cc54486cd217e16cc3cb413183ae0fac1f48721026226044c183290d2606c44be86c507de20dc420896b0f3a1f145a689391e021ac4493911b11fd06c64c0872113061a4c19486bd0d8a20dc420879d0f8a2d3449c86df05e6249c1b5928a8263075c39086bd01560fac1f381c5039a163c469889907822ed40988979075e17944c884070cb6193432c807d03f206c454e8e0a875f163c0e68899039622dc08983ae8b1f07340e281d7074a1c8435e80ab07d60fa419486c710821f142c785db0d9e1f0c38c868f0d621ab432d864d0cb201f407980ab0046005c2998085040e07b45c547c38782196c326865900fa06e4388c1310a651b3e194872108d6119446a8581169a405446245db976a1474443458f83ae0ca436388410f8a20fc40288370fb620d440881c50e420fa41f383af0bca1b3c357852b176a20c446a88cb11a2230c2b1836b0b1e0f3c74f842305f6199c2ed46cf874a1af41f583e907ce1a3c38c91f2875f075c39081c507070ebc55c43698d4e2a5a0cdc967128e259419480ab08da008c00b801d0042072c0e2819b11920f0409886c710821f145a6893502c606c40618252841b251c4ae89650652008c00b801d00421ce40e581c5039a066c464888f02220e344918861126a3c4c40141d78706075c106823f128e257439082f10d9e008c00b801d00420da2367c94712ba071446483af976a) (ReplayFast.packedGroup 6 0xaa43e2878f17ee0b6c17d89571216217c4d842db865a2fdc17d8b468467267c4a98907128219241ab87131e7626c2105c12f04320884357828b05a60fac1f4811305b23cc434786c9064e078c30081d70156005c00e802107ce0abc2f18315041601fc04882331546267c48d8899075601cc3c64233865a41045fb4219822604bc16c828b05a6075c1f583e90432235c47588ef11d21abc798868f05b623b4310823285b71b24474828b01561b6446e82db0e620abc47188d9094e0eaa16dc3a711ae0a2c46f832906ae1efc1e742d981560fac1f282b50e6e1a9c15ec2430ba908661f28023002e235c10188eb11b63ea447683730431088608980ab08da0f940118017044e080c7d491e30e6d07f61f583e724363e5a09ec12f0226075c09e81fd0e6e0f6c1a980ab08da117c31e82210b9a2aa437682bd135d08ce22f846507ce20b4192423185b22672110c45f08da18f41f583e70586078c0ff8247073608c4417899d05b20882118c3e7125e24ac31082219cda109466041fd827a04bc23683eb002e3cc40fe867d1dfe0b0a0fec113027a1cdc097846d08be0fac00b83e9004207c40fe832705861ab426c83850245086647688ef11ae236c47486cb0c421e5a10bc0ab0b46229a0fec01d004207f4922413d825e0fac1f283e70d4e1c0c2ea813d04860b947488600827b04bc35383eb07ca1c0c2ea845f08ca20b4381807d0156117c0fc80f31d46091c1ca9244825f04bc32c8465025e117c163412f822604bc10c813d042e1cea09ec13d0e5a045a097c13d025e1afc2fc872d044202aa097c231025e04f4354846d07d6008c1f4870884630e9408b42218d7e156452442178cb6085a10cc13d0e5e045a09ec13d022604bc055846b07d6008c00b846507ce086439a87390572193403e821700de0b6c28e80850afe17fc5b585e3062a082c03f820705da0884118898912ee262c472856d119d0886497892d124e236c4618b790442214494e42318d4608cc47688eb11c622f4118822084670c7c11942ed933e26344988b5511dd0b6e08982190e6a0c8c08982190e7202ac39a82b90c9a01f423680230dda2a6408982190e7202ac39a82b90c9a0cdc22f801703f249441ef421985b6086215bc385016108660eb8113027a1cdc326865b015607e422f801701621cdc326865b0b3e02ac0fc821908460624719421983120f9c715413d822604bc0eb80ab04320bb439b831d06460adc10b864d048e0f9c2cf813d06aa16cc1a043559ce20f9c2118e64827b2cc408c813c8683379c2118dde864b2f9c73c4323802e00740488351042d0c7610c8525025d0bb610c82db8e66045a10cc1130e6a02ac39c82b9042e0d4c23680230432299c54c8f96843311ac39a80ab0e720ae400b83e9003a11941f38091066e0f7c18883b30b0a3aea10bc0ab038f03d4079864d200504be08b8659022e1934089812f06ba075c4ba8693022e245c32d86c300fa02ac07988350f5e3ce40e3801d1f1d071e365823d22d224541448aef076e2a1c1a08382825f0d740eb81170e5e2a1c3968113122e0fa41f3852b1062158c1d083290e2a04bc42b4117842e180a089c1170226071c10bc2190bf1071e08b81130c05055e19f8602827b253444a81c7116504c61f583e910dd045e0898117027a04c439289508263045c1b482d1022604f449f86bd0da60bcc49581310d4e0d541f583e501f62d7c417413d822604c408b836905a61af436982f308be119409e829d0e4612fc50588f305a2055c1aa88f482af1a9c1f583e5105e38cc0f187030ba904f609e8131022e0da416886bd0da60bcc49089330d320c8c86888370f3a2a0c16d413d8e4a045a098c11706d20b4c08989970e4a254c14e8906822f044c055846b07d60fa408b81310e56055c1a98325042e265c4a9899d12e20c743568f011282149444c859906be07041768c3d11a604f448d421782ae0d4c10b432582ae0d4c08b81310e5627f408b8157064a0d4c18e86d486630214929432586a604544ce42ed852e29520abc113022e04c4395846d08be18f40ab82ad1c7e085c16cc9970c42241a156c2d706e62ad210bc115022d079e749825282c70aac1294157815626644ce895512120ca414e83671e1a4a446fd88ed073e0aac48e4131822e044c0eb845f08ca12fc39e8131133226744c184a70d320c8c86888370f3a055c4c180ab08da008c719890915020dc436f91611172058c12988d514ce070c44d41318226045c098898103ce25fc236845f0c7a23fc31083731c7d079e86888370f3a0c8c34f81568263045c34f811303ce265c19186c7106e1e740ab811303ce265c0eb811705ae11b422f83e70262108c214863d120a1f5c71f8f0d105e324c474825f049637ea0f3c11308ca117c25f811703ae129c0f382171c660dcc48342178e7a0f6c055846d08be005c31e925103f1079e08b869f03ae434441b879d0646129c098815786a60b6a098c1130e7a119422f84bf022e38cc1ba8373015611b40118a8111421b7c8aa8253117e299c0e18888822f044c0eb846d08be0fac1f484650262055c39584bf022e24ac47e8927125a129c361883d106e20ac3ed81e71c6618f4479862106c6192c48f825b1e0217346f241e787b60d4c49580ab08da117c00b863d11e607e431080b10dd20e14366891e822f)) (q (ReplayFast.packedGroup 6 0x5bc0d6414b822208ca091c08907ca0f9c0e38bfe80ff0b6429882c701ee16640558737044a0bb415a80f501e602ac00b801d08ca00840a5807f02463f7c175816514ce0352176c3e708da0fac01186011d22094a175c0ab07b6062407a422585b21d6207bc08905b211ac22f8a4108ca12fc09980f7212e060c1128a9285bb0fac1f38e930a09089616c845f08ca12fc520813301ee1cd41f3853501560fac0428b3d1551082e1058258826702241f289c081ef0b641f483e7044a03dc353852b0a6a20c40998e7508d6119439d858506720ecc31c422587d20fac37a86fb0cee1b4c16c80ab07ca005c1f4801d07ce14ac29a873b106204cc2c4833900fe299c1d983df056a08942d3418385b2117c1f4846507ce25644b1811905ba259434b8183097e044c07b852b05ca20c454b86d90ac625a4261893483070b644ac89650d2e258c16e8119058e1b0c089883501ee3ce43648183152e1b644b48935074e1c4a0c1c9630112167c236845f07ca259c0c1863712be1874729418392ce258c044859f07ca060c47c86211ca5060e16e811912c60b1c08980f70d920b644ac89650d2e022436188370fb63c5c2cc845f002e0fa401083e70c2a060c374835309c2132c4ad851f0a2e0484182923285cb0b64235845f212e0b0a16ec9650d221b0c41b8f17107a1ffc4b1869105b2256404484e10cda0b74271896685bb1a4404486a712be16dc30f88f8858f117c23282c685b7167c72a42d989e60b0e04483e51ca9088604483e51c9d07ae19787470d8d071e5a084271805046604483e51829044e04483e51802282c3464089838e022408c873d08be11b40898089038e18dc2cf8aad1cfd079e24484dd2222103205fc02d017d075e19486c510a242da0e3c65b038d044e0eb85f10225075e0eb80890232146c08941d787d6022408c873707d2079c35781d683cf022408981190e7a14a400b80210241046605581190572071e089864d03cd046604480ab08da117c0118113023218dc8f181e68233071c08981eb02320224356846d07d6008c00b82c30bea080a0f5c1c705b2022439a846d07d6008c1f481eb0d5a2a6a0f5c46b05b2022422f855d038e044c29381eb0e6a11b431b822105b60f6c0f342db9c7e0b6c16e8b8d06c90b7623583eb07d200840b78f010d6222941b988a085b738fc23583eb07d200841ba856902de3c0435889270392222a110c089155907ae044899d01120b644c181c7022608842fb852711da226c2f8898b14c220dc3ce82db011223b44c58695065a24bc0f582dc8443044c0e380890a4e226c19786c7044220f216dc119039222e2110c78b0112044c0e3852711360cbc110808911da02ac236845f0c7a2424559850703ce0abc48e422181560224089846d08be0ad411042d9838e148c08942b78e323c72156c22b0f9d071e1c381c7076a04741c381c7076a11b4011801700423e5c1568aa102450ab61c3846d038e0ed47cb80231b99088631e81e78156117c232882d05b5071e0e380ab022612e40f3838705b5047600b8021024204743b741fb846207ec11089190c4223c2110c2ad0c42242c47d822111110ab64cd896f112e0886365916910a24a5a0fdc8ed12e624744848ab30d2e07ea0f3c1c7011211b422f87330c79071e08980ab0112079c39a82b9089e071a105c45f002e0ada0f3c089015612ec39a411d802e00847be4089811211240894089823a02240f3873b0c9a082a0f3c2ad07260b64145856b05ca08840f386fa85cb02ac16c828b05b6044a16cc2ad072602ac08982d3070e15ac37d82da855b047404480ab08da008c16c873b23c60ab408980ab05b7113c45342d9855a082e10580ab0cb6229a156c64d023a022423584650e761c04381822103ce1bec3608f8b14f22a7c45d88b1115e159c62741e785fe0b4c14583de823b079c08980210a52005c291811c83cf1cb40f386ab0aaa0e54236802310c60b3c236845f0df618ec18385c92465085e4a9829911d5079e0898529002e008429181208113044c0f380ab0112085c45380ab08da008c0b14233950624cc436891e83cf1af43698131042e491410c872108da0fac01183e703ce17ea10cc3eb07ca31ba10bc6bd0431082e227811283fb07f42118429195107f63778e5c83af11b40118a9a83071724306412f825e25541568920825f0d641b78ab48227044c32d845f08ca20b4089864d025d04f60c18f52825f02ac453812f003a41fa097c1130be604ba089c11308da117c00b801d027a082c0eb860104661cdc39a863d03fa024410b4233804611b40eb8f31025e1a9c1f583e9002e08cc77f87088467075c79883e504323ea2110c31306121bea0ebc2d9049a02ac042820b027a04bc08983e907ce075c39a82210552166435683111b05075e09783eb04660f9435385d50e02117c232882d03ae0f9c7b986fb185e108c60e42d9846604bc105813d0226075c1f583e507ce42ac15486a70baa27c439d85a3168a1bec17f830b049d0aa67cd87368467082c09e812f022617342e48247048a088411982170e7508ce055845f08ca1cc425f88a684431cdc1ef830905d508667b986fa84170a2c169845f08da082c31e86fb004602ac0b18f3084170a2c169812f02260fac1f482d90432088435783271e62078c34786c904161cdc36c8233065a) (ReplayFast.packedGroup 6 0x20d440888d7101624020d8c117120d04ee0d8813b11d506c60d881bf929a29f446f41b184220a4c19488e522262064790419b97722de43624183803a04bc55680ab0976190c08b82b900fe0f0c04483e51c9e060c3f187e71d323d648a482a504de022423683e50046082c6844183803a108404483e507ce3dd4256412f955a00742fb8023002e04bc1738206825f02241f28dd4822f007404480ab08da117c1f28023002e045c091812f0262261c2fb820504a6095c1598aa50162058c1c481ed1ba9058e04483e5026636ec1318dc6826709a44e1413187ca022472c412f822e048c2eb808908da0fac1f28023002e0fa409785fb0266303460786f51c7e058c6e981310411058e04480ab08da0f94011825b02c63812099c46d004604cc0cd818305a2095a0c1c0ab08da008c0b18182833704cc044846d07ca008c00b820904862f5c098c7b5026104ce044846d07ca008c00b826304be04cc10486ab031e341c8948862826702241f583e507d22ebc6e38bb10de904be08b8123003a02241f28023002e0e942fb8e590e421cbc32d8205025e060c10b8299026625320c1c08907d60f941f48bd71b761bd41348dfa8267022434a81e9253e16948ed85ba825f045c04488e511d623bc46f86950b4a0ca41d086c5107a21043ff87c50b7609a412f83ce824711b422f900e822f045c09141278be218f2091c127044e024409792450246060c0c7813308da008c550869a831f11b401191e88247048c0938227025e0594048808907d60f941f4818f182a1bd4714418f844e008c11885871c7d048e048808907ca0d4c0c18123046239620c1c127044e04bc92281e3041e0cb48208091003a1084117850705162a2c14d891912a20ec43b7412f8122049c1078089015611b41f583e5004608642ea83270d22066c94e883d0f16060c0978253055e063c12d82631ba5063e04483e517ee09a470241838336063c0c1419b81120f9411891e51259063e14d8f0d253a24bc41e86212525060e4cb8f0d125505961f583e5002e19f477f85d4824f024400e85f5022e02241f288e9024623b43108e5882470074044846d07ca008c00b82190d4e17d477f8c1514ed045e048846d08be18f4071cf7301120f9406bcc150df502462f8801d803a038a010c46b08be154a00ec01d004202ac25180910cb603d2048c01d024e06fc010808907ca024408b801d011211ac22f83e5024e035c09182c30aba063c47c82631c51049e04483e507ce047472441178946007401081270cb6045a093c02101ae05941068721024d0596010808901560f9415c8e031f320592093c0d712ba049c0cd82f082470084390872f047d035e0d88020803b02241f281231cae0f9c04483e51c92008432c808903060f9472780210c8648bc3f08ea91ec6008400e864301120f9491787e31d32196c11280d70c8238046819265038d035e04480ab08d6117c1f2809d01ae075c6ad818f13910896010801d0c8602ac04483e50c9a396491787e90efa1f8c74c858d0cb60fac0f5822501ae35045be8d5b17262a74695422581120f943208d0283d705ec13680a4803b190c04483e50c9a396491787e31d32196c00e41d7811202ac1f28cf701ae2ef200ec08907ca007411281eb2292075c7cf8dba844b022405583e501ae357a0f5c08907ca34220ebd2650b3e071e04483e5003a3e7c6e8418380421964091808907ca060c0df816f1ca106fe04483e50b1a0b6c4ae41b18e5a1c9c3998126830702241f28e4b02df167c320416581120f94700414b8b321902091c01d024641fa09dc29312a5048e23584650b323e2c01083a5015611b40118017010a09348cf850f024629442c283b9077a0962099c8a305e5049e4b4896712ca251c34981d68247166401087290e4215f429a88c70bb6224c0e2888c823b109c65140f7891243ac8d840e3804202241f286591c9d02463268e5880ff02241f28e068043022407b859907ca395c0c182c7011203dc2cc859f00fe119409d801d0042035416c851f0122047409188350d6a0fa41f38517024e02ac1f28c05193e356c466819f01c6221c4608e01065e09c4139874c824702244a54021830603dc04482c70b3e252c010411d837e1b1c197889080430b640c182c7011203dc03f851f0b32024417680ab055604ec1f2811d112e224444381bf106a3ce4091888d037a2214010813302fa222414e811701ae36e2099c0ab055603d4444808907ca00742528a948043008400b812108da008c4ff41238e621cac44d889d0d960eb4389411d81ee01fc1f483e70b32145c09381eb01230fa41f380f70b3201fc28b83150276147c16c88d301222adc44c831101560aac0e0811d12a5024607b807f0a3e226404485990276234c4cb83e907ce145c18886c1058e04cc05583e5003a119406a80910382254c398872b056a0aa437c91151cb1024607b818300fe147c44c80890b3204ec46983e5002e007404888eb00e632840cf8c6480ff060c16380f70112089403f872b0e460b6429880ab07d60f941f483e715523a4c16e86010bf206c419d82ab025e093c16485cd1e020e5a08bc08907ca0f9c6438dff084e37f203fc2d90a62054403f82d90a620b1c09980f703060fac1f4811702461bd4353812301121bec1f383e50e62167c236846b00460084164870d0296))) (q (q (ReplayFast.packedGroup 6 0x8468808e7f064637b472a819d80aa122421192cd21021f2475487d321c63abc0288561239a06741088e8f22721e4a191cded0952395218fc3d516c10c7601990e91caa128c179c0f91ae50b8e35c86bb081100ce01990e91ca90b66211804f005a3e8496c80790f4e0fd2019c2d90516108c1798055210237b417184dd006616cc65d8309a1fe070c05440338846015484082e309ba0584019848919720c7c3a787c925b60fcc1fa8143038616d4871908d0ece1eac89f42f39e6e35ca16cc2d91bd90b8e3f183110f964b3465c42d988460b6402a908109120bcc26e8cbb05c6070c16e915b0b6639ea171c03321fe46fc2d9822b1c310b66251807d1ae212a46a34233802644120f8c2d903e242d468f41f185b2347c013823305c6121432890f71812327c6ad8427009e07c45e990811ca10b8e1d48e5484673cdc21184850516185424480270ca208cc1718161256a35bc6f4831f00661f245bb42338ca2108c242828b0c2a12242b1831d05c605841848033063e1f24119431f9d521f4c75780510ac24734108913a86132f0c18442e388461f8c3e582e31bd90c765c28308862300b421184890fc61f843f287cb0fa61d4c86d83f522f24b6c2da8bfa86132f4c0f842e3806608ce1fa81dd8b5a0b920a7c03700b603fc01281dd0c1e08cc0bf8fff0636053c17142ff884635cc02a876b21020b7473e42fb852a2b9216cc2d91a3e43dc72a42f98e064b9a179c42300aa420401984890fc61f843e58ea90fa60fd41f98051239a16d484642f181e643d216cc2d91a3e0bb6211815124ce35cc02a90811cfa0b74871876b0ece162c3d58f6123990b760c98195224a36c216cc2d9005a00cc64142d9804e0b646f68d1f05ba32ea175c64305cb44cc80882c885bb121416d412d825a1cfa16dc64308460b6c5f190c516762f4c87942db88463afc3a98c470fca431495a8bd31cf90b66211848918a216b415881610fca1d4c16d82d905ba00f424281610fce3d643f187b70846122462885ad1ea605cc1728c8d079a495417c91d885cb05843f287531d7e386a16ecdfb1d7e325216dccef19be3afc62f42d98c2a31fc09dc13b24790ace1a48256841b111c125865b041909ee12582b304f62092168c2ab0aa10b3e2bb857b0e7508fe244823e802f005c50042cd802e18c2165c0171ff904de00b81368593005c4d942c7802e3262161c0170e910ae600b8b00856b005c5c042af802e3d92155c0170dad0aa600b90bc850f005c7654253802e11c2084c0170211009600b8024847f00bc521858b166908ce1a2828704a908c61238fb101e20332112c6451659088e38581398c5e1f8c0b084dd0c86162c09c42218cd637e210ec5ad056108663e58b32842f092c227820d8b5241fa105c80d2045007e8c383f1003d081e257858b0c81080e3218c5083f700d40be80ff02a2203c82441ed877a3c9414441d7a00e095a063c017007e3bd47e181d913d6031c06089b3004a1b8426b9234822709ac0898fb3206907463ea86d10fb1071e8528a4c837f04ac107913a836312242138c511fca05843f9923d0b4a1a843f2820f0ea61e1c1958654833700fc24286512012090c305418f914e3b6a0c1c5c9253505966288fe50d42204a0b1c2270c86175c7d1413b8912109c6288fe5205a1fca098c5c913d504be29a81170a65049e16582cd0e7d048e00b89ce82331c0409c41178d5a3f82071ce0300fa3522055c6e31c1210a464440919f5e03c2044c017043a088c012407f884e3af2011c17520362e7a010c1751b15007621791dc802f0b94071801d00fe17ac03f8021120600742fb88e701120f9472c83a5015611b41f58023002e0fa40488205130a07a431182531762264c15986f502c501fe010801d00fe17d42f7898f1206261430f813080ff008400e80890156117c1f28465022e179c4c78131155201fc157812e80ff045c0b28021003a179c481898f11ce04c431089930046005c10c8203031e0da44ca86a7053626444a7807f0a4625b457c836d06ae22d449e85550e19045e1f583e70bf63a445544113a5b21f747ca40d781ba37f203fc2cf10d21cf2010c11300fe008404483e501f6035a089c021026101fe010808907ca396400e846d08be049c0914021803a00842f88117120a008400e85f50112117c1f28465025e008430a807f0432078c08b801d01560a2c08982af120e235c0b2820f06d22fdc39d878f0a4614a442088fb252e2222089c0210c2a01fc10c846d1de501fe03f80ab08da008c08991e30e79044e03f828b0042185408b801d015614a42918113055e23dc483890911ae222447d906b041e20dc0e8879d03c6457419388f28227007429185290c2a07ec39582ba80ff02241f289f52229008604483e500fe008472a407f823201fc08b865b120901fe089808907ca38a44fa81190dca044c30a8117003a10841f38221033617dc390872f00fe04ec67c8abd095a0f241e287e30fce1e947ac86290c5a0a8c304880b1022205c41a885922261c4c4cf412f905a445208cc5d70c86045c04480ab07ca17ec4fa91150556241c48088f122da2064950411388be0fac1f48465025e060c0cd81190dea20b4089419b822e24120c1c08907d60f941f483a5182a1bd2097c01d025e2ab42fb8183036206fc00e85f703c6185408b83290336) (ReplayFast.packedGroup 6 0x7d45a78c7504f632da0fac1f5049600bc05187571d5241bc87181930886160c32d8f3104f636c20fac02f01461d5c7548f631cf907a68108cb8822701fc08e811903d240840fa8e7f0c86044a0fac427005e1224596826b1cfd044e0278427022507a608c81f503d1071e24f823b0492071a0fac36700fd07a608c8d72829f0b2c0dc411d9caa046603f811904ce09ac61a8e590ca2183c6258e288233046488e802f01463a643f18027080a01fc0a7811d256a0d7c15b832c829f03740fa4119986a00bc05187570fa601fc244811900aa0b04651844f0b3e092c32d8c11203a169c2eb86ad0f82104208cc02f01463a643f1875b0ea61d5c3e9807f0912053c95a8119009e45e403b85010282395c27990ec829f109c08ccca301ba357a03fc07f023208e467a4119823201fc6e24119829e046403f8beb040e108c09c8c8d1a622d0c1338e990f9637ec8ba8b3302e600840f4917d05b648ea0b2d1b70eb63b7459985ad0eae1f4c1c88cbd243d053e08c807f040e108c0a78055057e29cc1338dfb02c200848408bc71c2d05862118222829f046403f82070272351c0a78643089e04e4211816104ce37ec30782b10e0616b431e8df902e645f40104161884612247a0919d236e162c26d87570eb614ac3e98edd0a022ccc20485ad1fa1053e09c8be317d6108c24482f70f06292c133802109b6053c6fd4139884604e208cc20708461fb4710807f806601fc08c8dec824b46dc3ad87530eae1f4c211919d0e861a842448031044a189208cc165024a32ec03fc1650912081c2118031044a01fc08c82bf02c20a4414d8eaf0eca1d9c3e58753166637742d6929b1901046603f8489040e108c0188225094604e403e8d3c80ff05942448207084600c4112926504ba1d6c7a08b2d057e1d4c2c58643023201fa0b2c20702ca37b401884890846089412e82bf24ca3a643f18f41233a136c59687430b5a190c3af8f5901f64ad42c5844f148235cc73e823d182105961038423063a059409cc701027105962448423006208946f94161884612240b087e11d521f4c757856104e2059218ec489040e108c018822504ba3d0459682bf0b16190c08c83ed063901fe251807d00fd081e1038e1b040e0d12126c5650e8908fe2c8836c840f093411f803306ee04946518405089e081c3228d351cb1081e11f803306ee0494651844f049a499474c87e30912081a126c23f1ca908f62cc805b044e093411e90a5174248c4137808505422edc1e18b61067d0e0e3788736847f00cc1bb92650ebe3d3c12e8125005e08fc6858383223a33021c1cb5d16b211ec24486451486162c27784030b5a172c2df8d2d0c5908fe1c1908b047e39fa1c1c12519750dde6ea803306ee38bc6f9437786de320c6858dec86e715042ab437184723422191cb2f0645055e2d6815686df1224213802904490db6227864086d31f8c3f28e990ea63e5414d8f76812b00a421384892476025459687e1051a3a92112c2650449066e0cd8d7086b7009402f828885ff1e246a542f1852a4662105c055041508e611c848303163a8c04e803285db00f4178407f9a9631ac03f8d3c85bb318c03e8c868587108c2138c9e8473027406cc40501b1050e86d85b103761d3c0a1419b80fa394a06cc03301b2066c68f8fa71ae6395411c82ed197508e602a8423210239f401682ff05ba0c2487185b10eca1d9c3e587530286436a00fc243003d066e01980d91a3e39fc251900b1dc6066c0794209808607647e18ef504120edc1028333047204c603182c281b300cc06c81311a3d0676251819d00f90b6601687ea82633e9c098861503c6128c73e8e550b1a409403e84dd19760a2c3f187e10fca1f2c3e9875305b103660198d1f02620d6c23f80d91e6e1854251807d093e009c6518c1522110d9e06e8cba81b30d6c098842708fe118c06c8f3706a61854251807d222a38041e6826310ba2af206cc427004e0d9c06c8d531c710d9e23f8615094601f488a8c091c4a3d7c5e987e50ea6496427c8b890b8227ea1adc1311f4e185472a90031dc104c60988e7e86b319ec27891f28683113c0b7419d85160b620a1c58d0846419c0e1814321c642346fa4033868200cc1ad819d186a34220cec359033a33921acc4230c2a12242518ce5199216cc96680f90f920d6463087d30b22013c8ad9179028214047ad43659b2a0a1a0c3c545030d0d56326835486c71514143435b86820d6c69243618b5a0d7a1adc0330682009c1ad435f8b3e193419c435d8c1e450a1adcb6f1575061e0c38b3e86b33184691858d02a90d5e15b8d2486ab201c6ca9202827700b409d4349a38604ca1a2cc351c0d0d06894803283eb128c380859f056e19347bc84a10e7a0ce439a83b503ea0ae219cc7011ef2201a197c0f919810cb62e38e568623108c24484dd1f421f8c3f081410f961f4c86d917909b61c7a0aac02b009e109c24481e709ba1f8c3f087e506221f2c3e987530fd6436c8bc80790b6a0552194c04f084e122401684dd03ce1f8c3f087cb0fa6436c1fa840b0d42424215bc5910e0248143268f790e6a139415b8806864f191467a432582a203fc0bf8f6884f735ac5e98bab069e39020f8c3472316095c13d8eb6806707c40198d1e8647349c07c8d7a863b128c108cd7901f23962019c03304220c720cec4a90339)) (q (ReplayFast.packedGroup 6 0x181c1268502812b128c03f80f70176025421380ed09123eec7ca826d024a1d4c3f284ad222a05d46af8e29090e3672092c03300fe03dc04a80bb1f763e54213804f005201dc0a0826d02e603b40ba80430ec23ac46c840bb81ee049409c807f0052013c21380970066078c24483e30eae1d6c74c8ea90fa6049c3a987e31d5e0b8c7bb84ad052a02ea09cc12500fe03dc014842709123eec0969207095504b603f8f950052013c21380970066078c24483e30fc21f9475487d3024e1d4c17187a2824b025403f80f7024a04b40df828b02c504b609280f7084e12243ab87d300fe3a643f184ad0c86487c027875b0ea63ddc11385d70285049607b807f1f7604b4092811d012a01fc019817b09ea353a096c0f700fe3eec09281f501ee01fc7ca809501da00cc11c81831a0d049607b8095084e03b424481250ea61f9425686430e823962092c0f700fe3eec0b984270ec200ca04ac07f012a03dc5a1807f1aea0dbc21380331d321f2c8db8b3304da16b45c48dfa812b01fc07b8b4301ee04b404a807f024a29ca04ac07f005200cc0f18095036104b607b807f168603dc09c828b025a01fc014803303c606c4092c125023a03dc213807f0f962ccc2d692250d423a648db8643009e03b404b803303c612241f18481226618ec78586050b16116c0f384cd1d2e1fbc26f4139824a03dc03f84a302aa3a648db813901ee109c03f81550f962ccc2d680ed202604ea0aacb4300fd04e671f826105fd049603f80f7024a1f2c5a1412580fe03b407b80290066109c40f40f781ee328c07b807f0912108c0188139016604943fc8cc1044a323a09cc07f084603dc24481250272015c66041398062128c0f28154824b04e4076c12502ca39540dd807f0166066c3fc84270066078c5f08e1917be0afc05d80ed043106ee213805500fe02544dc8a7506d20afc59984dd053606ec3a78ddc8337109c059807f000e07c470d807f00660afc1308b891c71059609280b301ee01fc64f82c3000e01fc5398173006203dc0198489191a089465c8ef504de415c75782610eca369464a41259caa0494145807f0066108c02b8165025a066c0b9842300ae00c43e88da51685066e092842300fe001c27a8032825b01fc01981e3025a45d20b2c423024a01fc02b80f70066378c6344125824a39520a1d005006504960b28143033601fc09281f582f637ea092c07f0066078c09282611c7105960a1819b02c9079611282dc82cb01fc07b8af2828701fc018842301ee12242518df90f06190c0a18615044a187c0b282dc828701fc8ba80f70066078c0a18cba82ab01f46354143828605520cdc0f700fe066c0f28e0106de327a0f2c19b0c2a01fc24484a3084600c403e82251a8d066e01984a3148e066a09dc03303c604ea0dfc4a314a635720aac1250259050e03f91750eb61d4c3c184230066078c0278f77053604b207bc0f7006646ec01980f71f3e017c20285c10482196c2f1901c81ef00cc11c84a30461021e0b9815101ee021c7128b2f1b21021e0a889e717b6021a07bc44509ee3da407b8f4903fe08ca09cc13900fd04760bd8e3e81ef13dc0a8811e81b305ec71c407f823a08e4684842300fe03640aa8c61005a03dc279831103ca0c243e5814281ef08e468480f716de036401380330ba234920aac0d9047201fc02a8423210208fc69140f781b208e407b81551a4903de11c80d900fe015421190811a46164429f8033064e453c07b826f1f950676379909680ff01fc08ec1bf01b1026e0ec802480ff01fc04d81f506e2185401981e30472128c211807d1a4604742c6819d256907d611c8d2502aa03620f8c5c90065026e11c8cc903e208e468480d90c2a00cc11c848909460f8c211807d16da2da4121811d005a07d4279928919a6026c0f287cb21b60fd435086170b5e14ec22d41e5884612240f241f5805a108c0198489104e31420f8c0d9004e08e41ab41e58ea21f54759419d8fc61f843f287cb0fa61d4c0ce41d18b3e281200fc18d003d07262a09234837f447c0194161989200ca0aac1830065047663080dd199104666e583251b01044e6c38c87165e380203fc239199100ce019807f0516122408984231aea00c408c811d009e06c40969175236e2d0c19487cb039248945998647237220a43a787bd0fa63a5c90f412d884612243ab875b0fa61d4c76e921f1bba4b6c9128b33041e0cac2d286a10f0d047608c807f0226108c3cf8c828233044c2118031012e12241f18119009e34c40e88b4302aa102c74c87cb0b1a4894599900d0b6a0794096874e823301fc08984231aea1e7c08c823723be31e465d8545023a058464d411da2e238fa08cc07f0946044c21180071aea1e7c74c87e3256a32ec14582d3065e0adc65f411380fe044c0138dd5023a30d408c41638052013c21384890eae1d6c74c87d30ea61f8c90f917900ee3ddc25692b5037d047608e807f0582044c6ea81631f7607ac0ba8c351a76372c5e08d8082c7013c21384890eae1d6c74c87d30ea61f8c90f8f7702c612b208ec11300fe375461a811c83d3196c10b411d880a083463f4119978631c46f5411380fe044c160811d00fe044c08c802f080a07d4837826704d6110c2c181e9211600ec61f8e3f1b5e0c5c0f841f5823a01fc0898119005e028c3ab8ea91ec641bc87181930b06) (q (ReplayFast.packedGroup 6 0xcc70741eb89ee14d20e8c03319d502b601d81171bf602b470d8e1503d603d40198269059633ac0e8803319d6167c215883285973e142c6859f13ad09a62458dfb19d2321c014858d02f6445493441eb9bf6342c67481eb1d321f8c88a922e83a309a49708cd483371afc20e41358d1a04fa056c03b1bf6045c03e80ad03f204d4019819b198633ac2c6819f208e3164030843b064e3ab466a826913b5066e7c291b71d321f8c0cd81d118c610a495a41d19f0a46dc3ab8ea92592323a0cdcf850b3e113c419413580fa07e46fd8ced1a8a3e140cd817b1b1206044d640ad9c3600ee01d81351cb202b489482cb015a045c184864501ea16340e84309807604d472742c196ea2ffa0cdd1f90eae437209ac19b026a09ee03e8d78826b0b2c09a819b022e33042148142837300b419a41b3862629247cb910a833702b4894813500fa045c05686450b3e163411d416d806633120b2c03905c5053e1a0818e826b39e416082cb114e02b408b8135029e120c770414f822e0b2c03e88a707c2053c0d98165138a26f4132861918ba1844667414f822e02b416581351f4a01f40ec85450086060478f814e826b229c76d807d114e09ec09a81b302ca26f209ac27b00fa229c0cf830902da066c09a8d7e833706e44ef90ab03350c2671983cd13a2133c4de40838092020a17bc44f048e1704301412d892614e40bb812c85c7091c4ea412d825a3c0a0cdc3bd03350b2e1a080ad815a39fa0f6c049081d02b601d80ad1ca9060e0198e4881df39240c18d5e815b39cc322811701de01f4165803305c2229c0568c691ac610a489640ad807e191424582dd13b602b41318463033e325477989c517ca07b2170c2471f8a110411a42dd805a06142148bcd247d0b6612384411f890b2e03e8e73022e37b4322848b04be16cc2c6918f0fc61f846b98c410f4a1f2c3a58b9d0c5a439422c86090c0e1a740f3812a858301f46b642ab82a23b32151c73d076a1cd2077ce7301de08d60198e6681df08d4077819d80c207e420740ef833a191408b823501de0a8c21b89f708523182151c645091609941098cba846b00ec72a419d833a018401d8e4f087607e4937419d8076045c0ce8d19046a48743ab8cb50cfe35b20cec07d1c9d04660198e648077046401d82ab02af00cc7364119823200ec07d813f885a067208cc03b1cfd021e1308f94807743a41558087007602460198d1280770b2c1558645022e0464165803b21720b2c16c80870556045c245801d0a02163409f918f0fc21d2c5f48cd10fce3d643d9849d16ea10bc01386450a220a8c0488193034e15c422c815717390466078811920010a8e00e851104de2dd41518227219e41da08cc0f100761634160823a810f0b2c1558645022e122c0198087023216349178a4514861f8c6ec80030eea11541c58d7c82330b2c01d90b90596045c155808704ca0b7474c9265014a05d40bd811885bb19143f1922e810f0aac13282cb0c8a045c245858d245e290c3f180031d321dd422a80a503d6021a16dc0ff1b45021e1f6808685b33fbc165c2ab059600cc689842b004e347c0cec47b03390b2e15580f50c8a09944ed42c38e7a421439d42c18a4a456422e92b6857f2bac1498af685672ea401242ab986a39ca140c71b0e7509ee12f826519b907f621d902a822f39f408b81fd068206de0798eda822f01f408b8e56830700d40db41179cee07f4013827b08fe12742168f431d2a019c20d85dd23ba045c28e85cb0556146439a86db0306094a13dc0331cd507f670f8e811cee19141408e7d056603c40fe827b086e27dc72b8429197d09ee322843b205609ea0fec2b30066391407b8d0f006208941a081fc8567191403e8d0504ca0d0407a89da850339dc0138e7d08f600cc735842d033b167c20184ef217216fc2e5819d14821064347427b93b6097c1328ce084e33e0c8b2426d82a24002126cddf1a2629147074241882e30a20c2c02d08523142062c1850a8a120420a80af1eaa03cc77880c5059108fe21b91dc847b2dd4614423b81e22812093c0331bf900be0178126847304946ef4235805200c464e419b938e08d4532819a846b27b414989e4845f3bd4111c717218108665ba8dda842f10a416c420f8b3e0ce2063cf73018d06361bf818c83cb10dc0f2419d8a860672106c4810fbd045e360811683af11bc0eb41bb861606ea07bc48901ed081e30982b2820b151c08241ff89e60de20f8c4811c59079e35d86728323010c0c8418d831a08d20f2c19913b1078e5ba82e0802f3dcc00b41bf885a0fea0a3c321028d06ee18a8280836303dc72e84931ac1066e14a89e2820b041428a41838d7a1b7434784d509a214c20b2c19f0abd058e20b8161a0f6438418d410d821a004c794411f89f2047a0aac383203e1cda0a1c04b2101042e7ca9035165a1d5c14a810a8277089c03a413990aa033a096c7790eee1dd47548790825712340cf858d0ae1049e12e87fa824b01848284095806e025207bc48b091a3592076c5ad07ed02ee1a78f1c812f1514091409581fe009203fc02d21de0fd203bcb891f0900ce0b080f7084e01fc0198095025a12240148b9a806701fc07b80bb06de00a40278427012e00cc0f1848907c61d5c3ad8e990fa61d4c3f19179243e3ddc03b84ab0656083c095822f0f0a20443fa85d90cda) (ReplayFast.packedGroup 6 0x71c0b9816d0239071e34687990ab61c1437e86f30d1e076c0e34105893614fc2899211020a47ec7838580838f364c817411d8026007c1348cf501c610a40b991751bf21d6c2d6875303c5011e326801f01c6004c08e80470e02120434681c709b6436c76e87e523aa162c7bc84f109ca412c31e41c781c61c0434681b38b3e083c9018f791b29050e0a18cf082db46bc8ba411d8946038c00f816d023a06da0b6c0e30066007c009842915fe227c675411d858e038e00f8e1a80d3128c246848b01c5011e2458e1e803f011c79b8069184a011c0348013085205b4019801f06ae39a4688800d256a36843f18e9922ea05ec197401f8d1a004c034804702da071c1108429003e4ad43f18e9922ea05ec0d9401f885220ec14091d504921f8c6f78e990f96007c08e917485032dd42c584f3184610dc32d85df23ba14d428887691dce0a0c140873b22823caa124c4291e82475413387e31c7a3a6424391df1b6508866908217085200b495a87e30f960fcc26d87e50ea616b432d81e3886e167c29b41c78d1a396c016842907c2348c10b92b50b661f8c3f08ce50f963dfc1f9867109b6078c66941b3811e38fa0b6c01302da00cc1ab8e6c82db4324023412384fe497c0ec9055021d02ee24d8d68808f01a489480130852001c66480470026012c21490811a45011e0098429000e06cc0348047068a05b2023c1b300d214fc00980bb0246011a0d9c0131cb6332400980331cb601a40d4cd1301771644421850d086e0d6a034c0bb1e6e35cc009842900d2012c054d0811cf901a6009868d00d200cc73381b31cfd01a605482351ae6090c01684290d1a311c863843700d601a47ee8fed0b5a17941fa87cb1dce0d9a054cd731bda00cc2d98e670152050421b82f882c312346b940bb859a0aec009868d059e39fc0198e67017600cc0d48e668177194424e80330f9a043c1cc8285077210dc0b091dd060a0924301850b017606d20d4c7cd0852194413f810f07320a140d481af214a071c1eb8f7b20a60882167c2cd0576004c3468d1d0ca200cc686849d00ce2d9c01684291846431c21b85df0bba346c8ee87eb0a22142c2d683511dce0ca463e8cab0e364502166c0130852001c68f41b3a18e01a4286843720be126c20b86510b3206cc773873d063e31f416782cc86cf012c3a88765233240fc8da435b8a66064c0a091e086af396c04842bb8026396c68f427186ea07da063c0c71dc504d64518b8909da2f62009c013026a381a0dfc42d082e06fc13841358576004c01981351c1d0aee70d80138576004c65142bb80260aec61a8033194d0aee00981351975004e00982bb063b43a40c142bb80263fc48948e5480271a34009831d0575059e24e810f0732059c14343398902127429f8706865f121c71f431d806639246848e55093a019c01982c10052432461184371eae395c2ef91dd001a16342888d9d1c6a0c04425926902f6121c71442df87860b7a15dc013056734240198e551abe3924159928102f605d4714809f1b390ace0c9819f1086395a11bd0c706b60bba10cc591249d004e0098338808f00cc68840138026011c346849d16ea06fc8b2842d23ba29bc28585cb1f05011e3468047065e08dc95f8e7b001a36bc32d842d0d06177c13f821904920f7415d4237a0423472023c68d1a3e4afc5b98e7d008e37b413591490ebe1d5c74c8f4f0e961f8c21691dd0a22140434185df16ea09fc08781930b1a003491785710aea36c432184590e1e08647738737049218aa023c04700ce09fc08781d905663ed2009c68d046e0d5c11a8013006635a2009c367063a00a4025848d0a7e164477781731f7641b43ab81931d523a0c332826f09de11ec85784030886004a18ec03306390d9e019809106ce452c6ef4367806630a423d87a10eae3aa4332826f0806110c27790af0027172c1fe8013002a416c37386d90b550d5e1ab823686b700646bf435788560eea1a2caff198d08de11b8339986a08d211bc68d046e1a3409f8d731a3e39f48a58ded06721e8211bc237027e0d120cdc6c103350d166578e7e846f04fc8108e3f1a3a35c473d914b1bd608dc19cc67f0ead0cd62e392b9085611f430685f90d7e1774273432f8b8e10ac851841718e10cb62c68e7a865713f42a743298c9a0552193c4a30c8602b2192c48d1a990c860198cac863b408468843179e964252188c49d00ce1444286813885f3143486f41b38cb61664741831f086e04be863850d00d61da429940898c1e0be2042c599089e434c3268485006a3dcc87a82e5036643142de86870a1204bc295808509a640740448ab68617418401c8ef503b2088c38b810d06b50aa624d82a8861317b42f98f6f08ba3f3a17fd0d31c05053e245814e85d309841328e3e85970994100419d8066434c707416f848e2cda08fc2e9023d053e2468d76814b3f0405240ad807602b471041279c26163417f83091c09045e0ce8e0c815b02b4874803b1c0e045c01d80ad02de049c2c6807d029e03cc21b830b0b3e0b2c4f9430b8b1a351c1848c8c829f045c01d80ad024e053c70d416f824e38446ff807d036e053e21c816e824f053c093814f0b1a00cc6fe8e0b1a86067c82383411911053e708814f1bfd049e03e8126859710a464741438286330a056c0ad00760b2a184c19f208d0b2e0478e1a84d3))))) (q (q (q (ReplayFast.packedGroup 6 0x16b42df85cb1482189c31680bd1a5902a6930814f1ae607147db4011801a004c023801f001e10b424d84171f021d5c7548265005219145d6920d0a1a00440138d73091a1fec7db858b03260c5c77b4047801e3124007801f001a004c322828b0946011c03dcbd1027e37b2007c00d00663924007800d0565003e0068d09001a004c00f8029001e3d5c521858d1cad003e059800e803f01ec019801f1cd901ee717800d0066007c724404da4fe155a00fc00d003e396407d813f1cfd007e07d801f0c1e083472a4047896209bc07a915e803f193419a4017801a3952007d0c91abd0036023828b009a0034251818f001e01ec65f8017008e007c2468c6100621634521407b801e00cc656804d00f60794630407b801e005c0238033195a007c026848d006208942108843218e08dc0c9804914e2326a026c00f1975007e007800d1981005e006800f0946011c145807d18d9003e00684a3003e0a2c00b88a7001e3b6c03d804b009a014c04dd07d1a45013603d80e2801f128c00f828b001a229c00b800f009610a4054400f8852012c24680330ac6026c00781b9017e12b4114822d0fc23aa48da8fb704e604a417e8e7f028a013204dc6451cfd01ee025848d005a10a4087810a809b10a4322848d005a089442480331bbe0b740484017801a128c00f828b00fa00cc0168429114e01ec04d8017009a06c41128edb19890136251807d085210dc0268d76802f026c00f807b09460a2c006807d006635a401980bb0b2214fc7c58849004e10dc69f801705dd026e00f84a30516003403e8d7280f70034251801f051609ea029c28b0946190c01d40518092026a00bc4f3002d01362c6859f13e5005e2a2818101fe010c78f8fd921fa3b94081831a801b00341908017215a128c028828b009a0bb400b404d801a005c24e82c916ba185407d80531b2a01ea00bc00d18c2014c0268c9b020a32fc00b8c6d213e061c63c404d80a600345ae8c61008e185407d8261236e1d743bd8105197e16345c9804d18f1041602980c78c2a03ec15b4053801a32ea00bcb75093a005a006c00d2252014c11a400d80a600340484053803e0a2c2518053018e041408e80f30d6d047608280c700a6007c145802d0852128c08e80f302860fd42d684810c1e2afc94380c50359050e2148edd13721f9495a8d76824f1c040d9411d95fe014a082c0c700a6003400f861501f62dbc66489b921b6136c1aa40e3806606a2063c49d16ea014c30a80fb06ca01ee24e8b750902183c31f8ed303e1014e006801f00f6003402990ad1a3d014e5ba8053001a007c68f8e3904b6031c6f6405380a6003400f807b805a10a46b981611a3e26e41fa85ad05d606e411582dd1bd9014e00f807b00a643245b9405380a610a43218703056248542d682ad1bd901ee033800d003e347c71c807b01c6431c5b940e3879a10a425687e71eb20a9c113822b108e37b203dc643001a347c03390c71cfa077410b4053843a0612006c01f006610a430a80fb001a014c11a8d6913720d845994053801a007c019802d0852128c029807b04c238c41ae82c70e8216b4228820280f7014c0068f951d321f8c2148033256a227c7354053846a003600f828b00a60034082802d08523e543ab875b1d323aa43a987e300f64ad444f8d76801b014c00f861501f62dd424e80e304c2097419c811d042e00342d6835d050e15146cc411d9c7a37c41ae828711460722071c0530852185407d8361209d014e00f828b00a6038c082c26104ba0414087c02d0852123408791a503721f841469026821f0a4414d87631ea1041669f822f2131038e01684291f2a1d5c3ad8ea90ea635cc03dd0a105e21992029c01f00a6432403d825d1cfa37b400692371b6101ee214821d209d014e21490c901b23eec6fc8ff50eb63a642d684db0ea61f8c029858b086e193429b405396e64752023c051008e014c082870507b6196c2cf82a32031014e0288047020a16442b74051820a44a400f8321003e326c00f8c610026007c0718047020a01ec0878c6d029e05ec8ba87570eba3aa43bd805116b62d5c65f858d033e41e45c791a700a60f2c1e387a8821f043c6308193034e05ec8ba875d1d321dec3f18cbf0b1a48bc5c7864305bd038e03d81050d1a126c0c080ff035640f410c8591020e143427986bd0ab61bf4347852f02a61da42f0841e80f70414894801f0642049c00f8013023a318464d80e318f245d403d8756823b004c00f8047020a049c630811d000d049e0828047003e004c093832102ce318463c8cc1197e477c02b848b0b1a1d5c210874b23524772093c01f21920c8208ec42105dd041600f8cba81c705e463c407b98da3a3465f404d820e12048624047991e007e071859f0946011c00f8105015a004c13483ed00d210a432184ad0fca1d4c08e81850b6600b47f286a109b601f407984370a6a27e40a091b900f601348f6410581c6007c08281e504d1041600f84a30026011c03e80f301c600b421483ed020a01a405681430c863f9425681850426136c3f18e9922ea05cc0fa83530e0a156c3938733023a188c4f78a0f15f2283208ec1271c39041600f84a30026011c03e802d08520c9467a810509b6436c7fa8edd0fca47549038d4c820b038c29f85950026007c023826909363e2c67a84a300fa0c940798429020a) (ReplayFast.packedGroup 6 0x128c04e80f1006600340928e0e8013005c03d8013003a0024000800d006a470c01984a31cd638c42c6819f025a03146d1401d80f602cc251800d01e20494048401380f644a40094017818e0002009c0b30002003425181d121a633c42c6859f0c9a08ea007c0010c2a03ec55d4009801a000424280610876066c30a80fb25d20d52003c5e90ba5000600684a30002001c0078210800f001c004801d00a50026251800d000e0a2c0048013013a07e40008033003a005c0fe8e69010641f200bc01d002600040038017005e1634740401d801a434c00e401380020034251800901f200cc0098027198e0b646b34027801a004c123809b0556003400080070066009c02990d31cd9009e66680011c7e009c1968007079a12340068039000212bc3f4877d00d20b8c0a081d5033e39ea034c0010231009e6668001001a434c08c401380020034251800f0422000400680130136198c73f4013801a007403080011c7e10e4869809b002607ec6db4013800e014c000817700263a0200ec00102ad005e0008df28027001c2c6922f033e391c6cf4007801a128c00480010026027401981170026003478d8017001a128c00480f9000e1084000824b02a208cc4e98118802f002400684a301f200cc00080171e36359a00bc00d1e36123400480011c7e05ec8ba87571d52003425180f9000e1084019824b20fe012488b8da1165e0462009c00101463882004c00f1cb2000600684a30002004c00480f9002e191427f8e990fc648bc00e90d31aed005e00684a3001203e4009801d002e353200ec0330012003425180f9002635a2004c001013a0034251801d051608c4006801d0c8a003c00490d3004e3a643f1922f06823942013c001003a004c007800d094649948c483231ba10076009800f001a01bc25180a9003a434c21c802701ba20548ee8e0300d248bc280858d0fc21d2c5f48112804f003400790431a8100760098033001e003406b8d5880270004009802709fe1d5c754875f1eb212340188a430166027414584a3001a03c41328645081e033402482270039009e0598001013a004c14584a3001a03c4092800880270004059809d001a128c008801300f603c40fe4013800201ec0548031017209ac01383270026387a05cc07b1b8902a6251800d00f60044000800f1b76452474c87e3222a48bc17f407b801a3c6c00840418b3e0d62008c033003e399a004c033001e3922000c00d0002026c1708001199a026a000c4a3001a026c000801f05e60034019800f01dd000603d80a3064e003403780a9002216340cf907d245e00cc00480010fc61f843f487a50efe1f2c754874b0efa469c70d80411bda097c05e40418022003c72a401180220034331809a802302a4246807b01460c9c006806f01720044202801f0b1a067c83e84af001200043f187e10fd21e943bf87cb1d521d2c3be91a7017601046f680bd8b662f3c0fb81f321ca1164149812b028e075205dcdc51bf616cc09981f70c5a0dd41b581d2802300cc733800d014602a40cf807b064e12342c684af0fd21df43f1877f0f4a41f400080090066026c05c80350022377c7188e0f0b66367c138862c8173003c00f8e54815301ec00f8e7c8147026c3ca800c81370034251809b01f2332403d809b0146128c00681f91a460c9c0f6907c8147003412585d30121026e0078d0880f7007c023c00d21a608d2020c25f04c6373a013c19d0019007e1a0800c803b0a9c0e280b8802716343fd400f801a342c0074011869236f41318dc8801f08d4006908b001e005c2518011001e128c00b801d002603c200ec26d0019005e006806104963e3c0064013815a00342178f431d2a018418485e50dfe14748ff4011815a00342178683003a01842f685e525d5003e869800d801a00440078ca28023003c5ac8033195a04fc65d400f803e003400986450022010400b800f1992012c04d400f8022005c0198d13002e003c2168683093a010400680130516007c30a84a3004e02b41d285e5140613ac27d81be804f005c0088d1e802f43a4020800d0026007c3228047002e012c83e4017802e43a40068d5e802f43a400b800d0305005e61185dd21d2005c241800d00660b040138b94802f43a400b4047801a395a020c0110082011c0078bad1a3d010602381e5002e0104023842d08fe0ffc2df849b082e0ff401382a909cd011e00880331a26003418e4011801a004c00f809d04ca00a40518011001e1d7c74c8f4f0fc6011c05480f7231e162c03d8443003e0034009864508f6100c27785ad0b7e172c520862d0dca155c013845681530034009801f04ca00a4051875f1e9e0274007864500f611ec20184ef0b5a0bd4857407b813a004411a4047801a004c00f82650052028c74c87e30ebe3d3c04e800f002200cc322804708861f1c8c7858b00f6100c23d84ef0b5a16fc2e58a410c5a309c696407b803e003400982650052028c74c87e3008e027400880330c8a48bc7314047813a003c624809d001e110c24f800d0026007c132802901461d6c3a980110066191414584a301ea377c258822b04de03442cc804900ea05040f54011803e0034009800f008e004403d92e10b9e118c7c087571d5235cc42e866480f710b47c087571d521d7c7ac8f4f04ca00a4322814f00f6290c258858b04de02a423d8a6f09de)) (q (ReplayFast.packedGroup 6 0x2fb4710844b04d63e146e2814d021e020a028c03104ba099417480f71be605345c48db7025641bc7364013802600dc011803100be01440498e6b20de36d45978e7c8127027401180130126113c02f91b70eae3a9c754815117a6165c5248095184e377c7cf801900360124839812d1b4605d40ca9117016e114c137910302bd04b602f8095165e399a04ac023006241bc04e80130126017c04a8d85165e37b204ac023236e1d5c75490e303263abc137803120de113c0a8859714922f4c04e8f9f048e006400d9073012a2e946c7925f0dce2e3492b812c812b05447cf801920e6165c24b8bd30a962eac2c28f010cb20bda049c2310021014684f8a8f209a0b6c0288dde80bf008c0098151013a174c09281f9248e05942f68b711bd9004e011805f0b5a16cc07b80131cda174c92385ed16e239fa009cc5518a603dc018906f151e36dc740801303560cfc5dd405f82a200dc011805f236e08043c0875f0eae136c0ae8ec5000a0b5c09080ff20ea011a02fc22702a2008c04e91b704021d6c26d8edd1666108404981f920fe017c0a880930ba647dc25e8ab68047008c03d8d0b00b9008e13c80230c2a025472b81671ca9008e04a82791cae381c72c90d304ca39240118d9d165e395204ac0b3012a0274078807b02a200dc2b18ff3088a13dc200847d012617cc05640958ac6025404e80b304f2396472a813589e6055a08cc59d0301029677a8025044608ca04ac0150232099413c819f012a39242e98495248e39542f68154812b02cc01180a51b3a05ec04a8e288257174c2f49246823309e470340259dea076438b8025043e0a2204fc26702f22e9a00ac17f02da027c72a8e7d092602cc0cf909f231a36c40b980d901fe0054694834702324aa204fc16d02fe027409580690926067c09a918d013e05ec071412b82da05fc0c18ed7030a112404e80b30256125491092b301d5061604784931dae427c6cc819f02f646320c1ced71cae367424981a11dae36740ba918c83031c2c0ff417f84f230d402e416f84f2011a0b6c06104f2328c65f909f02d731e476b8cba82d32b0c56f81c515b9045e23b8116827f11cc21e85208207027409f40538b3a11d402984ef087a342c23389dd01d6040c2ab4167800e39620abc6532406119c0ab40bd88ce26d2055c5910215014e21e84731a16167407584c080673b24090401f8062014c29f8591006643ac3ab87c922ea46dc27f81731f0a1bdc00f403380621094055921d20de1d5c6eb80328103168c63d80eb02a20202041c037013a0b9c123816f046616b408d81470321007e05587ed003d014e018809d017a020c0294035813a00d4000906c82c302cc24881b0828f05cc26d8bfc823f1094248802d1f6e43fc8df87670b5a089c3d581470bf902560a8817f023e02520abc59d08ea055407584c482ab112c2d0414fa0f2346a0a3c5d706190516037813e8287089c5f8413f8166200209ec54504a504d6068804700f6427c034413385a2094a096cd1f025a36c40118e6682330ef453583150511025607f817f21960b141a3811925521a040f0881b077a0252096ce7f04ca347a094c189007a202205fc9c513760a7c4df40839f4a064c0668083017e124402a8a71025104ae6da8e6b197e00a48374129813e038a093d06f005d02563d68094823b11348a6411981fe05fc1a382c50f360c641898168806b065401a4015868e45c40bf846f058a095c00a80ff22e214f41a5817f068e11bc2a6827d02d24aa412b83191041014e05f906f00a500ee321803a822f193c089c5c91655043e09a85c1171100ee145803a821711ec1954105860606ea081c633098d03ee1e6825b054100d60cf803481f32c3c56c829f16150006000816a81ef000473c40ef800230ba071c0011c65035e0008b6281a3000468c40cd8002345a063c001186d0316000864a817f000472f40bd8002384a05dc0011bfd02e60008e148153000470840a380022f7204dc0011a2902460008e70810b000461640838002393203dc0011c9d01a60008e7680c3000465a405d800239ca029c0011b51011e0008daa806b00046d34033800231ca017c0011cc1009e0008c18803f00046df401d8002378200bc00119b900460008de6801f0004680400d80022d92004c0011ad9001e29f8497050d00060008007006608f4006844f00b6007c30a80fb0012399a003c01f000e35ca004c49d0d0647742ee850b0a223e3c4078f5d0bda000430a80fb103a3cac000861501f60f041d98154800f0004006900b016601ec00384a3013a03c400681250021001e0048643002e00cc059800d001e018421c819b003a001c68f401d8002120405980330012005c007800d00c210e40cd86430c2a03ec9748126801f128c00086430c2a03ec7338c290942049c007835e802f01ec019800d21a6005c689400780021214006843900c2185407d82e5218a142c003841c802f0004242800d01120212009c50f034a0172007c4e505710026019848d0166128c006807b0012003c00b8013013a03c4092824c802700240078017091a004c00e84af0fc21fa43be800d006a005c0008e7d033e3d4c0b98e8d1b3e36c409e8e38802f163473e401380f6002470d400f808e002603d80b30946005c004809d01e2004c013802f0b1a313c0074027806608e400640138166) (ReplayFast.packedGroup 6 0x1264028804900960024070843f0026126408284491c6e0c1c33a86811e620af431c40518012018c0d180ce8097002407084990506069c069404989920022020c9a7134a0a7c4d0400980120d04020403f85262b82004c00900da012a004c06100060124004808f007e0f4402882750081023e13c800880c30a2c04e80eb18f60022001c00319763c14030408b892e06bc38e80ca81130c0c19b8ab681070f4c1ec8f89063502060708c6680a73cb421a40138b4602042c18beb05a6004c0294081874a2e4424c8823188501fe24f8497001100f601e807f225202a203fc9cd00db44a4020406b94622c740e18ac880bf109402f401f8b46007a02fc04f00fd009e5ba802680ab30d403d4003800631b2029c00316f501460018d688097000c664404980063532020c0031ae500fe0018d5e8013000c0044039862208fa01acb751ee60052012cf3701a1008e0cc802e802b1724104401381c209da007c31b02622932001c00f0026005400180391cf90056007805c8027008c007d129002a439c00180132252348a003c449007d000e007804108f20124001800700a2003c02082791caa04a471c8263004a4b243b2877f005a311c03780b31b6200d40258ded00163faa028c4f3001e062c02a8040809700940bb89aa8083003c001828b004a01bc05981b700b9003e00980d100060a2c0a280248007004c028805f0006026c61a800e8007014402f8053004a012c2b180070c2a004c13c8d0309e63b5c23a819f199614e496487650ece1dd43a9808f0cbe33dc5b8817719fe057c105833d00061124416907508d201040a08fe30276169a02fc05300a2009400980d11a3e067c32e82750892047c689405380a2004c67a405180a201b402940558b3a3b7c87d405380a23a8470d4051a2520172012c013004a31841a08022804b0094026c06100570d0402e402580da039465d401f8cb21cea00bc60f0279001e02680171976001c072801e802f005c00f8007004a039c70d822b005601447b585931caa39f48c084250fee399a012c01700560144003801f004a386c1158f6b0b262bf472a8e7d1cce10948c040519cfe013600f800700a2119c0264051800e43ec00f404d831619ba012c01f1d42001e0098d25003e31ec012801f000e195c23b801301d2317c025804d029e09e4681844900a2026402f8d0c80a3168c00f404d8b26007a012c01f089213cc00f80070cae167489b84672405008e0098d1e800f007c0098d1f0b3a10cc00980b3003e347c0298d0919ea005c6898055000e348c83c87670ea63afc63080131a3e167405e811c800f004c0038d1e803f004c00f80cd0026003600680d71576026a00fc0f700ba12140598c25031602bc20a80f2802f009400b801f0122004c66680cc803f007c009809b00463f0c77a83b7207226d2011c1d90902003406b870b040e01442cf804c803f3b8c059801f0c1e12140114025802e0094040806a809b37dc1b98df7246a0132040c64f08f2044a035c6591cfe00940c58b9880bf1d9c3d5805509221094206913f0bae140401687650ece1f2c3a9906700f2050402f4025822e0092028c68b0cf2170c5fa40178026014400b806b19c6001c66f406b80a2005c2c98f991bd501460288017803a004c894801680a3004c0358ce319c2337c040865706f62dc462b8cdb25921d9c3a987ab223a11240288cd88103004c66f80b3026901b60c58659173101ae8948dec80bf14b411384db01da17f2028c655227e05048784049807a05f4058403f8cb2180201cc47920b100d60ec84791d46489c3b8803f10b600d442280391de6418c67e8fc5040a0434144821f056900e67c1861303ae13a4080903b1d0a04dc285806d061e1ee4128403591563c8a019c50f0e224a9a018c06b0bbe0b52012c0131a49008e80480f2803f42d4185401581a2004e01280b3013a004c00a801f004600c41458689092e112432e824110462abc2308e670892165c24b850d029234dc09740238026005400f809d0166008c018c13f255a4272011c01f004600a483780b3004a0f446ce8ed71ca9009600f80130205008e0098025004632b2012c01f0026112400a859716ba2d6404e80b30a1a04bc0408659063d008e009801f04f2328c018906f02d5007e0128013002a01742c884f3004601ec0308029016600bc83780470a9e117424083d1003d0096009801517a6031c0ac850d093610dc82f8fed0bba1664295853309f21da4347871d0a91008e00980610052008c0b7805d1f0e049a011c013002a02ac02e401380263c6c0f480138026017404e80b3002603c40118b2f024a0544018844f081e3aac02489d30296058401a401382a200dc0128013089611dc2c9864f011200e4279811920ba017c01940398046004c012808900a200e430780310116136c049875b1dba020c1fc4093a4ca3762045c15120e90226307812b016901467078039802611dc04480130c9e164c20284770896054401b8025013a02cc02f803900a23b2404040519f3a014201cc023002600942258477080a193c02f860f02a200dc07f8039010716b405a405f83de4a14919815a80a3046c0f790488073046c0a38120804b00e400980b302a2009422580a4804b054404e80b301e200e400980b30c1e00940ec801920c6022a009c1510046004c02881710172))) (q (q (ReplayFast.packedGroup 6 0xc01380110786168c88580130e7600a41df8037039607140e6803b007e015c0408045008100fe0e581c50076004c1e180bf007e0284022c10904361da201dc3c30eda015c527829f147d00a6001802700220f0c0148299007500fe0e681c5142e0a7c5084037806e00fc14f8043940a015c567403f958a015c4e5403780260f0c0e081bd006e1da4032821b0212297414f8aa680770a3c14e8ada804f168c1e180b70e761cf416186d3004d00be059850b0b46004c32c803b18ed009e8a080a88007009c001402b804e0002014c029057e0a7c17d402995ae2b4c14b8ad4800700ac0178029000500f600280008077177405a4037946628e414f8a1c806b00dc25a84b3096e00ec5938b23038a07340e58acd146e2a4402b8035161e0e7c594873d071a044458d8871163100ee25b84b3096a00dc01d873b0966009c00880b3096a12dc01e857d0782405c39e403d804e004425a84b708c202a439e8ef7210900ee01a805702d20a7c14d8af4801f010c15783bf042a003a01bc037096e12d439d910b00ae12cc023803b042a02e419d83bf0142015c02182af001d00ee01d806b142a071451a403b828201ac0e681c1159500de25a84b3096e009c01b8b2716462c3c57d828f0d1a00440e680b5015228dc31a873a806f12cc01b8027164a2c2c01d8b210bd22c7c57a82910c3e031465288288077175c05a801105222bd201bc4b3004e00dc01d80b5007a004201dc0370966009c25a8b0d096e1cec01d803d853a2b9a01dc68d002207340548635144d00de25a84b3096e009c14b8011016602a439e873b0da63dc201ac0f9006a00fc5914035852a0a5c56e40339446288414f8a1a802f01bc0344003802e000a017c151000500ae2268002805300dc001402780ce000a010c07f006500760248162803701442cd401780b60232008c0150012005c005806d00020044212809f0fda018c00d85ad00ee213200dc0110fda018c6fc87430042053405d40199776000200bc00100a2014a00acc7b000100460bf808e801b11e4002400b8002011c3f84009800211d4002c047105900060028001005d0016025807b00fa00142408049005600240528017003500268948005809601ec03e8049015e02ac21b80b30a16013400289b7090a183c164813324fe17945bf4005809601ec03e800500de0294053803504de025404d84b100390016002800b00120262005c643085a4224059850d00150026002804d00de012403e803d014a006c1b18094800b056421b80b30a1600140008009001a1214862400d8c860014000800915760004004804d00de0294053801b04de49b400a80e3003a026c043822b1daa03ea002c07d00f610b4059850d0075000600290e900020342002c05d225201ec03e800d000301340008097004e001403d9029003900160008011009a013c0148097045649943ad875300ea05043af8ec5206e108412e804500de0274052907109ee35ac22e85ad000a0b5c090801901fa03fc03080bd0af21dca013c001012e0154013804c8003021402680c100f601f421280930002021c071870b0c5e1d4469c40018126030403d807d00b201342128085008600a404e84050ebe1d5c3ad87bb0fa61d4c76e8ddd0caa3fa459982270282136c2d686a1230e15cc77291cf01c60adc00082d7079a0984228838100e245e490f86cd0b4a079a049c0c100f601f434680930029030661a8085989201ec03e808501de0052013d0290021002601380088107020c004408b81160022056cfbd001100d601a8008802b0054004400f801e0022005c00b015902f609c80088177002c7c24077801601da010c00b004102e60058330816f0d3400440b58d060022059d1dd001102c63e6800880fb0024005807c815f308c00440aba1920022054cf2b0011029e8af8008814b002c07a40a381aa0022050c0c1001101960328008813f002c70c4099801602ea04bc00b0171025600580a88127002c05140918016386a047c00b1c0d0206064800880e7002c1ef406d8016383a034c00b049d019e06f800880b7016c004406380163702030c0cf0011015e061800880a7002c67a405181b60022024c49d0011011e24c80088073019c00440258ebe3b043ad4023903a002200dc0390011002e00d8049008e006c145868d001600940348e2f00450096004801b001600940ba80dd00060144071827f1dea0e64008833d00a6027a028c01b0016017406386510319002e004802502ea0374001801b05161a34014804901ee02843ab8ea700a2008c03d80690126065c64284350016015c00882430245015e004802500ae0374001802901421d743bd875f1d8a0a2c13585b3014e07dc3c086a500e60d0c0e74051986a006c02e404b88563cbc02e401b8cba006a011c00921920024012802300f6024c62d805c80470024040865d0012009403d865101ee018402b842100450096012804b00370024070849918ce0e8c231800901c21264024827f1d72034c00d806317aa0962025c65d004b00940044049809601442cf804900da042c03d406d80da0124068406d80da0124028808f0dfa1bcc145868d018e0244049c0f700c200ba048c009020e3e4c611408f80a2167c279841280db025c0284061801203740ef800280a3012402e404b9e6e0022024c65d001203847d6800901c2) (ReplayFast.packedGroup 4 0x3762017c659000100a62248000804310c400040178b460002002c4250002004c2cb844918f6001400b84611f1a00d40108082804f002473f400f8006003c0a081cf0326028c53382c2803b00040098031086200bc1e983d9003900360068000803f000401687d50fb21f2c3aa83f5028601e200bc001016e196463d80050892118401a8089011601ca009c0130001003e02380008007000432c85a30006009c00883cd001e054c00b8297003e00a41998033039a2c4c08a8b06806728ac08a8a24803f000c0138011002e0a742d183c3001e054c1e6910b003e00dc0e2803f00660ccc08a803a807f286402b89a88077284c02b89a2806f007c0a98301079a00dc51d8333022a28b200fc301079a07340e080370666007c02b8ad1022a2b1a00fca07022a27a200bc00f02a6168c00b801f039a0704021401f9472269c0e28057142d005e2d1800f02a6000c0138011079a00a401f8333039a28bc08a8a3c801f0f0c01d800f0006009c00883cd0b46005c00f829d052e2ba40e68aed143e04540888ae2803f005c1e6803f039a007c1478b15145204540888b08803f2c14511811502222bc200bc017003e072c01fcb11051e2c0a00fca7b051e29b200bc29d052e298c0e58ae8801f168c8858003008e085463d801f002e028402b800e8077)) (q (ReplayFast.packedGroup 3 0x118c01080b30a16144405580370076089c137801901523db400383b9069e06d2000c04900160004212840500223b1c00d8005008e09943a180130721006e0288045005e006a000c049091e00bc212804f0052007c18685d7000217e411385ad00bd004e2d682270031002e0058026800f004c75a4001800e0002004c0090f65006e00d800080af41d40004055801202c2029c00901b1008e009802280a302b4000400380060df2026c0091a3d012e0048090809300240bf8e54808f002468d4045801237a2021c0091ccd01060048cfa807f002471c403b80060a9201bc003054d00d60048d0c806700246f640318012) (q (ReplayFast.packedGroup 2 0x2c30a800d001201240168001006200d47939149045616cc01284db0282015a001c001008600840598039005e0034024800100aa002c00e8017007a02ac2888463000e0134029803f1f021d7c3ae8f590f761dec002800f00ae136c16585ad0c3a00640018245067a008c12a40078176098c0204005807a) (ReplayFast.packedGroup 1 0xa802b002a012c006804d00060014055800100aa007401c800b00923e043ae877b002e00bc01980531e4e003c26d8056800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31403 : (runProg 6 (evenMask 217) (s31403,get4 s31403 0) p31403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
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
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h46 h55 h74 h85 h86 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u80 := (R u16 Z777 16)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,(R Z4874 u8 8),Z929,Z929⟩,⟨Z1762,Z6538,Z1762,Z1762⟩,⟨(R (R u116 Z2698 116) u124 124),(R Z7646 u46 46),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z180,(R Z4044 u8 8),Z180,Z180⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨(R u101 Z1939 101),Z6803,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2936 121),(R (R Z7846 u55 55) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4348 u86 86),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1379 91),(R Z5477 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z6993,Z2170,Z2170⟩,(R u128 Z3198 128)⟩,⟨⟨(R u74 Z704 74),(R Z4664 u124 124),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1526,(R Z6145 u46 46),Z1526,Z1526⟩,⟨Z2430,(R Z7314 u46 46),Z2430,Z2430⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R Z4955 u86 86),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,Z6590,Z1818,Z1818⟩,⟨Z2768,(R (R Z7685 u55 55) u119 119),Z2768,Z2768⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4132 u86 86),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),(R Z5169 u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2009 u119 119),Z6843,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z509 74),Z4428,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1397 27),Z5712,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),Z7028,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3292 128)⟩,⟨⟨Z739,(R Z4735 u8 8),Z739,Z739⟩,⟨(R u27 Z1560 27),Z6282,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u128 Z2475 128),Z7367,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R Z5058 u86 86),Z1027,Z1027⟩,⟨Z1857,(R (R (R Z6665 u46 46) u55 55) u119 119),Z1857,Z1857⟩,⟨(R Z2805 u86 86),Z7733,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z332,Z4200,Z332,Z332⟩,⟨Z1252,Z5192,Z1252,Z1252⟩,⟨Z2059,(R (R Z6881 u55 55) u119 119),Z2059,Z2059⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z565,(R Z4504 u124 124),Z565,Z565⟩,⟨(R Z1469 u21 21),Z5992,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2307 101),Z7108,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3321⟩,⟨⟨(R u16 Z783 16),(R Z4774 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1598 91),(R Z6379 u46 46),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2571 116),(R Z7506 u46 46),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1109,Z5087,Z1109,Z1109⟩,⟨(R u101 Z1891 101),(R (R Z6729 u55 55) u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2915 57),(R (R Z7774 u55 55) u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z389,Z4276,Z389,Z389⟩,⟨Z1344,Z5378,Z1344,Z1344⟩,⟨(R (R Z2141 u10 10) u44 44),Z6954,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z643,Z4572,Z643,Z643⟩,⟨Z1508,Z6068,Z1508,Z1508⟩,⟨Z2381,Z7137,Z2381,Z2381⟩,Z3380⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4812 u8 8) u86 86),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6471 u46 46),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2636,(R Z7540 u46 46),Z2636,Z2636⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3764,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z934 u86 86),(R (R Z4891 u8 8) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1786,(R Z6548 u46 46),Z1786,Z1786⟩,⟨(R u37 Z2708 37),Z7652,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z186,(R Z4064 u86 86),Z186,Z186⟩,⟨(R Z1199 u119 119),Z5134,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u37 Z1959 37),Z6820,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z486 74),(R Z4364 u86 86),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1383 91),Z5517,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),(R (R Z6999 u55 55) u119 119),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3202⟩,⟨⟨(R u74 Z714 74),(R Z4684 u124 124),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1532,(R (R Z6161 u55 55) u119 119),Z1532,Z1532⟩,⟨Z2434,Z7335,Z2434,Z2434⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,Z4975,Z995,Z995⟩,⟨Z1831,(R (R Z6596 u55 55) u119 119),Z1831,Z1831⟩,⟨(R Z2777 u38 38),(R (R Z7695 u55 55) u119 119),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4148,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1232,(R Z5175 u124 124),Z1232,Z1232⟩,⟨(R Z2032 u38 38),Z6851,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z518 27),Z4448,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),(R Z5783 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z7057,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 Z3299 128)⟩,⟨⟨Z765,(R (R Z4748 u8 8) u124 124),Z765,Z765⟩,⟨(R u27 Z1570 27),Z6353,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),Z7374,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u116 Z1033 116),Z5065,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6678,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R Z7739 u55 55) u119 119),(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z343,Z4216,Z343,Z343⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5258,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2063,(R (R Z6899 u55 55) u119 119),Z2063,Z2063⟩,Z3105⟩,⟨⟨(R u74 Z593 74),Z4520,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u85 Z1482 85),Z6000,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2316 101),Z7113,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3339⟩,⟨⟨(R u16 Z790 16),(R Z4788 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1617,Z6390,Z1617,Z1617⟩,⟨(R u116 Z2580 116),Z7513,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1113,(R Z5095 u86 86),Z1113,Z1113⟩,⟨(R u101 Z1896 101),(R Z6742 u46 46),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2924 57),Z7788,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z398,Z4300,Z398,Z398⟩,⟨(R u74 Z1352 74),(R Z5424 u86 86),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6972,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z665 u69 69),Z4588,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1512,(R (R Z6093 u55 55) u119 119),Z1512,Z1512⟩,⟨Z2389,(R (R Z7143 u55 55) u119 119),Z2389,Z2389⟩,Z3386⟩,⟨⟨Z896,(R Z4831 u8 8),Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6485 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2677 116),(R Z7552 u46 46),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4921,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,(R (R Z6561 u55 55) u119 119),Z1791,Z1791⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7661 u46 46),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z191,Z4088,Z191,Z191⟩,⟨Z1205,Z5153,Z1205,Z1205⟩,⟨(R u37 Z1971 37),Z6829,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2946⟩,⟨⟨(R u74 Z497 74),Z4380,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1388 91),Z5568,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),Z7006,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨(R Z721 u80 80),(R Z4700 u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1539,Z6238,Z1539,Z1539⟩,⟨(R u108 Z2462 108),Z7343,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1012 u52 52),Z5002,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u108 Z1849 108),(R (R Z6621 u55 55) u119 119),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2784,(R (R Z7703 u55 55) u119 119),Z2784,Z2784⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4164,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1236,Z5181,Z1236,Z1236⟩,⟨(R (R Z2037 u8 8) u38 38),Z6858,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z544 91),Z4468,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7065,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z771 u80 80),(R Z4758 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1584 91),Z6364,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2558,(R (R (R Z7386 u46 46) u55 55) u119 119),Z2558,Z2558⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z5070 u124 124),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u37 Z1878 37),(R (R Z6701 u55 55) u119 119),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u116 Z2898 116),(R Z7754 u46 46),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z349 u69 69),Z4236,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5295 u124 124),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2096 121),(R Z6926 u46 46),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4540,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1496,Z6010,Z1496,Z1496⟩,⟨Z2325,Z7119,Z2325,Z2325⟩,Z3352⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4802 u8 8) u86 86),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1634,(R (R Z6394 u55 55) u119 119),Z1634,Z1634⟩,⟨Z2585,(R Z7525 u46 46),Z2585,Z2585⟩,Z3641⟩⟩,⟨⟨⟨Z151,(R Z4012 u8 8),Z151,Z151⟩,⟨Z1154,(R Z5100 u86 86),Z1154,Z1154⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6768,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2928 57),(R Z7805 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4316 u86 86),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u27 Z1363 27),(R Z5439 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2155 108),Z6977,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z670 u69 69),(R Z4612 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1517,Z6105,Z1517,Z1517⟩,⟨Z2404,(R Z7160 u46 46),Z2404,Z2404⟩,Z3437⟩,⟨⟨Z905,(R Z4860 u8 8),Z905,Z905⟩,⟨(R Z1733 u38 38),(R Z6509 u46 46),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2685 116),(R (R Z7559 u55 55) u119 119),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R Z4934 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1813,Z6572,Z1813,Z1813⟩,⟨Z2757,(R Z7675 u46 46),Z2757,Z2757⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4112 u124 124),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1212,(R Z5162 u124 124),Z1212,Z1212⟩,⟨(R u101 Z1988 101),Z6836,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z504 74),Z4408,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1392 91),Z5613,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2250 108),(R (R Z7014 u55 55) u119 119),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u16 Z729 16),Z4716,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1551 u86 86),Z6252,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R Z7351 u55 55) u119 119),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1019 116),Z5038,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z1853 108),(R Z6654 u46 46),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2801 u86 86),(R (R (R Z7721 u46 46) u55 55) u119 119),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z322 u8 8),Z4184,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1247,Z5188,Z1247,Z1247⟩,⟨Z2055,(R Z6871 u46 46),Z2055,Z2055⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z555 91),Z4488,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z5981,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2291 37),Z7087,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R Z775 u80 80),(R Z4764 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1591 91),Z6370,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2563 u52 52),Z7501,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3602⟩⟩,⟨⟨⟨Z113,Z3884,Z113,Z113⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5078,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z6719,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7766 u55 55) u119 119),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z382,Z4260,Z382,Z382⟩,⟨Z1329,Z5330,Z1329,Z1329⟩,⟨Z2112,Z6949,Z2112,Z2112⟩,(R u121 Z3138 121)⟩,⟨⟨Z621,Z4556,Z621,Z621⟩,⟨Z1503,(R (R Z6022 u55 55) u119 119),Z1503,Z1503⟩,⟨Z2377,Z7128,Z2377,Z2377⟩,Z3373⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4807 u8 8) u86 86),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u128 Z1645 128),Z6457,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z7533 u46 46),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3651⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4028 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5108,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u101 Z1935 101),(R (R Z6777 u55 55) u119 119),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2932 121),(R (R Z7815 u55 55) u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4332 u86 86),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1369 27),(R Z5465 u86 86),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6983,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,Z3193⟩,⟨⟨Z679,(R Z4640 u124 124),Z679,Z679⟩,⟨Z1521,Z6128,Z1521,Z1521⟩,⟨Z2415,(R (R Z7170 u55 55) u119 119),Z2415,Z2415⟩,Z3470⟩,⟨⟨Z909,(R (R Z4865 u8 8) u124 124),Z909,Z909⟩,⟨(R Z1737 u38 38),(R (R Z6525 u55 55) u119 119),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7640,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z930 u86 86),(R Z4883 u8 8),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1763,Z6540,Z1763,Z1763⟩,⟨(R (R u116 Z2699 116) u124 124),Z7647,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z181,(R Z4048 u8 8),Z181,Z181⟩,⟨Z1182,Z5129,Z1182,Z1182⟩,⟨(R u101 Z1940 101),(R (R Z6804 u55 55) u119 119),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),(R Z4352 u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),(R Z5490 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2193 u44 44),(R Z6995 u46 46),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3199 128)⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨Z1527,(R Z6146 u46 46),Z1527,Z1527⟩,⟨Z2431,Z7317,Z2431,Z2431⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3816,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z4962 u86 86),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1819,Z6592,Z1819,Z1819⟩,⟨Z2771,Z7688,Z2771,Z2771⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4136,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1224 u8 8),Z5171,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2011,(R (R Z6846 u55 55) u119 119),Z2011,Z2011⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z510 74),Z4432,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1398 27),Z5713,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2260 108),(R (R Z7029 u55 55) u119 119),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3293 128)⟩,⟨⟨Z761,(R Z4738 u8 8),Z761,Z761⟩,⟨(R u27 Z1564 27),(R (R Z6285 u55 55) u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7368 u55 55) u119 119),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3570⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3866,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1028 116),Z5061,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z6666 u46 46) u55 55) u119 119),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2859,(R Z7735 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z334,Z4204,Z334,Z334⟩,⟨(R Z1253 u86 86),Z5198,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2060,Z6889,Z2060,Z2060⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u16 Z570 16),Z4508,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1470,Z5994,Z1470,Z1470⟩,⟨(R u101 Z2310 101),Z7109,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3322⟩,⟨⟨(R u16 Z784 16),(R Z4778 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,(R Z6380 u46 46),Z1606,Z1606⟩,⟨Z2574,Z7509,Z2574,Z2574⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3984 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1110,(R Z5088 u86 86),Z1110,Z1110⟩,⟨(R u101 Z1892 101),Z6736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2916 57),(R Z7782 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z391,Z4288,Z391,Z391⟩,⟨(R u74 Z1345 74),(R Z5418 u86 86),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R (R Z2143 u10 10) u44 44) u46 46),Z6956,(R (R (R Z2143 u10 10) u44 44) u46 46),(R (R (R Z2143 u10 10) u44 44) u46 46)⟩,Z3155⟩,⟨⟨Z647,Z4576,Z647,Z647⟩,⟨Z1509,Z6070,Z1509,Z1509⟩,⟨Z2382,(R Z7139 u46 46),Z2382,Z2382⟩,Z3382⟩,⟨⟨Z883,(R Z4815 u8 8),Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6472 u46 46),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2646 u119 119),Z7541,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R Z4892 u8 8),Z936,Z936⟩,⟨Z1787,Z6550,Z1787,Z1787⟩,⟨(R u101 Z2732 101),(R Z7654 u46 46),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z188,Z4072,Z188,Z188⟩,⟨Z1201,(R Z5135 u124 124),Z1201,Z1201⟩,⟨(R u37 Z1960 37),Z6821,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z488 74),(R Z4368 u86 86),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1384 91),Z5532,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z7001,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3204⟩,⟨⟨(R u74 Z715 74),Z4688,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1533,(R (R Z6162 u55 55) u119 119),Z1533,Z1533⟩,⟨Z2435,(R Z7337 u46 46),Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R Z4976 u124 124),Z1001,Z1001⟩,⟨(R u108 Z1846 108),(R Z6605 u46 46),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2778 u38 38),(R Z7699 u46 46),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z295 u69 69),Z4152,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1233,Z5176,Z1233,Z1233⟩,⟨(R (R Z2033 u8 8) u38 38),Z6853,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z522 27),Z4456,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z5890,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7058,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 Z3300 128)⟩,⟨⟨Z766,(R Z4752 u8 8),Z766,Z766⟩,⟨(R u27 Z1571 27),Z6357,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,(R (R Z7375 u55 55) u119 119),Z2537,Z2537⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1034 116),Z5066,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1862 108),(R (R Z6681 u55 55) u119 119),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7742 u46 46),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z346,Z4220,Z346,Z346⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5270,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2067 57),Z6922,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4528,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1483,(R Z6005 u46 46),Z1483,Z1483⟩,⟨(R u101 Z2317 101),Z7115,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3340⟩,⟨⟨(R u16 Z793 16),(R Z4792 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1618 16),Z6391,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u116 Z2581 116),(R Z7516 u46 46),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R Z5096 u86 86),Z1114,Z1114⟩,⟨(R u101 Z1898 101),Z6745,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2925 57),(R (R Z7789 u55 55) u119 119),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4304 u124 124),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u74 Z1353 74),(R Z5427 u86 86),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2148,Z6973,Z2148,Z2148⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z666 u69 69),Z4596,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1513,(R (R Z6094 u55 55) u119 119),Z1513,Z1513⟩,⟨Z2392,(R Z7146 u46 46),Z2392,Z2392⟩,Z3390⟩,⟨⟨Z898,(R Z4843 u8 8),Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6486 u55 55) u119 119),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2679 116),(R Z7554 u46 46),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4924,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1799,(R (R Z6562 u55 55) u119 119),Z1799,Z1799⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7664,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z192,Z4096,Z192,Z192⟩,⟨Z1206,Z5156,Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z6830,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z498 74),Z4384,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1389 91),(R Z5569 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2207,(R (R Z7007 u55 55) u119 119),Z2207,Z2207⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨Z1542,Z6245,Z1542,Z1542⟩,⟨Z2463,Z7344,Z2463,Z2463⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1013 u52 52),Z5005,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1850 116),(R (R Z6622 u55 55) u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2790,(R (R Z7710 u55 55) u119 119),Z2790,Z2790⟩⟩,⟨⟨Z300,Z4168,Z300,Z300⟩,⟨Z1237,Z5182,Z1237,Z1237⟩,⟨Z2050,Z6860,Z2050,Z2050⟩,(R Z2998 u124 124)⟩,⟨⟨(R u91 Z548 91),Z4472,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z5958,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2274 108) u124 124),(R (R Z7066 u55 55) u119 119),(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z772 u80 80),(R Z4759 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1585 91),Z6365,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,Z7389,Z2560,Z2560⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z5071,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u37 Z1879 37),(R (R Z6702 u55 55) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u128 Z2899 128),(R Z7756 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4244 u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5313 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2100 121),(R (R Z6930 u55 55) u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4544 u124 124),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1500,Z6018,Z1500,Z1500⟩,⟨Z2370,(R Z7122 u46 46),Z2370,Z2370⟩,Z3353⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z4803 u8 8) u86 86),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u128 Z1636 128),(R (R Z6396 u55 55) u119 119),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2586,Z7528,Z2586,Z2586⟩,Z3642⟩⟩,⟨⟨⟨Z161,(R Z4016 u8 8),Z161,Z161⟩,⟨Z1156,(R Z5101 u86 86),Z1156,Z1156⟩,⟨(R u101 Z1932 101),Z6771,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7806 u46 46) u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4320 u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u27 Z1364 27),(R Z5444 u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6979,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u128 Z3187 128)⟩,⟨⟨Z671,Z4616,Z671,Z671⟩,⟨Z1518,Z6121,Z1518,Z1518⟩,⟨Z2406,(R (R (R Z7161 u46 46) u55 55) u119 119),Z2406,Z2406⟩,Z3441⟩,⟨⟨Z906,(R Z4861 u8 8),Z906,Z906⟩,⟨(R Z1734 u38 38),(R Z6512 u46 46),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2686 116),(R (R Z7564 u55 55) u119 119),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R Z4937 u86 86),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1814,(R Z6578 u46 46),Z1814,Z1814⟩,⟨Z2760,(R (R (R Z7676 u46 46) u55 55) u119 119),Z2760,Z2760⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4116,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1214,Z5163,Z1214,Z1214⟩,⟨(R u101 Z1995 101),(R (R Z6837 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z506 74),(R Z4412 u124 124),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1393 91),Z5668,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2251 108),(R Z7022 u46 46),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u16 Z731 16),Z4720,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1553,Z6258,Z1553,Z1553⟩,⟨(R u128 Z2469 128),(R Z7356 u46 46),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1022 116),(R Z5039 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1854 116),(R Z6656 u46 46),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2802 u86 86),Z7724,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z323 u8 8),Z4188,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1249 u86 86),Z5189,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2056,(R (R (R Z6872 u46 46) u55 55) u119 119),Z2056,Z2056⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z557 91),Z4492,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z5986,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2294 37),(R Z7089 u46 46),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R u16 Z778 16),(R Z4768 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1592 91),Z6372,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2565 u52 52),Z7502,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,Z5079,Z1106,Z1106⟩,⟨(R (R u37 Z1888 37) u38 38),Z6722,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R Z7770 u46 46),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z383,Z4264,Z383,Z383⟩,⟨(R Z1330 u10 10),Z5336,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2117,Z6950,Z2117,Z2117⟩,(R u121 Z3142 121)⟩,⟨⟨Z639,Z4560,Z639,Z639⟩,⟨Z1504,(R (R Z6023 u55 55) u119 119),Z1504,Z1504⟩,⟨Z2378,(R Z7131 u46 46),Z2378,Z2378⟩,Z3375⟩,⟨⟨(R u65 Z866 65),(R (R Z4809 u8 8) u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1647 128),Z6461,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2618 u52 52),Z7534,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3661⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4032 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1175 85),Z5111,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1936 101),Z6794,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2933 121),(R Z7834 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4336 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1371 27),(R Z5469 u86 86),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2160,(R Z6986 u46 46),Z2160,Z2160⟩,(R u128 Z3195 128)⟩,⟨⟨(R u16 Z685 16),Z4644,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1522,Z6130,Z1522,Z1522⟩,⟨Z2424,Z7310,Z2424,Z2424⟩,Z3472⟩,⟨⟨Z911,(R Z4866 u8 8),Z911,Z911⟩,⟨Z1759,(R (R Z6528 u55 55) u119 119),Z1759,Z1759⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7641 u55 55) u119 119),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z932 u86 86),(R Z4885 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1765,(R Z6545 u46 46),Z1765,Z1765⟩,⟨Z2700,Z7649,Z2700,Z2700⟩⟩,⟨⟨Z184,Z4052,Z184,Z184⟩,⟨(R u85 Z1186 85),Z5131,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1941 101),Z6818,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),(R Z4356 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1381 91),(R (R Z5503 u86 86) u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2194 u44 44),Z6996,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3200 128)⟩,⟨⟨Z706,Z4676,Z706,Z706⟩,⟨Z1529,(R Z6148 u46 46),Z1529,Z1529⟩,⟨Z2432,(R (R Z7318 u55 55) u119 119),Z2432,Z2432⟩,Z3508⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z4966,Z985,Z985⟩,⟨Z1822,(R (R Z6593 u55 55) u119 119),Z1822,Z1822⟩,⟨(R Z2774 u38 38),(R Z7691 u46 46),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4140,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1225 u8 8),Z5172,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2016,Z6848,Z2016,Z2016⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z511 74),Z4436,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1399 27),(R Z5714 u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2262 108),(R (R Z7034 u55 55) u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3294 128)⟩,⟨⟨Z763,(R Z4740 u8 8),Z763,Z763⟩,⟨(R u27 Z1565 27),(R (R Z6286 u55 55) u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),(R Z7371 u46 46),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3868,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1030 116),Z5063,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1859 108),(R (R (R Z6667 u46 46) u55 55) u119 119),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2875,Z7736,Z2875,Z2875⟩⟩,⟨⟨Z335,Z4208,Z335,Z335⟩,⟨Z1254,Z5201,Z1254,Z1254⟩,⟨Z2061,Z6892,Z2061,Z2061⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u16 Z582 16),Z4512,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u85 Z1475 85),Z5996,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2311 101),Z7110,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3327⟩,⟨⟨(R u16 Z787 16),(R Z4780 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1608,Z6381,Z1608,Z1608⟩,⟨(R u116 Z2578 116),(R (R Z7510 u55 55) u119 119),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,(R Z5090 u86 86),Z1111,Z1111⟩,⟨(R u101 Z1894 101),Z6738,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2918 57),(R Z7784 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z392,Z4292,Z392,Z392⟩,⟨(R u74 Z1347 74),(R Z5420 u86 86),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2144 108),(R (R Z6957 u55 55) u119 119),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3158⟩,⟨⟨Z656,(R Z4580 u124 124),Z656,Z656⟩,⟨Z1510,Z6072,Z1510,Z1510⟩,⟨Z2383,Z7140,Z2383,Z2383⟩,Z3384⟩,⟨⟨Z890,(R Z4822 u8 8),Z890,Z890⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6473,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2674 116),Z7543,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R (R Z4901 u8 8) u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,Z6558,Z1788,Z1788⟩,⟨(R u101 Z2734 101),Z7657,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z189,Z4080,Z189,Z189⟩,⟨Z1202,Z5136,Z1202,Z1202⟩,⟨(R u37 Z1962 37),(R Z6823 u46 46),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z491 74),Z4372,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1385 91),Z5544,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2201 108),(R Z7003 u46 46),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3209⟩,⟨⟨(R u74 Z716 74),Z4692,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1536,(R (R Z6164 u55 55) u119 119),Z1536,Z1536⟩,⟨(R u16 Z2444 16),Z7340,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z4984,Z1006,Z1006⟩,⟨(R u116 Z1847 116),(R Z6606 u46 46),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2779 u38 38),Z7700,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4156,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1234,Z5177,Z1234,Z1234⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6854 u55 55) u119 119),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z528 27),(R Z4460 u124 124),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1403 27),Z5910,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2271 108),Z7060,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 Z3304 128)⟩,⟨⟨Z768,(R (R Z4753 u8 8) u86 86),Z768,Z768⟩,⟨(R u27 Z1572 27),Z6358,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,(R Z7383 u46 46),Z2541,Z2541⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1035 116),Z5067,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1863 116),(R (R Z6682 u55 55) u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7745,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R Z347 u69 69),Z4228,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5273,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2070 57),Z6923,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z600 108),Z4532,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1487 85),(R Z6006 u46 46),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2320 101),(R (R Z7116 u55 55) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3341⟩,⟨⟨(R u16 Z796 16),(R Z4795 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1620 16),Z6392,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u116 Z2582 116),Z7519,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3635⟩⟩,⟨⟨⟨Z139,(R Z4004 u8 8),Z139,Z139⟩,⟨Z1115,(R Z5098 u86 86),Z1115,Z1115⟩,⟨(R u101 Z1899 101),(R (R Z6746 u55 55) u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2926 57),(R (R Z7794 u55 55) u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z401 u80 80),Z4308,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1355,(R (R Z5428 u86 86) u124 124),Z1355,Z1355⟩,⟨(R u74 Z2150 74),Z6974,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4604,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1514,(R (R Z6095 u55 55) u119 119),Z1514,Z1514⟩,⟨Z2401,(R (R Z7150 u55 55) u119 119),Z2401,Z2401⟩,Z3432⟩,⟨⟨Z901,(R Z4855 u8 8),Z901,Z901⟩,⟨Z1712,(R (R Z6488 u55 55) u119 119),Z1712,Z1712⟩,⟨(R u116 Z2680 116),(R (R (R Z7555 u46 46) u55 55) u119 119),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4927,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,(R (R Z6564 u55 55) u119 119),Z1811,Z1811⟩,⟨Z2753,(R (R Z7665 u55 55) u119 119),Z2753,Z2753⟩⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨Z1208,Z5158,Z1208,Z1208⟩,⟨(R u101 Z1985 101),(R Z6833 u46 46),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z499 74),Z4388,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1390 91),(R Z5581 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2209,(R Z7010 u46 46),Z2209,Z2209⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R u16 Z726 16),Z4708,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1545,Z6249,Z1545,Z1545⟩,⟨(R u128 Z2464 128),(R Z7347 u46 46),(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u52 52),Z5014,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1851,(R (R Z6623 u55 55) u119 119),Z1851,Z1851⟩,⟨Z2796,(R Z7718 u46 46),Z2796,Z2796⟩⟩,⟨⟨Z320,Z4172,Z320,Z320⟩,⟨Z1244,(R Z5184 u124 124),Z1244,Z1244⟩,⟨Z2052,(R (R Z6861 u55 55) u119 119),Z2052,Z2052⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z550 91),Z4476,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z5966,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7084,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R Z773 u80 80),(R Z4761 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1586 91),Z6366,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2561,(R (R Z7390 u55 55) u119 119),Z2561,Z2561⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z5072,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1880 37),(R (R Z6704 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u128 Z2900 128),(R (R (R Z7757 u46 46) u55 55) u119 119),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z352 u69 69),Z4248,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5316 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2102 121),Z6947,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z611 108),Z4548,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1501,Z6020,Z1501,Z1501⟩,⟨Z2371,Z7125,Z2371,Z2371⟩,Z3359⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4805 u8 8) u86 86),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u128 Z1641 128),Z6449,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2592,(R (R Z7529 u55 55) u119 119),Z2592,Z2592⟩,Z3644⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4020 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5103,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u101 Z1933 101),(R Z6773 u46 46),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2930 121),Z7809,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4324 u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u27 Z1367 27),(R Z5454 u86 86),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2157 108),(R (R Z6980 u55 55) u119 119),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u16 Z673 16),Z4620,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1519,Z6125,Z1519,Z1519⟩,⟨Z2407,Z7164,Z2407,Z2407⟩,Z3443⟩,⟨⟨Z907,(R Z4862 u8 8),Z907,Z907⟩,⟨(R Z1735 u38 38),Z6521,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2689 116),Z7633,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4945,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,(R Z6580 u46 46),Z1815,Z1815⟩,⟨Z2764,Z7679,Z2764,Z2764⟩⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,⟨Z1216,Z5164,Z1216,Z1216⟩,⟨(R u101 Z1997 101),Z6840,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z507 74),Z4416,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1395 27),Z5710,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2253 108),(R Z7024 u46 46),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u16 Z732 16),(R Z4724 u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1554 27),(R Z6269 u46 46),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2472 108),(R (R Z7360 u55 55) u119 119),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3564⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3862,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1025 116),(R Z5051 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1855 108),(R Z6662 u46 46),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2803 u86 86),(R (R Z7725 u55 55) u119 119),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z324 u8 8),Z4192,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1250 u86 86),(R Z5190 u124 124),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨Z2057,Z6875,Z2057,Z2057⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z558 91),Z4496,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z5988,Z1447,Z1447⟩,⟨(R u37 Z2296 37),Z7092,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u16 Z780 16),(R (R Z4769 u8 8) u86 86),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1596 91),(R Z6377 u46 46),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2568 116),Z7503,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z5081,Z1107,Z1107⟩,⟨(R u101 Z1889 101),Z6723,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2904 116),Z7771,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z385,Z4268,Z385,Z385⟩,⟨(R Z1331 u10 10),Z5363,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6951,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u121 Z3143 121)⟩,⟨⟨Z640,Z4564,Z640,Z640⟩,⟨Z1505,(R (R Z6024 u55 55) u119 119),Z1505,Z1505⟩,⟨Z2379,Z7134,Z2379,Z2379⟩,Z3376⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z4810 u8 8) u86 86) u124 124),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u128 Z1650 128),Z6464,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2623 116),Z7536,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3663⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4036 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1176 85),(R Z5112 u124 124),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1937 101),Z6798,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2934 121),(R (R (R Z7835 u46 46) u55 55) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4340 u86 86),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1377 27),(R (R Z5470 u86 86) u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u74 Z2161 74),(R (R Z6990 u55 55) u119 119),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u74 Z702 74),Z4652,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1524,Z6132,Z1524,Z1524⟩,⟨Z2427,Z7311,Z2427,Z2427⟩,Z3475⟩,⟨⟨Z918,(R Z4869 u8 8),Z918,Z918⟩,⟨Z1760,Z6534,Z1760,Z1760⟩,⟨(R u116 Z2696 116),Z7643,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,(R (R Z4886 u8 8) u124 124),Z933,Z933⟩,⟨Z1773,(R Z6546 u46 46),Z1773,Z1773⟩,⟨(R u37 Z2706 37),(R (R Z7650 u55 55) u119 119),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z185,Z4056,Z185,Z185⟩,⟨(R u85 Z1188 85),Z5132,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1958,Z6819,Z1958,Z1958⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4360 u86 86) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),Z5514,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2195 u44 44),Z6998,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3201⟩,⟨⟨Z707,Z4680,Z707,Z707⟩,⟨Z1530,Z6149,Z1530,Z1530⟩,⟨Z2433,Z7333,Z2433,Z2433⟩,Z3509⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z989,Z4969,Z989,Z989⟩,⟨Z1825,(R (R Z6594 u55 55) u119 119),Z1825,Z1825⟩,⟨(R Z2776 u38 38),Z7694,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z4144,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1227 u8 8),Z5174,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2028,(R Z6850 u46 46),Z2028,Z2028⟩,(R u121 Z2977 121)⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨(R u27 Z1400 27),Z5770,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2264 108),Z7054,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 Z3298 128)⟩,⟨⟨Z764,(R Z4747 u8 8),Z764,Z764⟩,⟨(R u27 Z1566 27),(R (R Z6288 u55 55) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z7372,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1031 116),Z5064,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),(R (R (R Z6668 u46 46) u55 55) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),Z7738,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z336,Z4212,Z336,Z336⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5240,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2062,Z6898,Z2062,Z2062⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4516,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u85 Z1481 85),Z5998,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2313 101),(R Z7112 u46 46),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3337⟩,⟨⟨(R u16 Z789 16),(R Z4785 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1609 16),Z6389,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u116 Z2579 116),Z7512,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3992 u8 8) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,(R Z5093 u86 86),Z1112,Z1112⟩,⟨(R u101 Z1895 101),Z6740,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2923 57),(R (R (R Z7785 u46 46) u55 55) u119 119),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z395,Z4296,Z395,Z395⟩,⟨(R u74 Z1350 74),(R Z5421 u86 86),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2145 108),Z6971,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3167⟩,⟨⟨Z660,Z4584,Z660,Z660⟩,⟨Z1511,(R Z6080 u46 46),Z1511,Z1511⟩,⟨Z2388,Z7142,Z2388,Z2388⟩,Z3385⟩,⟨⟨Z894,(R Z4828 u8 8),Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6482,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2676 116),(R (R Z7544 u55 55) u119 119),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z945 27),(R Z4903 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1789,Z6560,Z1789,Z1789⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7658 u55 55) u119 119),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,⟨Z1203,Z5137,Z1203,Z1203⟩,⟨(R u37 Z1969 37),(R (R Z6827 u55 55) u119 119),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z496 74),Z4376,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1387 91),Z5547,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z7004,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3211⟩,⟨⟨Z717,Z4696,Z717,Z717⟩,⟨Z1538,Z6237,Z1538,Z1538⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z7341 u55 55) u119 119),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),Z4987,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1848,(R Z6608 u46 46),Z1848,Z1848⟩,⟨Z2781,Z7702,Z2781,Z2781⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4160,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨Z1235,(R Z5180 u124 124),Z1235,Z1235⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6857 u46 46),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z531 27),Z4464,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),(R (R Z5946 u55 55) u119 119),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2272 108) u124 124),(R Z7062 u46 46),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 Z3305 128)⟩,⟨⟨Z770,(R Z4757 u8 8),Z770,Z770⟩,⟨(R u91 Z1580 91),Z6362,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2547,(R Z7385 u46 46),Z2547,Z2547⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1036,Z5069,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6684 u55 55) u119 119),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2897 116),(R (R Z7746 u55 55) u119 119),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z348 u69 69),Z4232,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5294,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2093 121),Z6924,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z605 74),Z4536,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1493 85),(R Z6008 u46 46),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2322 101),Z7118,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3351⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4801 u8 8) u86 86),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1628 u64 64),(R (R Z6393 u55 55) u119 119),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2583 116),(R (R Z7520 u55 55) u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R Z4008 u8 8),Z141,Z141⟩,⟨Z1148,(R (R Z5099 u86 86) u124 124),Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z6767,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2927 57),(R Z7803 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z402,Z4312,Z402,Z402⟩,⟨(R u27 Z1362 27),(R Z5436 u86 86),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2154 108),(R Z6976 u46 46),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4608,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1515,(R (R Z6096 u55 55) u119 119),Z1515,Z1515⟩,⟨Z2403,(R Z7158 u46 46),Z2403,Z2403⟩,Z3433⟩,⟨⟨Z904,(R Z4857 u8 8),Z904,Z904⟩,⟨Z1726,Z6496,Z1726,Z1726⟩,⟨(R u116 Z2683 116),Z7558,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4933,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1812,Z6570,Z1812,Z1812⟩,⟨Z2754,(R Z7673 u46 46),Z2754,Z2754⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4108,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1210,Z5161,Z1210,Z1210⟩,⟨(R u101 Z1986 101),Z6834,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z501 74),Z4400,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1391 91),Z5602,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2222,Z7013,Z2222,Z2222⟩,(R Z3237 u55 55)⟩,⟨⟨(R u16 Z728 16),(R Z4712 u124 124),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1548 u86 86),Z6250,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u108 Z2466 108),Z7350,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3859,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1016,Z5017,Z1016,Z1016⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6624 u55 55) u119 119),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2800,(R Z7720 u46 46),Z2800,Z2800⟩⟩,⟨⟨(R Z321 u8 8),(R Z4180 u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1246,(R Z5187 u124 124),Z1246,Z1246⟩,⟨Z2053,(R Z6869 u46 46),Z2053,Z2053⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z554 91),Z4480,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z5974,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,Z7086,Z2276,Z2276⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R Z774 u80 80),(R Z4762 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1590 91),Z6369,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2562 u52 52),(R (R Z7395 u55 55) u119 119),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z5076,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1881 37),Z6717,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2901,(R (R Z7761 u55 55) u119 119),Z2901,Z2901⟩⟩,⟨⟨Z380,(R Z4256 u86 86),Z380,Z380⟩,⟨Z1307,(R Z5323 u86 86),Z1307,Z1307⟩,⟨(R u121 Z2109 121),Z6948,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨Z1502,(R (R Z6021 u55 55) u119 119),Z1502,Z1502⟩,⟨Z2376,(R (R Z7126 u55 55) u119 119),Z2376,Z2376⟩,Z3372⟩,⟨⟨(R u65 Z859 65),(R (R Z4806 u8 8) u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1643,Z6456,Z1643,Z1643⟩,⟨Z2594,Z7531,Z2594,Z2594⟩,Z3645⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4024 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1173 u55 55),Z5106,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1934 101),Z6776,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2931 121),(R (R Z7810 u55 55) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z406,(R Z4328 u86 86),Z406,Z406⟩,⟨(R u27 Z1368 27),(R Z5460 u86 86),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6982,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,Z3192⟩,⟨⟨(R u16 Z674 16),Z4628,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1520,Z6126,Z1520,Z1520⟩,⟨Z2412,(R (R Z7165 u55 55) u119 119),Z2412,Z2412⟩,Z3469⟩,⟨⟨Z908,(R Z4864 u8 8),Z908,Z908⟩,⟨Z1736,Z6523,Z1736,Z1736⟩,⟨(R u116 Z2692 116),Z7634,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z4952 u86 86),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,Z6582,Z1817,Z1817⟩,⟨Z2766,(R (R Z7680 u55 55) u119 119),Z2766,Z2766⟩⟩,⟨⟨Z264,Z4128,Z264,Z264⟩,⟨Z1219,Z5165,Z1219,Z1219⟩,⟨(R u101 Z1999 101),(R Z6842 u46 46),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z508 74),Z4424,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1396 27),Z5711,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2256 108),(R (R (R Z7025 u46 46) u55 55) u119 119),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u16 Z733 16),(R Z4728 u124 124),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1558 27),(R Z6270 u46 46),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7362,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,Z5057,Z1026,Z1026⟩,⟨(R u116 Z1856 116),(R Z6664 u46 46),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2804 u86 86),(R (R Z7730 u55 55) u119 119),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z331,(R Z4196 u86 86),Z331,Z331⟩,⟨(R Z1251 u86 86),(R Z5191 u124 124),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2058,(R (R Z6876 u55 55) u119 119),Z2058,Z2058⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z560,Z4500,Z560,Z560⟩,⟨Z1450,Z5990,Z1450,Z1450⟩,⟨(R u101 Z2304 101),(R (R Z7093 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3317⟩,⟨⟨(R u16 Z781 16),(R Z4773 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1597 91),(R Z6378 u46 46),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2570 116),Z7504,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R Z5085 u124 124),Z1108,Z1108⟩,⟨(R u101 Z1890 101),(R Z6725 u46 46),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u128 Z2905 128),Z7773,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z386,Z4272,Z386,Z386⟩,⟨(R Z1332 u10 10),Z5375,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R (R (R Z2140 u10 10) u44 44) u46 46),(R Z6953 u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46),(R (R (R Z2140 u10 10) u44 44) u46 46)⟩,(R u121 Z3144 121)⟩,⟨⟨Z642,Z4568,Z642,Z642⟩,⟨Z1507,Z6066,Z1507,Z1507⟩,⟨Z2380,(R (R Z7135 u55 55) u119 119),Z2380,Z2380⟩,Z3378⟩,⟨⟨(R u65 Z872 65),(R (R Z4811 u8 8) u86 86),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1653 u80 80),(R Z6469 u46 46),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2630 116),(R (R Z7537 u55 55) u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3670⟩⟩,⟨⟨⟨Z172,(R (R Z4040 u8 8) u124 124),Z172,Z172⟩,⟨(R u85 Z1177 85),Z5113,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1938 101),(R Z6800 u46 46),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2935 121),(R (R (R Z7840 u46 46) u55 55) u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4344 u86 86),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1378 91),(R Z5472 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u74 Z2162 74),Z6992,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u74 Z703 74),Z4660,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1525,Z6137,Z1525,Z1525⟩,⟨Z2429,Z7312,Z2429,Z2429⟩,Z3489⟩,⟨⟨Z924,(R Z4870 u8 8),Z924,Z924⟩,⟨Z1761,Z6536,Z1761,Z1761⟩,⟨(R (R u116 Z2697 116) u124 124),Z7644,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31403 ok31403)
