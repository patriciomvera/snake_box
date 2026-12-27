import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s39814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224751841) (lf 7231970450385677025328) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1144021519816441908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197728441) (lf 136350985551916) (lf 141300197728441) (lf 141300197728441)) (node (lf 105784551419033653416149022) (lf 8781587004781436207116) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 1135032459752079460) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 125358553464916) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 114359142055956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10134659219) (lf 3178861) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136852) (lf 7379508363183486566428) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448521) (lf 6493947543058389352456) (lf 14027448521) (lf 14027448521)) (node (lf 131407411994799) (lf 8191147086930162090010) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407194820755) (lf 954848892238331932) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064438813) (lf 105564391079976) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101255833) (lf 8190993956846249820172) (lf 15101255833) (lf 15101255833)) (node (lf 2072701) (lf 96768029491236) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597573) (lf 3547567) (lf 8781541999571487998020) (lf 1597573)) (node (lf 125906229502117) (lf 1026926277485690944) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 7084387492795500675124) (lf 1613893) (lf 1613893)) (node (lf 9371950412022486253726) (lf 6051225688587089690638) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 11342651529) (lf 3260741) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 1144052853146370172) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794255) (lf 139653010145376) (lf 1794255) (lf 1794255)) (node (lf 6913040425) (lf 120956211920916) (lf 6913040425) (lf 6913040425))) (node (node (lf 99516071190675) (lf 3309941) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149973103722518) (lf 9298059818845317169180) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1744981) (lf 140746616209416) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 1540156) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569877) (lf 963857191004717086) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 9371954888128416448552) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117015867253227672) (lf 8117261023746805940236) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224719069) (lf 8781496945983028166692) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 8707800060372300988486) (lf 4630585349)) (node (lf 11745419427) (lf 1135017066589290568) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848834) (lf 138550948364346) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101305041) (lf 8191093037137563779086) (lf 15101305041) (lf 15101305041))) (node (node (lf 11610988677) (lf 3244369) (lf 11610988677) (lf 11610988677)) (node (lf 131404458762415) (lf 6641539521041959993372) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 7231754255613330292744) (lf 15906611405) (lf 15906611405)) (node (lf 8255299691) (lf 7674737328758622568468) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 9298185919634883772444) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785941) (lf 7305703361494888349704) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 107764756545596) (lf 16712114389) (lf 16712114389))) (node (node (lf 8117414155484147122316) (lf 1008898684836642856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298010295745849426076) (lf 9371756731943835041836) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14698569883) (lf 6936714439023520940044) (lf 14698569883) (lf 14698569883)) (node (lf 70927023726687) (lf 120958090969136) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 14362894422) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528773) (lf 123158724870216) (lf 4899528773) (lf 4899528773)) (node (lf 6778806341) (lf 8117504219226196017166) (lf 6778806341) (lf 6778806341))) (node (node (lf 11879440521) (lf 3277149) (lf 11879440521) (lf 11879440521)) (node (lf 1369129474381430828) (lf 92369446043676) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966989007) (lf 9445372551661757775880) (lf 14966989007) (lf 14966989007)) (node (lf 139104127590605) (lf 90170288537626) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84122774184073) (lf 13087473688) (lf 84122774184073) (lf 84122774184073)) (node (lf 105016045559963) (lf 123155906297886) (lf 105016045559963) (lf 105016045559963)) (node (lf 1540278906820018198) (lf 8191246156226359771144) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8523849851) (lf 130855172161606) (lf 8523849851) (lf 8523849851))) (node (node (lf 999886538786652302) (lf 1135001673426501676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325103) (lf 8412670155297269645356) (lf 12819325103) (lf 12819325103)) (node (lf 139103322218709) (lf 8117360102938608271372) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023841401) (lf 130855037943876) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548869) (lf 1157564759124410592) (lf 8117459201921619902512) (lf 548869)) (node (lf 88255274414894044026257412) (lf 963872584167505978) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545776) (lf 9372080991117006307372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862871) (lf 8781641047976964751372) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 33538124849165) (lf 15436636262) (lf 33538124849165) (lf 33538124849165)) (node (lf 936859236700815496) (lf 138552693194836) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927751) (lf 130851816718356) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 7084387479601361141788) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 9445426594857286320136) (lf 15101206729) (lf 15101206729)) (node (lf 140203773255855) (lf 8191345245313766752282) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8043618172539944263818) (lf 1026927927893983260) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977629) (lf 8412616109902717845544) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101239497) (lf 81373255860236) (lf 15101239497) (lf 15101239497)) (node (lf 70926889492541) (lf 120957285662756) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597575) (lf 3227913) (lf 8707800059272789360708) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1116998270033264704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 109963242962996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 70925010329681) (lf 103363622961166) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062946280693858444) (lf 85772107743256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925315) (lf 138553766936676) (lf 1925315) (lf 1925315)) (node (lf 8121000009) (lf 7231916391796985692180) (lf 8121000009) (lf 8121000009))) (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 9298113862040845713436) (lf 1564839) (lf 1564839)) (node (lf 51132995510293) (lf 7231862342004387381256) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1802332) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230805) (lf 1035914785042776094) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138589) (lf 126455112319016) (lf 106115557138589) (lf 106115557138589)) (node (lf 1794139) (lf 1146892) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 8707755005684329529380) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 8191345275000580702288) (lf 2483200005)) (node (lf 15503515783) (lf 1008922874092453972) (lf 15503515783) (lf 15503515783)) (node (lf 127007486189767) (lf 116561118134336) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564942032) (lf 108861181181966) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961593097067773902854) (lf 3162451) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 855780697969049742) (lf 86871887822876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 8190984947447971807240) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 8781541973183208931348) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 138548935098396) (lf 12416622761) (lf 12416622761)) (node (lf 14832803989) (lf 8707655911099364409352) (lf 14832803989) (lf 14832803989)) (node (lf 16980549813) (lf 129754989428796) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 1144006673658003496) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 102266124582956) (lf 4362592303) (lf 4362592303)) (node (lf 68725718605909) (lf 8707601870102859120652) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304358985951) (lf 107764756545596) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 1026943869671735392) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528713) (lf 8486529204579442917448) (lf 4899528713) (lf 4899528713)) (node (lf 59930162274341) (lf 84672327663636) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14026907785) (lf 3211615) (lf 14026907785) (lf 14026907785)) (node (lf 106114751783081) (lf 6862963500321660567580) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 81372987424776) (lf 16040714439) (lf 16040714439)) (node (lf 1067481769849749676) (lf 108861986488346) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876937) (lf 711654512359882780) (lf 10268876937) (lf 10268876937)) (node (lf 137451705696443) (lf 139648580960286) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038103) (lf 8191291192222633558024) (lf 14967038103) (lf 14967038103)) (node (lf 8523833403) (lf 129756331606096) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140077751713934) (lf 864790093830291508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 9371900847131911159852) (lf 17114325167) (lf 17114325167)) (node (lf 8265136760400524181660) (lf 7305793435686459179020) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808577) (lf 129755660517446) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 548871) (lf 1157564758855778496) (lf 8781641067768174051376) (lf 548871)) (node (lf 99517413499043) (lf 13087752250) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620096901296) (lf 8265096203806836424750) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140202699612375) (lf 9445732841830971326476) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9740205152082650513412) (lf 3350935) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511141) (lf 16644595832) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 136353804124246) (lf 876635) (lf 876635)) (node (lf 131407143297191) (lf 7305649324896429572116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322458773) (lf 9297996768450533867548) (lf 134702322458773) (lf 134702322458773)) (node (lf 102157552558725185994768402) (lf 103363220307976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1144045712696787118) (lf 107763145932836) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 15944730714125) (lf 1116999920441557020) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 9298059825442386935848) (lf 68723570810925) (lf 68723570810925)) (node (lf 14295834777) (lf 7305577262904345001996) (lf 14295834777) (lf 14295834777)) (node (lf 114852565098911132447113276) (lf 7231916400593078714404) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3244301) (lf 8707854102468317904964) (lf 1335443)) (node (lf 1368103) (lf 963880280748900424) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 136351522422836) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585337444088922192) (lf 120955809267726) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 1155211) (lf 3457353) (lf 1155211) (lf 1155211)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634058124478226382986) (lf 138555109113976) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1621361843396968488) (lf 8117414150532183326740) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 107761266884616) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121131061) (lf 2097280) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386137229) (lf 1135014319085289502) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 139649252048936) (lf 139101174472861) (lf 139101174472861)) (node (lf 6376087579) (lf 108861046964236) (lf 6376087579) (lf 6376087579)) (node (lf 139104127525053) (lf 8707854084876131860516) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000343173) (lf 3473689) (lf 8781650099156684619868) (lf 10000343173)) (node (lf 2751782921) (lf 1117009265149542484) (lf 2751782921) (lf 2751782921)) (node (lf 127008023044231) (lf 136352327729216) (lf 127008023044231) (lf 127008023044231)) (node (lf 15504023779) (lf 8117414147233648443406) (lf 15504023779) (lf 15504023779))) (node (node (lf 13892706439) (lf 3490133) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664227982) (lf 6346436651858344083484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465167) (lf 5682236760618164142088) (lf 5436465167) (lf 5436465167)) (node (lf 68726792478821) (lf 8707800032884510294036) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642887) (lf 810731505138958360) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 7822194193255813709854) (lf 12953526425) (lf 12953526425)) (node (lf 134705007206597) (lf 7674728314962298044424) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040562678857908) (lf 120959433146436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 87421577519247) (lf 878304193461829676) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 7896107278036934131756) (lf 4228341791) (lf 4228341791)) (node (lf 68725718556701) (lf 108861046964236) (lf 68725718556701) (lf 68725718556701)) (node (lf 140204578824383) (lf 129754989428796) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 2617368583) (lf 2617368583)) (node (lf 828759099802173604) (lf 15033983072) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436416009) (lf 126457259802696) (lf 5436416009) (lf 5436416009)) (node (lf 134706081079493) (lf 8117261028144852451348) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 114358739894408) (lf 3375457) (lf 114358739894408) (lf 114358739894408)) (node (lf 11879686313) (lf 8264916049926136627228) (lf 11879686313) (lf 11879686313)) (node (lf 16040714383) (lf 7305577260705321746440) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 90170288537626) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 774704907143184412) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 94569274638376) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 8707854069482969071624) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599003) (lf 130856648556636) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235080355) (lf 963869285632622644) (lf 15235080355) (lf 15235080355)) (node (lf 35738356260913) (lf 8412724198492798189612) (lf 35738356260913) (lf 35738356260913)) (node (lf 9298167940976408625308) (lf 8781532961585907662860) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889394241) (lf 130855843250256) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 8781541995173441486908) (lf 1106053)) (node (lf 125905692598437) (lf 900825487919087680) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 9298167915131978907694) (lf 1614019) (lf 1614019)) (node (lf 8265145767599913156766) (lf 7305577264003856629774) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812916909) (lf 17046790270) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794253) (lf 126458870415456) (lf 1794253) (lf 1794253)) (node (lf 130857387475110) (lf 96766955749396) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 8412616103305648078876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14698602707) (lf 120955406614536) (lf 14698602707) (lf 14698602707)) (node (lf 1666398940121808978) (lf 129753378816036) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 51129237069837) (lf 1144021518205829148) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187765) (lf 117659019165736) (lf 106115557187765) (lf 106115557187765)) (node (lf 16711950489) (lf 9445399575458545303564) (lf 16711950489) (lf 16711950489)) (node (lf 139105067180253) (lf 8191147092427720228900) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1089541) (lf 3162383) (lf 9445732872617296904260) (lf 1089541)) (node (lf 11342766243) (lf 1026930679290298440) (lf 11342766243) (lf 11342766243)) (node (lf 8412670170696942895236) (lf 8486511182484352008250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490653) (lf 140747018862606) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1206980094170578948) (lf 3293515) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 91277957943850287122137102) (lf 136349643374616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 76974940848136) (lf 14027432077) (lf 14027432077)) (node (lf 1621361843262521384) (lf 8191237155624174780436) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 9298167905236374257692) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 122054918258696) (lf 14832804051) (lf 14832804051)) (node (lf 7852433461) (lf 120958090969136) (lf 7852433461) (lf 7852433461))) (node (node (lf 846763051944411276) (lf 878296496611885096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100905906333) (lf 95669054717996) (lf 139100905906333) (lf 139100905906333)) (node (lf 14832853147) (lf 129751768203276) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513899808129212) (lf 103365904662576) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074117765) (lf 3195163) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 1008923973604081750) (lf 2751766537) (lf 2751766537)) (node (lf 8486466154191170060422) (lf 8412670170690432434248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 8191237152325639897102) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574514024582) (lf 3424599) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35737416622121) (lf 7895963154052764991516) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449862223) (lf 7231763262812585050120) (lf 7449862223) (lf 7449862223)) (node (lf 1639378441399517228) (lf 9445723839029763080212) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 31337759285257) (lf 1008889888743620632) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 94568603549726) (lf 16711622809) (lf 16711622809)) (node (lf 9003002017000365523092) (lf 8781532959386884407304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114361) (lf 140750642741316) (lf 16712114361) (lf 16712114361))) (node (node (lf 122608365592731) (lf 1026927928967725100) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 9298059827641410191404) (lf 12953575611) (lf 12953575611)) (node (lf 12839492372788973043740) (lf 129751768203276) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153061709118423230) (lf 114362363281476) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 828759099802157192) (lf 1144037463741677664) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099008066820260036) (lf 96766955749396) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 114361021595784) (lf 3211625) (lf 114361021595784) (lf 114361021595784)) (node (lf 1482805) (lf 9371720694350722990108) (lf 1482805) (lf 1482805)) (node (lf 1513262256791076936) (lf 8707529810309797806088) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503516619794991923246) (lf 8707601877799440515098) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 98967321215016) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711868629) (lf 78074720927756) (lf 16711868629) (lf 16711868629)) (node (lf 17114816699) (lf 140752387571806) (lf 17114816699) (lf 17114816699))) (node (node (lf 29140078370853) (lf 12080734260) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421873) (lf 9371954890327439704108) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701855) (lf 8781541968785162420236) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002337) (lf 140752253354076) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 90117) (lf 141304224751809) (lf 8117450194722365145136) (lf 90117)) (node (lf 88255274414894044227608610) (lf 864793392365174842) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728433) (lf 138550008840236) (lf 141300197728433) (lf 141300197728433)) (node (lf 105785658228184424664121374) (lf 9445669791436188024844) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350157) (lf 1135032463510175844) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 9298185950421209350228) (lf 114912455598217) (lf 114912455598217)) (node (lf 1099008066820014244) (lf 120956211920916) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10403094675) (lf 3195245) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 8264952078723155656732) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101206735) (lf 6936669400828223897608) (lf 15101206735) (lf 15101206735)) (node (lf 140203773485231) (lf 8117414153830718210074) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073901723) (lf 954870333855924252) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 9298023796645367906344) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711868617) (lf 8781289767206029213708) (lf 16711868617) (lf 16711868617)) (node (lf 70926889607261) (lf 103365099356196) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1138823) (lf 3383707) (lf 9445624786226239815748) (lf 1138823)) (node (lf 125906229436549) (lf 1035933476740448320) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 102266661453876) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 3293509) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925327) (lf 126459138850916) (lf 1925327) (lf 1925327)) (node (lf 8121016393) (lf 129752305074196) (lf 8121016393) (lf 8121016393))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564857) (lf 8412670146501176623132) (lf 1564857) (lf 1564857)) (node (lf 51132995625029) (lf 90169080578056) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 1605700) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569869) (lf 963877533244899358) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 8486529186987256873000) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117010369560772760) (lf 8191048000041778364428) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224719037) (lf 8117450188125295378468) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409392645) (lf 3326223) (lf 8191345269503022563398) (lf 1409392645)) (node (lf 15503515811) (lf 1144024265844047944) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 139650460008506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248821469) (lf 9445471634152094990350) (lf 17248821469) (lf 17248821469))) (node (node (lf 11611119757) (lf 3260753) (lf 11611119757) (lf 11611119757)) (node (lf 131403519221903) (lf 7084261378811794538524) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738445) (lf 7305541231908302716936) (lf 14832738445) (lf 14832738445)) (node (lf 13355992209000642732130) (lf 8117459186528457113620) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 126454307012636) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 7674638242969750470664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114357) (lf 108864268189756) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282651824268) (lf 1026927928699289640) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808193998979228) (lf 7084387488397454164012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16846119067) (lf 7231862344203410636812) (lf 16846119067) (lf 16846119067)) (node (lf 14093889002893577404478) (lf 122057602613296) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 1135024763170685014) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 9150593976835685220424) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8781641049076476379150) (lf 7315693637) (lf 7315693637))) (node (node (lf 14026924169) (lf 3293533) (lf 14026924169) (lf 14026924169)) (node (lf 1369129474381414440) (lf 9150341751067296202780) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040730831) (lf 5682263782215928414216) (lf 16040730831) (lf 16040730831)) (node (lf 139104127590573) (lf 1261594) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893333) (lf 1134990678310223896) (lf 10268893333) (lf 10268893333)) (node (lf 138001528627387) (lf 126454441230366) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967038163) (lf 8781541966586139164680) (lf 14967038163) (lf 14967038163)) (node (lf 8389615723) (lf 140750776959046) (lf 8389615723) (lf 8389615723))) (node (node (lf 999903581552459926) (lf 11678081070) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325087) (lf 116559775957036) (lf 12819325087) (lf 12819325087)) (node (lf 139103322218653) (lf 7231970430594467725324) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841377) (lf 114362497499206) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 90119) (lf 1157564759124410560) (lf 8191246178216592326704) (lf 90119)) (node (lf 88255274414894044227608580) (lf 1008908580441292858) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231151800) (lf 102266258800686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862863) (lf 9445723834631716569100) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 1135033559263707238) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 139652204838996) (lf 745551) (lf 745551)) (node (lf 6912794663) (lf 140747421515796) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161240211) (lf 3342701) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 7379535384781250838556) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008921229322191048) (lf 90169080578056) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144045712696983758) (lf 1343524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 8043618171440365453450) (lf 10470121500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 8486403086197690269736) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711950549) (lf 6051198665889813790732) (lf 16711950549) (lf 16711950549)) (node (lf 70926889361469) (lf 122056797306916) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1204363) (lf 3326217) (lf 8781587035567761784900) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1135012668542779456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 116560312827956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 70925010313297) (lf 107761669537806) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 106507) (lf 3227975) (lf 106507) (lf 106507)) (node (lf 1062952877965025420) (lf 92369177608216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 136354877866086) (lf 1925339) (lf 1925339)) (node (lf 8120999977) (lf 7674638249566820237332) (lf 8120999977) (lf 8120999977))) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 8265105201110486532124) (lf 1564823) (lf 1564823)) (node (lf 64327672045589) (lf 8117306057544056471560) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389599349) (lf 1818718) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186381) (lf 10604339230) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472885) (lf 9150620980841263448104) (lf 139101174472885) (lf 139101174472885)) (node (lf 6376104027) (lf 96766418878476) (lf 6376104027) (lf 6376104027)) (node (lf 139104664527069) (lf 8781541981979301953572) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 8781641085360360095824) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1026937272601968724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 123158187999296) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859683) (lf 120955809267726) (lf 1859683) (lf 1859683))) (node (node (lf 9961593105863866925062) (lf 3375445) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071961176731410598) (lf 9150296715071022415900) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465223) (lf 8781280757807751200776) (lf 5436465223) (lf 5436465223)) (node (lf 16040943843) (lf 9445624759837960749076) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3309953) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 139648446742556) (lf 12416622745) (lf 12416622745)) (node (lf 16443416773) (lf 7231970428395444469768) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 130854501072956) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882882575) (lf 1144021519011135528) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592287) (lf 9371783753541599313964) (lf 4362592287) (lf 4362592287)) (node (lf 68725987057749) (lf 96766418878476) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358887647) (lf 108864268189756) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 15033171979) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416069) (lf 125357748158536) (lf 5436416069) (lf 5436416069)) (node (lf 130307497681093) (lf 6051225691885624573972) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14027202701) (lf 3277151) (lf 14027202701) (lf 14027202701)) (node (lf 11879702697) (lf 7084324429206577840156) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 6493920521460625080328) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930401964) (lf 114359544709146) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12416393365) (lf 878288799225069596) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261210) (lf 7822194198753371848744) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430036119) (lf 8707800026287440527368) (lf 14430036119) (lf 14430036119)) (node (lf 8255266875) (lf 140751448047696) (lf 8255266875) (lf 8255266875))) (node (node (lf 1335331) (lf 878307492533633076) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 8265105209906579554348) (lf 17114325151) (lf 17114325151)) (node (lf 9298167940976811344028) (lf 7674728317161321299980) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023611969) (lf 140750776959046) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 286739) (lf 1157563659344150720) (lf 8781650074967428808752) (lf 286739)) (node (lf 125905692565667) (lf 1135009370007896122) (lf 125905692565667) (lf 125905692565667)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 140202699612319) (lf 9445804899425009385484) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9740205152083657170950) (lf 3375425) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318390243469) (lf 16912572540) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328519692063621130) (lf 139652339056726) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 130857387704518) (lf 8117306064141126238228) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 29139004497941) (lf 3309935) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163456660) (lf 105563585773596) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430150867) (lf 107761266884616) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712428351662) (lf 108862657576996) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537051025429) (lf 1134992877333479452) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 8265096200508301541416) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711852185) (lf 7674512144379207122956) (lf 16711852185) (lf 16711852185)) (node (lf 141304224768237) (lf 7305703376888051138596) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1597587) (lf 3260685) (lf 8781641078763290329156) (lf 1597587)) (node (lf 3154452519) (lf 1008916274136809483) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 139650057355316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585337444088905808) (lf 122055320911886) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 1171595) (lf 3162443) (lf 1171595) (lf 1171595)) (node (lf 61027123585039) (lf 116558433779736) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027432133) (lf 139654620758136) (lf 14027432133) (lf 14027432133)) (node (lf 1621351947657871400) (lf 7305793440084505690132) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 8412724189696705167388) (lf 4362543157) (lf 4362543157)) (node (lf 12544308438262509879316) (lf 108860778528776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 107763951239216) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572181645) (lf 1144001176099864606) (lf 121506572181645) (lf 121506572181645)) (node (lf 103915996946589) (lf 9298275998224501112872) (lf 103915996946589) (lf 103915996946589)) (node (lf 14967087323) (lf 114358605185036) (lf 14967087323) (lf 14967087323)) (node (lf 9445872513900345131228) (lf 8781641061171104284708) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 8781713149551467921500) (lf 11074084997)) (node (lf 26940786647049) (lf 1135023663659057236) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489772093634) (lf 138551351017536) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772459235) (lf 7305793436785970806798) (lf 15772459235) (lf 15772459235))) (node (node (lf 11745353871) (lf 3539285) (lf 11745353871) (lf 11745353871)) (node (lf 1450033) (lf 6862945485923151052828) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 78074452492296) (lf 6375989319) (lf 6375989319)) (node (lf 68726792429613) (lf 8781587009179482718228) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7895918115861830975622) (lf 864774700667502616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 7895981169550786134046) (lf 16711688377) (lf 16711688377)) (node (lf 121510330671253) (lf 8117450172732132589576) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 122058944790596) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076311) (lf 864785695783780396) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 8265042159511796252716) (lf 8523341883) (lf 8523341883)) (node (lf 12839492374438441861204) (lf 114358605185036) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140203773386943) (lf 130854501072956) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764852231) (lf 3326257) (lf 4764852231) (lf 4764852231)) (node (lf 792726454291169416) (lf 1117015862219309152) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12101424440460528091144) (lf 9150620998433449492552) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 134706081079461) (lf 9445426601454356086804) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 936845489046913160) (lf 3490145) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 12953460909) (lf 8412490002516081475612) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 61030076833839) (lf 6493992588950267789338) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 32437673631771) (lf 783712106397941788) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026805) (lf 9150359772062875484200) (lf 35738222026805) (lf 35738222026805)) (node (lf 999917328870719638) (lf 8781641045777941495816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 140752253354076) (lf 16980598971) (lf 16980598971))) (node (node (lf 124255955353763) (lf 1008905281906409524) (lf 124255955353763) (lf 124255955353763)) (node (lf 70922862567473) (lf 8486511174787770613804) (lf 70922862567473) (lf 70922862567473)) (node (lf 1826911) (lf 9445615748240659480588) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 122060555403356) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7674737355146901635140) (lf 1138821)) (node (lf 125906229469349) (lf 954868683447631936) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 126455514972206) (lf 1630403) (lf 1630403)) (node (lf 9371954918371161194654) (lf 7674512145478718750734) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 10268778629) (lf 3178821) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577741) (lf 17047249022) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925325) (lf 9298194964217533874272) (lf 1925325) (lf 1925325)) (node (lf 1071983720075411622) (lf 107762072190996) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675319459988) (lf 8486403079600620503068) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14430134419) (lf 122054918258696) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 130852890460196) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 810734803673841694) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187757) (lf 123156577386536) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711753881) (lf 84671790792716) (lf 16711753881) (lf 16711753881)) (node (lf 139105067180221) (lf 8707655926492527198244) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3211535) (lf 9445804930211334963268) (lf 872488965)) (node (lf 11745435815) (lf 1035937874786959432) (lf 11745435815) (lf 11745435815)) (node (lf 8412670172895966150788) (lf 123157785346106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321425) (lf 90169483231246) (lf 15101321425) (lf 15101321425))) (node (node (lf 1206988890263601156) (lf 3342667) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524477583) (lf 138548666662936) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 6051162634893771505672) (lf 14832738501) (lf 14832738501)) (node (lf 1925227) (lf 8707745989688981749780) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 9371954881531346681884) (lf 4362543145) (lf 4362543145)) (node (lf 14295916741) (lf 129751499767816) (lf 14295916741) (lf 14295916741)) (node (lf 112434676557187076642734132) (lf 122057602613296) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 990878240020267148) (lf 810740301231980584) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7084401006900703232156) (lf 6862999537914772619308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14967070931) (lf 130851279847436) (lf 14967070931) (lf 14967070931)) (node (lf 9335178535360133824700) (lf 107763951239216) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3326235) (lf 13221601413) (lf 13221601413)) (node (lf 3288670217) (lf 1008923977362178134) (lf 3288670217) (lf 3288670217)) (node (lf 8486466157489704943750) (lf 116561655005256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 8781532962685419290638) (lf 15772442787) (lf 15772442787))) (node (node (lf 9597722761) (lf 3178845) (lf 9597722761) (lf 9597722761)) (node (lf 35737416605737) (lf 8264898035527627112476) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989263) (lf 8117206978352254140424) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845590572) (lf 8781650059574266019860) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1261038683667218452) (lf 1026904287253135384) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9150449853405299277976) (lf 9371720695450234617886) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1761367) (lf 9445615746041636225032) (lf 1761367) (lf 1761367)) (node (lf 17249018041) (lf 120959567364166) (lf 17249018041) (lf 17249018041))) (node (node (lf 122606218043535) (lf 11543863340) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 12839492374438441811996) (lf 130851279847436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153061708313116862) (lf 120959433146436) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 1035953271707844708) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 139651399532616) (lf 14027399367) (lf 14027399367)) (node (lf 1099008066820260004) (lf 103364025614356) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 95667980976156) (lf 33538661720085) (lf 33538661720085)) (node (lf 184723389923400) (lf 8781316786604770230280) (lf 184723389923400) (lf 184723389923400)) (node (lf 13503584176538449985582) (lf 96767358402586) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 102815008792731) (lf 864776899690758172) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 102265856147496) (lf 33539064504365) (lf 33539064504365)) (node (lf 14430150809) (lf 78074720927756) (lf 14430150809) (lf 14430150809)) (node (lf 16846250171) (lf 130857722298476) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528357437477) (lf 13087703092) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744829) (lf 9150611975841031946284) (lf 141300197744829) (lf 141300197744829)) (node (lf 69825364451359) (lf 9445624755439914237964) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304359002305) (lf 140752387571806) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155653) (lf 141304224555201) (lf 8191237171017337569328) (lf 155653)) (node (lf 88255274378863047984037892) (lf 878307492936286266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695665) (lf 139649520484396) (lf 141300197695665) (lf 141300197695665)) (node (lf 105785658228184424395685918) (lf 8191345237617185357836) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 59927477755949) (lf 1144039662764933220) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490495625) (lf 126458065109076) (lf 13490495625) (lf 13490495625)) (node (lf 1892455) (lf 122055723565076) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 98966515908636) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 7231817306008113594376) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452495) (lf 8117450182627737239578) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6862900449933387776138) (lf 1008892087766876188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 9371810772940340330536) (lf 68723570860061) (lf 68723570860061)) (node (lf 14430052505) (lf 9445372553860781031436) (lf 14430052505) (lf 14430052505)) (node (lf 68727732019293) (lf 107763145932836) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1204359) (lf 3178761) (lf 8117504248913009967172) (lf 1204359)) (node (lf 6641602578041397330052) (lf 12886040640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940565910847266882) (lf 9297996781644673400884) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 53332690051153) (lf 1163278) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 13490266249) (lf 3342661) (lf 13490266249) (lf 13490266249)) (node (lf 846773498580074636) (lf 6346382606463792283672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695883) (lf 9150621013826612281444) (lf 1695883) (lf 1695883)) (node (lf 8121016361) (lf 130851816718356) (lf 8121016361) (lf 8121016361))) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 116558702215196) (lf 1515687) (lf 1515687)) (node (lf 46734814781461) (lf 6493992579054663139336) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 1622086) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 1008893187278503966) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 125355600674856) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117015867253129368) (lf 9445426597056309575692) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224653533) (lf 8191237164420267802660) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483134469) (lf 3391763) (lf 8707854103567829532742) (lf 2483134469)) (node (lf 11745419399) (lf 1144024269602144328) (lf 11745419399) (lf 11745419399)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 103363622961166) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046286980775231620) (lf 3293521) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 7895918118056491204636) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 7674476113383164837896) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 8191246162823429537812) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 9150620974244193681436) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 8117360100739585015816) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 120958896275516) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 11275427880) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7822257251347178405932) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 7305649320498383061004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889002893577273406) (lf 129754184122416) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 1144031962425442390) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416071) (lf 9298167929425630068808) (lf 5436416071) (lf 5436416071)) (node (lf 7315693605) (lf 8781650056275731136526) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027202703) (lf 3342685) (lf 14027202703) (lf 14027202703)) (node (lf 106114751783085) (lf 9297915703657241051164) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448463) (lf 81372987424776) (lf 14027448463) (lf 14027448463)) (node (lf 1135037413930598604) (lf 103364428267546) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893321) (lf 1143997877564981272) (lf 10268893321) (lf 10268893321)) (node (lf 138001394393243) (lf 136350046027806) (lf 138001394393243) (lf 138001394393243)) (node (lf 14430134471) (lf 9445624753240890982408) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 120960238452816) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459918) (lf 13087653934) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325179) (lf 9150539918246993887276) (lf 17114325179) (lf 17114325179)) (node (lf 139103053717661) (lf 8117414146134136815628) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841345) (lf 120959567364166) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 8117504237917893689392) (lf 155655)) (node (lf 99517145063587) (lf 1026927929907249210) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231151792) (lf 105564793733166) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025097375) (lf 8707863078881247084556) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 9740061028098481635332) (lf 3522875) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 1144040762276560998) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 123159664394326) (lf 876623) (lf 876623)) (node (lf 131407143526599) (lf 6493992585651732906004) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 945840594210685075) (lf 3162479) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 134702859460773) (lf 8264979100320919928860) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1114120) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 96768029491236) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043618172539877081226) (lf 13087506460) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221912093) (lf 109962437656616) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101239449) (lf 6936642381429482881036) (lf 15101239449) (lf 15101239449)) (node (lf 68726792364093) (lf 129753378816036) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335435) (lf 3178765) (lf 9445669822222513602628) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1144019867797536832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 123157382692916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12987084341976450695248) (lf 108861181181966) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 122891) (lf 3293511) (lf 122891) (lf 122891)) (node (lf 1062952877763625100) (lf 7379508360984463310872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794187) (lf 138553901154406) (lf 1794187) (lf 1794187)) (node (lf 6778593321) (lf 8707655917696434176020) (lf 6778593321) (lf 6778593321))) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1368215) (lf 117658213859356) (lf 1368215) (lf 1368215)) (node (lf 64327135043605) (lf 96766150443016) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131109) (lf 1933420) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 13087522846) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557073053) (lf 136350717116456) (lf 106115557073053) (lf 106115557073053)) (node (lf 6241869851) (lf 103363488743436) (lf 6241869851) (lf 6241869851)) (node (lf 139104664527037) (lf 8707800041680603316260) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 9445723872015111913552) (lf 4630814725)) (node (lf 1384489) (lf 14228217940) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 125357211287616) (lf 127007083520135) (lf 127007083520135)) (node (lf 6913040483) (lf 122055320911886) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593105864873598986) (lf 3391829) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071953480082833550) (lf 9297870667660967264284) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376005711) (lf 9445363544462503018504) (lf 6376005711) (lf 6376005711)) (node (lf 16846282987) (lf 8117504222524730900500) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 756688309610414104) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 9298275991627431346204) (lf 16711622837) (lf 16711622837)) (node (lf 14295802005) (lf 8117414143935113560072) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 108864805060676) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030431759) (lf 810742500255236140) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 53332555767837) (lf 103363488743436) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358887615) (lf 114361826410556) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222793) (lf 15033524320) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 9150611991234194735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497681061) (lf 6936669407425293664276) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14027202697) (lf 3318163) (lf 14027202697) (lf 14027202697)) (node (lf 12953460911) (lf 7379472334386467536924) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 6936642379230459625480) (lf 16040845519) (lf 16040845519)) (node (lf 9298226494919463764140) (lf 120956614574106) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416393353) (lf 756690508633669660) (lf 12416393353) (lf 12416393353)) (node (lf 137451571470490) (lf 8264916056523206393896) (lf 137451571470490) (lf 137451571470490)) (node (lf 122609976631495) (lf 9445669789237164769288) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114833147) (lf 122060555403356) (lf 17114833147) (lf 17114833147))) (node (node (lf 11208532131) (lf 900818890849321012) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751483038) (lf 8412679162496524402732) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9298167940976811278492) (lf 8117450174931155845132) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889590881) (lf 120960238452816) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 7305793462074738245692) (lf 548883)) (node (lf 125906229436579) (lf 1135014320964337722) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 9298113871936450363438) (lf 581699) (lf 581699)) (node (lf 140202699579551) (lf 81373390077966) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9740205152083657170948) (lf 3408193) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304007577765) (lf 16913031292) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695949) (lf 125359358771296) (lf 1695949) (lf 1695949)) (node (lf 130857387704486) (lf 8707601874500905631764) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 46731190542357) (lf 3342703) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675520925860) (lf 7822320292945868685340) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698586323) (lf 108860778528776) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 120957285662756) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069845) (lf 1135014318951071772) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 116559507521576) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711950537) (lf 8117234002149041668108) (lf 16711950537) (lf 16711950537)) (node (lf 141304224768221) (lf 7674638258362913259556) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597603) (lf 3293453) (lf 9445723865418042146884) (lf 1597603)) (node (lf 6912548903) (lf 1008916277022687304) (lf 6912548903) (lf 6912548903)) (node (lf 7822338331541218279556) (lf 109963645616186) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321437) (lf 129751902421006) (lf 15101321437) (lf 15101321437))) (node (node (lf 1269899) (lf 3195211) (lf 1269899) (lf 1269899)) (node (lf 11142112670088899641358) (lf 123155503644696) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832771277) (lf 139654889193596) (lf 14832771277) (lf 14832771277)) (node (lf 13282196221107966115880) (lf 7674728321559367811092) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 123155772080156) (lf 3825639465) (lf 3825639465)) (node (lf 12544308434414017740820) (lf 114358336749576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 108863462883376) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730837) (lf 1144001175226966046) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905971885) (lf 9372062974519473537064) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832853203) (lf 120955675049996) (lf 14832853203) (lf 14832853203)) (node (lf 9445872513900345131196) (lf 9445723847825856102436) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 9445795936206219739228) (lf 13221568645)) (node (lf 3288670245) (lf 1144030862913814612) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 139650862661696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 7674728318260832927758) (lf 15369789603) (lf 15369789603))) (node (node (lf 13892837519) (lf 3359063) (lf 13892837519) (lf 13892837519)) (node (lf 26941189365801) (lf 7379454319987958022172) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 78074452492296) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399517284) (lf 9445669795834234535956) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1253401) (lf 900803497686532120) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 8264916051025648255006) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206549) (lf 8191237149027105013768) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693423836756607032) (lf 129755526299716) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 105014032031887) (lf 878307491996762156) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 8412616112101741101100) (lf 4228243487) (lf 4228243487)) (node (lf 12839366271999406669852) (lf 120955675049996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153061709118554334) (lf 140750105870396) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 1135030260728823904) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614661) (lf 9371981927318366765128) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497435301) (lf 90169885884436) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 114361021612172) (lf 3514795) (lf 114361021612172) (lf 114361021612172)) (node (lf 12953460905) (lf 94568469331996) (lf 12953460905) (lf 12953460905)) (node (lf 53331750412361) (lf 8117233999950018412552) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291503) (lf 6936714446720102334490) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590831888008332066826) (lf 810733704162213916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026797) (lf 9297933724652820332584) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101255893) (lf 9445723832432693313544) (lf 15101255893) (lf 15101255893)) (node (lf 17114816747) (lf 129757271130206) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 1026919680415924276) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 123156845821996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69825498701911) (lf 8117459182130410602508) (lf 69825498701911) (lf 69825498701911)) (node (lf 14167680482238421270592) (lf 129757136912476) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8117459212916736180292) (lf 1204357)) (node (lf 125905424130181) (lf 963875882702389312) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 9371954918371161129118) (lf 8191020979543525720078) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 92919001325701) (lf 3195205) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460010125) (lf 1135043454868357240) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679499) (lf 136354475212896) (lf 1679499) (lf 1679499)) (node (lf 8121016421) (lf 108861583835156) (lf 8121016421) (lf 8121016421))) (node (node (lf 83418980840616371454885892) (lf 3539315) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466967) (lf 109961632350236) (lf 466967) (lf 466967)) (node (lf 14698569875) (lf 129751499767816) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 140748495257636) (lf 2007267) (lf 2007267))) (node (node (lf 33537050976269) (lf 864777999202385950) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 9150593959243499175976) (lf 106115557187741) (lf 106115557187741)) (node (lf 1117015867253227720) (lf 6936669403027247153164) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139105067049149) (lf 7231970443788607258660) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 8117504250012521594950) (lf 1409359877)) (node (lf 11342766215) (lf 13422911560) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 126456320278586) (lf 1630279) (lf 1630279)) (node (lf 17248821471) (lf 6936714440123032567822) (lf 17248821471) (lf 17248821471))) (node (node (lf 1206988891270258698) (lf 3178833) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 131403519221927) (lf 139648178307096) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 76974940848136) (lf 15906480325) (lf 15906480325)) (node (lf 7449976939) (lf 8781532965983954173972) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838675991) (lf 3506557) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 125354795368476) (lf 4362543129) (lf 4362543129)) (node (lf 14295916693) (lf 130851011411976) (lf 14295916693) (lf 14295916693)) (node (lf 16980582645) (lf 129754184122416) (lf 16980582645) (lf 16980582645))) (node (node (lf 990895282651873428) (lf 878300894658461736) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808194401697964) (lf 7084360466799689891884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16846151899) (lf 140746884644876) (lf 16846151899) (lf 16846151899)) (node (lf 9445872510601273245884) (lf 108863462883376) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 3825541129) (lf 1035945571368353878) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 9298113886230101524552) (lf 1646665) (lf 1646665)) (node (lf 8634112179769926238370) (lf 9445615749340171108366) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879440525) (lf 3195229) (lf 11879440525) (lf 11879440525)) (node (lf 11215908654132681343016) (lf 8412471988117571960860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731087) (lf 8190993954647226564616) (lf 7449731087) (lf 7449731087)) (node (lf 1639378441399468076) (lf 9445732846229017837588) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10330428896601853558792) (lf 1035911486507892760) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1414197357364871227) (lf 109961766567966) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1540282755446358086) (lf 7674737322161552801800) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 140754200461496) (lf 122059079008326) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 122608365592719) (lf 13087637548) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 7896161321232462676012) (lf 12953575583) (lf 12953575583)) (node (lf 139103322218715) (lf 140746884644876) (lf 139103322218715) (lf 139103322218715)) (node (lf 1148555359906676926) (lf 122058944790596) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350181) (lf 15301959780) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 8412724220483030745172) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062975421309026468) (lf 107762072190996) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299797) (lf 6862999529118679597084) (lf 64325524299797) (lf 64325524299797)) (node (lf 184724396580942) (lf 9445399573259522048008) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 108861986488346) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 120407194837147) (lf 900805696709787676) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 9297996775047603634216) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101255881) (lf 7231763265011608305676) (lf 15101255881) (lf 15101255881)) (node (lf 16846119099) (lf 140753327095916) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894308389) (lf 1135006071473012788) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744817) (lf 9298185928430976794668) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825364418591) (lf 8117504218126684389388) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358969537) (lf 130857722298476) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 286725) (lf 141303956119745) (lf 8707746005082144538672) (lf 286725)) (node (lf 88255274414891845003001860) (lf 900822189384204346) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118384) (lf 9298276000423524368428) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202833862875) (lf 8707854071681992327180) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 15436177510) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399305) (lf 136353669906516) (lf 14027399305) (lf 14027399305)) (node (lf 6913024071) (lf 129752305074196) (lf 6913024071) (lf 6913024071))) (node (node (lf 10403111059) (lf 3260781) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 9297969746852769595420) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206733) (lf 8191047997842755108872) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452463) (lf 9445615755937240875034) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043492070650799079562) (lf 1008913529384468508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 8265042157312772997160) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711868569) (lf 5682263784414951669772) (lf 16711868569) (lf 16711868569)) (node (lf 70926889492573) (lf 108862657576996) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1335431) (lf 3211529) (lf 8191291225207982391364) (lf 1335431)) (node (lf 8412526040113757855906) (lf 13087801408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953868501719538221060) (lf 8265042163909842763828) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 70925010329693) (lf 96766553096206) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025444) (lf 7379400274593406222360) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794243) (lf 136354743648356) (lf 1794243) (lf 1794243)) (node (lf 6912811049) (lf 140747421515796) (lf 6912811049) (lf 6912811049))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515671) (lf 9150539909450900865052) (lf 1515671) (lf 1515671)) (node (lf 64327672045637) (lf 6936714436824497684488) (lf 64327672045637) (lf 64327672045637)) (node (lf 137455329886418) (lf 1704016) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 103914386186389) (lf 1008913529518686238) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138605) (lf 9150611973642008690728) (lf 106115557138605) (lf 106115557138605)) (node (lf 1117015867118911640) (lf 90169349013516) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224653501) (lf 9445615761434799013924) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3195157) (lf 8781641079862801956934) (lf 4630618117)) (node (lf 15503581351) (lf 963886877818667092) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 109964048269376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248821457) (lf 107761669537806) (lf 17248821457) (lf 17248821457))) (node (node (lf 1171471) (lf 3342673) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 8264852999531353325596) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898083468) (lf 8117197971152999383048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726115) (lf 8707754996888236507156) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3441023) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 136349911810076) (lf 12953526453) (lf 12953526453)) (node (lf 16443482325) (lf 8191147077034557440008) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 122058407919676) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915351) (lf 13087604776) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592315) (lf 8412553061706957799468) (lf 4362592315) (lf 4362592315)) (node (lf 1810525) (lf 8117306059743079727116) (lf 1810525) (lf 1810525)) (node (lf 141304358985967) (lf 140749300564016) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1006706695) (lf 3440943) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 1144031966183538774) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453641) (lf 9371954905720602493000) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 9445732842930482954254) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879424137) (lf 3162463) (lf 11879424137) (lf 11879424137)) (node (lf 11879702701) (lf 6641602571436743295004) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 6051198663690790535176) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413930598572) (lf 107762474844186) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715094446217) (lf 1144021517937393688) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222637210) (lf 138549069316126) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038151) (lf 8117504215927661133832) (lf 14967038151) (lf 14967038151)) (node (lf 8523833435) (lf 122059750096976) (lf 8523833435) (lf 8523833435))) (node (node (lf 999903581552427150) (lf 878304193998700596) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819226783) (lf 9298113870836938735660) (lf 12819226783) (lf 12819226783)) (node (lf 9298167940976811344076) (lf 8781496932788888633356) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023808609) (lf 122059079008326) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 286727) (lf 1157564759124213952) (lf 8707854091473201627184) (lf 286727)) (node (lf 125905424130211) (lf 12483387450) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231119024) (lf 109962840309806) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140202833862815) (lf 8781650055176219508748) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 9740205143286557491204) (lf 3309885) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59927477723149) (lf 16644137080) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 126458199326806) (lf 647179) (lf 647179)) (node (lf 127008828350631) (lf 7231862348601457147924) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3260783) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 102265050841116) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 96766150443016) (lf 5839167571) (lf 5839167571)) (node (lf 1076488969238724782) (lf 103365099356196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 9150485872852442087464) (lf 33538661785629) (lf 33538661785629)) (node (lf 16711852233) (lf 7231790286609372577804) (lf 16711852233) (lf 16711852233)) (node (lf 114852675792889672658288700) (lf 130852890460196) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3195149) (lf 8191345268403510935620) (lf 1597579)) (node (lf 8412526040113757855876) (lf 954873081494143048) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125908377215173) (lf 126455917625396) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585337444088922204) (lf 114358739402766) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 221195) (lf 3342663) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 139653412798566) (lf 1925259) (lf 1925259)) (node (lf 8120770601) (lf 7231970434992514236436) (lf 8120770601) (lf 8120770601))) (node (node (lf 7822122132367603810436) (lf 3506553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 104465954029718) (lf 9150548916650155622428) (lf 104465954029718) (lf 104465954029718)) (node (lf 12544308438262509879364) (lf 103363220307976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131093) (lf 1949806) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730843) (lf 1134993976845107230) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 138549740404776) (lf 139101174472877) (lf 139101174472877)) (node (lf 8255168603) (lf 107761535320076) (lf 8255168603) (lf 8255168603)) (node (lf 139104664395965) (lf 8191345250811324891172) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 8781650092559614853200) (lf 9463472261)) (node (lf 22542605918217) (lf 14228676692) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023109831) (lf 126456722931776) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181492323) (lf 8117360104038119899150) (lf 7181492323) (lf 7181492323))) (node (node (lf 10671480967) (lf 3424597) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731410574) (lf 9371657643955939688476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449747535) (lf 5460875831733246869512) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 8191291198819703324692) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 774702708119928856) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 92369580261406) (lf 12953526441) (lf 12953526441)) (node (lf 16443416725) (lf 7305793433487435923464) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 114362363281476) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777399830) (lf 878300894926897196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341807) (lf 9371810775139363586092) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057693) (lf 107761535320076) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204578824415) (lf 122058407919676) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543626759) (lf 3244337) (lf 1543626759) (lf 1543626759)) (node (lf 6789194545579406164104) (lf 15033172035) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899512329) (lf 9298185943824139583560) (lf 4899512329) (lf 4899512329)) (node (lf 125909316706469) (lf 7231817312605183361044) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 96766553849992) (lf 3342687) (lf 96766553849992) (lf 96766553849992)) (node (lf 106114751766697) (lf 7822194192156302082076) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966972559) (lf 7231790284410349322248) (lf 14966972559) (lf 14966972559)) (node (lf 1135037413527748780) (lf 129752707727386) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 828746454143238280) (lf 878294296783290396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 137451705688218) (lf 8412490009113151242280) (lf 137451705688218) (lf 137451705688218)) (node (lf 118211661586583) (lf 8191345235418162102280) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 129757136912476) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235063971) (lf 954862086377865268) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 9298154428528259072156) (lf 8191237151226128269324) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590849) (lf 122059750096976) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 8781532987974186729532) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 1144016569262653498) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 9371954918371161194702) (lf 6051198666989325418510) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10268778631) (lf 3440961) (lf 10268778631) (lf 10268778631)) (node (lf 103915728511117) (lf 17046683659) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679555) (lf 9298185957018279116896) (lf 1679555) (lf 1679555)) (node (lf 127008761233574) (lf 8781388850795878055956) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675520925844) (lf 8265042150715703230492) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14295916691) (lf 114358336749576) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 122056797306916) (lf 958547) (lf 958547))) (node (node (lf 33537051025421) (lf 1144000076588236828) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899516968988) (lf 9298113868637915480104) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101141145) (lf 8781316788803793485836) (lf 15101141145) (lf 15101141145)) (node (lf 141304224768189) (lf 8117360116132747804708) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 8781650085962545086532) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 1026930675532202056) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 116560715481146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212113) (lf 130851414065166) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 126454038577176) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15906513101) (lf 5460866824533992112136) (lf 15906513101) (lf 15906513101)) (node (lf 1621361843396739112) (lf 8117450179329202356244) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 9150593952646429409308) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262509764628) (lf 120955406614536) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852564565) (lf 114361021104176) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730829) (lf 1144021518340046878) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971869) (lf 9372080988917983051816) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846135515) (lf 122055186694156) (lf 16846135515) (lf 16846135515)) (node (lf 9445872513900345000124) (lf 9445732855025110859812) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3162395) (lf 8781713150650979549278) (lf 10000375941)) (node (lf 31338833158153) (lf 1144030866671910996) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486430125394151096454) (lf 8265096218100487585864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772475619) (lf 8117450176030667472910) (lf 15772475619) (lf 15772475619))) (node (node (lf 13892968591) (lf 3408215) (lf 13892968591) (lf 13892968591)) (node (lf 35737416622125) (lf 7822176177757792567324) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302181903) (lf 6936615357632695353352) (lf 5302181903) (lf 5302181903)) (node (lf 1639370194860933164) (lf 8781641052375011262484) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13745439023113) (lf 963853892469833752) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 8412490003615593103390) (lf 16711622825) (lf 16711622825)) (node (lf 134704470204565) (lf 8707745983091911983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018101) (lf 130855037943876) (lf 17249018101) (lf 17249018101))) (node (node (lf 122606218076303) (lf 1008900883859898412) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 109962706092076) (lf 8523341855) (lf 8523341855)) (node (lf 12839492374438441861148) (lf 122055186694156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153061709118554302) (lf 108864805060676) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 828759099802173576) (lf 1144037459983581280) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512069) (lf 136352864600136) (lf 13490512069) (lf 13490512069)) (node (lf 134705543946405) (lf 1212436) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 114361021612168) (lf 3539297) (lf 114361021612168) (lf 114361021612168)) (node (lf 864788446912544936) (lf 9297933718055750565916) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1513262256791076936) (lf 8191020976244990836744) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13503584176538450182222) (lf 7231862351899992031258) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 85232590957989897477251082) (lf 837755301926486044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026781) (lf 95668786282536) (lf 35738222026781) (lf 35738222026781)) (node (lf 14430150857) (lf 9445732839631948070920) (lf 14430150857) (lf 14430150857)) (node (lf 17114816731) (lf 130856782774366) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528088969251) (lf 1026927929504596020) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806492703664705601592) (lf 9298167914032467279916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332690001951) (lf 8191246158425383026700) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304359002361) (lf 130856648556636) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8191246189211708604484) (lf 1335429)) (node (lf 99517413499013) (lf 1008911878976176192) (lf 99517413499013) (lf 99517413499013)) (node (lf 1859779) (lf 138550143057966) (lf 1859779) (lf 1859779)) (node (lf 9371954918370892693662) (lf 8781316789903305113614) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 110511187370117) (lf 3227973) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 1144050654123114616) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695939) (lf 138553498501216) (lf 1695939) (lf 1695939)) (node (lf 6913040457) (lf 114359142055956) (lf 6913040457) (lf 6913040457))) (node (node (lf 83418980840616371656237060) (lf 3195253) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516119) (lf 9150485866255372320796) (lf 516119) (lf 516119)) (node (lf 8043744303020015894674) (lf 130851011411976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 1441840) (lf 2007251) (lf 2007251))) (node (node (lf 51129237020685) (lf 954849991749959710) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 9298167911833444024360) (lf 139101174472891) (lf 139101174472891)) (node (lf 1008923978503880856) (lf 7231817308207136849932) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224719085) (lf 8117414159328276348964) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3260687) (lf 8191291226307494019142) (lf 2483101701)) (node (lf 15503532199) (lf 13423370312) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 136351925076026) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490641) (lf 7231862345302922264590) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887652997285959254020) (lf 3211601) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015240155279) (lf 6198817663272125448220) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 6493884492663606050824) (lf 13758931085) (lf 13758931085)) (node (lf 8255283307) (lf 9445615752638705991700) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 9150611967044938924060) (lf 8120705081) (lf 8120705081)) (node (lf 121510330785989) (lf 7231916385199915925512) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 130853695766576) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873420) (lf 864783496760524840) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401632412) (lf 98967589650476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 14967070875) (lf 90169349013516) (lf 14967070875) (lf 14967070875)) (node (lf 2089087) (lf 114361021104176) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 89462576903014139050622984) (lf 14362435670) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120453701) (lf 9371909869724328706120) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 8117459183229922230286) (lf 1876069) (lf 1876069))) (node (node (lf 14026924173) (lf 3244381) (lf 14026924173) (lf 14026924173)) (node (lf 1369121227842879528) (lf 8486258964412544385052) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14027448519) (lf 8781289765007005958152) (lf 14027448519) (lf 14027448519)) (node (lf 139104127639781) (lf 9445804903823055896596) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1261038683667218440) (lf 10201686040) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11585104751533025091610) (lf 116558836432926) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1540282755446358038) (lf 8117459179931387346952) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2056315) (lf 129755660517446) (lf 2056315) (lf 2056315))) (node (node (lf 855771350710796430) (lf 1116987274916986924) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 8265096202707324796972) (lf 17114341567) (lf 17114341567)) (node (lf 139103053766813) (lf 7231916387398939181068) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 129755526299716) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 15302418532) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 123159530176596) (lf 13490512009) (lf 13490512009)) (node (lf 1099004218327990436) (lf 108861583835156) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10109185061857406386195) (lf 3539307) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 11363716799950966136868) (lf 7084360458003596869660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 184724396580936) (lf 84671522357256) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773485287) (lf 7305703371390492999706) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 102815008776339) (lf 900827138327379996) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 8265006128515753967656) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711950551) (lf 8117206980551277395980) (lf 16711950551) (lf 16711950551)) (node (lf 9372081034554964132026) (lf 140753461313646) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894341157) (lf 1144013270727770164) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 126455380754476) (lf 106115557171377) (lf 106115557171377)) (node (lf 105785658228184424664186958) (lf 8191291194421656813580) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358772929) (lf 140753327095916) (lf 141304358772929) (lf 141304358772929)))))))
set_option maxRecDepth 524288 in
private def p39814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1938323138a0cd425280b50166285c50e8a3b92c625643f5896514631db487487d8943b0c8c19a8a1d149928be1e38320943b04f405a850f0e72045c0ae884d109e208c40e88d510ee233483683010a660dc41b9862706ce282a50bca1b143e254c2878739022e04f40ae884d109e208c40e88d5119a41b43138532940f257442749ff94aa1ce408b885293fb0c9419187d70e421a524d7c1e90ab6271451e86a7094a008c0178455064a26ba4f8c6510d2d26be54386970ca21ab453e499f912a257649c887692af19040784955816a02cc0ef49518ef21f62341c33504b209448418302859f208c43f832083d32714252849d005e00ac011801b059e1d741ac834d03d2162c2bf8595026610d452389f112ae115451880a90663045c88141e983d2160c52f41e9859e1d741988359138a008c00d80a90d061d741a68359064e0c8c24e80b5016600bc015801b0266167c21a895113e629244ac8a35022e04ec0458cef03d226924a8c75d06b2167c1a68353064e0c8c05a80b312aa25744f489510fd604ec4ff90db1335257600d849d005e10d4015875d069a0d640998353064e0c8c05a80b312ba286c4a98a19022e04ec04589fd133907a64d781e892bb006c24e802f086a00ac3ae834d06b204cc1938323016a02cc3f58a07027625744cf90db14a9257605a80b30276045c4ae8a431366022c4fec1e919de26be2b3910092bb1db43ec861513552556015801b026612b424e80b50166258c2f3813b12aa27d408b895d145626bc3f581e90c2a2a824aec7f10b96257450c49f594a61fc450d495593fa1fc44f442cf938a1cfc3a182cf13e227d42c186ad13d90b3e016874300361cfc11587410e7a2714256849d0056008c52f85830afe161c05485e702660b3c4aa8a0994961ab4517495592aa07f44ad8a81146e045c2e5895d811633d24aac95d12b61ab44aa495d822e3a4c67385cb01162902198c3310d0715e452f43318d060cc45264683869a27e2198ca5f06a6289400d802306b2160c054857f138a257450381170e7200ac1a6813306620c9c1928323094a02d4059802f0d061c8434b90b903d228243f889a90eda2a4a504ca3521d626924d4c7f10fd6214c3b98aa092bb26a4015801b069a0d640998327064602d405990ff03d22572341c323016a0dbc2bf8a07022e1ce4198868314da214e3f58a1702b60dcc4298301103e21ea341c323016a0dbc4e287d70e0e283c4f182330d05281e1ac895e935308d450e8683140e0c8c05a8a0906de1de43b98a650fca298a4aec0230036257452e89a9022e160c0548a3b21d7022c87550ff8056006c1a6835902661274017802321fe257452e81170b06159c05484351476440e0458cef2203118467850ff846a28743418a07064e0c8c25684a5016a02cc504836f0ef2077c3104a07864602d42c1857f0d4e28d450387eb06de1de45214a1d86a628742c186a714311a0e39c83590eb20d4c198849d005e006c1e38373064221fc411887506020bfc08b81f503f207f44ab894f12b6160c2bf843512c61b8c34150fd82b642061909081109943ee287908520d943e639e875ca1ef0f7c3b690f5a1661f62879c3b1037d43c63b68726a1df02cc05880f0a16712b425280b5016600bc01680230036186485981dea1db1d3418c50eb816a02cc6678cf70392338a167c49d003600bc21b8959149229a44f98a35084607f416750e983be1862873c76d07d21f62872c0b5016200ac00d8133025e06fc1d983a905ed438e6c490e183323a0a86fc1951b3d437640f8852a1b718540f450d98ef21c9a86bc0b1005a006c1158229076a0aaa4b1c95912c61fc44a950d582d202a2869cf811f8a0a346e550d1851e3ee2867c0b3016203d2866c94311a934a63b687d6859f022c69442cd859a0ca416750cb83da092a425c91110951ef62dc81868f731ef438d87b8a1931dcc1b650c786424204449467d8486196434a44118cfa1c74341440d88220c8c20650c598a232c43f28cb2a1871d2c33c50c18ffe42fe1ef87d8a17b0d5413b50bb880a0ff419750b98ace115285bd0a50cc623ee45186b31037206c47d4905920a227e491889ea16b0ca4204506380b6418a15cc2b9153f0c84433892b110529ce20d845694532a7c53987eb145109e611f869884e709cc1928278a167050c0a08619095a00da858c247215f194434a50ad808a09fc855c0bb21530b7c853c82f126621b2845c469211542962098663008210a240cc0bb1062206444f8428a147198c36b50a1868e102a84fc5d7213b20cc84dc91111c142663a28726a12f00fc12c8090a12b1b14258486391da218a849c5bb0e4d424636286e8a11f0ac4065508d8b7e12c2839c04520e602ee05580baa11701b404840cb815a032a844c04d04aa199c102508786a2103a842c71911ae24e448d48a79262229a841c32110ea42064a1887ea0ff01cc06547f987d61db43fc507d905a41ee4988838a0f324c442b507790b224cc41d5075921223b441a5073840a41c641888619246218218fc6650dad0c7618e831f07ed41be2e587330f1d23ce47a88f2a0db143c2af47f98c1e1fe43ec506b847e0cba834c3e50ef20daa833c4f101b14196107821d006d418e25f8436a0c332ac3508baca0bf1a7c63b505d847e1a5282dc573028e169a82cc0c30385) (ReplayFast.packedGroup 6 0x41b452643c58eda43043ec87d5078a0fac1f486f1135627144af813b068a02d454587450f661b8c17b8a2513c608cc16c82b91df607247e14a8b8d5629f2534c0b50166385474281c91cd128b616980f493af1a0c53483df13ae25cc3208635137643043af81e9141e2a4c4e28343016602c44af89ab02760f4451680f504660bcc19089db11020e0c40e888906b928c605980b1146129a60f48a930fde28924ebc3df13ae28b64f18a1f81660bb420783250591275e341895f055e287c4eb89c4943f02d405980b10b12142407a8a4d21ca06ec4c58a0b822a28824ebc1e913831abc51e49bb816a02cc30781e092e702d43bc836e90ff0d1439889f312e625dc4b48233079e04ec190887f104621d418081170d5e26042c4897c929b04f409d89a08d0729b40f487e7138a2a640f48a631376253434180b5016200b400d876d13b60ebc49687b913821edc0e08a0f0dc61d244c5822b14fa27e41be81fd13ad282651687f314ed25364a689bb14d927a644b8929925624a24ddca0303d125360f48a6303d21a0c4f4827b005a006c1d883ab044a253400d802b025a27e44c581f91376044c4af49bb816a02c47498e6b0332362a4a6c01b005607a434189e907620eac096894d12da26ec4f9c113144127a613d8a6d0fda1f9c4ac49d7816a02c47cf8ef5033237024e0c02b00361db43db87470e9204ca4acc4af093a2a6454987b90eda1ba44a7c7450f6d1a0e0f484ad093a00ac00d894f0bd21a0c0da813312b20d1c20583df12ab25545364959940629b24aac7e715311a0e0f4894f093a12b42f385e9016a02c434181b907620ee44eb468383d2253c24e84ad0bce17a405a80b1005a006c13d81b914120ec41d287b1044a256c34187f313d2286c4df895303f2045c73a468384f600b400d82250ea616842d389c11492256453b8a0b13e6287c534872f12aa07e408b83c7090a2694691813b0d05288e3a489cc93a74374497494f83d214e42a48547129d256e3f387e9143d24b605a895a90cb219448b892c939b0d1c18b494f895a127405a80b1129e06e42f689d313f2257c4e6898a93a702d486480b1037202cc18b8323064e0d1c0ef8a03130a282c50f89a506ee274a501c7f31449274e0b98ee4939b044c05a80b11b1239a40cb8e7a929f298c2f2879d0f62253c4a689c112da1fcc4df83ab140626ea4a7ca231516253c4f98959140626124a7c3430fce1fcc4e983af12e2253c4e68a03822639da4e9c371016a02cc4f489d3145a254c4bd87310746044c50183011cd221dc0b9881d133a213c1f581df0272056a545c3ab076a275e4e987f313ad288e54583ab074229b413d802d00361fcc501897b0e4e39b418c82290ca21a945114e6d816a02cc191832703be2674550c1731dc52a2e13d802d003608945454a698d5610445344a8b81622a1e7858f2d051a36a2540c95d124d27864eb87ed13c1298e54987ed14d929761f581de83cb0f740ef41e183c20cac0f24a4b9dce11847744a479442287650e819f148306546cd4a21816a02c451049ff93fe0c0251dc46108de34ca51bc7210f6525561f58954946b39b40cc8eb0946302240784a2f8e921eda515c7490eda1eda510d0e31cd1287605a80b11b6a3a0c509c1911dd92826256849d016a02c40dd81b9076e179a4fac6410bd1258e328867892b70f641b34955816a02cc0a790da83d32a3c0f4833113f1214e39f89f1064a1d72198c743069a1d720f4c1e90ab62714252849d005e00ac011801b05f2214c3ae873f0e8210ec4aa85990b2a04cc05484551412258c4ad8331146d258e3568a3c92ab214c3ae8741149a27140f488530eba1ca439f873d0e8200b417c801b0456258c4aa871b14fa127425685e70ab61ab44fa859b14821f8c52183df21e927d60fe833505f200ac00d813312be04f408b83031d2621d431388231425258e24e84ad0bce00bc00d843b066a0be40158a4914d229d428781fd0d5a28d42cd813312b2045c1818e931d1e21d43c186611231255619a895513ea29245348a7503fa0e2c17f8877103a213c3568a350b36258c09e8a17822e056a4fac955066a1fc44fa8a8103fa285c4b1859b0d5a290250bc13d022e0c0c4ffca0702b526be49c884e92ab127425685e7005e006c21d82f90056286c50f8a21145607f42e58fa3084628642cd813312c6045c7494853938a0be40f4855b095a129405a80b30056006c191832706a61d641ac89af0b2a163c0998a1710a6286c50f89530e72045c09e8955140627fc5168a311436287c256849d0bce28ac2e58ea093ff0f4c3414955816a0dbc3b9877914561f8c51648538ab600bc01584ad0a3e0c9c1918a1d027a214c5248739022e27fc390895514161dcc86c8a750fca29da4aac73912a927fe05a836f141625561e386829233208c48c871890a704f4193832506460cd42ad80b50fd625544ff836f149a04f439c811702b6214c42687d9104617cc509c8d520d927fe09e872114261a5c2878117087a056c2b089a9a19a21324aac7eb005e00ac256851f066a25543908a130e72045c4ff90d91351284e4fa876d14a927fe3f883350e72045c0ad8853109a1db44118a8b142621fc11a8a2e92ab12943f584ad066a02d41b789550c321f644ff4a1d895a129405a80b31475285e0f4855b095a26bc2c7859506b2)) (q (ReplayFast.packedGroup 6 0x12f426786230932125430b87cb1ead39be46388e509f2122c2ea4965808e2592736c02b003a13140624e6b80be12ec2a984349b8323b4484461f897e031230dc61f0942186a6c5c4a3095618624a8c3e512a12a6602a848508712a4e1ab8276951f0494545c34b062d29b60478839907224c44124a699b56066479c48bb9176124a531c89d117d297e0238a558176293627c8a4b906e22444634a4787be1022521c831012220a6491882892af255c4c74a3d8592091c3854a21816602c451080f4946324cc48141e98fbe07a2514c0b10166028c0774a25816a02cc1ee814f03bd288624e80b1094a02cc285848701dd287e25684a521660f7c30b4a1d8b02188250dc17306bd267e193832303bd250e4498941928625021fac99f07e928662d881c902e9283e195840e9413221c05d4a0390762276499889c93ff03f44fcc0b9135705d44cdd0791059259605c8427110f20dc44888a490ff22ac491883c90fb239c49888bc90f324ac43c4877822e0c02411c943110d207e1f382c8903b086c1dd47f9833239ba1aac23f0d2d07a60f481e5016a02c44b28a2506aa162c3a3858d0bc215d4547895f14be0d143f4813d15321db43db83710ff20edc4fc87310376043c4ff47f98ff226ac43e8a0f0bc2162451e898b02e60f142ba84a5004600bc2c48455016a1534525435583ca07a424e80b5016600bc015801b149a20742e386410c6a178c0f0898b13560d54087812f0b32165c2c08a8f086a28f44118a5e86ab02d405981e113562934252849d016200bc011801b14d2045408c895f13f20d542cb8581133610d422a8a3d043621fc53e819108463b9a40ec0b5016228240dd8a0903ca07a44b28a25021e293405a80b1037e25d41b883b70b32165c2c089f9151e28f452f83330e720c043f4850f10ee21ec54c881d103e1fe446b88d11356280c2308534941307940f48965144a129424e80b5005e00ac011801b13160f1409785990b2e1604547843508aa28f43f48a9910fa1fe450789ab02e6292a4b2ca0912ca0bd42064965949a25944c580b5016600ac00d83ab026a27e408c83c50c6a078453489aa941325944c5802b003616342f08a1b0b1a17843a38965131612bc24e802b00361ee45048a1885d30f6c1744a09869e282418a82170dd1286e1d58a19825a0f12505c6210c9128263a2834f0756086c18a4a03827e143c2b04955822627fa0f4c1e503d227244df41e983d207941a783b114061d143ae8a8f131625543a283ab076212bc25280b3005e00ac011801b0eda0f7c3ec8d2905d21c3c11f865113e242e42b3847721ee19e409687b107890ba611d82e90591280e0f481e5075e006c1d5802d045a0d3c50182f504e1280e25784a5065208ec11f870f1a52255487c8a8e93e7159c30c49ef86aa02840b749ed8a721c9a4ebc3dd081d274e39187b683d307940f489c986ae43e24e0c3e90e1d26fe5368a03151d07a60f28a6d151e1fcc4aa81e91449256e194832304ed25664ad8a2892a70d5c3ae41e9869e0f7c17a840883cb07a44df87f30fce254c4ac81e5144a271454c89c10b0a43da4dfc95914d9266e3a4831892b7256c5044997834236824b9c02d0036273418c83a70451255e4c287ed13250f161e28a2092a707a44ac8a6290fb0f944b94877816a02c443b88cd060214cc1b885c7037d2086410887c929b254c4b648d58eda1f52411c13f016a02cc397850f0a66232c41188d50ac225344ab8ee708be3baa4b4c939119925660f481e5138a165c4e04957827e0724836494d9c5e117c715487f9b6236bc22f8db2878b043c05a80b1143907961e281e515311a0e4e9815c83cb07a40f287e1152507964af81e501121a0c05980b112ae1a0c43f8965131625344dd896913e625624b4c87f129a26ec0f2868312ca16244e2808b13da27cc4be494d83ca21fc341802b003625940978589138a022c51e41e583d20d1443f86830056006c4cb896503ca043c096812f02ba0eac1a3857508160f744a641e58d0621fc0f48345132e259405a80b31376266c0ae8139027626fc0f28968937f02d40598023003628846728635015207842be894c93371a0c43f81e9068a265c4b280b50166266c1ee81df0272057a4cdc3451316044c4cd813b02bd265e0f4887f0d06213c40e88cd132e1484015801b12ca04bc4dd872f138a26fc4fc89c10b8e045c2be85330a1e297a4dfc52112b227cc4c54997932e29324b2c5e312c926ee1d58a22933b1d2418b4997938a07a434185891381259605a80b121e5254e357897c90ff0f1434181e910fe254c4ba858912ca1fa44e486af148525964b289be92eb02d4058802b003604bc09983b7037d25962c486af1431254e43f8975016202d40dd87e9148e265a43fc0b5016600ac00d86350bc617840f0812f12a61fa44b2899714aa21fc4d949538056006c09780b5016607844bd8a1b12a621fc4ce43c58d06275c1e286350bc617844dd89ab0056006c097895f1316293443fc11514d10f160f4868313ae0f1431d860f0be61824518887e92eb02d405881bb148e25ea4acc9ef141625d243fc7810f7e02cc05880230036257c4e28a2507be25cc50f80f501e20bcc05489590b120dc41d883ab21ca21fc4fc4a31816602c4011801b067e26ac4af8a5f146204ec0af80f1109a02a4411858911aa) (q (ReplayFast.packedGroup 6 0x23b649c891a916724e445940ff927203fa473c939126d222649c88888e7723b439d48c991da252a447c8ed111d22ae49188aa8a2324c428848459262211240ac931102922e6498890c916f24c4473473b92421cea45ac91f0e751c6648e87188d8723fc36148b391fa1b0a288c8c90a21124e45b8492910722d424948819172124a422c8b309250c864418320902f220419040ff908a03fa00bc817002d205640a8016a2ef104c2378663008245da83fc4d7015a41fa8cac055086d2a6620c8a988c3f02c430f47bd816a1ef20c4c0b50311061605a8184831702d40c5418d816a0632852c46f2149116e20d845a88a7106c22950678166419a06cc0b301b1061e05a81868a3f107428f40c58162031221ac4190869116620d845888ab106c22a465d883e1972219c419086510ee20c843a8873106421c4437883210da8c7c419231d39ae20c8e6a83cb1f7c0f250638832418a488c5210bd1243e48788eb922223aa4d5c0ab032203f44d580bea3271a441255191913a209a8c7c0610976154433b843aa31b13a42584eeb8b6e3baa8c5c41b08ee39aa883c4bb220d462627389f2a30f0aec865491391da244a8c2c4bb0832151421d51838f821bea8c0c055097610642a28485086945fe02e8228a2fb011c1468669103145ee03b917aa2e702ac8b9517b80f20cba8bcc321110624ac43382b6a2ef10a48bac9050dad45c622f804722e213ea8b9c03b22e520ae448882aa2e745b48b8c8bf105e02e28b7c46509f545b623384faa2d70a347c15169883212ec2a280610869459e3c685d6845f01b48724227845e007c1135165868e0d44096516383a20cba775c5b50e4d36ce6d981971dd522161908899110921664998858a2c33d940cd8eeaa2bf00c4099515d869e101a8adc419096610d28accdad1e8a0664772515784b6024a8aac827105f24cc4175153843209ca8a8c41d0961453e1438fd0a29b18ec285514b8832018421b5149807644da77ac0b51de92386470891111413c262d985e89b473c24702819b1b453c260cb81a31e11451e3bb87d8a28b1e3436c51438076096c05d90a705c52ece5d98b9f0fce2eda8a0d0a705c10dae1f1836a9b3745040d1819b1b3545066da81971dd944fe2a485e6a27b1e243c68f72a2770c941654873912221ca896c019225944e62898726a26f096c845491b92361c6289ac057034a44ce0818134a263050c1f381dea25f009c114512d804e089242ec8f510b944ae0238663103144a63e78726a24f142462351258baa448646e88be9207240c49988be908f12ec89040959266211a049c0950002024a890c4192242179a891c3eb0fb144862a8853f223d2126491884890af215c498889a91b324ac46c511f8962447636686cb0e4d440e2389102a20302cc8804909808e242405d50a38032009c1558228935f106402a8485086d23364d788cc921320d447689092145446e05a84b0a23300cc258511782aa04ba88ac71d0e421eea889c7cb0e2144463b98368a21f107c393510d890e34ca885c6270bad10261a78408a2130c240994837912220da883c5450bd1237649988dca20b13cc874510384b60242880c0d921ff01d407c50f78b661f2c31c861ca1eb13cc07b50f3816a040c3de50e985a603e277ac1030b7e061a729c03b0175360e17189ff90e223124fcc75b13f923ee13580a8898f01043338259091f23ec2144457891e12ec22b84d11c62131c2478d830102125c24a90e8898f123c25d8457099a3db2247c4571b06394c26684cf09a2123c24584f31fba27e426380811c8d27e67a884c31b5d131e31180b7098e126424b84951c563d5c2b390b90c32185c22d847f038a076c0ee81d70f9e1a343488d13065e3b9c01d89f90e4e151c3ac85a102d639f40c889fe93f3126424b85390a3e03ec0828e7d032227e222bcd8308ae1334268862b1dea38e40408497092a3de4874c4772171360e22b84cb1b0618ac7b14d838996360c7a650e58076024222bc45709963c926c1c4bb09963f9222bd0e508ae159c22b84cf09a2188c24c8497092a185c3e590e9097e360c23b808108a943a62678f56a1cb115c72984cf09a2188c87290e88f47015405447978f2e1e8c39350eb80f611e453950ad84aa42b24a1c94307ed43a624c8497092a159c30b87cb21d2020485c84771ead43a672d84bb1cc5439605b84cf09a2188c2798499092e12542e384c70ace11dc30b84550f96020471b50dd8eb61692749cefb0175115e72984571d25436e2a6812ea1071e3484150b38a9a040c02f812ea1070a3c0d186d920ea02f27cfcdc111c53bee83a86d889eb096c5c64457897612fc26584cd09ea133c268848f0916188c24b84951df63d747bb8f751c6611dc040845508ae15942b5868d0d223e7c85985a721061f1c3e68c5b0e4e0cbc2e585cd02d631e458e87a30385420e841832f06a22042841c49b092a420a859c49b092a1d6c19790ab8f9a420e16387109f3f12fc6db849b093214842bc854d0a963a143938043033e1f1c05c8837112223942ec87810f1a20343bf8f4707b210041974efb89763db2758c03b04b642aa749c4cd1fb9394e26684bd1fba3bec25e84cb09a2188c24d8499092a3a4c75887cb0c3a1c4406985671ca53bee26084bd1ea23bd63158f5890e323b44384eb18996133c2b390209d27) (ReplayFast.packedGroup 6 0x48c11642b9879e0ae297dc82b01214be68f08428a5ef194439352f58b7a16ec96852f39b822202978c07309ae0322249c8ab09254bbe44e90a4a5db15ac22a51178082109c0478521222d4bae1108314a5931534964511f89d2447a974c2b101994b9e0c59275030d4b9603d841b08fe23d2847c4dd211d4b8e158907f107a22ac8cc52e18cae116a96fc5670d2a116a96dc8b711b5046e96d811aa5bb17b42f487470ede1c9a96dc00d011d4b662d985670c6a116c37f8616a5af0f8c0c551fb809647ea96ac0850d2a114a969c5c30b824b4633586710e4d4b3e41288a723314b364898840a41b216490652cb8a8a4b2623b8434a58f090c32c81f2a58b19a495452c388f239aa960c6350bcd4afe32f9072a57b07148b952a98d7a1b5a0b6c055083212f48ca84350cd647a495491e682cb05b40b2832ea41747a490552bb8e8a19ea95cc4d910894ade92580bea56b0f841b452b387d61c52958c2c5058e0cba957c541248d4ab62d986350bd14aae0ed81dd065d4aa62e184b0a54f06a4081818aa54b12c40c5877b06d14a8e413882f22dd4a86418889f21494a7e10a8036a53b0964049529b8646078a94cc16b252f07b419752958c86179a884c16b22114a4e03e807f065d49c625e9270a523018424c85c30b82469421d516383aa458a947c295044d235e92384b08abf143c2af853312d2235a946c05f251712f42a68434a513009c115508da23a4232943c16b02c60cba930c41b24c1417e0b4905ea1ab014486a528580a602a413480f4a50702141975281820649fe028854902d204ba93ec5630a3d49ee064907d017149e626087ab0aaa17ba93bc6c5211b02d4846527587c64442939d2310e4d49c633a9214a4df19d48b6526d84b2422a935c067011d49a6023866324cf492c05c487f888a21fc06452658c4e174a931c4c50542016406252618d8a463292fc887234549764258832a4b709fc05d5259839224ca924d24920fd495e1a78270a4ab136c0e480cca4a7083401b5251825a1d3c097444189aa1a24220524f808e09fc333924d8176492e4438428a49320ec41780baa48f1b24922c6c70e4d490e096812f0e9e0c52920c0fd032223fa91fc445055e1a143874137826e080291eceeb0e4e1b24258523b8d522b8a91cc65f085148de20c84bd0961476626a91d8a46b159428f523388de488286dc05f21b548b625e922ca41f136c9075231820a147a917c031045148b633a914aa2ff45fc18b522b888a48a643f907e826f0be4098c137003a04c2913ce5322aa4392912c00f20e5488e13d80baa44300ec12c91dd2322439290cc4c10ce619b490c442f897a19ac338842f1dd617bc36f84b0a43f1704393521d89821b948a8c7ab0f323bac8a88726a4371a1422252199dd617b42f4879913d9485e1f09110a427484c8a451c98322472290ac6c5052a1ba2909d1551ca548460cf8529126d483e0e480c8a30b018433a9184a41b23a4300520b8832482621b8435096219ac33885150b7a1c9a903c5290235481623091fca40741f483f5201898247fe3d286e4a3fb199c21451fb8a52109a8fcc7810dc947de41680bea3eb018433a843aa3e7479c21943e587ca1de43ee51f18fee1eda8ccc4d5233147be24a84a30dd147b62a6843a90c3218441880bea36f13748db51eb84b611bc0489191084d47a636486c723cf14ec2a58726a3cb22948f1c83701714766333846123b14786453889aa3bf15ac0a951dd8cce11bc21451db83f610a28ecc4290d12226c4538444a3af01542a691bea3ab22a441780b8a3a71d1c3db51d188ee418a8e7c7cb0c2d473607e819502e90dae3be836a829b05240a68036a39741ec06451c981fa05d28e3c74b0ab147163c386dc8da31b442ec508d89da42328e1c43523831d2c33d51bf890a10d28dec57b08a946ee2b38452a373464421451b780ce423a8dac7d3065d111e2ad8446a36716ac45d51b189d6020415780d8a35f07b401b51ad8a861c9a4a4c88d129146ae0cf8043017d46a602f843aa34f12442eb51a58cde19dc39351a38a5210b28d0c73f233f194433d519d92261be200ad0790b5a00540ba519b8a42175200ac015108905e62d680fd02f146663448444a32f244c456517d911a0d728b9c103030d45be01d80b8a2db12ec02f8553087544ae2d88932a1ef019c06450e1850e394a85cc4e908a942de03380caa15713ac04080d8a0bf040c0974a198c3a26ae3bc83e506d125ce158907e92cb072447f800d0191252e018812c8df71af415886fa84db0994136832e9273019c416907b0195123e209848e926f02ac4b244c788de131a40cc047103124ce02189aa9263132c8b9492b899645ba491c4cb22d92486209912a923f0d1c4b9491d88de42da48dc41322f9245e27890aa921b13b488948ff815e286247ec19121c123d627390b8884f104c213442b882610aa216c4130859109620984248853104c2144447882a111a0bcc0af02f105de0578176888310542204445882a1112467c69d20bd05d60578174819b02b406640c9815a0322221c415088502e605580b8817b02ac05e40bf815602fa44cc4ed21ed223644c888c90ab226442a432192560c82448c92b119d216e448885a9087224442148b5926622d2441c9331105005e499801690bf24cc42f48d191ea2342458c9171161)))) (q (q (ReplayFast.packedGroup 6 0x10caa36c8a720f601cc22180c90ab64ecaa35c4b50c82142a910c46f00ce4882a34c06d0889519e14380ba9223063c4885465884e23842e95463896611d421a51e38bae478c47254618e4a1c74a3084b30ab15186392871d0ca210dc2ac545f8216147aa2ec4b70c7e142a47ac41b08ee23d2a2dc08128b3106c47a54578f4e1b9a9d6d3ad01794ca62d9871789824ca229bc4cf1d4914c629b87170a61285e19b8a16a8ab04fc836545386721d52a1ec03b28794a0e0419282a8a312fc21a544f808602e452593d0a68f06b49a3544d865a09daa25c9651059512626f84e10ae5511e0ce8f48a88b16cc273861688130bd42045443868243f2a20c19712c950fe02d843aa87b019c268933ba676023aa1dc48702d2169aa19c47b286550e60368463011d50de03582cea86b00c400f8132a2bf01748af822ca867159c2ce543181860aaaa17c50f0a6550b61ee9420a857230c27c5223905e488aa14c3dd03c60c9c2054a4d949a02e28c6c41b2319509e03384d121ee20e49fe5425a65a024aa11c08109d611522afc13f0abd50861a8840aa23344640c5541f88ee10caa0ec46d09f14a2600c9288a8372a04181541985e61032a0bc831113e477602691dca82b00c4115541389ae110aa08c46b09f5503e26884f8a81b072487b540b851202faa04c1b50261501e3978754a80b183c1f587da9843130c0db80c495d70d1409d832095d30e341c7838118412b9e5748bbd15ce0dcc5754bbd95d20ddc1be8bbca8070a3ca014bc3852a4de25ddc067266e0242574cae917760e245e1540385123e328dcc04123724ff29f1c12927c505160a28141006d500621493ff94c613e29fec46d0082023a9fdc04701754fe626880ca94db13440338a6d01954f7e6a793df1aa14fde3d485eaa7eb22f427e4965a0f241ec26d8964a7e720bc45f84faa7e3095417d820aa7df198c2358428a7db11ac93353eb80ce01cc66153e9a322422a933c04724cd4f9e0a58036a7cb1a3422d44c78826131a9f1c74f06314f8647389448e33208438c48f1928223c29efc46f08d2406a6a7c46b08ca11c46a753dd89a213ea9e1ca6309f54efe9e193bea7b712ac24c86e4a7b31a945a153d78d4a30f29eac82312694f4e0238a09084d4f4626584faa79f019c04853cd810629ca9e5c4712793019c9bd53c780ba04b28f5c04123d520662098818a2ef11b48bb53c5a4aa23fe83b88fea33b01748ce812ea7874f0c5d686ad194d4f0e35786a917494f0621a8680a77f2e3463586ab18ed4ef641680baa77715cc22585a6a773138c28553b78d7a133c42251cb80ce472c4164605838a156c30253b5850e1b629d9c1c50c314ec60cc85ad02e94ebe0cf9393275b42742ea53ab8ad641aa9d4c5ab099a220a9d3c57908a94e96418882f113e22fc21384f90a42188c2f545f180e611122f5c5eb093217c29d1c7c10c05245641b8914a7433bec05f444380e6110a9cfc179023a0dfc2ec51cd8b5a47329cec8e10bb1216e42d88e4a737109c9ccc8e10ba94e5e52584fca72b059c183c30702594e4e021819f01714e460368442a71f298c213538d83324e2e02380b88da3104c0238529033e02e441688311066211444f909b0da210b29c4c019004a16e40d6818b0f7a03142f683e307464442377c47f0152161c22a46e78dce126c3774855848e1a52318c15f0c62215447b53878b7e0622120c03704820cba9c2c76f0ee212c2945c05f08ee4a2a9c1c019004e08b29c0c45f09f14dfe20c84bb09614c86022866526410d7e3b4835ea6fb1ccc2e8878e98e70ea42054c6d9ea21e1c7aa4c6987960fda5c5c4b323292e261db8a8e93d327a45c78b8b0d3a2e224f4c9e90d561a9463449e998e61a84636433f8fde0cfc3aa89e907ed45de8529177113e123446084faa6f7134427d88c701954de636286eaa6ef1db43ec5375896e142a885c5ab22154c1e05681c90b624c1c06453738b664dc627684b0a6df3bac3cc85e6a6db011414680baa6d7123436b5369899e13ea249c41509254d9e463907ea6cb189427b536380da46649b0d32512454d7e14980c4a6bb0fac3ee535b8c5613da9acc51f24894ca63219328a6af1aec3c086eaa6ab147c9235353908a240436c535189464d3e6c5861707d61f5a00bc01704514d3636286e4a69720a488b52d7a5ae45ca9a4c4ab0dd14d1e2dc85e8a68b12ac2f453438c72473a9a0c057036603128d6c5390a8e491a2abc55723594cfe2df933d834a45ca99dd32d09f14ce62dc818aa39f13b48e75337a396209299ad09b0ba5005e0f58016a48b1bbc374876f24894cce1468fd08aa31b2436385510a7e1c9a998d1cb1179231e42188c68927466435e8492a65f00fc936d26d12564cb641588c681ff005c07f8816a6571f2c30d5315a62a1112994c7a50bcd4a3e33a928ea64f44440c6532591562302991c4ef0c314c8636b931fa0ea02ea98ec03b12564c6e52580baa63316b44415317808602ea98ac6a1211521ae83d886a91f7059c47d511f8836447a989cb770d5e3072988c02501514c3e2df81e6a61b0884098530b913a109a984c6c50e214c1e42188ba9deb075c77a52eb8e9a4baa8cec101065d22068ce8880a60b10a445188a510c620ac1029303801e0242980c2af0e1d4bfe32f92f38f021bb2962c2810d7a4bcc96252fd806e) (q (ReplayFast.packedGroup 6 0x55f61a7906aaaf7052428f5579829e0cbaabbc7a726ed55d63b687fb0f6d55ce3339554a30713648c1557188c210a2ab7c6890f8232baab6c0471256117caad556b885252365319364a8670c2c11353a1851e4e829f8c04927e14c1e26d9306802b02bc00a470991aa1c229c4c19929192ef6261938895d32ba45de51b988da46e2377c07b0ddd49662d89258a6c711c49b15321851a4c828ecc04d23b14b7e27392dea5b3139c96c50838156420a221c4d7088529260c78a48a72b18eca1950d1850e4342908c051272945ae147916a98e70d1c6395205809a4812288c4132421105e20b8510a347012c8d1548f80a2523aa76c33929d9524602994908be3135c2f854d987a65362a2ec4e128b94f9627493e486bf0f4c1af527d8b7649f2964c05f259105e60ca8178a2eb45d4214556989de07741f480d8a683130c9a054c78986531aa75c3ab29d5514602d9450a87f12fca1f53e386964f8a5c4c7491711559e25186eaaacb197caaa5563aab613ea4c9c4c1132545fe8bf8226aac316e48c6555f88c24662aaec7ab0cfd556e5318428a50306a494055598286079aaabc7b12a755556235842914c64da2aa9c46b26d155462d58600aa9f21f4301430782d60c1aaa6c74d0cf1445e02e9116a0bf014482f49c193821c2aa71c05329c5552e028841b016a552608194ab006d551e328905caa8b11fc86a549580ba525292fc04724be4e4aaa1c62b09f92446a388911271524de20989368c3f016c30f50f3835243caaa0c47923292e2e2418b8aaa7f16dc96853fd80da4ff2a9ec4cb08ce51a2960c5b3258154ee2dc81af0bdd54e62d593aeaa6f239441b9392aa6b118493352e380e64b8aa99c4e128d5111e34284470c3154c60b280a8aa5f1a24247552d89be1152a95c4e7096154a60908036a6cb13349b25527850e2482887c41d221d5496237825b25f64292556c1191559548e0d28103222d4bce2eb86bb25e5548615086ecaa3f00fc129949e840b003c102551d810223d2a8dc03b22924554a3355198c1e1f62249c469092547b602f91ecaa2f16ac2ec542b8baa133484d942aa417482c21a51f5897a47d2a8ac05508f210d29a3c25908e200fca5052cb89764b2a1b5c4c3268d060e0c1836a82b747ec0ad444388c6110aa89c05b0a8a5142a88c189031a040c0e1550f89b60322a86c05701894bee97d88a4a57316ac95c550b88ca4662a84c4692331541e1d192169293139c27686928e270f4c3b4835d12921f0a386c71309461c32a82c4c50189540e0818184a35f106c04291aeaa0319fc25e867a886310c433c84c10ab11c263ed895107be0efa381c7030e1212c2772cee503923d1aa7fc7650f1d456605a80b11b37366c8ac54558bee5152a7ec74f02522a2a48fc74f0252247aa7dc345280d09d60448274a9f324a43aa54f7895e12940598a3d059953d60508276a9e704f40ad54f187c20b22a77c735060153b639882fea9d70d1ca74c74906294cce7c193331b99539e09281b8a26302d40599130a9cb1fcca29c73128a5538e1348228a9c302c465e4a53816a294aa6fc3e90fb553761f08710a9b711bc93351cba39645ba92ac117275d239e4738926a0e3231c92a4209a0e2082219fc72b067d277e1d383ab13bd52362d6948d133602f2512c0b50166078425684a5144a20143fd86168f531ea42f654d98ed21f12951c03b00ce4a8c04854d786921d3410d831880e3197c933406f80de01c419054d5869a0c5a91fc34d0e860c524f0c4d7247d277e4f089dea9a712bc24e94d1852a1baa53ac7d90e1529264c08a750ba22922a67c7a70dd50236414808c94a70f841b349938f621baa4c0c9810b9a173c52949819302172c4c949a18bea17e44d04a4786a61ff452354cd8e7e254a487c6fd121e17fa477c84311dd532e1d6840ca6cf4d9c49554c985be0cec17054c7836e52d2a62c1ad0189530e14181a30179496e022925aa97f16cc27094bea983094c13f82e2a86f01a4a1b54bf8c6e1872a5ec56b0d220cbaa5dd1b7056221aaa06c4db281921ae43582dea96b0164a5a54b98e4e447420f9372a96f11c427d54b5853a0312a4fc06d08ce527c491431386960c4aa59c513026523ee02988faa907020446294831226124437b51bb89ce46eaa22c567288952c60399198a24344842eb5443a16e08cc03380c90076023c09d83d5288552be2548036a66f4cdc04754ad86b243e2897c019225d52ae013867d14e552a626f847d294f01ec53954a58ca21a4aa51c4712943134403384fb293f4cb4048549d917e13f2a4dc46712464cb411752cf80da11a4967908aa9330ac485480bca92f20bc9c9549586160892a49c1a71de9524613181ed0449523e0808161026552360cc8174a917427405e54898ce619b439354878cbe089aa42d3972725520e27588c5117a244c45b86030bfe07142ad80d908b60abc34286fca903189426684fc88af13ec22b84fea69312649a4547f80aa10e29d0c78d0d7a4e82a3ec4cf23f6298c9ad547b89e202043468a72a62b010445f88bd118222744538829262a10a2a3cc4cf09f9446605a85c306ca4462a36c4d728d9452e259914aa8ef251c3e253c388d64f0c9f7523f80e641ec453923f019551d6114822703de0c3439351bf809e12fc8df5473808211b42135471808e109aa37c4b308ea) (ReplayFast.packedGroup 6 0x198c85293c324d25554ab688a31136227c245848d09a213340c78f2f1e4a370483c88c11c4a3cac85581dd0daa13fc0e281d70f02173c3118ee31e5217ac8e48e77061646441e090c30e420dba9e4c047055e4f24712866305865554797569b88060bdab4cc91b1e155a5e34291baad2b050c0b756938b8a12c2b48c47b14e556ae14895aa910f46ac44391a2a63f4c7c36e568f89b621126b6c46f1ad95a3614882f6ac13582441a568b8e9a2a2ab44c07b08b15a1e39187b2ad0b1d143d956838d7a1b5299bc067266d5a062d585d2acff00c400f8134acfb12442e9567b8b6651b2b3cc2912865493632f924cacef1344ae049098d7a242298fc047263d59d62748813101e1d6c3e694bda5061154a5e8a72ace74a0ca2c5671808e59be26893c2acdb163c409566bab320632b34c5c30e4d4e3e9c784faa743068c9d04e3b851a38ea985c5212615599e16087cd0e1955ee0a7957aa247106c8c6871126e616dc891416b82d6153c2d349ed8a8e27b27e9c0470bce17b4290818f1fa506be2dc81af0bd9578e18595e2a27f12d4320913eabd306a4af45665832202e209bc00f026d598e11d8a92928753244a182e0acc306d42f553f7836a4fdaab8c0470cc655c2b2fc3d9073e4442b2ec463045d0446088808ea2130174884565b84b64b3a69acd351e4d59663cb83bcacaf0a1cb2ac66308c22062995c41f03de00da360c63d265516be36085af1089594e3558b3c9a6b11ac69a48f18e8a1a02317c7c511e218ba854d0a928cd59462679642ac5b05a42a485a6a6374c6c9e84d359a6a58b405b80f8ac9f0d1c197564b8b0a116ab16cd352c9e592c79e92e52c5a593282bc4cd20ad593e69a964b1e7a58347de564d808e4f0ab06c0472c19592e69a95271e59488e023956d27a2197c45f922304513e3613f8f8cac930644743564789b256c29f4c041214a096c9f456458a9e0c4409948818d7a220242dd63d10b64732b21c6bd0df13e7e7cf86dcac8347ec470963cac7f156c0e29550ac7b16b429481950ba958ee1848130a02340243449010ac73172c2135637850a1e3436e5635a9fa0c5c3a485eaac67240c36e4d359a6a3c9ab18c3f31ed557ae18581b100b204c409a81550062024c12695eaa6a70a143c69352ac5f0f7c3ed54fb8a7a53ea977c549281134d6afe8d3525dd58b62668fc2a9731e543d094b8a5df4bbc78f562b91364292b14c04127855896348845aac4713349e152ef9e5a3434b1292ef09f61334275808104b62474b118f2aac4f0a1479052ef9a1a4bbc7965625a5de248c79254fb820a49f235bd4fb0d6d588e3429618ac43209c44e91dca6074c0c100561f83de197296cc41b25b158763128d1aac370204b0cc56708b5585e45f889d240958568fd8d36ac271f3c3bf5611845600c409a52d9a5b24dcab07c135102b00c4116411182222052b06c4cb2785582e0208ddb099e4f0a977d2ef117d57d648c892482cf059cafa56099b821b72b03c10d0e4a19e2b02c6891e49580e3318a7eac03012c9e155ff8cc61b729f7c4fb117e227402593eeabfb036c6d449ff89f627fc16f5205809a47f2531c92b14c64812afdc26b04c60cbaafcc1a7031557de0a1832eabeb0c249e355f38d1231c20b0c1610202054aaf8c1d71b6d576e0a495daabdf06d42f451758cc6013414093c3091a45d2444c05304d622228d8c1c5236157b60188224a8130c2ca0441dd83ba451616390aa901b451485583dd07d620328a2c3e907b620323c4c28522891b663c486d8a6a71af49a9401380260472a62c4c329894b1620992c4abd70a74a4a55e98b7217ba444c3090449205e4448816abcf1f0462a55e58206069409755e38206069c9e355e18b720622ad8c0af2b61560e2df9582abbf11ac2308fe2abbb0f7420355db87c605fc0f14d5d88c211bc6ae4d3588d6374c06d8d34abb30694a81556197ea15d45f152a789865582776c46f198934d6237846b1a6939a62dc92a691fb23f4734819f1dd939a647e8e68a53f088c94f522f803a48baaebc2670612089aaeac1c32b0606fa84ed09d017d574e2d681990bad574624c84ab0dd5573eae781a3033e39eaae7cf45033a3a0aae6cf4b03463dc29ccc529273247ea671c197033a338a7e9c0bf110e109a7c7cfd31f1d572e2d685ab1a0d215e8fd88572399572626784cd20a135de312862b1aed571e3148ff29fa70a247e955c58532570e3d886e6ab834c6c27d55bf9a4218ac68c55bd899e132c7b055bb8c1e18542d0456980fa076c2b4810102c6054aadccf7f0c523ddaadbc6250c563de2adac299132548f6260923cab67130437284ab0bcd559e24a9566a62b01b498a511389de0b0c3629112ab6316c442255af8616457c1138155049a024aad6c46f1ad156ae1339584ab53133c2659046ab4f05240a193c6ab4b3c54770c1991dc14646236805d044e08b41268031278e04d40aa852101264644a3955a388be13eaad0c45f27a1567e31484f8a11313bc0eb82e701b12186023827f10c24222acec7b1096e06bc2dc86410bd94af60d392bcab37040c0d3805d061604d2accc5c3243d565e417958cab2b109cac9ca6309fd564624c84ab0dd9563e22e9458ab1b22fca40558ba72e02e2ac4c5650e4d561e27780d8ab0b0c14113558382060632ac0c74d062955fe38d87210cfd))) (q (ReplayFast.packedGroup 6 0x49aab32c54d22b557e604297148e031c041239714a393170cafc499b808647244cd9664af1315942e257878cbe50fabc2d43f0c3e1b8c2f74111807a0442bc1c5452df219c43358eeb0e2d5e0632891e6a413106400c802324115dfe276870eabab57549c3552b8b7e02d420d952aaefb0a8c610416d816a05b2bbcc047082602ac2d69778abdf18dcaf7577b917e4f72bbcc845105a5d8abbbc019010a42bc21b57758b7616f425584ed0f964de4374870b0f3e4bdabb9c2a32ee31e9c9bc576daa824704a8a55878c6e16cc3d881b50bd9469e01d80bea00306aca5a4f9d80ea561a32cc2430cb21a5a36dc0bd106a20cc6e0909b234e1b6a7a3c1c50ab6186c2fb8f4686070cdc08b830296132c24141827f1f392c2680082891f212bfeab3871095d312dc3754ae795ce2ba45848afd06ea2bfa584c38706f62c22581d76d16055dbe1448fb89b3b0174185822c9b1b37946c681951b395db61bd838f16195dae363865ca74f163c9d35769a5a25502305c60b0c0e12c2bb3c4c10f4a4de2bb2cc6116ba17e463d5763833202e2bb0c51b029604329afc05926bd1ea632187a8aa1f019ca87575f8d8a3f829b0d3612a795d761ef83d90efd5d6e022828d26421234ae05759810213ac539575790b205d2baac4d1216d5d4e2a48130aea311b49b488c7236d5d3e36284c126e55d360708d34912750dc449574b80ce032c41e88292e9311c484b57478d5a59daba2c6252a715d0e27980f4ae83031c07a573f8fba202287fd0ff20cd4e9602392670176063c9d2417d82fa06fab9ec4f301f15cee22f9174ae73096ca4f573789221762b9ac8351b821b5ab99c54d28a15cc601d84712b815cbe22f96a0ae5b22f4a3c572b80b64b2ab94c4c124c15c9e16184f10d8a1c3a526c04314995c961519504ae4704bc1a58134ae43130492287ab0dcd5c7e83a92a8ac97592c539400b801600449db571b88da0772130c08109d60984133971aae3b197c2908438abf3040c1b295f8ae374aacb795719851e1b6aaa4c4eb08ee020402f841b01665522b8bc06125955c5632b8694ae2711ac0ee571188de0772b87c5652d8d5c369439434ae1719d48f656fdadfa4d8c7935709913a340aa00c65f28015c1e13c94a50cfa08a2456c103037d1bde37b88acae0b11749465703894217bab80c675097a47b24a5c03b06160174036822f011e09340aa894b29295bfe364836ea3c34784a8456c782165b1ab1ac34b2c694d3e25186350ac64d3a991c5bf03ae4c8ab7ec0e11a194ff645f88c1105e2274414916f28e604549fe56fb8f02176aa27c19f289d5be632187a5098256cc8d686e4835f13040d756f78cbe56caa9fc5b52a7d5bd63d286e6aa1301b4a8456f385d60362b78c3c9059d5bbe08195f8892701b426a8492addb00fc12c92ceadd701b4aaf91e121495ba63c39682a41b16c490691c8adcf065ca05c04528154f4645f9368a3334f449929198a89f1194a2741fd967a2b840fe8b04adcb273c0fe89d8adc73f241448f84adc301140218e8e8413067417d8209017d5b7e48192a88b93172421256dd88d6118482056db91364812ab9c04d2ae554be333952eadb318946db56d78dd61b9c363867e9e07064478152438286490a4e9c71f13a528d651a8197034639c2b6ac047113a5af2956c4c125595b4e8fd8e768def244c37b41af8f6206ba774cee9032239fab68d2791f995ad69cb80baa80745aca01560fad6a38c22a0c541020a04ba681c30b2c1d33b663b8c710d4a2e32671cce31a06064467656cfa0f622f427d560f80ba583ab66c47b0b7e27cca2c81d925054c3e987818aad970ecc09956c9a5f252c2a01d4031fa1476603991d8a88f511c7434911896a43f431b882d11362442b63c5390a3d5b1627980f0a66f055426e9336ad8716cc8c456c184ce09841974f499e92068c7b7560f8852109c32f85212c1d4fde2a493f6ad7f12d42dc89f58a9227d2a96c07b08fa54b2b5ec4290cbe1b9a9c0c4cb27015aee1208245065d5ae669782891a455aae26086e72ba25aac2f6567b833225929e4c4df279143f627086372cf535de1a08067216e032411990fc9aeb35dc6b786291ae949e67ea86291e8d49ce26092790bde1e6493956b785321b9c3d69244ad6b068c714509d808e068c84e96b38f16442a0e9c1d3065d5ac614c9456ad5f0af438756ad895617ba732c4cf1cc927ce31d84df13e543f609d83d521f95aae0c780709e1318dc78456a983323b8ab53cf6f03323bba9acd34926b15a960b495e2ad470c2ca4a803102d204b2b50c1dd1e59564eac98428ad3b1ec426086eca74713742d881c927455a66134954580f655123d7c3df0e210af615e87ae9243069c8b941dd83ba03840ee80ed124149a60e292f09243011c793966f1c491ebe160832e8917137cb4e41dd9a1a0774072848a8f3b0a34785448b92420a3cb4c8e251e424294452882b00ce4394126892104f649a40c788a31b82198c3678421091639dc28881911e523b8c25a80b50b7219040d785e90f021ebc3ce85392d06443c3938f2f0d96138c258569f831e3bd293ad0f31cd249d4af4569d88f651aa9e4c47b0a1507767938d0d03ba24828c8d2ab230f02041308691230d077613d828f2d324f240ee448b80ba0c2cb3c9495006207bc861813483bb1b3c02384211e42) (q (ReplayFast.packedGroup 6 0x17bc17a896c950704944b6d159131e1aac4b649d986960c5438e8313247e56044ec82f515051a7e5d1869f0d5a1aa45d54ba397461a8c3538ba697472e8c3578ca4994731ac65186a3194d41863548caa95072cac34b841b277e1134963823c93b30d2c18981250242049ca75923f2b0205fc4ec8239125a2caa506d30f030924b6121892c93b30bd425484970dca0bcc0628a91167628344ec8a8307064cca59dc6ab138d05fe1a583d902fe602c18a4b2bafd241846534acf8696106c941823c925b092411e417f87b224b41a59421080e2cac5678183222226ac197817f005245ec03f95db0c7a20242c38617092a13849af80f08ef70b945d4869f17190b9635086ad18e105fe172892d06960f641b4832f080e2cac567836702fe1c6c18b8127235e5b043bd872113564a5c11e824b093e1c443494b318c7a2022172c34b07b20da4197871b062e101cb60877b0e42444494b892d05ca09148bf823d0832125c37586789657602c5474acfb01a0f64567917306cd2b3e25084a72a152b1e1ec8368958b2b145638b2b0bfa2cea563c5f90bee2cc2562cac7158a17d4567580f80fe08f2c06c34b07b20c5cc05c71b06d12bde35e908295df2bc457b85cb15dd60262c28a730ae5576e1ec929703ce576c203807f01c200dc02e816eaa534a7cac0423d824e54a211cc23d0471510e02084db2546144405c8831105220b483d9442b00f067c498580588ca24ac9929412aa03540421a58038d9a12c28dfc521237d60063c3910aafff184438557e188a6115432882490e4e42bc2e186cd2319542e24c97e0a76702b483d8845019216a49d9524180e61194920950aa39f135ca0997c70ab612ac8e749118b662442925c0412496394a915c07309ae48aabfec4d11136227c83d88a711824bc4a0985f709f15fee232846b20292c1e10b8b06847308e401b57f98caa00dabfbc7750fa9482627388f508ee4824042971523755fd629493ae953f189c9d742b5953e0ad284ac0b309e24252bf9c7a50bd529760418a5ca68b126c9a253039e1a3cf49318daa841725441f581e103ce451c0a4818a840700fc436886f10be20a498140078416001c1014d2bafe23e5c12d8d2aafe3095412c8d44afdf19540f957ed8e4a1c842e256938e361c84340465b806a07cc39287210cb65a4abf5c60f03c55f9620d97e4afd35fa45d2869d17515fa635586a519455f9e64786a517315f8ebf18f190cce3d52b75cf5d1eea3ddc7a996eb1a355f9626f84b0afc7198c3328f1096b706c45ad57e186ce0da408185c325495f7e194832304dd5f760e48bbaaf23019ca92c0412a49235e20c92f511ad560e97888c7270128662df9583124228628eac03b23aa17c2bb7c6c509da48dab96c7110e16091c34b56df831e187a9a5c89d2695588625e9514a76f4edcb96442f894210ba920d32527b941de9209077281954362df9188a677067c5264c25adbe51e25fcc06d26752fbe25589e0960313842854aad89ca51aa553caa7022a2ab2553caa7022e2c02368c0ab0b56136c36845478a8e4b025f5c2c720cd2d6e26282a32a192d56bb1819928952c46b1093ce960f0d24a744afd87ba079a53bc217247d29963fb88d494b3189c7a249e393c60dec1c8838f1621278e4f18afd072a30924f1c38307022c1a4edc4e50a1526ce25084a30efd26963f48bac9343268453b8a590bfa26924d0c9a114ca17dc4d949c593b6271416a89e296a72d4c5f58b550bfa2fe25a9cbef16a617d45ad4bef8bee17e45f750c5aede4314bc88c54afb7551cb4457b9883219ac91e5769897a5da2bc9c05508f201ec0544d2784b60954693576f8f7e5e4a3acc27f2edd05ae3ac816aac8b0174b224d5d88d63572953c0b5254d1bee26e86faaf6b19b4bdc577381be5ed296bc10325ad0c0e39c8302ae1f1314bb956c78b6a5b1ab70c5c12e1d058602396e080ef01dc0b052a5816a4a92217c419085d243e26c890ea9071364a41411b807a046a97ec05d25f94b7625592dcafb31dd425857d7890245a2beac46f2d415f4e60b94df19415f462378510af9f20b49c553b98c8e4ee2be6c4612d414f1603391eaa0e703f40ca93c4811b094c01d925b20e620c4007808caf9711c49b257c9838a061a998c4d100ce4cc4a0e57c780e61f2c276922b8e221c2c157868524555f1635e84d90df15f0e23d945aa37b5504a3f84952379585e235961728215f06026846b2f7f199cac957bd807e094c04857bb885223842eb57b983de5ede346976aaf6b037469a57b389f64cb493557b189a258a28edc0411052227c8ed93cea22f48bc88b533b8996119c99d57af85421ba2164c9c105915eb638589c1228d5eae0c785daaf5315d4a1157a7890e5e8a9dac6bd27695e9615890aca4070ac490157a38c8e4dd2bd0c46313c15e76bce889aaccb017cb3252e989ba4ba2bcfc83d1156557aa89c4812a25455e2379156af3b229caaf531588c64c52bcdc45f28e1172633186bd082628c444e88830b925a0a7c6c2871f1946ae38582cca13f067c84f91aaa32f52c48cb97998d121af426a86f8af2f09fc1438fb0910f198c4435795af224312bc9d0c52f265e463f49790af271f8462957918fde32d28f2c04723ca10b26e1cfdf0cca370abc7c6630cce3722435c86b019559962409664af1b019cbc5c0911aee) (ReplayFast.packedGroup 6 0x3c0c58d840d100a3bbc40390ef07ba0a9c18a92eb24e6190c6415273898a1b9218acba30c860c5426286ea854f11247818b1b081a3bbc5d1880721de0f7436782a70c860c561a594fd031e3f240588ee7062a0164bb980c5092e12e407b80a1012e54a424a9296862b02c41a58313062a049c38e80c503e6125c25c9773047a025c07b42a788920a9c8dcc34b25d6112458d840d100e085c2cb93be854f1b3c15351a9892a5c0a58dc18f21de0f740bf91b92a062c6c777cf21192f3b8c0cb8da899073dbc7e8819b1ddd31f663e85cd0b9e320a63ecc7d0ba2325a7e4d43f25d6187a58dd1b902d246a40c794fd163617ac0bf90ef07ba46e4a81812710ca11241a59273098a12fc7e453339a6a03da939c18f0bd6103406280f725d650fc7738d3524c648fc40451a9831e2c6c05891b9024e1124206886501d2037c25c80c52792021c404923f0b360844285849f04792c6e05890ef07ba063c8dc84491e0653f41a5874929d2498c58d9341268a28d426192eb042208f42f491a9012e3bac32e868524e603dc2458086a4e742ac06f97731e9e34c49b08fd69637063c1a594e924c611240bf90ef07ba46e4a818121024e53f493980a1042e2c6c06284b91f9149ce78190ef07ba46e40bf818f2a0611242068803069653a493191150162048409394fd24e62c6c0628495092e12e494b929f012e3f2607b8d351dcf3f247ed819b1dcd4a5e9df912f0146036407b527388921034401834b29d246e41a592eb277e08440938b2b0d2e113465551b9831e58d47948f21034239da5c9cb930ba22e7a8acc49509321872877c34b0892101a781c44906960f6c2034e6986960c4c18a823d0e3a07ca6d1c34b047a00dc189805302dd363622d848899db0f740f1424587b60914b274ba3869604845d14c3d87062bc261cc08509d258925d3cb490fc22d2a5a2c7ed16912c860f68228946b125c25385e8932f265c5908a35033e3c0a590c9971b192c7eb7e8d14959f36ecb7e8db092db126cb5644a5962a2c842e58b16889311241a58743062e05a42cc859b12da129424e850b21dd25b64b6834b08921d0c18b8127066242ec0f683fd2d820bcc114817f0b36161c2cc8a8f10061ff4a7e85eb024205a45678651266624b4569c4190cf12b3e17682f32d82432c386928300fe3d1c5068b1f01d62b3c64d8b0b15a61a9c5a14b1f8c3603c4931861f168a2c7c5628b0b16c735746a7902696172c84585838315d92d167e78fcd2ff65d9258fd1611a9e5d94b75444986960bd4224831702de1d3405193be889333b417682f305ea25b40bf94fd024204941888b63187a028c58f930f159e2c6c22484889637187c58d8d9a959f03ac0728b45141a366a224c12716c60bd409294fd12da0bcc1768ced062230f458f930f22b2048459586792656019488a8215014616142cb844902fe055423d91af159e368c43290bb07ba576430d8ba718721a949394c399cd230e48b095b71aea46e47a84e699f9e3f5452c8c98963f0c440908127163e258c11481ed0cb219f443289d8963f028c0908127083211dcb32865921de08a458f8036987b049409394fd277e4d5465286510cf2106421a892d092a126c43287110d292d8e4b68311024a04840938ced05e60bd40bf94fd1cd24d045b18c3d277e39ac4b14c3da9fa05fc4b682f519da049c0908125062239a4179934116c6165c2f58c3d0bd212b42538771125a42ec3da4c3d8a0a12ec6d14b6385e6329498785970bd616145b185e9220e14146d14b638ee216cc3da83fd0ff6078c5b18ba7980230fc5b28c9d174e32425b1d2730d4a2ffc5b197e7187a2e9c64c527396e22e6cbf38b7b174e2d3a676c96d05ea0bcc1a59297024e33b4260942d0cda049418894fd1dd617a42c09272a85b2cac11490910cf94a5e18b89bb0e9a1b9a676c2f512da05fca7e8127024204941889297277e4d549998ca5994a33b435186af17514d568ac894ca66725b4336812505e6049ca82812105da05fc9aa89f1266624b4253818aa6ab4d548d78694929b25344c753558d221b1427488650e214cce17682f32e0e27c436283290492508448681e320ce05a407884e32f454a5e179950523ea0bb42c28da30a021414072847b1e8e540c94b8d9b261e4c24b83530f968e4f645705297aaea418637595d126a93d1e1ee8baa9b47028c17690ef091203c48d790ab217650b264dc61b158a3f3a61ccc9b070a30e258dd29103152b7e58d86a30d5e2b7a58dcad50d4a2c6a505d15b086a39ac24a84991415361e28f877f0e4d21961ef964e84bf0d0c12f88650ea932ae090932b047a106c34b4ca787b6091cb274ca599da32ac3538bac975728340ef4b4587ba540c6cd4b1f8ca224b4226869695c72c7c57186a71689112617a8448974f0e047a349d989d21c4425592352239233e467906118e111264b689d9174e197c1a582f305da028c8978b2b167605bc092823d125a196433e964f08f611241ee83df01b21c44078849b26bd2cee59d8a90974f197c9df4997974e265c6c3819b1b29265e0c98996974f067451a4b7d8fc22e82569cb7d15a62b941c18ad096fb186c6d18b53072a0e045be49e995aa1aac58f469f8d3e27a25d1c3170e3e04324ecc65f12da006c01682f3045125b6a7e834b0626560491f94eb024a276424e84ad14fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1174a1f8a99197e5d6c6a44b3f967e120454c8d42967f401c80186650891246e22e86670892403c806891b1bc22ce625c80c4964f3e5c7cd8f95089212043318f9088af13cc0448ae5089203e407b97730c3e03147c8845703f65092591c4d12f652bbe7c4828d1fe9112663e844895cb2bbc5728b2317ed2b962e885cf17bd2b5e5728b270b9e172c56b4ae5972e2e7c2e68ae496675e5c70382811b8d2cbeb7791c9243d2c9e5c98ada964717345f349c59e3e53dc4e24acb895e52ba541c4ad094e00da392c0a7061624b4b2783f921a5026605383a715962a0c2c683ab075246a41cc834b013200740128031024216642c085970c8618d422a8b0b161a0624086871f0e4a0c6494b8228961b0f7457e80e1081d2c2e2dc85b5021902665418581014e2a0c04c83df15960d2c3ff840f164609b443283a701362c845854099814e2b2c541834b01321d0c1868b0c9647029c186834b15062b2c3a18b0d8b2e190c58683f904da4efa586c40f065209c49df4099814e0eac1d48a830b1a2b2c4b683a707320d2c56c8099161705a418c4add9f1a434a50ec49d15b90266390841f0e4a014ca3a8a1d01322b7625685ee95b33bac6c34acb814e2a0c1a5859702de16641858643277e2b2c1fc906b06292b2ebef840e9507029c1d483ab069617ac094816f014e0ea41d585eb27c60e9c0298a83151f098c5904a83814e0ea41d585eb27c6014c09483a70af614e42c98591151e128425684a70b72043404c8a82951f029c1d483ab0bd604a42c885930a7215ec9f183a7073217b4547818b13de48ba547c49d092a014c05383a7021a2874541d12f265628d622a8eee943b125c24e809980a602649294a1b809e54123e2d3e10f8927a607a809701b1216e0e4885a93b31184b20498faec2043428b859c93132874324497d899a585a4b4c969033206546cc49699c16064476c443b897a10ea08fc19f2726497408f4927814e0eac1d386e68c5f145c2ac455f83125d82224cb411646172c59940a7869611240538329080d0c4e24e849704710b963b085f907ae18ba153c3d1143505fea7c893a81a30e14a7f40a7889205fca7e834b10ca3c0c87783dd054e0c4c5d1855f29ce029c3a1923f0662161c18b88071006166c0b48c9b01a24bac4938af481a309dc06889e90cae07bc8bf82ab0dca12dc07c40d1967a0b9457040a7854e0c4c5d1855f29ce1124068809d869609c485e809d0132029c10d820d12d225f43548991131e00da4bec98914fa00da4b4c97d12fe00da068c3130abe539c5d182a71e0653f41a580d10e9a2764ac040d1a77e034443284490b2e202420640d18626157ca738ba3054e3c0c432844929fa0d2c3a494e91376049c4ec8a8f261e4efc0688495093a126c38886950d32113499540d1a9fa3c0c87782a706262e8c2af94e70e920d2ca7489bb089225a44ec8a8f277e4c3c1ee8865146a05a42c289e9081a186c392841f0e42195c0f787a50b8a03445418a7c81a3049c65584b1089a03440434a8f82d242f251ad4fd1e060a9c1898ba30abe539c3a4834b29d226ec22489d9024e219498790d713d2428c99549d990ca086c98789f10ca227624c0d159160125a6402840c925f26044c2492796920e0c587462d8e5e1ccc5a6455f90ca11242af862d17122a3c20687430c862022316c55f054e1124206862d0c862cd2316c55f0986171c05882a721de0f747818865089253f41a586232c6a17ac2f48a35021e4d04a7485b5160e506410892630fbe200c11e8ad9012e2b84592862d168e23ce1a194068c5b249c497896911e614c4316977321e9157e2af874917120d2ca7492630f72200c88a84491b462b2a56cc5f3158a15cc0b490ab01ee12e49e44acb86262e8c1538f0310ca53f498789e98d2e27664ec86948abf11242af840c919f2c3461e8b388abf4d54093834b29fa0c4c87788cf1f920a9c1ee8865089205fc91d90bd0abe1d0c91f859b0b32161c931861b19362b144f48b3d25d6258c0628b0b092a12e42298b6293d33fcc25286ab8d5a2b822afc10f29fa2b7432f8b3f13d2165c2c28c83158a1aac5938acb169a2cbc39b855e8d571cb43558ad7157e2b942af8ad895bb0d2ca7e8fc915ba0c449318ca315be258c571cb3f13d12b7e56f8ae29947165c404455f8b96157a56ed4fd0696560459f8b2316822b744f48d2b0b2e328a91dc16926a92cfe59f86ad24752cfe59f86af15b94d561a5831702de1d0c3a680a32371233e09281bc862743bc1ee844902fe53f4467849b095606240c68b89151e0494206874d06264a544f79059245d4a5e1aa8314919f219422488cf17122a3c2068743252e20229a2c6251e6d4a5e4678125151e1d343a18597237327bc9df4eef8d2e1a7a4f4c9e9163139a67b68f671ea611ac2524da3869653d2651c5cb19072cdc59986ab15b52c6e051816e919f3c0c0bf90ef07ba06242508185004a0d2ca8183170e9a1d0c38e89bb10ca1124388840d1012165c2c088ce854f43bc1ee8f0310ca11240bf834b031e2c6c2068807054e540c0c28189062e160401284a109561c743a685970e22233e22a869b062b233c65142a7831e2e8c77780b1054e12a424d8315018a006400f8da2862b2c6c22482a709520d2c77780b121de4bac8dc8e69081a201c2cb80972fbe4efa153c34b0892) (ReplayFast.packedGroup 6 0x264876859b0b2616642c3816f012e2cfc48f8a2107520eac2f5839906e21bbc19887df0c362c9459a8b4b16922c3c596876120de17d43e2461b8b9e186c334491f87be1ff420746ef8132535c1a590ed044605bc48f86ef014e166c2c9859901c62cfc1d383a90756249c271850b09361c44653870a8ddf137c37749278bd6249c5144a35964a2cd42e58b48945317ac5148d951b2211842524a298bd628a46d585eb146a2b9456b82d51af241fc6d84a359bea35fc4b98e089453197c41d883d113a22ac8d18df51afe38244efc0732abd249e32f892713be067c79449df9d12385473f80732f3e25cc74c4927a71620b4418907b113e249c8d18e791c2a39fc4b98e88924f38c479c8f7112e63d6a48fc421014e02641a590ed29ae166c2c985990b0e05bc04b8b3f07520eac2f583a7073203d45c994230cda559cae8833107f61ff4b278617123e034c0c485cf158a39a248fd0cb0d261e3e3628afe8cd32f1c6d7461b8446106421a9291253e0cc424d810b0ffa1dfc8d245cf91fa29046da44498eee424a08fcd9f1bda06546c7409fa05e3ae40cf8dee8133027c2c9809f02524f8c05383a7069602641fc816f2c9e026e0298a8e8133027c09493e30132249c05383a7069627bc2bd816f0b1a026c5908449023e37544328f6f1e720a1cb2783dd0c362d3208fc449014e0e9c04f812913de4f8c1a5816f01362c84897891f245e4cac051858d0af6148404c83a90732055408f8f4728463bba08fc86507520e6417c81850c36173c08f88fd158a3a122e7c8650c360ea45208ac51bad112605383a7013e04a44f793e3069605bc04d8b21225e247c917932b014615ec1d480c5092a28d204fc0a7013e112420182f517c1112622480a7074e0ea44ef81270f1e0314334830b0242027c1d5834b145212942e786ad15ad173e050831304dd12962e784a49453029c4ef83a70752049c3c780c5093212e424a809f061602641a58be7081e201c5148273277d28a60b489de88931e3c05383a70752277c09380c509721254334809f08720eac1a58449145205a42c08b1917a92f9e1ee83df07f626225eacd5d27bd2c66a11845501ee0fe49414a7d893212541ee83df0c411e3e334809f13be029c18583a907562e8c3c784490b324efa3c7c9df024e029c185809f08721e3c4938dc3124e1e3c05389df06165e3a514cb1918b2174463746698132249c7b789df02d229f43c78099124e19a4bb98db48cd31e3c04c8dd50cd2029c4ef830b024e027c04c83a70752055406284b901ee2f545148f8897ab29f404c8bd508de359a5eac46b14f928a65148bd494fb19a404f89df024e10e4053830b02421e3c04c8927074e0ea41a58ded20623e8c0628497097240940b48d5314fa03749a38e5694fb354c7d18a7d20060a041298b6f047209ba334c09f13be049c21c80a706160264493866917ce40c2334cf6f0cd23c52520ca411b112fee86982811b7d173e2e785d10b9a31922e7cc5d0b9e315a5fbc0e91b512fb67e082811f112f9e3328fa293bf0d2c0b7809b13de027c05383a717c20fec5f3874313be593a5f3c9ef013e4efa5f0c331277d2f7e16a8fc091cf239ca7f47c587a61f125cbc0d126fa1d845e5478f813e1e3c5cb91b8978f3d440cf8e7c972f029c1858b971747028417a8272972f027c3c793be972703e4ba680f4823f010c08f4b898f3a3cb25b1c19f1cf20a1c743478f814e2cfc053878f069605bc185809f0b0e166405b8099124e0e9c1d483ab01de03e459383dd07be186c56e8ae5169b2d4c7b64b27816604843a180a707320eac1a5840f2c9e1ff403f89db092e126424d8b26967f100c19849df96420c623c7c743014e0e9c1a581690632014c0508b2108af593c1fd8330840712842518d86813f166c0538203013e0fe420185850b2e117404c8927074e0e641d583710696028c17a816f021e0c2c22b964f167e1e3c5a689df1f692d361b883ab07320e9c2cb8585021e1e3c332859720aa277e4ef8b2b167624b259fc0a7069605bc1fc809905ea593c1858403124e05547c48a2920aa079459580a70616026449383a707522bbc70380c5092e24b2514ca29007e34da514c28d1baa34dc07580dd1fda2c8c725445785ea029c1d583a908920e9c5728ad703f60d2c0b7830b1e15080e2cb8927014e0e9c1d483ab0696115c051809f02de0c2c1018ae5145209bc56b82d5167e103c1ed8c1715f62d062e78c1e967f029c1fd964e9453165c2248ae5014616147c68a2901f21204139978f15ae096c6604203814e0d2c051816f0616027c22b85850b2e117404c8927074e0ea41018a29166609cc6958b70945328a4051861f018a125424b84b9125a03dc03f8d8c964f361c0f8823c84070e9c1d483ef05f22194b2783dd04062ccc30f80c5097203dcbb98fda8407186c5a98d6f1f5e094c10182e29637139c244491b923630642e68c14923717442e78c108f1f2ff45f08bc717f62fc45f687650e5e50bc3f6878f11a224f222bc09f014e0eac2cb8099124e0e9c1d4834b1636115c48d808902de04847e08ae5089207ec56b826f0626031486944578b2e11740aa8f97164e115c59f4b1b814e0d2c1858b1a967f028c692491b8b2e2cfc5a0891a813f0d2c093809f02dd2d062798d35014603da59fc597167e2d040518d3e9683)) (q (ReplayFast.packedGroup 6 0x264a252c34b013a0a9a1aec203014e0ea41ae43d38c5a1cac594435d8b2e0c4e5a38ae10d5e2c72068c0a7074e0ea40688af4854f0f6c176840e81a3080c05383a7075603445ba8c070d5e165c5ec40d18406029c1d38c01014e0e9c1cc8bc906ba029c1d38b710eca1ccc2e880a7074e0dc41a1831307a20a9c445888d127e03443f086af07a621942c08231064204fc2cb8bd087a7029c1d3859717b50c4e2c680a7074e0eac1b883d3062630121e9c09d014e0e9c1a5826f16b10c4e3b287e106264df21aec09d0b1a080c05383a707320eac1b8834b16d62f945e283430eca0f4c5f487e106ba05fc153835f16a205c40cc83dd03be36f406e840e82ff05fc44543d38b1a029c1cc83a7178a02741b8834b10ca1604137823117ba2d441e882a7027e205a1aec58d014e0e641d38bc504062f9439583ab01a20c4e49d817f925205fa137c3df0c1e2c343ec8ced239205ba120c09902d2535a0b9c2030b2e329204ec09d02e61ffc3ef858d0406029c1cc83ab06e2091412089251046250413785d1196a1574620426f991630dc3b4835f29b20a9c0b885f319da2d7a122ccb10ba2321a120c09d02e61ffc05383fb0fbe16341cc83ab06e20d2c1208245194e09bc2e88c850b2e1a8c62d426f995a165c3518c78848b09bc2e88baf183e32d4620906b048a32b2137cb951826322c61b906b190a091637a87128483029c1d5858d0fbe05fa0e3c72f0e5632220bfc3430b2e1d54397872b0d5e317204ec7ff014e0fec20187df04060ea41cc83ab06e20d2c5878b4716922d2c395876502fe249404e8afb0e261bd45a1906b04de2b8204ec0a70752100c1018b470132329c9ec8ae129ae08ec090809c82ff0f4c411894106ba0d7ca6c87c315f605c42f986f119da0b2c56482310476071c5708343059d05ce05383a9073205cc5878173014e1f7c2c6820307520eac1b8817f111a24fc5a38b2516921cbca7f417f82e6090410180a707520eac1b88b490eca0d7457d8ca7261d05ce05387df06e205cc0bf83130e6609143b294ff127624d4494882312820a9c3ff87df0406029c1b8861b16ca1294659461b8fbe09ba1aec3cf06b909160b98245014e100c10183990c36329c3218f3905aa302a30dd3d7187d0c4e0538399075631043ef8313104625042ae80a707561ffc65a455d814e0eac1b88769054e0d7ca6c81710be633b45b3431382fe05cc05387df04060eac49288f3196109be1a1875482ff029c2c683ab191216340538399186e05cc2c68203190e029c3ef837106861cac0bf94fe82e709042c681731729090612280a7080602641d383a90696086ca6b81270242190c050826f062603141204173814e0e641d5837102e512961af94d902e217cc67641738ffe1f7c31e8b7b094a05c40b98ced169d12965d8835f0ed2223449f937d175d09163ff80a70fbe16341d383a907320eac1b882450c86129457a8be30b9e05c45e48c03180a15749ea835e8abb1ccc5cb44a58696091431e80a7074e1ffc1fd84030132535c4e290ed044605bc3a683a90732498c30f80c501b6025c24b849915fa4a7c0c49606848b029c04c83a707520c2c49e824488af540433f4245814e100c0b4864701f1080e2cc8202848337547e0827f1f11080e053861b024e0e9c1d481691196029c1d5861b025215743778a49074e02643a681210616161c48c82030caa08f403f845684070d2c30d8709123e029c1d581290aba0904377891b07520e9c572858702d20c2c09081270132166c3a6839904061294b27826f07ba2b5c16a8761048a4dd4869476196b6187c34044a58e12029c1d583a90c3604a42cd86ef094a0ca43b047098132166c2c39423014e0eac2ae861b02521bbc52483a70e9a04841858919024e0e641fc964f00fe1f1406e80e5047a03540f88b2f19da53ec39385bd0c2e1f3cb548ace8ddf029c1d583a701321d3430d812902420c2c2c38919075217ac2cd839906961c241ee8f470dde593c059942300fe035411e81f1165e33b4a7d87270b7a185c48f87cf1eb65bf47b84709814e0e9c04c861b02520484185858702d20ea4093859b143e125438493752a0a0912384c0a707520e9c04c859b0c36049c18583ab025217ac2c381210482287c24a84990c32126c7f9874d233e1c3c49389a116a61ff438449278132029c30d830b07520e9c4934a1f87561d341d39061086a10424d0caef1ba909062ae80a707560e9c04c874d0c3604a4090830b0b0e24641d485eb024e166c1a583db0482127450f8a4922623db4830843513425a4c3fe87d8927b2d6c493c61f0821091607880f928461f12120c3db048a090248cc419083e125c830868091972cfc07b8b3901dd1d862cd85872846186c0b48129014e0e9c1d48b270ec11f163a683a70756100c1fc82ed05ea214cb27807f01b2092c24a956703e24f022aec0a707560e641d480990e9a166c30d8129061615723b0c0f90c3e2f52377c0a707320ea430d81211e8e0f742c381290b360394593455d8b0e043c1b88a35163a2c9459a8b49161e2cb439987650a1e50bc46588d1219a246449e94550c961e445648b2f0d9e33b48cf85f3168610fc2ae461b8132029c1d383a9069643b4a6b822302de025c59f891f0c36498c30f80c501b6125424d83310e9a0fecb2789632356432a30dc34b014e) (q (ReplayFast.packedGroup 6 0x42c0e387210dde091406992b1270e5cfa122c0f5059a4ee440484990f9609920e3c98f02160fec20187270b8606240e380f506ba079c4d9945d0c2e19e42bd915a838f1c9c2e181890806022406980d503ea20243ba9119086217ac3ef8313048a114435781c7181e2f5c16a825e88a317ac56b89191ba9091663b8bad262630041228bde87a73cec9a28f3886bb042c39385c30f9209960f38188848302643a680a7074e0ea41a580b1009e031404b8497048243b422887608483029c1d383a9009e031424b80971842187c05880990e9a0c2c94f862f014e0c2c1d383a9009e03141cc8097013202c424b929f0932028c06d818107f6027410183ab0b3a5d840c481e70c2a20220c0c09d040602643a680a7074e0ea41cc834b04de0c2c11180a3012e060405880c501ce125c24c840f253e0f7428b81892ec216720c0cda90abe038405383f9073209bc1a582a706ba0c2c04c8215048202741d483ab0302099432883d30bd6151490c90c28e27011c504842c87a7085413285cf141a042c44586ef03ce1f3c97294a48303157c07080a707f20e64137834b054e025c1ae830b01320854120809d07520eac1e981df1e8e079c0c0810b0dde1c4c3bf857b12da24621e9c21507a6222c2e7810d0a7217aa445c10b0312170c377c74d25ee09922afc09706960a9c1ae80a704de0c2c04e80990e9a0ea41cc83ab081e0f741ef83d30dde145e28b855f02190f4e1118215030a1c2454185cf093a17b21aec34b014e09bc185835d0b2215ec04c8223042a090404e82030e9a0ea41d5809707a62a0c40b929f0752253240bc41d0832125c2f685588f8b261c4c2929e87a70e641d382a704460854185874d07520eac28b810d0abe103c07083d30312079c97282650ca21c9c38987cf2e0d1e3e59a8b45168d1c4e4d9861687a7145c2dc83d28abf0f74af0818907a715642e191a486bb0d2c053826f06160264111809d04060e9c1d4839906ba02c406280e70146025c24b8499081e167494f83dd0abd0d761a580a704de0c2c0fa8241013a080c04c874d07520e641d582a70146025c2ce835d07ba0f7c1fc87130e125d8428d93870312170c1e9944925ee6022384c223042a1d3438447138bd624bc4ab8ff88ddf027410180a70616028c2ce80970132088c10a874d07520e641d58a2107a626043778709a53e2b2c541817e8ddf1674bb0851b0312416c24c93c887a7025c07a89e921563e7424f85730a364a7a1aec0890752103cb2782d304620d7459b8adb0d5e2c5a1aec3a9168e0ea41d585eb07a62d1412f8ad71ff109be04c834b02d243b2132d64f22f6092a0bfc77f221d05ce1948265081d027604c809d04362e8a068c5bf2ddd02760b9878f06ba02742c680990e9a029c1d383a907320eac1a580d121da16040b782230dde05fc389834b014e0ea41d38099013a0d7406890ed0b02088c0b786ef0b9e09bc2df8b0d102d09be1a580a707520e9c04e80d10b020264876822302de1bbc1ae85cf07560e642cb874d0312062c1378b0d02164b9438486510e4e1dfc88e970682ff165c1b895d10aba173c0b881890d5e09bc61a8c7918f60d7c3f0817e8f1f163405383a707520eac3e2855d0696026406890ed0f8a029c1d383ab2ba2165c1d4809d0b02088c0b786ef06ba080c1cc85cf031232941378b0d194e4b943c794a48f8b03441ae87c51116246679488cb833e39da445c34b014e0ea41d3809d01a2160404c90ed044605bc377835d0f8a173c2cb858d0c461d3432f83990756205c1378b0d25ca16fc31d818b02161c2432887270efe126c21a8669111622365ca85d1175d222e6ca8dfd1bea012c22f9592902f165c04c874d014e0ea41cc81890b82170c97b87088f8b0d2c068809902de1d34389d1810e2619e2392cee3032239da389c0990b2e080c3288ca481a3165c06844518caa08f2068c0a70616049c04e858d01321d341a580d1081e0f741ef87090ca2114434085811415114604c834b013a029c1d583a70e9a163418580d1081e0f6c384865107be0f741948121024e1c4c3c797ef0dd6418434d84511595034605383990752048416983ab074e02643a6858d06160fe42c080d11e8e02ccb2789190f89034609380d10b1a029c1d383a9102e106430f8435093a1c2425e8724902f029c18580990e9a0e9c1d584112dae1c4e05383a707565744ab383a9013216341858713013a127424b84b7131221943e2c92d0e111c4e4b68e6b13261042252c9a12d5236a20b9c09902e619441ae80d1013a16343a680a7074e0ea41cc83ab06961294207964f0e2643b42c0816f044603b437780e10f8a173c3248a0d02164b942df93870e4e09bc3bf911d29491f164b691811326258a389c2490486026432882030e9a029c1d383a90756049c090830b15961d8430d892d093a287454e8a510dd617444d0461b8832125c3758680894b165c04c81730ca212941ae80a707ba0f7c1fc809d0b1a02643a680a7074e0ea41d5834b0b021c4c0938121061605a4505861b0d02141c83047138b0202742c680990e9a029c1d383a907320eac1a590ed02de085411186ef012e1c4c3e285cf0312042cb3447c5a35251ac4f44713830a2b2c56c85ce8c37103c07c85812682186c062470984063292377c0e701d23084062840f0c3729f4324455d92da) (ReplayFast.packedGroup 6 0x2cbe97a976e965b06c4a5a4b298b825222593caff0dd52c960209562964300044e24b19853e367258bc59901512c363c9879f221d2bfe3cd87ad221d2bbe2d5878724c92b962368ad980824c12567d7df22b92b2e129803f120d212e07e85ad0a5247ec44d88a120f2212c84d939e959311c494e4a9d80ae0694547ca1701ed29460d582970c3d292637586e90f02197cbdd4a41808e1ec44c986e504f6493251ac29505ed28a65e98c27070e311219fc3c9067d1bf63e091830dfa124434285ff0ab65a2250fc4b30865287646e888326ae175a50bc29b2a091f262d587c894171e1c7cf9800941318942d5942a940f426c4f4c8c326c925b6276889b17de25b2485c6bd2641240614392a91202242c83d8837211e0004a3349c588ca46624d9c2811f7126a614082532975268697888c71255264647f940c9313096ca514985a81a07242d880fd2eae20ea4c0c8bd290125e62ad845292db117c44d889f28da2304311938092af0a1c04d8f2c91af13842dd84b08aa3259446d45438a32522204dc09b0cbe09fc13d8f0b0cea19cc3368f230a863c9c25b855112ae1174230846f11ae3c9468692470e4e106c26f952d295201ecbd390af20ba3cc4a4881e521aa4a7c25885c32ec1255e797865f0cea3c8c2a18f27008e10a444d907b12ae3434b2d91b704b63c94712848f09be0204342969092af3cbc169848701c6389416682b1181d154604d865f04fe3c2c33a8f230a863c9c25b867305063c8413d86c509c6264c3758f290f36522488788d724be499c73b805d0616154246bc46108de3c9468685652a591546082818f033204d477185152235150e023846b2aaa55b493384291e5e3c9444f841b118213ec9ee84cd1c4a3cac059974f1e52497c46b409b850609fc13d89571e523c2c79086e70f021e6c3d687a7221e3cc404d8f270c56150c79785511e46011c4b685a923c6067c0cc8ee308d639dcacd85212b291546315922d097a47d422e852111ce22fc46e95d30ba63b8c2d592771e55150e31584cf0aa2521445f8e7711ba3674ae981ef1dc61c9cacd85c10a8625b4791409ba3de3c2c49c8f2f096e0b4c4bc809b01c6389416682b10dd23cbcb8a94a92c0a306a4bcc0b71e160b4c0778d0d12723cbc25b8f290dce1e9c79887ad0f0249141228f25010225e473b819f272620cc84d910b2f863caa4bcc05d06163674082822703da19f485e94b308b5235e46b8e7692df1204916496d92da20c44178829113e22fca408f2b12de14842948e770616457c0b48d0d08da56ba4b7d4732f3634349728f2492db011c05c938d2726063c7718e7722e6578c96b830b1b3a569c94c49639a423d647b997d11d15255eae18f20929b11b403391db107a4fe2493c047124d24fe12d94ba927b136c15887c10df924e625b9090926b02143488a7289ef449427b492f88d6549a496c2a12681249e4f093bc9237197c900490780ce4f3c41c908e90e716ac8e287870c4e4cd4483400b856224044858dc1001622e443988c50df60b843f5947892071b14ada48f388c20772473c62b09fd235e0c781991dea3b8a45dc4bd2ed2150ca8a48b1a6ca3caa445c2591e3121ae3cd872690a34ffc85247c9815a5a3a172c5cb0fc60b923e2c7f726ed1ea61a9875c8ecf0f7c8a3476186160174b0846ef8e6a0e2c17f46db8606281c50b4655876e28ba239c84d10a24334458856108e61434210855882a31d0ca6a414582a24f9a04bc145012d057609e815c8c5f04f428781170ac226a40ae462dafee2354375455f88e24da22a8c4cf2a85145e93184c30cea47d42a885e52a411296290978688a304bc099830b037d0fee37887df0f82235463d8caf0d461a9c659895317610f16231946886bb1af426e88ba851b0a343c386da84df13848a642658b5618948f1425f9272394a122c03b2cb5090623d9758840700ec10180ba847b0ac426e886a84074554b2e406f88da5282005c4cf120222e4485887320f60ac437d908f019a0b84a6483cd001617ec037876728ed071e26695c08303133431484fd10fa1802093c90309f904861ea813b059d029e33888d6813b11b459140998c563d3a04bc34b014e0eac1d483a701321d3404b816f0616027449e80f92cca19fc208865315d203e204ec0a7013a100c798409d82420bd405383f90302027410183a907560794132878f2d523ca2090c0a7012e0d2c0b7830b024e02641d383a9038e0482094c6271ecd048605383f9012e0bd41d583a9074e02643a6809d069605bc093812902420c2c120825f03ca09941768a3515ca593c0c084a52ba2559c12280f100fe036467694fb248e48dc3758497047a195433f4265ac9e025c1a5816f024202643a680a707520e64b778b2f141a129c32a980e84bf100c0e38ddc848b12dcab393750b0a4182120c0a70302025c1a5816f024e0c2c04c83a9074e37540e3c61f2a0a10420c0c097013a029c1d483ab069617ac094816e812f02741018099014e0ea41cc83ab03020904137830b012e09140e3849d095a1ea41e2898a848b086c18587df0e9a0dc40198497094e1ea440b818b0b9e1f144c18991132a25e44b7862d11e6172c47341c7813209bc04b8215044600dc05180a703020fecb27823106960eac1cc83a9074e0264101809d08060904137830b0446085410d874d131e)))) (q (q (ReplayFast.packedGroup 6 0x35fc2cf94ad0b3928a633a80531aa201c4111805d00b2008400d801d0dbe1b843718a2914ca52243c98099205929961b88deb1afe147c2e081c114c935fe2ad85190aca12c480d84c92722525c45449498042006c33686df0dc225242589385197f16eca444b1b8a861152227c5bd291101c63708b1b1b0e08740388ca50f3201740298021003619b436f87451dd612c44f685a70b3a051c2278697064a05ba5ffc50b09be138ca52444193da49f2038cd8700e22c6c3cc87a507ca088c029821d00b2008401c801b003a19b433a86df0dc21b8c3a2865f21f20c941ac92191dd652244f6859f096249f42b286970f4a43e419287a90f623654271844108862ffc7ea8fcf1afe0fec230901897ff2ffc3538c2f070e32fa5ffcb81070e2de2221cb710d4e2ffa220c7a50f5243e46ca84e306b2167c2ad844309c6132407782f708823d32221c7a521f20d642cf855b031e1ea49338443055e0bdc07744439b76110c1fd95f31bed110e6c28dfb199a48a42214d958992063c5ea8c611b2a368e7ec8da1a4ce374a6cad5631b2a18a46c68dee9b2b37cc6ad89312045361e320807100a601640784b1583222a9c58a40718042006c36f86e100e212c433687451dd501c63cc866d13da13c427594a50cea2c6c556805317aa13bc25087990f4a087402c801d0dc21d1465294890a3e15fc2f48c61031e01c46c38dfb2be6384a6c3cd871bee57cc7074d8787f618a47004071955a014c3a280711b1a361c6ad9023126240b26c6d0271aaa24c480f4d8787f618a48154d7f9faa3f3c1fd901699bf3f541418fc69637014c010801b0cda19d436f86e10e8a2c6c3828eeb09612c6e3a286e10dbe006c010805900a619b477584b10a0203c2220c2af088222a4457889d108610a458d90b71aaa356cab78d589637396472e956f1cb5110622093912826337a532d0c915cd208e6008c050fce2fd2382c4e509d612221f2c70508ba1db4111805d00a6087402c80210036006433686750dbe1b8437187450cbe522441183e50fba12842e08a65228e1d9c4e0832907d60fa45f589f1043a1b8c17b8b1a9957017402980590cea37cc660809b1bbd2dde02e805300b2382c663809b1bc12c6e029805908f603ca532c7a70f4a1fec0e0906915ce3d044d2c99724ce37323eec4b1231a138c24443e58eda017402c801d134a23549ae87dd07ca1e9c3d2966b195607044cb930e9047112446b8b1b09611c16411876d043a19b436f86e10e8a1c14a4448238eda19b436f86e10e8a208c3e987cb1afd208e36f86e1043a19b43a28823194a26963fb90f9064634a2411c0210036252422484b08e0b1db43828a6511aa1f746558ca48e0b017402c802100360d7c41187a70f4a1fdc6528705096217040e089970625208e3b68d7f06520c8c34b90f919490f86194869713810d7e00d801909d2115428c926081371e6c36f86e31326087412d8b710446016433681f50dc21d145c6809b06be0ec45c082d7134a2ddc1f48d7e86bf0dc45bc802100362b841f08b81073e1ea45bd8bad29da21d4411835f17620f7c6bfcd7f26ed0d7e871835e9aff008400d87d708924dc21f0cb7107de0b5c1dd8b7707c226943eb870326ee16ec86c49a5976226943f585951735026e12d821d0dbe1b8c4c98b7104462de402c86750e8a197c6bf809b1b5d35fe12d8d871afe1edc39187730ab22dec5ca837b0232499c6f24d7f971a35fc5ca811924ce36d26bfc58f0b2216245d68aab1afe2e6a6c3cb8d234614a44518b951036156435c85910b121c8c5558b9b0f6e35fe08987f315c20ec45c045438ee2150a51acb2f097a10da3ddd68d146a1eea695c41f2ff1195e34b86990cae1f4c27687109a4b04cc59b923e997f31344f88c4e99570ca43e68694994f2e6c3578c9c9947514483185210cbe3e7c2ec4c83850e08f41588001215131f601e852908de4e6a3dac76d0e7a1fdc3da45e58bca474a5fec11717f931be14e861e919b39f40ce8dae88e7573c2398d89034236d2444c7730f7514d639f867882cf2224018816688e7573c6d6415d8a1e0574466853482bf04f4239815e98bb0ea44e64c5990061ea2583c3b5160d0bbe1a782ef080d315e1a383a7080d3116a6686e6987b16cc2f64c378a8a17aa60fc4850f4530669f980bc982b4a0c22d47418e821ea2609c02b003604b2608c33712a9302e73881911b41301e94980d897fb0cdca774bfb9cfa06446d74bef8e361ea24aac73112a92fa638582470e212f9e25e86750dd12f96022828901752f8e25e843497c3196434b841f006d27d60d496be8e2f12d44fa45398f4a130414a96f90dd6574433992470a721c5a5efc46f08c23324a548df697bb138426f901e93b33ea474a8ef913b23ec256ecadd17f52f6e02a915a97b320c444f9570824f18ac09391c497a341c4a4049e98c4a16ac26682c309e227a430181c501b20194222932526c927a647589e8978b011ca334ba389a25ad25cbcc9d193e1fbc6254b6b88fe1a34a534b65a72e496a5afd39728cd004683d86bd108a00448474b5984aa54ba37bc6890dee54225a9c4632d412d46a9f9590969f09fc49f4b4da8ce41f48474a13833e284a5a2c27f2b8106460c88ee2811b09fc0464b43917e09ecb6a4b3f864e0c8c0f34b398dbe1b84258455d8f62157259bd6cb025d) (q (ReplayFast.packedGroup 6 0x13cc4028801194a091c17b80f8848f19b442a824705fe27c22e6c4f30c910fd681c83f51d7d14b646b84e1270a5222293c01b00321b7c37097e509be2c6a289c5ab033e478a17ec19f0a5216ac2ce42658a5216ac312946482bf057c029867504ca0bfc6a7835f05fa017402c80390f02197c29385130852227c460936519ee497c664452782be099417f835f05fa01c4111805d00a6016401c86750dc21b8c23885270a5a37bc6c78de90b5618942669365082a2fe45198c27117e044c50e452d88e213cc296862518c114b604f8d8c8a4f11c41af805d0072197c214889f11824d94491852724be0bfc762452786be016417f8df686bf0f9436f89490b9909960af82fd00ba016401c80190cea1e0432f835f08e2149c1328429113e23049b2852d1c1e51644918df88a5b11c49b2925f12563b6ca2c8ec884cb37c475e9807033e40841329459206d149e23893632aaa4da463088bf0c4a20bc29393931bde51646f445279d725164759435f85fa057c279805d00a6016401c80190cea1e041af8bd508d65164289ccc119de35541fac19f04c90d7e0af82fd00ba014c02c80390cea197c1af955526d233046779497117d0d7e6658d5924be33ea17ec15f00e2017402980590072006433a865f05fa0d7ca2c83f51aa655546b943f588e25724ab18f5086bf197c6a795a9294a0d7c1fa90472aaa40721facc710d123b5c8198e0927fa52da1afcd5f2be635ca17ec15f00e20f94111805d00a6087402c8039003a19b433a81f50dbe1b8c3a2865f06be1a144a482ff1a9e1a5c5f484a109e23f6c214889b114a41ec453883705fa54f46fa8ec32086397c8b7950f031e5f240c8435f8f023294385870d0ea6316426484e909e20abc6a78c6107ea558c6f68d531d6e407472b8a6d126242dc0898115116a20ea17eccdb1abe5ff46b7415f80e20f9402980390cea1b7c32f815f05fa0d7c385870d099213a427884e3055e2f5473090251ace10a450190b686bf0bf40af807100a600e433a86e10cbe1a145ff90251ace252423784292092226c45382ff207a134ca3442ff80361b7c370835f231a1dc4a4442fd82be01c41f2822300ba014c10e80390cea07d437086e305fa4f247f642fd8e8a197ca528ca518b20bf48128d53206640744ed826f2a121a242348e57205e22bc63a8c61108617e4a8742fd85fa144c6b3904b207a2f5417f451393b6142c13784c90a26336c6af8d7308c25b22289c46f18c20fd4296842b18b6226c2ac851320f6229c29390431cbe2394a874527aa124e4473190510bee543a17eceb71d9a33d428593c909c611bc2148ec323c23b5a0afc05d00a619d4370815f05fa3ad4677850b27922ffc2718eb31d7a11a4af942fd82be0bf403883e504460174029821d007219d40fa86e10dc61d1432f863113b6142c9e48bff09c6329462c852708c211bc6784527885231841fa889b0a4e41ec4538c5b0ab2144c472873b19e2333ca588cfa8e77543c39d48e58bee17e462f473b9c32542470f463180ba3a7a221c4c909e25e3470d42fd87ca01740298039003219d436f86e10cbe0bf42218cf31d9e11bc21494591292226c76088a72a123b4c2e6c4ed0e15110e28593c904de138c7628cf71db6118417fd1e108510bf675a826f1d71057e038805d00a60164010801b0cea1b7c370874505fe156428a85130962057c17e84430c62276c13784e317ba027c6f78d551cb2173481b4631a04e37ac6a884e709de13b40cf901b1caa40ac2e6c68923a9110e32f91a31136229c221863109da1732318c65f2346226c45380f1284613bc6b4904f2a1240fa2e6d25f1bfd110e4ed93c904de138c2888df71c1e52c46c042fd82be1b843a2867505fe14841f28223043a01640fa86e30f02197c2d5844317fe329463087530b26316431383f505fa468c2ce88a30e76044c55842fd8f020bf46d7819f0bb10bf63c088e311ca1cec41b82fd2726378c3d38df2888716ac290878118c2189c22187a71f9a06842ce8deb2a6e17622ced39d2345110e8168e032346067c9ce415f80361b7c01086e100ba1d1433a807105fe156428a84b10e46144c1f2822300a6087402c80190cda197c2218bff12922f5421e835f28462154295815f0b3a329a0afc5cd0d5e18c42fa8cb31866164c19a8abd0116057a318c59d192117365d885f51731167662c87bb01e514aead690268887329422c8c850b262f541378c5908861a9c6578c2f189e323c55b83350fd617d409e808b0c61110e5d88ba9173210fc2fa8bdd24be2f7a17fc07107ca088c02e821d00b207d437086e30e8a16745ff8ca51afe110c555852b190a0bfc2e68a28990b32643538b9a955732143538b9485ff0bfc5ca85cd05fe2b845bc811715560d6487c87a703850bfe3538caf185e0bfc6274d7f98c2316c29585cd14520fd66148bd7171a31ec62382ff866a0b6c3f58387079a0fd417f459d80a6016400c86750f02197c2ce85292346228484d8c5b0a522f542379459198a35a40cf95168b3b01c402e8053043a016401c80190cea1d146f5819f145216745ea9459204e361ca4487931afd361e00c801d0aca147c25084549aff16ac6f58781205a299631391e2945328a462c81c3062528a63d383b10f520c4a2cec67500a6354402c8deb0042006c36f86e114523f343d3879b2912) (ReplayFast.packedGroup 6 0xbfc38284b10f260f9411186e301a64ad457385431935091e00d86df00421b8433a805302be0bfc38284b10b52091c04d87930f4e01c402e821d00b200e400c866d0e8a1e04072848908e652242a191e30a2a116c31183f508871eec161885487eb200c1fe82ed080a1684b4a8c0685ff027c04d87930f4e01c4111805d00a6087402c86750dc61d140e180ef05fe1eec95a835f95ce3d0217fc15f00b2014c078807100ba026c3d381c308e60f9410e866d0dbe0bf6401826585fa4c3a123c0710cea3f6c04fc15f08ba197c933807101361e4c3d3805d00b2007417f9488813701c437080210036027c0af85010cbe1b7c22e809b0962091c933805d00b214ac2e7409b813e057c280802100361b7c37084b10a56027c370801b0dbe008425885a904ca091c1af807100ba014c01c86750f020fec04d8d5314ca355204dc67500ba01c412383fb0e8a1b84010801b270a1edc36f84b10b52027c132835f02be117401c878101360fd48178eb71e0a400c83b80e51cad0fd68f186271ea5091e04f835f0dbe19d40388265013e0f9402e80590042006c37082471b1e37bc6f6844309620fd429590de8887138c26f94a51be255bc6f443f580a619d402c8cc100ba363c3a286df00e2057c22e809f0042006c37084b1270a14ac3db8d9f195603f407289911af9091e3a2807102be117404f824707ca017402c84430a261dc42a187b707ea38145bb80e50b9e06ec0f08ac487eb057c22e80390cbe0fd2289c265013e057c22e807107ca014c02c80210072006c33a86df0dc2197c3ee97e5294a0fd428944438a56110a289ce051c1255bc6fa4443813e057c00d86df00421b8428084b087eb4be404f824707ca017402980590dbe1b841fa8cb7279217342898d9087eb09940af845d00b200e43c085291b6e16ac313946484cb01641328ddc86bf008400d86df0dc214b2132c09f048e01c41f2805d00a600e433a86df0dc2197c1328ff924be3a9a132cebf206a356c0cf80b9105a4f2445385cd2046542481d409f848e01c402e8059007219d43c084c904ca027c816903507ea37ca04fc4c90cea0164038805d00721e0404f90271bd640943138442813f132433a815f08ba01c404f88bf0a06239c817409f8f021b8c370867500b20174111807102be11741af83e500a6008400d86df105e237404f86291942149c3e08d53206645bc3ee83fb0a571dc4594409f813e45bc6aa452782be01c402e80530042006c33a86df0dc21e0488587c107f6067c0d18ebd1d5e1f743cd8b2886bf363c6f78ded099a16ac3149365185a29ac53788bf11ba287408c85d284cb13240af845d00e2017402c80390f02197c214889f11820d7c13285271bfe37f46c985ab0c4e14a4a32452791ce3814281c4cd2b3d09967088e031b320994705435f82be117432f803900e210a44528837099219d4029805d06be140c7b293931daa189c767450388ba10a444f88c10a06497c47393651db9140eae38962899319d4029815f0912006427385671292116a1afc15f08ba197c02e92670992067c74f815f08ba197c01c8429113e230402e955511ce4d94752835f1db913260af845d0cbe00e403895931ec90fee50983fa85fb11ec17e43fb8ff23ada17ec5cd0d25091e0af850900e219240af8053003219d44a4863b0912139cb0c415f85fa1e6c10e815f048e0074a448949194a162c93e42fd80b2087402e807102be091c17e80530042006c00e866d0cea1b843a287b7270a1dcc27384e10c1a59ac5ea899703822c72123c21d02be01c402e8059048e0bf63d3880105f90bfe0c789970b824b9a17ec1c308e60c4a123c05d00a60bfc12384c905fa11bc230852719e10bf602e80530cea33bc23485271d65091e12382ff07ca014c33686df05fa11bc23085271ac21d142e686931aca0fec6b142fd848e0bfc1f280530cda19d436f87450a4e173434982fd08d2356c6aa83fb1ab10bf680f87450b9a1a4c81183fb2041091e17f824702be188c038805d00a6016401c86750f02197c2958503088611bc17e8d668a0733142378dea85ff091c0af862300e2016401c86750f020bfc31885031bd637f46ff85290b565192281c6e10042006c0af8503270a1b7c258821d00e20f94111805d00b219b429394890b9a1a4c2e081bb11c918c61f2805d00a6016401c86750dbe197c6c98d8f196e10a4293889b1b2217344538513aa12365a264c2470c610bfe123815f0c4601c402e80390cea1e0417f8443043a057c311807107ca088c02e8059004200e400d866d0cea1b7c37087810a4e17343498ca50b16166428184b1270a2f1c2d4948923c6170475b81bb1629110e8128eb50a26409a17fc24702be01c41f2822300a6087401c86df0cbe10a4933889b031e229c22188b511ca1a1450182ff0e7617342648d6728d240f2501c24700e219b434985271fd92396652858b0b322a9c62d48b580e20f9402e80530dbe3b3467a85271d86542476b85cd89c61cea221c65f24be00e421488a51056226c453907b0dbe091c1f2805d00a6173417f8ce50e76138c221473b97d227c438545cd848e01740298745116a17346798cfd19ee149ca5283fa8b9b091c1f2805d0e76173245ac05d1d111cee63d87c11d09173602e8ed51dbe149ca848eca848f057c03885cd0dc608740af805900a6))) (q (ReplayFast.packedGroup 6 0x26e61f79794886316cc21849ad808e10a24c3c4e916d5247e1a9891e92cf18d4b61493589c64dd2468c4b51e1121ee02b95e48fbb1cf462c448389062f6a3ddc4e9126907fe3c081fe8f0711c4b67477188be488a3a0c4e922451c1626b97c68d031264bba45af8e464d3a104c289041105b6242816c8a67126c96e4513899645c221fc4bb2f0910c625a95ee87f713642d743798e9610c219ac27d27e10c0e0ff8a94846b107c20d835483ff3cc40ff82350e090ae60c585ce846b08d419d868315360f7c2be833514c20de4169830313f61dc46398a11131a284c2cb8961068a04f455089ad280a183c378820b018e0b0c17a89e5138e08cc15c4303846a0c0c2cb896086070cd411a8f310d062a6c2be8a6106f22aac19d83df07f6102c28983710e56107c20c813d087e21d443d90cd11a21624527850f022e41b429985f30f0642fc181871b0cf229fa1fdc1ff07f60cea21fcbfd13a90de619d868303fe2a6c1ef83fb081d0cd60ff8a90846b07fc5488a3f046a1abc4e34235867628fc17a833b0d062a6c1ef8235081e1abc4c341ff8e82162c19d83530d062aac0ff87bb08160f7c887873f0b2a29120ffc7410b2a0cd20fdc1fb138626f40ff89b8866b1d042c5833b0d062aac20d868106f231ec5228a5714025334429857f0b32272c5468a6712ce0cd421f46818e82188c19d83531556106c1ef891f0a2629b450e81ab036e06c406180eb18e6039c3ee86810da627646ae8667147129b619d874114da1ea438d863b218129b619d874106a6247c17a8a6d06760d4c3a08029093e0a9c07880d917de2c42536c02100522c5a3a0c33b0e8229b451f833b06a61a0c54d891f07be102c28984a7092e00d42f38a850d020a44a6694950fba1cfc253841f083a00cc86c8c5d031628742e7898c950b2c0c5554a6d8b36163c542833b06a61a0c54d83df08160dc45388735149e25842e58bfd022e21ec4688583285e2982434c1c91dc51a0e79887bf0d0629b23b8c34707b20e6420547198952129c1ec817e8d071efc798833b0d061c641bcc58b06f11c6679886830b16293c555841b13f615fc2ca859914c228fc4b08b03066e533442989c7151210fe045843f0c5d1a0e54a87e314e10de625484a7004200cc2cc8743221e1dfc1ec839918e604bc0a843038cce198438c83028677289c11aca951e622b4c3b8858b046a2aac5818868846b3cc420f841d0836533439f88530b321a0c52789c712c22a242bf90d90e660cec11a8a61142204f41e38379059e21d443b8a85866227ea522ca45150a108c52b48698b2a28fa42ec85d10d11dc679883ef0ee12c461f59518960729fc2118a4e95632ac45134af18e7a22d2569ca950fe229c2509c4a70066062c5098186958b107c20c954c8a6b107c20c85348fbb00d401087dd04592ade53887f315212ac654d87eb14e12aae20c8f228d03107c20c873f0d012a9e20f8ad294f71cf43b687b294db2a4454d87e1152929963f38a9094670eac8504a298952127c3d7c3db0f5d287624b802105e60312509c60f12a11b4e4ee8a7f0da62a52507cb3b14fd280e20f8419006a00842088679061a08921fdc41f08360c941a786970d49047e1fd811e93ef1d1c2ac41fbadca07e40fd89f693d712a424b841f08321bac372829f100927562c48a4e939f0fac69449a59e820fcc7994987938e0d3c513497f864a42d24b1c329064a103a4a4c41f083629ec1aa89c291cb1a844e348b58eda443a377c3330ddd057619b811702b9212e20c841b014a1222402c73f0cfd1fe607384888fbb533411246a595222a2435289c6813302647a847bb8952129c1a9975d08151dc654a8a910fde289a382ca71152a1fb4548468395361f9454a463189964c54ad1460d869e0a9a2e6c9870a1225fa16ec2af04b60b722a1c465183114b629689d506f627aa296c37506e6273a295d2a323aa1a84933452789ae02ac8b845138952125c14c8b268a03096c48344c98326012c42544438e8a19e21fac4ef016616f4c0140a7897a029a10fc25908de2c42108c211043e00da1f2c13d068a1a0c3aa435f864e283a18bc19d28150bfe25d8545283d0bf605a85b92e51099636284e30e21070625b94d0830701ec0afc47f2509027e3e8930881370c9418b949080e3016402e807101361e9c0e1809b013e200c36f807102be006c01086e10306140425887a707ca017410e80590cda14ac4cb8264813f197c37186df0cea01c40af845d013e006c01086e103061404258809b0f4e088c02e80590a5607048648ae7134a378a0c1c09b0f261e9c0af807100ba014c10e80590cda1d140c18595100a11cc0e180f901e2110c987418382be014c02c8021003619d436f86e1030612c438280f08307060c029809b0f26017402c84a10a86522428a80f907ea03c20c1c4c902be19d432f86e300e2117404f809b0f261e9c1f2822300ba016400e88110b1e160ca44851f0a56265c0e090c903062b9c4d242478a524f120c1cdeb1bde37b46f1862516062bc204fc24700a6057c04d87a700e20f9402e821d00b219b436f8473038603e417e807100b2017404d87a70386006c36f80210dc219d4029815f05fe1c14258809f04460064371851301b2060c1af451382be0164123805301f2142404d807100ba1e9c0e1847300361b7c01086e10cea) (q (ReplayFast.packedGroup 6 0x2a52125c03503f6092c3fe87df06e20b6c20c8ac5082207d44fd424b84560c0a0fdc22b03f612a424b82f30dd507ee01a83df045612a424b891f1426092c0fd86eb123e0f7c010802f005200cc20d82a3080e0c945d4424b8952212c052834f04e62ba414f840683f700d448f83df045612a425384970dca1bac0fd85e718ae129c20f80210066106c3528697064a101c501839b026a0ae44c641fb8ffe26c4206403584561a0c01a8807142614244258a6d0d4900d624b849f006a05fe2858a64806b106420d824b006a028c24440358456092c01a88090d0500d611586830eae11741158bd5014a0b4401a83530952129c38c840713d62e4c0bf84970042285201ac22b0952125c01a802105e6039c37581fa85a312a42538743221e1dfc1cc82d102a1092e11584a70d0612a4404824b090e1d5c53689eb154e0d341cc817e869b08ac34184030952129c01a802105ca09cc116910f07361dfa172ca7f11ca2a22125c22b0d0620242cd822b094e125c2f3845d0d0620241a9824b05a2070c0de80eb14720f6420342d186a600d4010803302661d0c546923f154e1c6420382f505e645fa125c22b0d0620241a984a9006a0084019812f02a2092c1ee840705ea0bcc0758ae903f714d411681fb2d421b4c6e4424b8066008409782d10496260a168c353094e125c2f3868308e603ac20387570e31092e4b585cd13320b944ca422b8456092c16882db883e106c5338355141d0b4620f8419088508ae3ee8af10456106c1688f31156214242c58a3f1606214ca668a890d4e271a168cbdb0a5a1cf4125822b092e127c3da82d11002142c553858f0b06166c54d8a6d14e2284453f8a4f12c2298454487690e6e193409e85f521f50b4612587b51e622ac412587b90c8208aa125c22b0952127c20d824b0a12284c39e88010a5a162c45a8aff07fa0c94191834d06a60d5c58188530dc61c2c16d83871f720bdc07282d087fb08ac125850913a2284a16dca27138e0b6c4ee424b84962bc45868f3104962adc1ef8b6b15fe1024507424b961a3cc45ef881084572f44569824b04562ac4798422b961a2b4c5e8824b0bf229945ea80a50e7a17a422e803500420ff4553822b045217dcb508b768bef029401080350452030cb018dd887fb2b4c5e8824b0bf214b45328bd5014a2f6c2f488f1247e0ff406182ac8a5b1dcc50243fd870e07ec787424b849617a41d88a65014a0bd49998b0d0819092e2f483b115a62f4453280350042092c2068803161a2e4c99980c31452101c1a3822511e2283a125cad317a2092c79887dd1021092e532841908361fe420283fd093e2f441768ad3094e00d4014852d0c3a185cabc8a6d049514b620d8a65083214b440184a905da597c24f8bd10e2217a4253841f0066106c2fb818d15fa0cb434d45f7876206fc3ca87a08bd32b4c5e884a7006617a453c85f90bee287420192e7131a2c546cd87a18f42443a514c0a50bf2107c20d8a288bef2b4c5e88a790bf229945ee9333014a107c20d85f714530ca4514869b8d361a922fbc98d15a62f4453c85f90bd22cec2038b17064e2f7469a965f094e107424f80330836062c5d5861d0ae617dc7e78ee303263a1253cc5e910062f74253841f083a00cc20d8a050f2e1dcc3ca818b15225dcc4c68a79144e28441bb8aa11c4a26847a14a918bd21cf458d898c8bd32b4c5e88a65094e125c01080331e622044558873d13ce443c2c7859b018a17a40978a9113192f765698bd117ba2c345efcf310fba2ac25eecad317a220445868f3097b7107c20e879695a7299420c841b09122994052859515a52f5620c841b0911281639e910e93cf0ebca0c452d81c212221c3c52d140a0e1c4f348f1883e10644784bd194ca212c5788b6b141d2ea65f086a496072c0c51f4a918952125c24f85cf223211ca53cd1611f99299651f841b2bbd296e0d59724942b0e6c54849b7958a106401a80211429269e20c841b0c8e2f524d1c2b1008e4922408ca65153517e655b88111e6117de2fc8a790bee26da2fcc5f9134e17d44d145f98bf217f452d4b9985622f42174c2e90e212a461ce80c494272a4451f841f08361abc3518a13138d2856112841094270d5454449b18ffe07fc1ef82f329960e6c1af89951426285455097eb1361205e253874b102d2dde1d9943096d71d1445a4b3b892e00841d883af0f4e03145c949d1900243e21c3c38713a12ca63b6873d23e12ade55b8a26964f0a147964b1b883e10743cb8b150e4d2c5e010803322c92c5625380330ee61e540c58d9a94cb29945384ad3883e10743528a0f14da1d148784a6d883e106c536869295473e3c6ed4a8d8952125c37292eb0dd5291602392b68e631cc45224a859f223bcc7cb96411d192a0609a85ce94070eb425484970dd6280a536c4a9004200bc014849f0066106c5f48be10e1527ee4fd8a91149e0ce4a768a81280d0f965488a6112c227ec1f28a4e94cf2a44544869d14fd295e193944c87cb045c1f24a458672506ca294a39894e00ccaee818c8d0707fc3418aa28bef17dc53348059b6a1e346d645af883e106440242098b6a16ba024c0490411280625593508a2702ac289471987be1c624f2c0412871276615195c291af107446b49d58532533a43bc33710ed05ce192817293971314a9049c3896e4f224dec34529e5) (ReplayFast.packedGroup 6 0x190c36e8781186d150679285cd002e1a94233808912464d8446288c10d0a21c44148f2f04b65ce4049803d02aa1504a638f2d2c4e0b8c1f98f208a83016c2798e752682154c0d9916d026203dc13d85410e9a13c416f911d2601005e00b8f1e8a2f0964572442f87e60b8a00bc0172a3e3c9200bc5cd1e4a10bc7868017230a3cca00bc0171b563c3401d806d0996119c491949f263624c4ab188bf11824ff4126827b031e197c44e8829222e39e200bcf0d00b20a8428b9341298a3ccc36b8e791dc602bc07e806d0996119c20a8923293e558c45f824d0cbe005a217c42f0b9a3c9435386d3007600f46d3926f1b1110be2e68f250e5210bc01e86d2885f145c0588e751cd6154c0d9916d085e10fa394d7390daf010401e8f11125a39f22e6cf2508ce173439486d72a3e36acbad8f3c8daf1cdc6d58f0d1e723cf401d846712464c6c49888c104f60a3c0c78b6310521b5a39bcf2d124622fc41790e11b511ca6792932f1e3e3c942e687292e7200f47968f0b1e523c9449188bf146212fc73b8b2d1e420a143c686dd0cbe47b2394c4cb0d4a3cccb148f3c8d4b1a94b9c4719a6ca3cea36bc94b1f711b4eb9c8f248b9b1734044973c8d4f1a1cb9c469392ae4c6a343c03b008236ba341c5e91b5d1736792932f0d261a0c79284670da61734495973904b622fc46288bd118200f49b088dd103620a434380930dae1b1435346d782aa3c9423384cb114e4e4437884c501621b3c20a8e7523da2d6c2a6887b0cbe2cbc7878ee30d723c5c2d695b1033626f431285d70ec622cc42745cd816e1b3c7928467011213cc786930323ea063c07b85211412173479d46d38d8a3c54353c2a117cd1a4e79286930d4b01047914693ae7218c479946839e4a1a0c01f96ed0d251a6ea1f8521098a187c376818f2df51a0e34184c51e4a01b434d803d138a3c6cb858e888d373c9403689c50d275ce479f46839e4a01b43418041138a3d5a341c6311eae596c7994655a65a4d92326c1a322cd18ce0e281d7239a3b8a30dc6dd000e0e2c17145f98e3e17122fbc8e707e6360a2fac7ed172117a64ab95c0883b169c20e85a48b9b008493182a123ea19d428b84bf01620184362976f07ea272c34091e70caa07bc11645af81c22c7c68f45918042040c02f803686331d3c1a483188a6b0fa43838d288a5b0ed4a7440139092004a254c7a509825aac13d8fd3274a12ac48d44a7a386465224fc1c909b6066493d449792ae4fea222cdaf1ea644ac73e441f816a170c88f441d8e9644e220dd52d29522e2c2419547083315ecbc9440988d6239a203cb3f2486079a1fec4c124ea1ec4af443e5a3023e12124d10101e9090e0108243049200da1e6c2f5159d0f1e01091472fb21f621c3c47109fd07ee26581fb12550d3639f854b28fd0cee2908a1e860712cc24093b885df29a4771424b934260149b3813f04950b9623c942285a3184c8a3428b89be12cc23a84552eee114a125c3d522f108d623d94228463096c12c8f9884571da43e18945128e23b446c864b0ac210f434b41ff97e62fc43508b6c82ff00ec52191a6813b04d42c8812c806b0a2c4d9400b8d7a002c36b4029837a06ec06183bc80432aac11580290676027401080a50069008611580290676008451f89a702fd008604e822b00520cec254849f046a0b94409858f14e20bbc52782d10e1e172c0ff822b00520cec04e82e51026163c2538497252a093425480210dca106c82990471ae6198c36993e912920bc480841ff813a08ac014833b05ca204c5ea858f0b0629c43ab84f30b3600843ef82d1149e172c18186d312c2092c178833d152618cc1188a6103fe23dc09e8884860708ac014833b013a0b94409858f094e125c94a824d09520084372841b208a35c402092ce85df0bacb3142e5813a142442542db8c4a560a125c029144d07fe20f841d079a0f1c54d90d9142107ee9928444813b008404e8a3f03f6165450741fb845600a419d8021083e106c409880f0eae0b9434987c7221d027611580290676117401aca650c8e05fa019c04101390086115802906761f7c20f8419083600842d7867f14261ca43a5874d102614242cb857d091202241f24021849607ec1158029067600d42538497252a107c20c8021083a00cc20d88131016165c323857d1096122404482db044204cc177867921b20a7c150905903fd0bbe110822b00520cec3ef872907c90b6e25484970dd626da125c1fb0b2a166c115802906761d6c3ab8aa7006a129c24b92950952107c010841d0066203c4f586eb21b24bac1508133038607fe01980210266129c0c58997131907ee11580290676107c20c849f142629943ab97a30cf100d620c841f218608ac014833b093e00d4bd186472cd900d61158029067629942c4966c805300d40bf81fb05b600a401a817f049608ac16881ff03f620241ef841b06060bcc1d682ef080e0c944f886a4860712a424b841f08321bac861424b805200d40bf85910456107c20c80210066092c3a58817025a2c5c1818a8d21850c0e254841f074e0c2c30d424b806a05fc16d81fb8b1e00a20bfc497093e05fa01ac0290b1616245094029806a092c01781fb00520bd417989b705b500be1ef83530ffa102a014c24b006a0f7c010802f005200cc20d8a47080e0c941a78ba8847708ec38742d18456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x426cb1e45f1a73a109227bc8ff241d01de03b80e70d4d0f4622f896d2ffa346a16dd24119a5059e8c08f3280ef3c7c03b824b09e603dc0278167298e5df48c08f251e5a3c2cb9d8f2282cf01dc12584f301ee46047928f23049601dc3a1876302ce3c8426180b105b6117c26595a1117a41ec9788f2d038a43cc9f78e7685b73b8c0108b2700e6568445f88bd1e5a28c483d92f1241e0714795937311321aec36c8f3082cf13cc07b804f1e460084058974f02ce0a8493194c5031e3b8cad088bd03ff2594795416794c63c2a03bcf1f03fe092c27980f707a21d3c03b87631e4a3ca426880731e5a12fc1b881671dc606ac800861f1e1609ec23289a1125660149b381fb0d16199412a83d5117e231409f812710be21c440d800705c61ae419c90c718d1059e2d68073082a13440568465134224ac9b381fb039222fc15786851e56220c35d977e80ef3c94794876302ce01da14ece872d4a3c620b3c1ab1e5a3c8c22f95a122ea22fc45e8f0b113a41eca5a91fb25e2126495e8e7680ef3ca477187631e5a16b4039841509a202b4791845f05b656849bd91751e5622fc45e82af1e1613b444e888320f6229c14e91fb0d764bc42f894131cee0714342855b03620c2c03b871502ce52448da43d186e2013c12580b116b60a8cb92818f03563b8c3ff874f0d8a5c3c79483d11c5a3d8c268862b09fa22fc45e88dd12ca1ed434d43d18b5a1bc436786d709ee1194265892b082a16b405788bf117a216444188a702f247342f883d10ed6193c8be86c289ef132c2d680b11d1618ac232892b09ee22f42908965287e2cbc74246d7899638e4232862b0dad1ffe027972503563b8c057818f05462d6c262824b0e865c3c79485ad0ffe3d347168e7f1ec6134419a862b29391ffe23284cb09f6132c2d680af117e39dc79183358a52104c46e889d110617648d186bb25fd07fe78f824b09e603dc0ff83351e521d8c7968f2508ca134425f84fb117e28c47908b270f1a1b7432f89ae8f4322fc49543359e521d8c7928f2108ca2c9c26884fb117e28c47918f2d0f1a57fa0ffc1ff049613cc07b874f1e4a008426292770f421b14794892b117e237442f84c51e423cac312848523ae1ffc8318e771e16197c19a47ff854219d434d47a18042131493b87a10ffe3c92400c5290ba91ffe2328f2912561b1445f88bd113a41ec4f092f109423c8c0e291fb267a39da3fec8c726c91e861258e2d1c6238ac719845f26ca22fc44e91fb1c2a06949318e23009a109c290876982d221ea3a1c24b0e851d8e1258e2483ff092c27980f70ec607fc78f87a11dc6092c79485ad0ffa3d0c3b48f5e8ffb3b8c3fe8f2108ca066c2d6807309961054057892b26ce07ec45f88bd055e1a1444189650d765dfc79547fd8b5a38a471a876983361da23fcc96511791e861258f290f423c923dacb2f1eb91e867718e251e42066c2d684651256132445e8f3112ca1e5479541ff83fe3c7a3cac6c50e0913263c5862b2242503a0ffc1ff1e523c9479184cb1e423cb4b13878d05ab198cb19941083ff1d8c1258f2509e603dc7948e251dc60b54010807309961b1426280b11e423c8c22f84c91cee0b6c79584ed096216ec2de9617300a07ec9b38f0b0ab61a1415782a129121c5434086130fa6182c79880772bf618ac0ff42db83920b6a16acee304f6286c0de802104f6286c0c7807309961b1426280b11e423c8c13e845f1e165044c0281fb26ce22f42ad8685055e0b5416b907b12ca4bc479581c509da01dc25887150d021f4c305840d1e6257ec3158b7e8ed30a143c6848519451d8e125874f1e6a3cfc9208e268e9f092c7128f2f1e4a11949714743ab7a38947978f231e4a3c7c4b988c72b451cde2908a088c37199412a861a8e531df41b647258b5618942eb46d7a37e13da369c04d16b11a9e00b8d0c8a83585c785424b802e036c68641938a3a52220acd6d91b69044601f88bf117a230444e88290852109c04881f70221046e0c98984802f005c01f926d1e49031601f821e802f005c1698f250996119c2a08f0b018a1ca408d918f12564d8445e88c1114e20a49c8855b0d4e0564498931d2936063c13d828f1e421a8436b894b1c4a1c9405984f10b724dfcb63911c82b303146d4411b88ce24ac46088291e5236a4498931d031e068c13d8f2112962462062cf25002e0b4c7858541097e03740308293018a1b4c378818f1c4a1d0c39b8f2526c21a2c49188c1105222fc04a801705a650fc2908467049639dc0ac811a8e873c9400b854101ba389416984bf23da1cde32f86d68e53150478580170da649c479646d7a79626841ea93610d1601b44e28923118220a4462881b08ce092c15b825d10ce024c57586b88da73c94353c06d138a3cba352c7fb26ed18c6312933a8b9b068c7a04553a556301a2a0cf250c623c8a00bc0171e3d04f62d99342802f3c94a8f8f250d4e173400b86a50996119c2a08db91b4e248c9b088c5117a2304438881b114e20a49c8825b2e721a2c049803d02aa04f46c4855322da502432f8dad0d720a144de834505be0b8cb78884c8d4f119c01d86928a833c949b18f250b9a1a942338923118220a42a0825b2e72024c01e81551cee4d042a981b3261a45b22a0cf25124622fc51885410b9a005c3528f191e3a5ce401e8e75268206cc8b6827b0cbe) (ReplayFast.packedGroup 6 0x3e24dec4c12aad15562aa92ae936f1b1438549b3a45a16248fa48178982205a4d8c825226d26be3129680934f0074a0a48838d92220a4d0c6c72c3d26663b881e92581265e8c08dce90bb373c8c08dd4856f12f44d741cf856e21740e749958cbe26b24c6c6432fe5260e0228b4492db0fac5f5496ba3025e0c67049618cbe2a62223c4470e1d252e1448e4492931efc984476b8d8a1daa4a3d3a92b19251684d96fb0dc924c63c69737210524b652593649257068cb5949238b56189489094809237218c00349199c7e47ec70b48ff83423f4247bc82513c923c636589ec91db34d47dd47f984b6095467342d58ff24d92142c78d050a0b5227bc07309ed2396b0b8f8891b3226c8fd48cd81c2391a0d8c1b10616028409848c7834a498a45ad63b233922ce21e8016910b015c54747898f1a59f43c4484f89da213a441c5bd0961219e14f943290a70fac984480b8e0e202a427c5bd0d9a12c2425c2a917e9205e36291fe90231b1c3a146d98b6613bc25846a7a35a179a2a3c7ab0a8d1a4e3d882a32efa00e4b5e468382d2040c0d390da8bd3040c96b868289970074988446589da1c541a5c4ed212612c214ec87b226a0d2ca7440af815e4c620fdc54d02d250d20b0c46b23f9005e00b8f2480ef011c23595c0802f01dc0b080170d4e36a48c084cb00e6119414e892b26ce07ec45f82af0d0a20bc79493931cee475c24a849b0e1d150e148969a8997038471242db85321e6c9bc429da4823cba00bc01709e601dc07a42118e2a171200bc21109e21b640b08077002e13cc14e82db1a1e01d48c084851e721194495975b117e3c3441793931cf2475c2a690d511f6126c54c8263043627c4a4792b1065e4acc87f42db8db2058400b8d0d23020b6c2658543289e39da2a1ce8308ca010c34944cb890a01d44ab84cb02d2153486a8a99043604c40c7854285b7058400b86d91a1a460440886d902c246044ab81690bd2132c2328c19031e42ccad2429d842202cc36c8161002e0a746878f3d00aa46042428a3517c64a3479c8f3b0a425d1473c429d8db20584265801712ae0b6c8c0881708ca1a4c60c804500865a9c14e8f48902f058424291810db248b494688118bd23c54a278e7485b734742328693008a010c685970119c9084616d8f1e8043008410843f580420fd2403c02116710536010814c90070084b5d40978042025a0a2c021028908e601082388fff0084a9447b5804242523cac02124ed182e010860a8ee30084ba7474f80424a7a3a1c02124791c0e01087028e2b00849c246c380424dca341c021254916be01092fc8a4f0084846451380424192258c021096100de010803685b71b647978465138a0004349416182c20b6c36c43d1850e3c7a16dd60d1e45058636c868302c25cbc7aa41618d061b640b0801705b6344c0708e2b0b5e3d5c36295b508ca3d44362807309960f4427c88bf117a20bc83d89e127264bc425084ed1cfa07144908f5308bf483c77143d19ea213cc04c86250e9d0b6e22f86d902c20b6c3d8877085b71b6422f868302c20b6c070804705320f443ca85130a4e1b0c71885111c29149e134845f053259e432f9267031e149a34dd5b71ee5144e02386c31c450f4636c868302c20b6c0708513031e1a6c38a879507a11c5614c82690a4d1a6e023845f099655b49c7865f0e2a5ac49208e391c6251f470a452780a25a8a1e8cf1b2482388a16dc04708be0a6400b82db0d8a56d468c851119ca1a6c66983d10a4e48140c78d031a151a6e22f86c52b6a34642888ce5008e5c9c16184f10d0a1c443df89e91a36444ca4995bf1dc64e0452597628d073cb400b807702c21b643a1846509961a6c26087b10ee23ccc3418f3312ae57040228f110f430a7c9bc477189961dc413d93d314be4e9429086232ded1dc6b6a88bf2702188cb55469b89961dc47998f5112ae1a6c7888c19178e0664b528ee28d07132c7ab8b210d051dc602384cb0d264e3c2898f390a42063c177819f20be39e23a1cd0f0e86344a3b1c109291105860b08f228b5f03849208e2a82c3058436c87632e5e1a9c2d787710982485432f956c8ee3038414a80470a261b0cb0745af8d4e09a402982950b5e5c1cab6865f044e054459545af8d4e038428985af031e09a40298771006249fa2d7d60f2482573216dc01709e616bc16d8d1e8ec73c7c3a1c04708be1a4a38acf710a523a22345d34925cd058603b80170d16058438a8daf1a263c447a088cd01c21d8a38ac1610d1601dc00b8da90f2a342c7878e7501c2067438a416180ee05846d78f331e2217a692d882f0f41058634584cb00ee117c3a181610f2a17a23b5c2a50dd117a62f48f0c8e87298c6d3468b9e461d0c34580170db21dac3cac6672ad91dae6858f0f01c2388c293819725023b8a3a1c68b00ee005c3a18daf1a263c447a08f5101c2068c3b1ce2b281620bc232977a8e9f3d4c3ca8f588e871a2c00b86d90e86005c3b1874f1a391d8e22f80e12ae6199c9029267114a583cae688372ffa25b45f28fce8e9f117c265801709e6344468c82890346297c29386252b7e334c68d91130b5d1d0e6858f0f1e2a03840d187158a4e388a36cc0771b511b5e33395628d871b1422f84cb2b42558c45e865f23de2782345c0770d151a6e6d780452b811a2e6d48f1f1e463c2c22f924e8c9f)) (q (ReplayFast.packedGroup 6 0x95c12781f701fd013eba484710ca9004e793801301b6013c2a0801308320f946d3895700ee13349728f1687cb0f9405987191e22369c78a84bd2a2a2174770852115e23c5a38cc4f10d8a2cac7c2454194ce013c7c3441981c23e02027c01301b6013a0f9c04d0cce123a027c01725ca07cc02780450e321062222c45d26c910660f9804f0026005c2a0807501c213c4362847f294e42e43dd856b1dc63cec2359205114a227c41b88c12dce140c7dc8fc70f4e245c19781e308021d6c40590fe83e7005c972804f002e150400981f304fe01d407090ad055e42ac0e28ee308fe42e43dd856b03c60c8c1389545088a12f420c951483e707cc00980e102ce3ce20f9c04f002e1504009898124b620bc45f882d20f2171c07090ad055e520485581c51dc607cc8e684bd2a2a153474249818b8e01140708ee3151207cc17783d30b5a20cc25e95152136466a027c01725ca013a42ec055132d013e00b854110ba01340278db690bb21742e38db71b5e12f4a8a84790a422bc494685ce8e332bfc92d454180262adc27886c5002e2cac97280e103e61504026846b02c2229444f88371182125c38c8f388a832ce46da41f39ea23ccc6d78f532b2e496a086c1f302d9004e0098f26809f199c23584cd2ac5004e59084e90026013c2a080e71c46389c026866708d609542478685021917e623f90b88a83013c15bc4d10a81043623f94a6809f2c84009810d009e4604715404f809e38aa086c10d23023c8a086cb21056e004a027c6c5098a02c48c6804f021a265c2fc42b7a5ca013c4c09725031e5c3c15b8ee316763d4c5818f5896772d6c36284c50162463402784e900f611e42a8d0b90f7615424c0d2e51301265e23c8a3493030adc77185f91ea23b9c7a98965130117e636284c50162463402784e900f611e485c87bb2e6615462b58a28856f1b1426280b1231a3c8c086d2d32a81004e590810d05fa17e400982b7008e388c7718161114a20dc92d96e71c4e240c71442b78bf235e2009c5f900260adc71540138aa217e4590810d05fa13047158e231dc638a4a8a9541258601140cb85210cbe004c70a45f996424b946d485f91642043417e8ee309821b142358a41161a3c5c787819728964e2a4c5c3ef2ce917e62fc85511642043417e8ee3098213a44c5845d294e1a348c08f5310d216c44cd8e7d2a8a03d417893792aba42424c5cb21021a0bf42a8898b1dc613444c191811ea63ccc4818f41032e512cb73498b9dc63c5c78888690b624b0c4cd8e748aa3265c086cb2125ca04342a88e231c6238cc496c04d165d17e69728b20821b2c8497285511c8e0adc086416d80a217e2086cb2108fe13a43dd84bd259205b4239810d005a196a2a8cb2125ca13442a888e50aa22c84274807b125a369c78b846b008e14449b28e75117e0144417847f1512529c96385f8925b1544026846b02c2227c46088b08aa3154479182b7856e03d22a8cb2109d21b144c58f151b4e3c5c787862503461544788846b125a4e2a2a8c5ab097a545459585211dc615442ea498b93163c840268b59167636d25acc04d16722cee57f8be4967301346db8b2f88d652340b0498b964213a4362898b1b362cac7a88f41034636ba4c5cb2109d211fca5392c71e46043603d847f217215942b584e9097a0154964816d021a00dc27486c5165606fc4c54b2b897a291caa04b278af642e2590ca67148b005c7f142b7897a0adc52282db25a12bf67c38afd1ba12996362918d09d229a4372879311c329942e28519187120068d188e110011676294859c963f199c235955b0a052c6e2d597f48d03067c3404b178332512c9c64b1598720cba586c46b09a21b5e02386d696071344314896527e92bfe418889f02c12bf61448fca95e318942d5912529012bae5338dd0948b0154242853b17c5266626089988d03189c2d593988717205cbb3865f04f6291218bc38b18f10bee36284ed0d0212c2024d57f13e21f6439d401385f60c5c024801310612ba63c5912126b508e611c827095a70a7cac24acf8dce4d249934ac58fd22d2a55bc4c10b721ed2215c5210cbe10aa558c2c303ae13b42df930913565442555c4f712ca00148fb4aa7816203ca41cc8392819264e15189929537429c2174a958cbe47e2549c8b712912a46427834a951f189c701494989e2071406989490c052a3608a947095135d8c7714a7f816e031c0784a79897a4242538c29f0616457a536c7230e361562534d57f14c1299e4598f2694cb171432d851d006d298e06380ee94c35fb42e2871f0cfd07960f481e522a64de2527c52d0dc9293608281030b8917e605a8103006d0b26164870e848749cc38a85f90f6d058e0b1880304860cba523c0b525a612c2521cd271f7128fe7e696311e6d22b602e8133115a22d251cc0a5044d28a632d8037144f1474086412982523d92121c2430e1d28763da83f5197d2856a7d94889427010497d8428942314a42f849f1865227c44e04a0f898a1b1493193790f265c3c37494890b8206f2502c52923d5280e9c98ce88aaf02d4081806105220c2c2ab932b0cde4e0a4fdc4c10d8a5d9c27897ad0f6927ae36489ec93d35d7c4c949d1890a153486d89d11532086c26549e586c61dfa4eec53b086927462a681690261155e8e485572b35271e0c88a4c8883110439349c5a302) (q (ReplayFast.packedGroup 6 0x1b144818161049e09ecbb3937921221eac3cc96e304ae19ac96883e51dd614fc015801b08ae147c22589c114e9093e27486c5049e394c416882f20f622fc17e825707165d54157870f0d1a0f9400d92ca871711c472085032f06390a17ec161049e0bf471f8ef72eaa503415788e91f490586127890308e20bf427484c10d8a10840b0827b26f242443d5865f0cfe26b4933865111361c3c83d82af2eaa38840cb8e3c82c3093c481847105fa394c2048831105e388471e889f117e065c4d6838b0cbe390c3a185031c81032e00980cb14ce058469943e589d213043629261243a19c4775425792061b143b885b30e8623a401586710cd6294c220416181960f943098161040e0bf406580131206093c12b846b2d72117402280bb105a1d047358cd519c6259467f42579206004c23586b91a710586009825701e6095c022820705fa032c009890302c21ae4b5c8541099a240c17e80bb14aa20b431487410eb225ac4b2928b19c51d66bc18d088e83336468294411a951ae636287710b661d0c474802b14a634c4338866b088311043cc96128a83240c66e96b92ced05864818045161a05846688cd7114a20dcb734257840e0bf406584c1002602cc3da824f0ee216a42db85b504ae150426689831a7e4b4440b916d1f8e33ac31489c68a83081c009824f01960bf4059877109821ed42d485b70b6a095c26685410d8a1ae43339267032e29047dc46b989821b1413f88190cbe29043b54541808a2d1468042579a8e341c856924f055e355485592d1038a45b44cd8cf68197095c57584710e821ae4065820704ae133417e803f04b21d64bc1894b0a062304414854092973614bee8da48eb335f4bee8d9e8e83004c103824f01f11ae64be80cb88e21ae412b820704b235ec2688067007e4f3c412907b01960abc4748dd68d73095c10380b30ee2375a12bc017040e004c3a080f3040e1d044a58471099a13043da86b904ae260413d87590f622d447dd4981807e57024aac6e50f621dae260876a9297081c26087b50b6a16dc05987710e821b144a5898108e225524c0c27b04fe1d6480292d12d392556103874101661dc4118894b12aa197c17f8fdc929702cc3b8846d249e3f0a3a0c24f0e8211c44819347099a00fc4a595c08e83093c3a0877100461d0c32f958f120609644aa934712952556912922691d31dc401584e90d8a1304984870f0f9e1a342a384408e871dc4016802b0d8a130437287ab0f325edc220474192063f3c2388be5106220a401f8259279e3932127c4e90d8a1304059972705861ed434690ab0b6a1d0c8a8921d0e821cfc37582f30c86204a103c013040e093c69146d78b5618942358654849f081c7c48207049e36fa32ac4e9058642ac98481c50f7e1b5a127c24f040e299c7c3424f8c26093c103801301e213a416190ab261207143df84710caa18942d586d68cab00ec32a916f27262a2478b969f1ce91956238882f117e239c78b9113051212f47d3424f8c2611b4288803b040e093c78b84cd0c4a16ac9b288bd118241ec45b882910ba388ca1e8d77279d093e103803b0026093c078440980ce11b401d924b2e8e489a127d113058642ac0eb8a89105e22fc2048f1c840f004c12782071a6d0a262748980840f081c06388e8840f004c07c8655040e1ae412c8471049e005c72585f309d21b1405982c321564c241f58fdb097a0f1c4ea8f45251611dc14495cf03862bb41788ad48daf1334aa784f88d7311c426686d6840f4d1c32a824f002e081c309c01301f1081e1038f6d0c26148c72b461389d21b1405982c321564c2430992371ea1081e12c8471008a477433392331146229456c9267001e01a4431881b10560a241038ac9066e255435c498185861ed485586132611093e12788e9802603c235ac8e71cb9093e32a801700261ad412780f90b561894266804510ba23a44758b2f105e230c9c993651a265c14672424f8d6a133432a8257049e3c7a35ac655002e004c35a80f91a360b0c85584e9261202cc02286c52226184c0eb8615246e2a24a118831105e117444f88bf240a239c6ad46b5802e195400989810c5603e405984e90d8a0b0cb93930921561a1434686b5132e444c30992371eb1265e05984e90d8a3de47a984770f8e48dca1189492f11260632a8017002603e412c84710166011427486c505864c2485583eb130212f491b85a90c26451c4ea8fcf03460a248f192270f02003c95f86e493030b0c85581c52e4e1a1412c8471008a1ad47a9911303ae2a244168831105e41e441488bf21ca239c00693b11e0d1ad612c8471008a4774333923311462294933800f00d2218c40d882b0346081c35a8c111591195632a8dd4929312f452385c323e52176161894921551c662ad85fe8cab195400b801307ca03e405984e90d8a0b0cb93824f21561c443428719098e36ba38cd2370c2636da32ac3e50caa1c6401f821f1af51c669a38d7c8cab0f9400b8655268e148c6c0465587ca11c41f29365118220a401f82590a834f3c6bd452391ea11dc00c8023146910662d6819b15d10f960098cbc84af11c44c1424f8b56189426682c3009e11c4032936520ce2a4c45e41f780ce013a0e6d08102b5072e0e48625266103fe2368413007e019c056862526ca4cc445f88c10222072c0e6889d105251cc21493cf0a46) (ReplayFast.packedGroup 6 0x64032845d142e063c68c95bf0bae236c46f907b113e4fe49028cd883e301340e581f10497032c1518231898a1b1405884ed096216ec053909083e3004c11880f70196131402682a32e1e072c0f8823100265fc423886c5016213b425885bb109e586c342868d0e4e1eb4ac8865f0d6623e440d889d118a477427f8099206908c60f880cb098a1b1405881cb09da12c4427804d054603749bc87ad06961a34387870b055e18449f280652e92209c412889d20f647749fc8e5683e3032c0e5804d002607c40fbc0f7019601340e584c50d8a02c427684b10b76213c151961b0d1a1c9c3d686ea83e3131436280b109da12c42dd884f2e1e0a8c06e909126f2197c3d687270d1a1c3c38582af0c224f94229806508ba0964ba48a13104a20a483d88c127f21ad20e5c0170026072c68c80130196013402781cb03e25c3c6ba81f7125a34c20fbd7c11aa9072e00b80cb009a004c02781cb03e303dc23b808100b6296c05884c524c22d6c0f841cb83963d444be8f6c8397032c0268f232e1e56dc01f846d2f7d013e05884c524c213a4b8782a30d8a0b6c84893792f5a1eb4346867f2b321c9c02d851504621134a28404d809a013c53380131a65013e0658013009e072c07b81f3898a1b1405884ed0962213c14d82568397013c0268a671fca39240fb8fe681ff072c07f404f8196092c026c013009a03dc14e951d00260134027829d1a2234dc164801309d2586c342945b08ba0e1413e82550bee07cc6ad43858026343a1bbcb7116f6030c570837d06ee0e145bc8b81175e0d1c2964369935653741b4429d8026013414e80f685f702041f2429d8196020405884c524c20a7417d805b08ee4a2c0f843e5aeb215f422d429d89d2032c26286c5053a0bee009804f1a32344c4968d1a840b0694102425785f60e220fec25716fd07c62748550809f07c40fe951d03fa0f9406580b1098a4984027808100b608c427487770d8a2fa432d8a29028a0fd623b942287cb4a2c0fe423189d223820fec013009a032c05884c524c2013c36281fd016213149308a69048603049a441fd87ea0b241c4827b03fa08c477343898dd2253cae841fd84e607f2164c0cb0162131427486c50f9626dc3468a910f3e49cc39f8b308487020405884c524c213a43628a6914ca090a162c4c509d21b1414eca4723a1087eac995630c4a18ac2688e66840f015c0d29504840b020427482052b3251ec9f285850aee21ea102c5c30b7e293402b925115064b1cb25404f809e07c6026801301ed013e009804d0196131436281f104e6197c103804f040a1d143a586eb04f6145c12c888d1ea1081606580810026013405884c524c213a436281f104e6197c103804f031e16fcacc865128f64f944e0870f0e1615dc2c2857d0ad60f1c2c1887b25620c6c1ad87fb0dd609ec28b825915ae3d420f8c0cb009a081c02786c501621314930801324e64d2413d820503e256643cf87470e920a74139823104b211c45ca8b7902323abc75b8ea90bee3afa102c6c5019649cc0c780b1098a49842df804d002608143cf87490c921034139825917022e6c5bc83892da1013e27486c5019602c426292610b8616fc02685a90026013c37495d10cbe1d143c0894f04e6566432889c10e1e1c2c1578b290ff60b14204821f0a2e2534728827d1c9d0b16040947b058a4f942bb85850ad60a74197831b06b5013e065804d0026013c8a981fd81860964570404f809e032c36280b1098a4984026801324e607c4acc874904e6030c0fe42318cce145a0f8c4e90d1a19740f882c8809f032c05884c524c2013400986c50186013c37182050e9209cc0fe420589d2170c3db9599122e1a3432e91110e1e00c40698184809f032c05884c524c2030c13d86c5009a004c9399153009e5fc4570404f88e216fc32f803f04624d9445f885f04b20814027423184622b82026c0cb00260f9422b80b109d21b14262829b24c2574438a86e90e8a1edc17d804d14c202c4262926109d21b1414d95d10e2a1ba43a287b705f6171428a8440809b063c26286e90b52291c698804d1a3258742358a4887cb032c22b818f07c9115e05884e90d8a131414d92612ba21c5437487450f6e0bec06e8a170c3e39b400c8a610e8a13a4acc865127ca27048888a0d029e06121f2c0cb0162131493084e90d8a0a6cae887150dd21d143db82fb01ba1e041f284090b8a1454534844188ee5142204c6c5148e5664328870f055e1024268974a8813395c72c8471140e1c921f2c0b109d21b14262829b24c2574438a86e90e8a1edc17d842114c21314362829b0dd2197c01f846d0852226c83d80b109d24984ae887150e8a1edc17d80dd0b525664328870f055e087cbaa8e4a843f00fc23684291142426c3c085f10e4a1484294829d043e38721c5c4e905860a24855930907d64dda17ed59924c1095e5cf87e51741081e23b8206849f1fc45c04207897a13a436280b5148e48dc3728437086600643a38a73038f1a34acc4161929248da065cf27002e032c6df80cb0026348c06582070026058412780f308e200ec26087b50b6a16dc05987710de2095c96881c704f627a4584425789821b144aa41c7838e3e92127c013040e032c0b080f308e202cc3b884e909821b14520876b0cbe26b4452883727f609ec37589fb0d1a45420b0c4e90982)))) (q (q (ReplayFast.packedGroup 6 0x3f34009829503ee19cc017809b02ca060a121d599030d060e00980e1030500be0f8847303b63f34009829509d203c4161802f21564c244d58ae7058a090c20542c5864e10140f19147013e062a0fbc013052a13a437382c5044e432417a8ae683e313a40f8832906460b041c890ab22c605320f8c01303b63f3427486c5052a5ed408081f7077e07c41848db306ce4a0c3a794d312ee25c41ba897b14661fec5128be907090efe009805d052a0404096809d0f764a1a0fbc013052a040402e81db1f9a485413095d7093a36cc0a69283077e46bc01b81df028607dc45a95a70b1e083415e4409820a14f409943e58a7a52221c3cca1193a1fa4625437785824c243e68a2a857b2b84b298b4684af017440a837683b7004c15e867304ae13a40ed8391052a03c404d81650305057eb45815e857b095c0ed8013052a1b9c1c3912f044e1d24545815f01e1040602e802500620404b60822506120cbc15e9192877f01748d783848723004c14a824b070f09a40784385865e4a0c2b5928702a50dde02e93c7270604d42bd809d08a90d2e2b38620858b0a5413082c5013d0b562c4945883a7040c14a95d703a62b3a116c22d24ce40e481a8ebf099a18c2164c47108d6356a116ce111be6382c66680412ad5042e13392830a25041e6138bd30722319204fc295003a00c4083810b044a08b4a4482672d820af404f42c5852a1b9c130899d04ce48ba130c68b0dcd095e009969904ad092e160824a84af076c078424ba6120f7c17b42318c4a3d120fbc4e903e60b0442941f3aaf24a0c85c41f1820602d418883092b324b5c97392830e9e1b9a0edc1f11b3606fc0a681f7005f004c27482c3261226ac85583eb230e0a5413087cf2226076c30782f7284200bc43295bb23a607cc1188fd483ef07c40098295037e05346cd84e905864c244d590ab07d6020405981e3064e05240fb824b15ce090ca14424b8e9e2674373424395ce1fec118c9e315e907de16190ab09d24c241f581e3029e508c22e8fcf1e8a18942d58654829b0b0c85584e926120fac0099187052a02cc0a687cf0aa62854aeb414d80ba0fac14a81e3029a569c10a820d0dce1a9417b41f1802613a41619309135642ac1f59187052a038493881d722c6074413382f7080a508401788650c924ddc113865f03e208c402e8103025a22b40fb818f0a4235d469c84cd0486331c9f68d52848716ac42e92db0ba908c623981c303e61a6c46741f78026461c27482c32156458c14a826705ee101498483eb2842074443281d700ba040c09688ad031e14840fb823108e21334009918709d20b0c855916304ce0a5498481d105ee21941139271048624dc7ed42438cbe2c946f6423188e228220fbcff32b6e07dc2388e6e83ef20dc8b78db683e30b0c85584e926120fac0eb9377230e03849388fcf1faa49e40f981f11a961b5c6a641f1899a11c427c8a4b03e107ce23981c30f1d07c602e8103025a22b40c78521141245bc6f241cb81960c8c1ec90ed0785032e1e083bf068e43b2027c0992059004e7938013002d01365338fbc80273c2c00980cb009a072c02782a31842016c058877103e2344a027c1f3019602c426292610d8a01349538013009e072c39482731a5e09f412a837683e7032c0268013009e072c69641f1ac2e133469c41cb819601340e586c51325072e23880cb009a5cac06580b1009a013c3b88f2304b200fc3338ae52ac613347e7827d1f85013e05884c524c213a43b886c505364de4bb391510d1a5eb2026c017009a004c68581f7009a032c0f9801308e203dc05884c524c216a41518b5b21224de402782310396197c3c080192e4a063c0f841f7809a004c685804d1e2a032c02680dd03e611c4b8780b1098a498427482a316b61b1412184ff03ee23143ca884f049616ec40d961b150a1a14346825b0d661c9c32f82058f5a1bb20fbc0cb03e65c3c324804d01ba004c1398f0d04b65c3c1218b9a83e7299c0268f87009a004c691804d03ee032c16486c5098a02c4427926103e608141c442438c563c72102cf8904f611c47c0825b1e1e17dc78e41f783ee01340098d2283ef032c0fb82050c3e13a453c84c50d8a291c94581bc840b01347c480cb05360814009827304f607dc026847101621314930928b04860b143948257290213ec2688e4084af096c45e907b1f16095ca068ef084af0ddc71e4205809a032c0fb82d5053611c405884c524c20814121825b04ad0b563128f1684af09ec1c388bf118a216443882df055e42ac0e28e75239a3b8c96991d084873ee47cc8e8d034228242908440840b4a2c0fbc04d1e2a0814065804d03ee11c405884c524c216a412b82d500820d2c3129365048622fc4c4889d12310d2e7cc89891c810b567478f911c7e0a7601e898884873ee41218e8c84af08140658013009a11c44428a9d1c463c5c0c782d51dc50816065804d0162131493085a9040a3c447878f171cea1894121c1a118f9081606580b1098a498402b8205048507de23880b1098a49842d4829b08ae42449bc818f0cbe29a43c0820703e33c547888a111ce9013602680168397131436280b109da12c415193790f5a119434697ff27c9013600980cb009a072c12581f103ee0a8c26286c5016213b425885a92e1e03749bc87810f5a1194346870f0e160abc308845b08a6) (q (ReplayFast.packedGroup 6 0x2ad409f86da809f004cbda84e90d8a025c90a867303a22f0c01782db053e5dc404d804f031e028c38882c106de08941dd830b0429089600982252429028e14f937712a22074125404f8026025c90a865f005e0b6ca44829f2ee249c411682c5009e0414009815f029a042cb6084ad0ade028a116c09b0026025c90a802f044b0b6ca4489bf24c21474085415182a22cd2085c01302be042c0a6409b8026025c90a802f053e5dc4a66814c812f00bc04b87a7098a1b1404d937706ce057c0794151968e1fcc589413982a2147a04dc09b0271088e1988953044d026e36284e90e22131404d421592d236940c88e7282970f8c8a24139898a03e204cc62b2b8d025e04c8499093a004c017829f2f6a13a436286e70ce604e41828215044608941cc87af012e4a0c01b8243029608b4207414b89d2100c3d48649217e1c8c1bc85a102964eecb5742438d8a2fa43bf8763065d0896262822501f108b63e387cd29124a0c01b81090a362c52112c013005e0a7c3738139043613140a6411f809e047c4b48c0b1b4a497c7394139898a04e407c41539942327c3f28c4a8273004c017829f0dce13a43628099098a127409c826702be042cb609283013e04240a481bb29125bcc1e083c30ef20ba209cc013005e0a7c37384e90d8a026425e84c50272471c391814d0806051e85f82ed0e2104e6009802f053e0b24274824b0dce19cc32f86c5013212f426297b5027211740a683ff08061ea43248153028e090c2e7878f009d054e0a98c392bee16820a9c4e9029e112cb57414783760e74b3541398f7613a4009802f053e092c262812b07fe0532095d28325da0cba04cc02f0026126414f97b501321eb43cd86e11b3a00c43938565014714f428f4099898a03e425e814708ba004c017829f0dce197c27486c50256063c24e849901460c2c02e810f098a07d4169815f020246bc0859287292a0534a1a8027073a0ffc201858f07ca15dc2c4832f0efe305409c81530e0e07840638225056a0d0c12b822d0132499c0ac8da084af30ec12b8c16856b2ae461f8c1d0682095e1e78233056908965d78b79173608945d6422d8d36368481642258fda1cc20a3c02f00260a7c26286e701f21eec00984e9098a127414f815f0202042ca4a802708aa05341ff80a5065e051c8ef414d81365a32095c013005e0a7c185814d0782127424c80a300ba5ed427486c50dce04ac3398be9235e041486c414d805e004c185829f09d21b8412b412b89d21b14017801306160a7c1e1814d025608b20a6c02f00260a7c18583c307820f6408083ff029a07841c240a386160174af18103034e2484acd92d7013a15ec0529423167d00be0178013044a498c26280b124c20a8436280a3141e06f42e183888147004c26280b105420c249bc84e900f6498438a8107291208541f38519014642e2184c2a1098a4242175cecf2092167481342258026102c339802f098a498cbda822501ee07440de84c50026287404080b124c2016415084e90d8a1bac1b38715149a0f948d78a830e9e5c32112c013081619cc0179263098a02c4bda84e917861c540e88727129e06f4082822506121d3c1bb9282844b004c05880590ce613142748bc30e2a5ed43938105235e498428a82a102660894289824b250d089627480590542009c04182252d820bac3e69308881700bc262801305424242204c69b1ed5064e23f8454820f01ec029803703264982050c74f144e4982017c1070026028401786c501ea02cc1b384090f7610160b28404881311fc083440580f6014c05490b9041e0514afd43e780a61022116c2c900ba04d404e93c70f7642f41128027164d013e116804e85fb004c02e84e90d8a19ccbda86e1100e119438a8a4d07ca04ca164c01d2bd904ae4ad834f025507ce3f08ca083a302d417e40a58f7607ca050c0a503a2041c03d80a32172161c05081c308e62b8a052c2c9005e041c07a807b014a42e427494a7002609ac362836727550efe28c85150b410e46bb080368593004c083805300f60b221b3c4e903064512188cb1315c20b6457d42c988fe02a2162c2c91ada40b215ecbb316fa2e7211dc3eb078d07de2a7813083ab07545f541db98a21aa462641d1820e01ec01786c509d2076c0c181d083e30fcc62541db8026041c03d81db04c609ac05290b90ad60cba0edd545020d074e628869d189d04ae52b812b04ed07465f580f483070fac1f3871082a3162422a412ba0d608ea092c74721e1041e01780f8809f380c8268ed524be40b2017c013052a5ed40af802f037e070c05a810300ba46bc027812b024a0c44184959925061ffc3738acf03a655e491887270f260cc432485a0809f004c01781bf016a070c081815f0306042caa2802f038606fc0c181db031e03c405a80132f6a13a4339959900ba0a54081815f0216201c32f91af1f9a49c41618ab121560bdc8b181d121760d444568521009e11746d1404f8cbe013c7a7865f23ca3bb2027c649020e0544933804e8307004c01781bf016a070c02e8103235e057c14a95d7044e2b3c134916301e105466fe8a8f1bfd00be0af8151005d057e27482c10722214c855415183e211cc009818300f603840af8013030609a40a882bc8307004c14a81f70dce19cc10d89cd030507de4ce89bb04ce060e17b809b858603c2017c1f103b6) (ReplayFast.packedGroup 6 0xad45cb438580260e247ab8f3f01c2011c26686291ee2347c1c5846d283a4e3cac588bf163e14842e888dd07090e2eae686291ee23d2c2d5878b23c50e2605b84cd0c52004c7ab804701ea0e24ae6958a87130a640238629002611ac2818b1f117e237444e89ad28e2197c29086e70f020e167b88f1b0d02574c744959b1dc50e0627580810c5213643e088c5117a520c48988b70d0a460c22d84910e310de63168c0486ef0e541c687f486df11b452f4363850645049fd435d994258bc62541458f1605121a6d40d11de4e8a1a1c6a1193108b611687a886831f846014337a3ea2f9c3b791d2862f32845b085fd19190c361868af5177e0df45e4430d861a0e3c1c08c22861b2c3c1bd8b04861330043f48bcc860b2cd461d837d18590bf61c382fd0fe61fac65942fd870e31543f38c5085f732743518c9885df1cf411142eb988e31dc3f48c7a85d32d1c5628b1285b731dc63d87e118f10b56623831718510b2662387f118f10b1605a84b0856b1f6c3ea83230e361d72050c0a124590a2625097ac84d7135437b4267816e0bba00dc01d00350406339810084af05a44e8424b89d60bea121c4c10a8d08c605a8590845b12141a6422b8e7221da114c6471385089633689a0843b1524b30421b816a5f8210ac4d90df900460568010841f01742284205898229020f9c52324110796234852a83a31b3c56e419388de21420b2c3290cad057e19b862e829b02b41ae4149967a1aac58e41479f9e08c47e641458346478a0a0c53d246104fe38e87210f6d04e626297ae8253178c324401394ce004c7924109934e4f1a079c7770e4e146428a85a28037146c00d40a18b1e47d2017cc6718ca1f84631401b828a15ca009c02f219e1b1400984e92f6a006c2609151231a16dc2da94890dc900be00d84c100264854009867309825ed427486c517861e648a88eeb291227b40159234803713a401780a1003601ec0c98013053e5ed42b280f282030c343d687508143004c00d80a1005e0a7cbb884e90d8a0404084826904d61ebc20741098d8a13a408087af0211047e20482150251042e7a988691c550426009801b00a6041e03d847f0f7654c2080c013005e0a7c050801b021209a410d820f0202042c867810682171e6c1b183bc8203004c131826b09d20402084c013005e0284bda801b0ce60744009829f00a613a403d847f2a8a1eec85c80a90aca5d840b2948904961e6c3e88363219e1c241de410188fe04aa051cc9d03e6327a050c013003600bc050807b0dc2126427486c508fe1eec09590b90aca52243e889e48143006c009809786460c9424e847f0809006e017801b012e028405186c500260a7c376879b0f5a5ed439385bb03c903ce37387ad10d5028604b801b0142028e262809701f102860098a1d01ed027e2dd844e81370d3c5694097803600bc00997b509d21b14050809701360b6c90a94890ce615b42dd8a910056008c09c409b8026006c0508097005e0a7cbda849901361b9cad587ad0f361c9c2b68c3902be4a0c19782d50212147a04dc49d0026006c050802f0dc2026c0af84e900260a7c0a6810b043604041e1809f0375028605884c524c2213c65f9214812f006c04b828901e1025e009802f00361264274829f2f6a025c37395ab0f5a1e6c393856d1872186495580f0812f004c017801b012e026e1ff82ed01e2464485540978026057c24c849d09d20534085821d041e5b040a481450c31013e27494bc8037025c00d8013005e0a7c027926307624de2038cbb30fc61fb45da404f81f2006c009802f053e025cbb884e90d8a0b6c0a3401b802600bc14f80972ee2192404b804f00e2004c017829f2ee21b1400d86ed0f5a1e6c111809b03c9006e0278013005e0a7c04b977100e2006c27486c50de20814050879b0b8a5eb428685190a2a1a4407c926301ee0edc1d2840906ce55dc38880d316c231fc6168c8d1896328461d8739027e0f2c11540a1812e013c0388205095a004c017829f01ee020405087230a3a1d3c11283bc814300bc009829f012e5dc402780710ce6081405180f7023e02045ad84ad0cea17142ac877d077a1d3c050976102821682051c013005e0a7c04b804f00e2006c10297710cea197c07980a306160ef43be822582960dba102c097009e0796362918d0f6a2a9a038c013005e0a7cbda86c5016a49842e085c32b325224102401b809e004c017829f012e5dc436280710dda1eb43cd82230036498404dc5c50a3230e41df90bd044e0edc93180f88037006c01689590452256c9bb4071809e004c017829f012e5dc427486c50cbe19d411687810f3601c40f2948924c2147428c85150b5246bc07b808106ce508c3a7957706de1c441dd809b250e0bf204dc18f03ea034c11283870b36026a116c09700261e84017411f86621d741de83230efa0dba027c013005e0a7c04b97710c92013a051c2c5023d013e009809717861e04017829f2ee20e2c938804f0162498c930818f0b52028c16284091ed63dcc2eb909b1186503c71c40a38026025c90a802f05b6522402780b124c2145428c85a91786498c1db818f16b65ed433981d10f02197c14f9771071649c40fa80a3044a13a41c393770656092c4f783be81471e0432f90f906b2028c112c21505d6189c7b24215ab6e571a051c1e10137323463f8c2d16c2))) (q (ReplayFast.packedGroup 6 0x3d403a8173036f10340f88f3e82e71f7c0db82fd07560ebc6168bf503963c6c0fc8b9b069e05cc13841cb8cea28e491641b7939243e41ac8c1e82bf00e407f87df138a192208cc7df056a087c3df822d0145035e01c862901fe1f7c00980d7023219248c080f900b64b2c00b415d8b161654a2841198fbe103410f40d78c5203fc25e87df0026035c02d82a32efa18b4373864902a6072c05140d7807203fc4e280390c5203fc3ef80130c92327c15a821f0fc203e41168c9c807306dc31480ff08421f7c00980390f820ad432485c7136646042a2815d11aa1e642ee85e303d2322c21f8b4b01ae32cc397815f29d630cc19c81190a62234c410830106fa0d720afc0130fbe235407f84bd02be0de437182ff002d057e62a838d1e41057607f87df0c92460425e801302ba1f6cbfb862d06521b9414d90af01e2092c00b415d81fe1f7c3249181136612f40098cb502ba431465a83cd05e62ec437583410d922b1c62183831a5e09647c14039836e133431480ff0fbe004c01c88d502be19242ee85e30bc226cc0f49181087e035c17a822b29d6597c551830d06ee379a115c0ff002608aa17ac8b304f61b8c1bb82ff1bf108ae25e8aa30781035e25e89c90fba0e2407886e3100e035c17b415f916618a40af822b193a0bf417982f517ea2e6c2a291f529d630b40fc8fab0d5e11dc630422b8fbe0cc487c8c2d06b2151455a8c7f022e005c9458e8882bf18a43c087df02be0bf417982f517ea0cdc5cd94eb185a07e47d08fb3071e248a0afc13f13a60cc439e87dd0e4e30b4625877318760dcc7a54039802603fc45984cd0c5212f43ef815f0c9226cc8c080390fb65fdc31683290dca09ec14d90af06ee03c41258df880731f7c31484cd02be00e48c0822a86831f7c1a0438798061f84600422b802e347c23b847105b500e62a284bd071215fc2ca866b0ce2514421a8eeb0eba006401c85ef064a22cc0c790af2b1611646fc415f8fbe0ad410f87bf01460d4c115838682bb108419885990b1616542bf815f18662af46458c7b1926119c39a815c856b1f7c1c5415f856a0cc42cc858b0b2a0e242bf8c33157a322c63d94cd19262ec4045815e8713162c2ca8432843f1f7c10f434198020d041bc4377916613f445f882f01764c5c0228e9725163eaa115c7df05e6087e1c48152836f18a436780ff097a10843ef801306e20a6431681b70f82087c32485c70f6256d4ae285452ba232d4338855d079e322c39981b5218a31741ce8c3318861d943c8893b10f22244115852f157a143c2c08c92836f03fc25e87df00260a6431683c30f6256d4ae283772ba2559c33891810a8a15744de81b7079e43141fc83ff05da03c49238c072af633b21e7c57f0b2a491c28f801d17c50f0e07f84bd0fbe004c14c862d0c9218a414c8bf50fbe02841ff82f517360e1c05183ab185a4a3c1e143878f5243e433886e6814318a43ef8153070e02844e48331173630b41e1c1f91e350f063ef830906f1072e33887a881970a6c9a087b12b6a5714a6381b70196072cb7f43bf8cbe536a1ddc04108da558a1d2d38b070b20bc45f955286ef13043d882992b6a574435340ff81fe3caa0bdcbcf15f231cc2f1817b178230241bf8bca86bb2b1c621421f8fbe0d7465083ef11aa537c5cb8c4505ed03fe07f8f2682230a9c1ed913a81ff18a400b8399022203fa0a1d7f70faa1ddc25840ff87321f0400b814301fe0b4c31487df00260ddc1c28649043e0e941f98e2905625d44688847f28f2085646288bd122622dc10a43a585a6103462a94df181a0e561588e24870b13143ef835d19425f4c1f9862d05620a8c714437785a61f7c0098e2b05625f4c324834d081a269462a94df181907c60f88f4a828703fc00984cd0c52005c516814306ee04446dd4377a72e125a0a1c0170c523d5c088c38128f103fe78f80ff01ba0e1408880fe822b004c6ed411180260e946dd40ff828603fc26087df00260e5414d862d022218a43e08ca1152e0a6c602934101ce104c00b843d069a04541bb8e1519a6012c236850318f622fc45e85950b2e16242be889d07f632cc55e8c8b192610a4396866102ae1494842856086ef18a426684fd0f82231445e88c9116e0ddc9d18b4b035a3b8a08ac4cd1c52344473d804108da4cc4019938f10d204540d68b4a82230a6c9a080e7098218a471b8e890222347a1cac3851b51050e0a18f32869b264c0db82a3235a157210fc1b70546286c07b414380260e147ab81432dfa03742668629077637a20a1c013070a03fc7ab84c10fbe373c14d862d05364d0407387c1098218a400b8e2b1a2639f41a68ee3035a5b84736935f16965c843de9339167e0f8c87681e71866050c0898abc822311b420980ad00ce4cc4a078869022206b49af8f1a81ff0e143ef80130c920efc31487df07820e5479f862914de29ac3ef8dbb1ee238dc0738d1f008211b407f8947043e3c6c35d865f02710f0631487df072a3d5a1c2c38500260efe1d28f2e877713f41c0c4eb01021f04266862907010e963e084cd0c52005c04084eb09fa0e0645e8381290622dc15786852156181422d4385870a0e6479180170f82130405b84cd0c521f7c00984fd117e20bc9fd827b0c5a03c423f846b18f50e660098f2e870b18a43ef80130c920e141cac7c107173284b1788d50713) (q (ReplayFast.packedGroup 6 0x3cac0048167009a092c14e80f707a611dca28852120c6197c0fc8f3f184a0ad4578404d9e5600247e3816703263efc0268f391e66133412496291a1d092679984cd0492580473c424988fe190c0d9812902d255149a0962d14ee5d4a0c9c00911da3cac004816705ca3efc17d8fb90c4a13342d58f331c4e104c05693b71e7e064c31284cd08fe0bd4235892d2c02318478682491cf10bee713878d0c4a13342d580ad1e66104c9db8f3f05f6064e0c98d0e85f73ccc23f898708d6198c63c844318d50bd603d85f885cb005c12542b584f65b7a14ec8b31f79059e0048dcb01f23cac0048fc702ce092c07a801711da46041e9829d1e721334a428e78853b11fca11856b2eb2475c2a686832a8a0d7424d8a99047e0ad4aa38339122e09c40f18401101642aa125c0091f7d059e0048f2b04960a740b380f8853b3cdc6d58fb9053a3ce2125c0091e56092c7df429da1a20a162d58625066d092e6e584cd2c9903fe48980fe83630a1c98b415dabf6041a004c00902b901be020806e80133cb40048d351c4900267988f2b00123c9c0d88b9283a321a406441b18c861334331846b28224f0c45f88bd0002227483d8425019214841b5886882bf4b5caac95e280231484af540099e5a057479493331e4e3cac0af81d11a6a002400b824b1c4a11fc2d584cd290222f40088f2f0cc611acb00898718d639dc86181b0849713341428f2083a33c9c79584cd11ca4ccc7938f2b00120744459892d1f0d035e20980d7236d09262ba81b0845b41cc771422181ae25ca0e8c47f0822198c2358c6a82bf2e4c0aec0091e45002e0ae80108013002c0048f2711663fa2005c0091e563c9c0e8815f00b64b2c23c8097097e54548ca82212eda194400596888443025c25f95150a4208840c78af11fe9088625f8479232a54543a5861f18de088410c8fd12f26163459a8c2d060a0e4c4448c9e82bf00240e8847728a2418c3a584bf016203dc0af8f7c83a327140048db900123dbc79380f900123cac07a8625099a2d9478c835d1bb23fd40acd4851d45025e3128ff480132c8404b805b25960022005c5750af20bec63040098012025c7938f2b099a056427e88bd117e237425f95410cbe54543a5852101b611e403d805b0162074433d864b130e194469592c900165a2407d822d0b5626bc2ad85750af230b41258785082e3274afa945283a3056426684fd117e28c446e81d11e52092479041d1897e54542908c6f031e2bc479441598c4a3ca2004cf2702b2005a001c0030012251a0acc09700b64b2c0ac415d8df617ec974400b9c962fb40058ff682b3025c0ac82e51e4e3cac13984bf259211dc8319451238219440e8829d0c4a2e6c0ae8ca485cb025c0ac822a853b096c12a8d2282b3056407b4249ac6e12943c441d19c9634dc14e8ea082b3025cb958f27012e12fc0ac8f2b099a13f445e84bf02b213ac05884cd06ce11dc324906328a25d64a11866f0af2479c342855b039632743af8715068a327c3958755124a25047b988b70b56554417a85ff07ae1f0a0acc367023d025e793830106f203d407c8055259603e40e8809706023c9c79584cd05ca156c0ac84fd117a22dc4628871117e28c45998dc709d60df412481c50c02124418f41d181ea3cac7938625012e03e423c84cd2902231445e8871116e0ddc0e8837d85ca0abc16f824d2f261604425409781f20c047938f2b012e01549658dd4812f03d42d5862508f20b94bac855b0d0a520445e82f5012e376a180cf27002e03d407c8055259603e423c97590d0a3cac793830106fa0e24417925b1e290e2643688f91e2a496c41a88631b820a1c12a90ad0cca186c17186dd067e1ac21bec4cd0c4a2d9478543019e4e005c07a80f908f23c9c79582e50ab60df414384cd06022d7c021918106ba3a82180c62323020d7404b811f1d063dc498b80430d7a20d47498dc10f024aa4180896086fb5d6434282870156133431285ab29022d7c45f88c5117a002441793a910e222dc17a94c30d7e17fcaa8837707ae0abc4a187c286f322cc6e84377a84658fc8554367816611dc0308437086a19dc0af435d88f25d6403d90d5012e1534aa38a9886831e5cb3a4339a84651ec2b28796866f068ca45864c86332ee416c8bcc861b20d408b891a82bf13ac04094232eb24e9c2ba857b0ca2057c20e41f9897e545429d84792e66550402d80b1130e07e4253430188f201ec27582e52eb24e9c2bd856b101a204cabe979285eb136445b88b90c0246c4be2413782aa04da15ac0552a2a10e424a91a121d5092e39a872b186108b69f183190151006e018801a836306c4aa2422b88ee087e83194512eb219448e041f9a34a01ec3a590b9083e07c603d857b2ec2144cbc941cb8aea15ec55a41b785fe42c4bac409780f6121485c856b0aca025c2a5857b223a5e4c1b395fa812f121427487bb2a2a2a6424d809706ce04aa0b9c1a502064d2a0afc7150aea20243ba80f3096104a632193f681ff1af415884dd1202320c35086f881af210c0a640a1808e0a1cb04946680eb1f9c5c087dd175900e679380d701fe1f7c01c807501421b8c094861e8143016c21d858920c501d60af803980261f7c06b88d5007218a407f82b50f8201d40db805b0c520a8cb928bf50762028203ac0130c520ad43e087df01ae235401c80ff01f2) (ReplayFast.packedGroup 6 0x5ea0f9c4f3002611dca3d84f101663ca425d854505fe45a42dc865f25764dfc2f7953b0d76063c8b5973522dd05be23b94230ad6156c16190ab038a13c40408a732a3a13cc00981e3064607cc7b7854505fe462c8b4816f2342169c3118f751dc63a1c266920c83e70b0c8558477284615aca8e81e302960c8c676947b09e6004c79482ff231645a432f90ed257607cc13d83bd22d5072e7918da902b2005400b8f2909e6004c23b82ff22d2197c0e58e351c7607ce72988351b824dacb9841cb83e611c40e541f38f3a0d720e5c06709e6004c4458b89244d06de26084eb016616cc44184b10d8e18d42b389ed265228020acc1591e45058631a944482b3005cb6280b3002a13ac79481592a3a072c0db803b097607cc8c592cb08ee0bfc2a2816100c25d64a1191a10ca242ac857856b25760c94194969503c6169ca9d8623288e562a0f9c4cf20ad072e27580b31b7206de965847705fe15146c386712f7105667948da92e2e06dc3678a8705fe197c0ac41b788e25d6c78d416188ee06da0acd71f1ca5025633586710a8a12f49b792d0805f21a4a874015802a34b400a829d005e00547dd402f802a171c2798095016602042758159002611dca8e942328f615ac2b2816107a65cf425f906328a2087c8d28677274e15d42bd8715083e447c4c780f30a26013455a802f01160af20b0c47709e65ccc07c415989e605640b0419b83363b8a0b0c4eb010202cc23b80f900b65ccc1254159aa3a171c27983d32e7a056402687df0c9211dcbac942320c6514463095470396022c5cd4159ae7a016c25f84eb08ee073c0d0906282af1c7451b41478e0242c4374411d8ffa503204ad0f5002b0054686405fa34a19dc20f40159e46025408e80dd1e46025408e8017002a017c0a384772846156cbac951d02c207140ac815702f318947954157899e51e4a4288bd1d0a22dc0ab4159adb236dca3c814990fa055a0a3d51d0de2171c0a385cf029236e40ac80971ee9056601d84cf2b15052623b94230ad65d64a8e84eb01660a6413084772eb242ac15d821a828f11dca1185652a3a13ac2e381470c56189434d8f7503425ac20a3c14909d611dca118565028e133c0ac414988ee508c2b284eb028e36e202fc54d08ee5d64378805f0872508c2b5951d029207cc0b041498a9a11dc02f843925165d64a8e86f12a921bc46dc8f7500762a248588178828f12f40d096b6802b133c2e384f302921af423b951d2eb205841188473002a51e4b6c814700764e8200ac8bf117a20bc00a423188ee508c2b597592a3a1bc402f854d087207ce0f981e3065242ba0f9c47709d6020437894ab0461058634290ab055e59444898362802b07142e3916f002a201477189232be1052637885c708ee5474a11855b03e611cc0e18149038a05842af88bf117a20bc45b916f02ae38320b0c477284615acbac951d09d602cc2e3816104c3078c19486952e2a5fb491b416188ee48b427584bd28461594bac80810166068421b8433003a152c9d3857b23d20c6c0b0868f22c6098417882f306b5068625e86710341052623b975909d6020485596f30576070c23990af0291086e25e90af2e2a1ba20f9c477284615acbac951d0de2017c2a684390ca207ccaa481e306521a520f9c4772eb21bc402f854d0872194442a90aa823b389400b96c50de207cc14b861f031e11dc83194510a422bc47958477023a23d20f9c0172d8a11dca2885212e6612fc2e381f326be063c0de8af104363caa1b1c8c50abd08ce07e89911e5507ce9a38f0a839f11dc4ee41a1a48e291a04acf2f1e46025400b951d1e5611dca11855b058642ac0e2815711d6230cbe541798c4a1334416882f116e22fc222837682af13343129550812b3c8c04a96c48193155c5444095819212fc0d08017012a055c9648e8882af005c268847109f622f483d940d097e4b240ab8e84812b005c0ca80fd132202547bb847711ea418c08ed1bb010a42ba04ac0fd032a264401e84d10b5a05c423893472796528427d82af049a22fc46e809510b247340bc801708ee514429081570baa04742ec8f172b6e0dfc2a18ee4834338dc25f81a1002e4b2470a41a1802e065423b847128a214840ab8a091c65055e23b945120c612fc05891bb109e5e02064c0c91dc6055c00b84f303423dec54e8e88834312fc279801325923a1a0abc01714a212fc0ab8f7b1e9606840f984771eee5144238873682af294425f84f300263f440d0847720c65144290874b0a7611c450485271ee9032677180c9097e38949a38e771e1606949af40c994a23c843c681a11c4a019c268803d08e24f2c27d8b232942248c11988bd02ae41ec06483d5039d086e25f847709ce159c83194510cee14ec10d435d89a25cc20afc15f12410d162df95d4866f068c14180bd106a20cc6e0909b066d0ce64219268866f068cb1b971d126106c612481b083f313340fc431f8506453a182c287049202ea180c423263d0bee32f91e485cb118436942b587e60d8a13fc6632b250856158821484971154a5583908143198c050424981fe20d2110c415044107de18781f683f31344732419384fe095411e416788d61442026c009009a3cf207bc8b300b64b2c7de404d81ee059c02680091f8e092c14e84bf08ee0d9c10f40f7809a064c8c080f68327064c0048f388327))))) (q (q (q (ReplayFast.packedGroup 6 0x1660069105002900f615783768023047c051400f807a241a006cd0d001a13cc00882d3266500366868017015e051c00884cf0776197c006800f13b24412007c011001a05bc00784cf0776197c236936905420164a6288bd09e6004c2098ee3036e3cac1c096471e621aec3d289ca801f056c267846d26d2230441488bf10be01049c781211e16094cbde8093001e080408b8e76824311b49b484cf00824e3c45f88c11052217c29081b31e16094cbde8137012500360a380af1e5211b42678041271e048400680af89e60e62006cf29001a11b402084cf271e14a473b400d82de05cc931818f099e0eec32f800d08da131404080b304f6081c2d781ef010207b4279801325be4da445f84cf04f6104c7718f2b0c4a02ba0b9c011001a056e790827d1e15051e0358010801b0044006806b85a643d2006c4f3002600347fb806b001a13ac23684f30026056c266816f05462d6c26285371eee47ec44d90792c3618cc0a390aa82b70104006806b08da13cc009938f0a5205bc5ad8ea480d7003427980131ee213cc0098011001a05cc6dd806b099a096c020808109d602cc2368f4b1eee17dcb0d85671efe1a1433e863d098e123c9918f1b0cbe05ea035c25b008211b427d89ff117e2314460889d10e220a4171910322ae0f240358069067a0732006cf29099e11b4020938f001a0486294816f16b639da006cf2108da00442678041271e13cc874800d02423ca42948f0b118e39da090c46d26d2230441488c510e222fc44e82532f7a024c171806b00d23ca419e815b07e24202006c0111e5211b49b488c11052231443888bf113a216426780410336096c048809305c627fc006806b00d20cf40ad8ee3109a16b4090817482f7498c15085af037905ce05b816fa20a004209dd6d527a10346a2c80850032009427380d1034e0d84183812a823b16e40d485e881ef18e409e88990f9615c42b681df29720f74407401180223c7a06ec2672715032e26784cd202500760d194428023007406e801080671e94b7a86430dd657442f3865313d5004600e8011002a00cc00b84f300263cbc06580f7023a11b4798826126d104762798013023a133c2668f76823b1e9423684a90c4650745a1836e81ef13cc00980cb08da03dc27980131b7655cc29c8da681ef36dc6dd8dbd0702140a065c01709e6004c0db4033802a3cb4b8d8da8803b389401996c50022005407b829b2682130c00e805926be53140c78ee3046639da00ec29b268211b473b80cb003a1a4c0d7889f0c462304a0740cb81963b8c0628f1702363e0a07bd6c5002a03dc149811c81ef005400896c5006613442618041268203dc09d805926be53140c78ee301fa26449e18f748277005408ed7b104a103de268804127863a1a00ec4c30b7206b4a62801d030e4b9c0e285ed0c464cc2019c0112d8a130c058803302de005c31a85b323124b6452e8160806705ec00b401181ee0374712821f09e600cc00980f7002a08c400884d1008211b40f98e86802313cc009801100ae019c2368f75023a4d9477188bf02e62302008c13b09e6004c128804109a211b400b8ee30ace1e0c87b81c50d823df431588e7083223049c78fd110520042128c0c51e3108c6bd88014843f00cc00a8e4b09e6004cbd88f6e82771344020846d267e0714a1390f702aa20ec985887a806700cc71240af91ba16b497980ae80df55cc71140339e5203dc00a846d00ce01bc0198f77023a4d9477188bf1182227441491fb02763a22019c033002904ee02b952280df005407b8f292f6201bc7bd813b008213442368e8903e714a49c7413b89e62a7402b8a17031e2d6c26284d1016211b400b8f4b1dc6139c06287830ace53ec2d688831e3643dca4484c9038a3dfc31e8d8b027101be00a8f290067019c268846d2aa61e0c45f806f006643dc9fc889d04ba094409d82b3039905662b393b281ef13cc00a80f702b211b400996a082b3005407b815909e6004c0f9821f2db23764020846d04fd087e27980130082381cb118e0483e713cc0098db9002e36d427882c3008211b4b0d8685214a4f0c3319177123a228c246959304f609346e0862b0daa36f4b4d880482b313cc07b80131b720054020966f1af103deb6280f7002a36a4794821f1e5e11b4020801702b207ccaa988bf046209861c08f2a84632274214865f2d623cc20f9c23103463c820acc01709d6020402081f304c242240eb85bf21561b9c0ac82bf2d6234a41a54261870a2a22118c46d271620bc45f88b0843f3ff4794846d0a2201042678e872aa655cc45f8f19271e20bc290938b1512566c7a4421b831e366c68188fc83e70104ab241598102075c84483452156485c37340f7802a5c6cb054015802a05647dd401582b2005407b41cb8342092a07bc1592e79005607b801502b23f020bdc1cb02f505660ac8d0c82df130c05886c3109e18d436589ed06d5017e02d84bf08ee073c02f906282b3005c0ac801502de3c8a0e5c1ad2dc2130c27385670c6a54ac5de92e10a6505ee26180b109ce159c2d9896702c212c44cf83eb182a077c196971482df016c9658f2882b33c8c0ac81cb1b52005400b82c309e202cc2798013010211dc8558a7328f605bc0ea81f31ede12ec2a282ff22d216e495d91a126fe211c94a85ef2a761bfc0c78fff1fa2500c15689b9070e) (q (ReplayFast.packedGroup 6 0xc7f7407780063c9a037c0031fe101ae0018d1680bf000c6a1404d800638ba019c4e70b6612c200bc0031ba500364e7861680130ac48cb400380060034035804d01c20024279800d00be004c00b8f3f12ae01dc26692e51eed000e03584cf000602640044003801a000c0708f1e800701ac05b84f3145a000c713800d00d6024c0378033002e11fc023800300be55541d2865f2c1e5ac40514093800600cc03780171c4e003423f806b008e017c29c9565014500ce019806f8006025a035cda9001a036c026c0031c4900ce0378003818e000c05b84f3145a000c026809309e6017c009800d002e4b9423f806b019209a401995451d12059c7b840c989e6017c0098f3e8067017c2608003008e013404984d109e6004c14a8033014656e4235940080d70134035400380be024c0649263031e0a8426284f3001a013402984d1015a004c0018f57002e504497288bf117a3ddc4b28ee3298a081c7b88e890b560cd2064c04d09e6045402f40a380be0a54006826909e6004ca7180c9044d0136004846b01460134004804709a257044ab8f1e8147028c02f8093052a003413480c7002e01ec279804d016e11fc94281690012011c0099555074a197c23994e3044e5ac4064c67d06621a7a051c05f01260a540068269018e005c03d84f3009a02dc23f928502d20024023846b2aaa521c02f813b0f561ec4545404d8192017c04980c7014613cc07a82a10196081c771804d17323c7a026c00d009a005a065c00908d600240649369117e2274b6940c9801211ac7949369001a13cc05180170126014c45e805f018e03d4931818f05424b94a6281ff1dc501ae02f84f3002601aa057c4c1006502664ab807681270adc004405f9e5a017c004800d09e65d340498099125e389a04cc05f2e26002204bc003001a2334799409380be59c4004406b80063d5a02fc05f001236a479584f3001a5d34712866308d6133400693c32c02504400088bf117a227483d842503a214843b48e7680b308dc1904055a42208e201ec2c102ca599a004cf230007000c27980131e5a00340018055002e11e403d90b90ab60164035805f00120a1c01e8097066e026404981c50ad645140ae4099816601ec23c90b900aa3f3c2b5815d17d607540e28ee30b5a4e2449980fb1d0a00dc18581fa812f000c006805900be005c06d803d00d60024143918109d243ac346807b08f242e42ad80551eda15ac2b2815d17d6052c0ea83dd038a3b8c89585b11d060604aa281690a9a095c7b98a99041e06fc09182192cb100f6004805f00d600f4785925b105e22fca408f2a81270524a40400980123c7a035c00d2bfa016202fc00d25ca005a02cc00d0012005c02c807b08f2000c85c97430162017c83194512e6607c202cc003001a13a4875868d08f213cc004801300aa129c25f80f48013000c00484f3008b004c7964009801a03847128059008a0a4400682690006005c23c807b2172015400482c107f20bda022c03d001a005c051806b1e1601145d18625009901ae00684f30006004c04c40598146005c01e8f21051e0034142804da5ca3caa01ec00d23023ca2004c56b04da041a001c00d2302005c794804d001a01542798003016e00f405780f48007003402a8003015e3cbc0068003009a13cc07a8479097a46540358009031e187c37182cd1e3e0e545a08c168013000c006962100b214845788f2a8007013402c8003001a11e42798f751b723cf47bd809701b651e400482151c6901ae0068479097a4654b10807b0b1a15d4bed87a2809b3ca40518059007a0034b1085211e565d14578819903463b8c7908e77239222ea01ecf2d000701ac02c81f9007a13cc00183d309fa22fc46e8a3101ea3ce427986cf009a003423c94510a42024c577901281271b3c006847909e6418c32f96e90099000e7948f2f00d601640fc8093014605e457b86bd28f2521445f882f1e423cac73b80030191028e00680e71b51024e02c86cf001a02640bc80928133039c5434093801a01ec23c8c250cbe4654a3f8093092a14843d1845505e25582049c07b08f246f2035c03d001a038402c80cb1e7e003407084f307a613f4367804d07023cea01ec4f305a600f407a82d3007a01ac02c81f90d9e003423c84f320c6197c02687df0132192427e88bf14625a0c3c0811880d700f416984f301ea016401e81f905a61b3c006847909e6418ca28865f0a42013404c8ff7024e1e1caa1827b117e187c46e97aa807b00f42678f2e807b003423c805901b600f47948f2f0d7a3cac312800316bd00f66ea97590d0a5b6427e88c5117a244c45b8ddb0d7a1be401e8dd680b34b94006402999ba06c467b400ba0f6002a00ac2d304e613d2006c00d002d00462df84b0801f096c007400d80d6024c02c805b2596024c02c805b097e045c04084eb0166003400a82d309e6028c08f812108ee017cb9981cf20c6508ca28947b0cee46942b59761274e15ec2ba911f0e2a00dc3a780f30efa084c30f81bd005233b48339145100610040088008824312fc02d808109d602cc16984f300121f7c0a184772e66073c831975928a2092c8d290af274e400438a897f2189047e08b80930456016208bc09309e6004c02c805b015f11dca118565251612f404084eb0166072c21b40a3aa3a024a035c00d00d60052049c00d1e45) (ReplayFast.packedGroup 6 0x6ccbd1862304aa03b4162862301ce1b1400984e3096e3d6c7b98f6d1e7254b44c384db092e255c2ad857f0aea20b492c88b71dc602d425885a92b3217fc3df81cd055e42b415a8f1502023d1212ac013096e138c36282548697012c07381c100260d2c22e84870a2234621a5c1c1002612dc36281b30c463ca4162c52924be4e4c0cf865f128a20ca12acd192fea16a416295ca8383004c25b84e30d8a51ac142845d03222784be7404b81ce004c02581c106d206cc31184e30d8a12dc1a58113016203a42588d190a52346c687885b1dc617041958d0b04e609543338b95238e2e92089c0e70366188c00980c701de36d42948db11b6e54b44c385ab10b615fc2ba85811dc602d46438c5b15660744354959910023204089874d18550da6243847b1a290d2e1a58012855b03b465c41c18026138c060c48b221a51aa024c01309c61b1402481c104c20752025c0e70d8a004c271804b01820ab40d9432b8542084a060c0c101cd0ab622e848713c2226cb0a40c18026188c02584b709c61b1415680b101d212c42d4832b01810ab600984e30d8a0ab4195c46113c10ab644d836f1b69030644d88db1a6e14a48d18a950ba5012e21e804b0026138c36280c728d6117424389e12456226c65c8265010f021c4c6842b102d021e3628013096e138c05884b10b6e1f6419a81f106560ca40e586591616021c0608a82852f13b41be836909560dda073cf23070e3a8c14b838d070e039c156838b08de14447b7438b891611bc4888f5e855b0a5c1c6838701ce01046dc84b901d60e2c23782ad01d63cf47af90fd13610a5e1c38ea3071a0e1c07382971b720224063836b88de5a84077429781d60a5c156c2ad0a524f1479e42ad81120ab214bc4b909c619042378f3d06d60a5c771438d870e046217bc4ed08c60bda1c3c0e70112031c1c380b72e2203ba1c5c63b27910e26bd088f6870f01dc0738da901d60e16bc88f1e8703118c19088d886ff072442b436b850a0dac36688f081cf039c686437d8c76138ca36845d06d10dde22e89e081cf3c8c03b837701ce3c9479680ed2cae3c7a1b4c63b09c609bc24c849b06d10de652296a111e65b721bbcbf700ed0dbe23091fa86d301cc26b907b114e4bc483f81c5055e111a1b3c7870141039e791836706b6039c7968f1f1cee0a1c443848b1e510d9e1ad80e706c702dcba0435b80ee2fdc68640e780ee03b4698836301ce01dc0768ce901da0d6c68e436380ee03b41aec4e908f651ac69b435b8cc6497a073c0e7069703b40758cbc81cf01ac0738016868b1c843b6972c8673004c27184b70d8a0cd639d89f1078d012600984e30d8a070402481cb05320cd219bc01309c61b1438589c12aed0cd609f972d07c24dda196c0b109861b0a190c4d7082a02b442286bb13c10c6e38f968685ff1e1c8f142f7a8da12acbd042ed896a1b0a161c29903d90b064ab9212857f3ce4a8d8f5a8493138c3e5863f04910aee5558ee2856f3d7c8e28f628567031478642ad9e723464bc88f6e82f705ec78a429d816a084c403429b9cfe046c7a1429784b6019c0209525279e20e47ba4293ac923a1c4c28f74852351048fb425d935a09ec12e42899e6a3d7473f895724b10a1605a85b9096109fe00984b70d8a072c1dc86e484fb12dcac3426d8e8a194433f42658d8a004c25b84e3016212c42ef80c303d9084610884b084c31cec4f893768383004c27184b70d8a070402486e484af16e405a84b10aaa0ff20d2c6c5002612dc05a84e30962170c0d88103034a0da412b425d8cbe072a066c4db20f622dc0668603055e1efc0e64257abb2060c20342518d8a004c25b89d505325adc0f881ed0e8a4bda125c6c50026138c0d68b8a84731f4c24d84e30a0e060c8ac418da2f608e4054413d87362b1a09ac1352e4653a207bc81f29e2063201ec4ed027a22640a781df030600f4257849b01ed092638291cf095622bc19c861c8467028c08c822b012d08c66878d1d1a2608ae1248496843f3cd478691d91e65059673e8daf00860592093c4df08fa01ecaa5405f824e011c02f421baf4a3e1a008c4e10021085629088d0823b3c8405b81a3192e047479442138b82170ca449348840346948a540a78966138446b80a683ff01ccbce41fb82ea010c67741f9aef234020f9c0b70435057e0d3815e82230bb408840398be600e20f8c4ab051105ce0b9977083df05cc5e141ed82e64de20eac173242907460b99260839f1704a2f401b8056006a0e6c2650025072e49c8012836f05cc3da41b3926a004a0d8c1730f2906b625e8a4683531c543d9411791aa1f543bb85e68197045c18280ca830f344c5658f3283033dbc1828f3882f73d449108d1882f31264285405f80be0c1409141759a7e0c146ab41659eaa0c14799402990d2024a005d467106a20b4489907b09ba1bec00592e90f7e05940144173896e004a0b7c04102cf11bc2804165838a52fa0adc32d0d2a4f320a5c2b112e64b34bcc414992be050c55e41478c6e30f209dcd131eaa26a4788400d801a1862001c003147d04de0018fcc824f000c6624123800635aa090c0031f59047e00190408233000c7b4411780063b4208ac0031aa1041e001902881e7000c76940e1800633ca06dc0031d01032e0018eaa8193000c7b540a380063efa04cc0031fd9025e0018fd88127))) (q (ReplayFast.packedGroup 6 0x5a820c1c01701da0de404b417989ae01cc43f4173ad523d420b5c82d27164fec4ab826682a3402477f967b20150376023946701b904e61b08183030904d60c7852123c9005e00b8f22810f15242184057820601740d3830b2bc6566c0af809d0b1a05e200bc015018e015c27694fb002e1b1400981b1096e18ec041850b08ba121c09a8a2101de220c09c808700820acc12d93cf104a0bdc7924087802612dc276863b0a16121c063845d0362020c68580871a2904e6a448138826b005c00984b700ae18ec276850b090e117406381b101060054a7d80eb27d6012c0f387cb0f9e04d46de816302d606440df8d9b05e605442c7859b066204c20b5c0410096004c07584b70d8a0a64b5b81ed0cbe07a421484b1113622942d483211056425c6e241638a92266209ac013096e18ec276850b090e11746618cbb010f0a5cb6d404b8d8a07bc1a28206802f005c6d481a5009601da00bc01701d601da00bc057018e021c00b8163026a020e31d847b2792516411c84990106077c4f9416380ae005c0438015020a04d66dc81351b6104162df863b29f613b423d8104826b0a5cb1541058ace5b348dd861702d61a348944057802a031c1ad80410386004c27181d5069a05cc02b946b08ba3cac26d88691776096c78f40578d8a004c25b84e3016212c45ad80572fda04d409c82a103da0844082853d13a61464884864704525cb44f887c502c6168209ac6c5002612dc27180b109622d6c02b8a69039649cc10881050a7a030c09a41d586b6022406380ef040a0d6c0e1804100ce36dc26d886908be11bc5dd883b04b222746d3923903a9081ea4481d4840b0d6c04480c701de070c3628013096e138c05a84b106b6044c0628da683cf004c27186c5039a1c2c17381cb04da07b20e1c35b1b5201dc07581a5870a3cb20a7c413236505060d384ab12424b5c0f39559029e07dc0a0911c82e72d6c02b8207054206920a3c0130d8a12dc08185c302e606440c7827b0bae238c447839705f204cc2a785e5028e56620c8c1cb129e07b20b9c5c302064944acc87b7028f194437240e782d2014400984e32f4e1b1425b80b50206069caf184b1060e494409681f12b32194452781ca810f0ab403b404b81d2343201ec2c501dd005679180e70096005401e8086823720b444d825d1ca5021e04380b7002618ec25b826f08ba4f240d880890d8a031c07792210236173c93381e50cbe0754748411b842a24447744087802618ec25b93c90d8a138c0438d91016203142588e91013e04e2043c6c50026010425b826f08ba18ec04384e3052e046c915889b02aa362405884b10c22109c21485210cbe16840e586e505462ca2043c32d1b1100f60738015009600f40d8819127161b1400984e3105a5e8425b863b04de4f2422e8511042a3d6a01ec0e7002a012c009863b096e4f2404484e30d8a031c01e80ef14420cb425885a9010e051c1238f5a828f004c31d804105ee26c2043c01309c63cd41c08f38807b004c31d84b7279206c427180eb007a36d47718db10b5a0e0201ec01301d612dc0d886c5018e0bb4ada803d0372051c0f48dbc802b012c00a80b70112031c07782050096005405b80e70026138c043847b08de05cc14c81cb03da197c19b926704da0a742e7417388de02dcae781c31639021e0258015010e039c00984e30d8a39fc23189e1105a079472980492b9e09ec0b942058096005405b80870112039c362801309c612dc063828528d6190422e80ef040a06e49108e752432075200ac0871d0a021c025808901ce1b1400984e3096e031c109825508f603bc05884b1002a0784434846f16b90056044846f1cf20cac00a425588de39fc362801309c601044f08825279e096c73c4213810e039c1a68d8882270a5410940878096021c0738113016e022406380ef0112004c25b8265279208a4311825503223b8c9c590771066193c7b642558d8a004c27184b7016a12c42d481f104aa1a34acc817b0ce60752132c2651eba0ad47ad42658026138c362846313c2046c44d81c1951a0792089c067002612dc27186c5050a122c0e08191271620b483d845f1eb9021e08980870096039c0098ee301fa09941a6829b06d2117423d8f5d06fe3d6a1b4c1b30c463ca423796408537010400984e30d8a118c4f08825113647ec89b8f3884cb3b8c6db85cf1321044e043804b00ce039c009829b02260d34132847b06d109963628013096e138c05a84b100ce099429491eb06560aca132c08904ca3ce21b4cf5b140a3cd21a6c0eb0025044e073804b010e0a6c3628013096e138c05a84b10b82170c2d48db51b6211ec9e481130c4609442398c7c85371b1400984b709c602d4258804108c62784412889b279e47ec6da832b04b23c52132c32b08de005208dc01309c61b141c440878096010404480e70d8a004c27184b7050a122c771811b069a021c14d8f5c810f099400984e328d6117424586c5018e48ac4f0889b010d046e04480c71b6e03bc08d95b51b590d2e49389e104f6226c4ca81ca8097012c73b42c5890e51aa15ac5ab04ab14a428893af0c4611740d94215816e54cc22e8205126e06e410a404b81ce004c25b804b0c7609bc9e484871a2a004c25b826f090e117414b889b23f6346400986c505da2444a70404b81ce004c25b84e30d8a012c1a580c106d2) (q (ReplayFast.packedGroup 6 0x6ac79686c5246e030c2e18190808b1204a28853b20c6016ca8980b109c6187c0d084e3007a152c29d9665090212cc88e84b10b865664100888b22a6518456d858b15bd00f600b8d1c806b0054240951328a214ec2a58f290b56418c32f980111c6370401e81ab006a589c8e240358f0e02c425984e3223a12c42e182011e1a00d4651403d802a1204a898f2920c6197c30f827b141500be03b80eb1b5100a605886c5054608440f6401da30203ba00bc6c5035900567918029002e02dc06380ef018e005400b801d007a013c023848b008a012c02a8a89105a41ec01797d51dc606640628083052a3c5a041c3bf0395015623796a1023641ec0178f6c8097005400e803d018e013c0148d1b002e00a400e803d0916011468c8b171dc5011600a801d007a031c00b804f08f602d402a804b008a5f540e8811303ce08a405a81d10b8606cc58889512a06063c2379442808b02d4063804f08f65f540d981d10c4616a40898229008e031c0228fcf028a03147db4045820602d43dd84e9034e050409c8045250e0f1c25881f7038e1c2a025c017016a007401e848b009600a47b781d1022605ea02ac0b5002a007401e80c7002e013c025847b008e00a41ae8d1d1a3608a40d981d10b56348431185c30b8205141288d10809f0414041404b8052031c00b80b701de005c01497111a19011624d8499020613a40d3892102722cfc052403d802e02dc06380f100533c8c00a801d2a8a09349728017008e00a402280ed007a013c0258a89106a20b443880a11dc659ec79d8f751f9e0a0c11480548143005c023801d002a00f4014804501da013c0258a89105a0bd42b2847f02d2014497280a12d4e3b8c4b28f74814312dc0d98575014200ac4ba8b3703d9028636284e9042207440f686e50b8a0a7cabf404f89160112025c47f25ca3ce47718f6d1ede125c2d88869036620b431180cc807b007400a80170052011407682f50ad6551423f87bb09d201ec0b48051018e040c940816d03d600f4025804f2f4e4ee47a484990936218478c815d0f9a03dc388404f802e007400a8029007a125c41a887102d2551402280ed009609349728957009e01567bc842f1f9d013e00b801d002a55140148103016a00f40b4804501da012c02784971066426c9408987016e01540e885c32b320644b2282a480ab3d247e896b31ef9013e022928109d2013cbd38f6e809f05a4aa2804501da012c01e9281049a3dcc7a2849712ae2a6a025c103016a014402a403da50202d402280ed008e11fc9728f3d045207440d980e71f8e16a43118fb9028a3ce2014c01d002a005c014804b050e2f1441a8871007a031c05b80f52a8a093423f804f0c8e028417187811315013e5e28835103621c414384e9294e1a1433180a105c60b7c358913d067d012e0148015002e007401e80c7016e03d436782f50aca13a423f89870096191c9dc849b015e099c33191e50a4250ec3ab875b0cf2013c3d78341037e43441558af2815f00f406380b701ea01ecaa2816900a24b94081818d02da3ee479c81a30cc64794290943b0266083491f404b8052005400b801d007a031c05b80f509d211fca5386852a8a09340b492e51f8e012c0c680dd04ce20d441986631036426c35891e50ea614842d386231e721e1c88595d31e01012e7e390d11f723ce484e8f3a807b031c05b848b01e900a6367801d08fe1eec4c3807b002a5514972801704d20bc42088663021a03b406381e100521e745ab4005833201cc24f800509ed007600e803d1fad012604f81ca807b01cc00e81470306004c27184b7002e02dc00a80c7007a53ec0d8863b16020a5c22e882d104a03bc124804b0092344c01d909715123e8a024c0130a9209f495681632dc6063c8d38d5a807b051c01e81d5002e060c00984b7028e0074689803b09c61b1402497a313aa11744f0882d1fb6173405c403d802e00740c186c50026138c25b80b7002a031c12b803d28d6042c22e81790d0a1c3c17381cb03da02bc130401d82e6051c0c1801309c6005c05b8015018e0074a7d80ef009634549108f12803b05cc0c18017028e02dc00a80c7018203bc0c18017028e004c27184b70d8a0124bd189d508ba34547ad8f5d003a3d0a060c01309c612dc12b946b0182117408d907b005e3f9a0b9c18303be005a0a3c183002e00540d28f4d0026121c0d98623096e09bc27180ed058a00540b480512f4e1b1400b81e91ea2255c7a98f590b5605cc05a80e7096226947a081f10f16051a0b9c173057507a600980ed1e6506960098487096e09bc27180ed058a5e9c36281a503be3d6c24b882d12ae3d8c7ae909d2cf63d0c0738ee283bf1b1400984e308c20d2a0d2cf35018e118491589e112a220b49c5818f04ce082ca8141839e46060c0d281d5802e070e05b8a62834b005400b8183038606940ea8f5f03aa121c06381df04de126c11c81e91e6a3d6c1b38f6283d3138c3e58a3d1219077e06381df031a43449fd88351b82198c79a8f5b2c6e3d0a0efc0dd105a3d6c771967b1eb9075679681d521a259520eac169018e077c0c681d483bf0a5c41680dd178a4db4af18f80831b121c271816900a202d40818057034e05049088139031907565ec80dc80ab069caf180548387060c00b80b7018e0694271803c834b060c1b180168307005c0c18f231476) (ReplayFast.packedGroup 6 0x3a92089d7a51ce9039e32080e6821f5514aa394a8821b5994791410b9cf259947994045838629fc07e96651e46343402297d4820b00dc751404594fe0114b3280fc80af00ec0338037104e20ecbc5404594fe3c8c0228d0d00ce031c08280fd00ae48cc7854105806e39dc7958f23008a29fc68680c309ba02b44fa8105105a20cc41b907b114e426c85b8f211e5224ac0a78f310de608a41e28f24820b040c25b803b1ca602e413d818f020a1bac97384a10239041625184ab0bd101160228ee280af057c250805681f711bc681404581f629fc686806701863caca0685b11076210c417889d008a104c729938b029a4c1c13d81970d763f4425b86e90cbe11bc4d640459a1a3caca06883d115600ec5aa8a7f020a5994061804509163d42082c0fb02e2343401b80c703c23a140b880b7037200dc73d940d107621642d881c90076065c148817707060dec1ba8acd1582288c56140fb9a1a03ec416907b281a3caa07dc0fb01fb00dc73b40fb94fe03ec25a86410386030c37896650a9204a410e81170f62031c0b881e11a1a019c06180fd1ea63d640858f550f821af44da930681fb5f5468640fb9a1a00ecbb18f2881ef3ab40b38eba81e300dc74c40ef80525f3423092e31a91039e3d8821c806700dc7524023a8b2008c01940dd896e09ba066c47b28b200648dd856709be020cb39946113f24e5201bc005006d020e96a8454809f0524021c08b176100de0418077008600dc06e828a806f00dc02181c300ee020c23d84df1e463cac31d9459004603349ba804e819b11ecb8886631a36497c68c84b50065013e0278d1c80870334041807700863c2c79184b30516018401e9462815325bc791404380ee020c2458043006e01dc041847b09be02a49ba862316363ca2054d6a108de34643688d1c8087070c01bc0770106137c162808300ee106c7918077010652a4342952d0ab64b9479780cd006e3c5478b85ab0da23c6411480ed1e3a3c343e086270562243a01bc08300ee11ec01b807701da3b8c07e8042806f014c041807701da01ec26f847b295602d401b80fb00873c7c029808300f63cbc4ab82b1092e20d4418887110920b7c12680a902aa3ca4021819f240d0336041807701ce033420d8d0c81cf3c8c06680770cce03bc68f80ed01ce3cfa077d7a5019a01dc68680ed1e3d039e06680770106137c92f97a51ee20b1468f40cda4423c8c03b808305160334771907701bb159c79540cd9e5e242c041807705163cb426f847526ea15d42b281a128dd020e04180c2815f00147b0408381063c94a8488a9113a010c23488af105649ac066868902f25bb40578077015a037479180e72fae3ca2073cf151e32028435e84931e2e17ec13540dd9e4603744b78f1481bb5f5c78540cd88d20702057c083272620b445395091e49020e68680af010601dc5c580c1802a3cba041c0af010601dc5c58f2501823c8a062c4b50bcd02be792800501063cbc32f8005015e033406280c100ee010c08780b71ea23ccc320897312ae20ec41780bf17f606740d78f40819b497c9c98f5724063cca062c0af021e02dc061816501833c7c4ab89a2815f00140219181015e03040c08f7081834e4c416907b0182030e0028f2e815f0014039807712de02bc9c9882d20f63cbc060c9731e3d02be7b88f1503263ce2052cdc12e3102862409532810703b403b40558486491a019d1bb28b257e4019404fafaa3f7a025c46312210116a848fd6806b0014037402f800a34f2014c1ff2ae10076240914a800b00540028077002f12cc240826e800b005403b966500520014465802e800b3cac014801500ee599400e804b006a012c00a80772cca00a400b8ee3003a01140028288809700a406380b7002e03bc00e801500ee00a400b83032cca2e2c241824b0cbe14842d5804b1efa2a7c743404b80963a2c73c895710e5012e2d593af0c4e3cc200ec0170052031c00a80b7003a3ca2022c48309660bd401ec5752791005e014801500ee0c0cb3284810966138c076850b0c4600bc00b8ee30b5a00d47428f791a36010c0a291e31f9e1e043c382c3052500d677184db10d225948e5882d1405005e7958029005e01dc00a84b30902138c285862301da0c0cb3285ab006a00f401d80b91066426c2ea8521143e005c796403d89c6339401e833b275d00d62d580150966138c285862301da00d401d91e30f0e3cc201acce51a42010c17f402f80ee005424084e328d63ca2014c01500ee0c0cb3284810052063c6d4951300b65144831861f0a4214ec32f827b005e3b8c794819b032a3a147458e7b10e65c94743402f802a5144290906300b6138c79481a1005e00d4022402f831e005430f827b0cbe00bc795404591fe3a1a01aca5b1e5900be4398f30805300bc6d48f2b002a01dcb32803501d23b8c18180291a4226147454029802a01dcb3280351dc61204a8980e9008a21a402588db018e0784a28853b0a4212cc271862715de176c3c5804f00aa25bc0148273148606f455f4055930a3a1a027cd1d00523442025d07b20f24734a068ce4808b3db474189851a3100d600a8077090251442a5853b20c6544c05883030966138c79480351e763de488e81a109623dd42d485c30f0e080465182811e2d00d603b801506063cc400a80770606544c79480e90162138c3138035008a)))) (q (q (ReplayFast.packedGroup 6 0x1dc00a80450c76000425b93c9005a3c940258f288017006c26e802d105a41ec237803b00ce20c4414808f001600dc6bb400b80ee0054022802d08de4a8c0c7806721ca209c44e94710a42234400d84dd105e394c13d803b1776071491980fd0c76138450c8a8903e63e22000c00b0232002c00a8d1d018e005405b836b00020054022800b01423f7a005c001003a002c00a80450b6644fc3c08717031e021c0508023051e00a405c938b0076352a014c001003a002c00a80450b661c5c0c7913f0f02008c147808721a220b4a998015008a028422e847b03ba43f480a402380361af477d80bc803b0054035801b003a005402280010d7a002c01d80970c6a15242d984bb22da441c960865f031e06d43c080b9026e029441a401d802a011400086350016006c00e802300522912011c6350a9216cc2b39459231205842cf808507d64a1a00ec4210826019c00d86bd09ba0054022848909ce159c9d9962a801700dc06d800b006e007474c8015008a000405080372faa3a6a00ec015008a000405084b50016006c378803719d633bcb50845d004600a4678400b8002006c26e8015008a00dc06382d305620074143825f00560384050800b008e07ea015c01d00361374158828704be240432f82d3002a011400085b3016e45b4015805f022900ae1438717227e063c3c080bd20ea4ed200ec2d30002006c00a8045003a048c0508230803b00ec169800100361bc400a8045006e007406580a101ed0076000801b002a011400e802b010e0c7c49f402b820e462c122811e803b006c8db883b113a20bc01d8001002a0114729938b169e09ec18f818f010e03ec09040018036000400e803b00ce2d34796401d8056028c00e9665000200ac0198fc500361374056802f1f7500ce0158fc0803b00ac01b801d1d3100be23785c900ad0076000803b0036019c01b811c800300ac00d8015006e00bc0008cf919d62404641822b0cbe1fe400e81fa800300bc00d80152cca00cc01a8001008e423c6ab80ff108100d6019802f2cca00ac00d801502ea08ac69d4033805e599400a80450056006c26e8d3f1a92351402386bd01de4e846a08fb908f603440fc402f802a01aa015c015005e00ac01b80331fb65f5469b4033acca3a82017c099005700ac016c0151a1900ae01581192faa00b4b32802b1fbd00b6082802b80760054022807709c218ec07e966500562a244168f2300361af403384dd002a0114209977916a64ecc2b38efc8057005402285bf0206599431d84e1003613743788a19038a472c0c781a303163c8c790836516a6009c792401b800a006a013c47b28b2021427085670c7627cc30b83eb0fae59cc94390dc80370054017801b022e00d200dc01b002a011401a847b01ba3decbea97911e7d006e01b80271d12006c057803b00ce135c2318b53246607940c78f1b2b9a0a54b848056804f3cfc16080ae803700d400a8045009602ba00ac07701da005401b80f31d32005400d80370225005605b80c701ea0434060802b00360054039821b1e3d005600a824d021a030478f8957047900560868421002a00cc00d802b005a121c0b4805121aa132c0138079016e329491f812d0266014c0c785210cce24dc2308f9301821ab457e949880f301e43bd842100a601ec18785210cfe2cdc09783b70dcd01e625b86c72ed6197c029807b0a4201e4097407b808e108400a842d0e26229441b8497043e046a03cc3b707661baa029c12d026a04ca016c48704f21a6403c90d4805701ec00d94a9258e05b4a9685652a8a08fc26f810d08420054087803304524b9425b816900a202dc138925720ba5c541ab834913fa1c7401680e72fda05ac258802b026615d44ac8ee31ee659ec7bc402d896e0a94922401b806604342108015016e031c00d807b08fe4b9407e81692a8a23ec94282cd04c6049c11494a9021e137c34a81e10cfa2c640958721081a0db43ea83ec8037006c086803701e23a742108015006e11849718ea48037006c0868f1f01823c8414189a31e49006e05b80c701ea00cc029829f021a108400a830b2e0e08940b480b7090e006ca7d863b28ba04a4290854f027200b46098d9d031e0bea094c16925de578c538820f0b4e19cc4a984ca803704a42438033021a05a497795e3053e02dc0a0852114e2083c33984cb0036168c2cf864712a5050618581411b3a197c4ab8712828305a401893c7031e24dc2308f24825300cc029829f021a108400a9707044a05a497795e304ce04a458c8a71005a148429e854f126e4e2c416813908c2054209cc4b709c2220c393412982d2578c977810d0cbe099ca9a8fbc80673c7c4ab8129090e03cc019810d0272268c9fd882d20f6423c974806521aa09346418f5f090e43541268c8308420054972812710d23dd209ccfc501e62424086412981e6043421082328237255c79f40f3821a030621080c0806704342108015006e3a9426e810d0842005402380cb006652a4342803701e20ac47438bc5122a590a065c037019603ca019c10d006e3a6402380370066046c023803700e604765a68ea28067108400a803282370c14763410d806e0d8c08696651d320d8c086811b1716001420d9665006e3a741588005018e10f4a5282cd0d12306a086c0371d3604341b1411b816e031c07a8005022f3f8400280372cca) (q (ReplayFast.packedGroup 6 0x2340038086802303a400840d78112035a050c25b005300a40fe40978142025a041c083047500ce0418032808b0284022400184820002033c067000101ce0398000803b0074000403d807a0002035c08300d5002604180088237020c0d4411981060ce208bc0a113ad0456041814282274514000410f92da0002001c0a1000504360418a908217020c1e34107846a0002082c0a11349008604180208207028466f40ff955a000207ec0a106bd03ee041880681f3028484340f78106235a07ac0a1123d03ce0db800081e302847e340efa6460002076c0830c1503aebac800081d3020c3b840e7a8460002072d2b10001038e2b4800081c342ac00040dfaad2000206ec0830e05036e05094ca81b3020c38a40d7814203e206ac0d9000101fe03f800080fb01f400040d389e20002067c0a10595032e1638000817f028420640a38142103a04cc0a1055502360508fba810f02840514081814209da03dc0a104e501860eb800080bf033c000405381a60002023c0d50001005e0408000800f000403d8d0d010e005c00080a1008e120425980bf0cbe1084272946b0a16188c323800700c2456c29080a90196014c08595391e75014e06589571ca620d46e082c1056d001e000848109ca12cc285862328d6011cb3280bf0cbe014c4ab80071d0e3dbc7ba8f19033e4e4c2d58253011a0c349d64007800212cc02989570902139428586470c4651acb3280bf0cbe438441a8dc110c6017c7fd8f731d163c742d58253011a4954003405f80021204272946b017e197c8e28f2880a70004050848109ca12cc28586470c4651ac02380bf0cbe10840858fc71e1a3cf479c819f0519011e05084810966022405b80bf12de026402f826f0002020c25984e509025e8c05f804706725294b32946b0a16014c0d0853b039e15fc65240538376173c5704047800202fc33884e509025994bac83f50aca011c0d092470376173c02981b30afe0c4a068c0a11e3d03360508f3b2cb63dda065c0a1057e3dba02bc3db07be015c3d740c78142258a057c0010d9602ba061c1cb0d8a0ebc37240c196da2dd43f68b72817f00042408a1f09661394285858b277e0284240914b171609ca02fc0a100bd02f65688aed01162a9205cc0a1055102d60508f3312ae36ba050c0a100ed02ce7aa84631ebd02c65d38b4680af1b2c02b40afafda019a056c327253502a600085892f51029e5cb80a70fe21fb462840a798a61fcc65840a58076173405f40a181ca000204cc67504e5025e79683d11b5100460008083096a007436384ef110616cc00840958002038c686408faf860002043c0df1b51021604482d305521044139825b2fc62dba041c0b3000101ee071800080f30b645c6407381660cd40f8868d2b1208d2035c7152131019e05984e50961004600887a500171904005405f84b2096c786405b80ee0004be18f248023090c25a84e10b6612c4008881080af1a5c386402980521fc43f58bb680a719ac858815b0d2a42ac19481ad03c5014625b804d93b60002025d6ab04f64fec7e988310956227c4ca86e4808f19042a2809528dd01165a48c532996300a01fd155092d00f69ed81b6806f01dc01ac4e50001006e27784e1003500ce1f483c6805f000406f8076800b001455e402d97622eb43f08bae8057037c0004029970a1f8c5c14027a38e27dc372402395522c740458ae0803b02cc36c40018002389200dc0010099005601280190259001655d87e115710006000800500ee544c791802d0186006c0b78d0c800b001479440118412235a007c6c90f321baa005c9ed018900262de8775096100160028077000212e4004802f0016016c21a803d0515002e004802f00560054061801b000a01dc2e3800f1a1e344c33180111a36002c77185ad0045004668984130d7a1b3c26e8077000212e405685ab0f9200a400e889b165a009a007cf2300ce01dc00484df0056030c00a86bd09ba02b42099791002242943c3889b1f8e4ae432381591e750026004802b0036003c68784691e69003e79280c302960052004c01b01860054015800900ee599478f82b1232e34540078e7e805f00ac00a80c3003601dc22e848108f600260178f3300123d32017c4dd015a172445489df1e6a5e4468a4015802a00b678f802b80ee03ac0004015805e030c00a807702de02a4796401581860ac400d8077000212e405880151a163c648db816f107a3c44455805b2cca120421b84350a76542473a91e91e26029c26f81a1045a3c5a00ac0c3003601dc00a845d159600b200ac0c3005600bc8db883f11d62104489803f00ee596c7968f2504520054798402f80363432015c01b00563432016c2d308ba120423d818705ca3452015cf2b018600fc280845d00ee000425c84e11e5a00ac0b78f22805702c402d920a80531374056813b258a035c6854027a3463392011c4130562137405680d70442220468d96971a29007668e93531a21006e00080e900ed002e2df863b09c211ec2b3950d0106185c0ec800a8023004448290a4802b16ac03b84df09ba1f0449e86270d0a25e42ff4001800236a2008c6632d05002e39080270199000603b80fd2cca3c8c00a804501fa53ec016803b00ee18ec00084b709c2006c237800b2716063c00e80b50b7e004450c85e9248e071499b81f6803b00b401d800b1512) (ReplayFast.packedGroup 6 0x42c01981130b32034409c807918da02cc23187871eb5015e0118499269a025c0148043005600d43ef804f0662015c5e68c4d01724a2402287070d42313a02bc499269a025c01580350fbe015c3f88bf5192a02e494480450e0e0d0a02bc499269a025c60180b919524a2435080450e0e32b2027c14b1735012e9448084808b043c16880d4808700a402585990096142404a813702721f9463d8043157900a601187df021a00d402b40238046141c0148b9b02662ebc07a824e8053000c01184b70a0a141c04b8029012a1f7c0228c9f18c2022c55a83590b0e164c63f80d1009e03d4086811701b629f418b8b350ba23db2027c7df02a6312c3df82d902ba5f4a022c023096e141404b8029012a01141f787f1026a04e42c3859301ce057c6444045805612dc04c809709321f7c027804518a6063c1a98117073606245b38aa11881013e001802b096e02642828499012a001c3ef87e3009e04d40458aaf0b0e164c0738c490b960332027c35301ea045c06d839b16d206245a58aa1188500a60a78b708047025401a87df005203bc284808d0b1602c42cc804f02220f741ec80d101aa096c5b88003004a00ac04a87df01b6021c01140b1805203bc04680b1009f142404a80350fbe18ec2cc8115009d02c600185090056025401a87df02220f741ec80d5004a00642cc80bd225a02c406d8023830a008a05ec003017e031418583a9030a173c05e40ef805203bc1ef809501a2096c099cbb1175e1f8c5cd40ef800600a401580350fbe012c026811507d2037c2c78025003203442cd8583066204cc07781bb0b9e0c42066c0cd08c63f920aec02b012a001c02d8f22805302543ef810d006a04640ae802882bf02540158da9000e3c8c18080b282bb1f7c01a8119021a0254284863b0b32013e09b81390fca013c63d4139957631e40458bae826f02548938aaf01162e0208cc10b00121f5a086c3530145023613d80970dce1bac39f80030b32025c9238509005602542bf858b039e02340dd80238b9e008a07fd685044d03360018fda80db01b406840c98d8a04340908651039501c603882bc818b0e9c05f40b18b32162c09940a1800629647e74093800e016c7ab4087804a006469240758006063c15c406d92ae36a2025c04b02a61fc43f58cb480ab2ec45cd87eb00e9012e0a98c550fc6314a01cc0071e45000e0018011800e01da001cf23005e000c796801d01a236a49508496801f0a1c8a1400d805e36a2005c0cd1eb9000e0178da900ee000c3d884c1001a1f7c2458011001604649a6400b800600bc03b959d0c821ec410e800701fe11740258bfb0982004400687df006a045401c80a701620eb4ae886eb001e1b1c005403980ee190400187b101fe004400687df098200d408a801d0072163c2f580c52b665744a6680db0141010607e811119da035201cc039010d003603b800700061ec42608f311e461914006804c8073007403b80030f621904237804a803b025403b40038006190403b4003800601dc003802b00a211746d4804b1e45003622e804a800700740068095091603444ab8003000e047401c810507e6080c7a14039801a0254068801d12ae051200ec00d005636a2001c003001a014422e8011012a122c01580070f4a3fec00e8df31bf6010409b84d300da04e44128e13114e03cc90d81f0803b040c08e8feb04063d62006c7a50192000c01c80130f4a1304049801d0b6600342b1805480df00bc06b40038f321e942ee80f30c6a1f5432080bf0006024c03795e70191056e3238f30828f04740a190e5055e019406a4029823a00a2057c4b70d8a02bc0a34049809203ca02dc05b1b5105660688497106220a4237815880b7034424b88311052049c02d401b81a2255c9e9801b1eb614a473f4159aa4e049c7af405780ae0f74089409780ee00ac04b4151869e02020a7c11d012904d62828135012a04745c64135800e00ac04a84b7096a1414283813500a60abc1268c61188e2d741e5814f18f2025c34380d105be21b4417889d1ca636bcb1c8db4829f1a1c06882af049a054404b8bd705be541c583886f186a30a441483730666024444983f6826b141c28284b5096e126c04a802b000e31846238c0f029e04d416b80d0826b2f5c05c821918d62f5c5838c290666303c1e4824d0d0e04d463b81591ca620c44148091286e2494a7241599b72198c6d74135981e09340a68135024603ac6388c7b0dea3d846dd82031ead05463f987eb18ee04d463d414f988e303c1e48c61029e31dc0a68c7101a208dc16b8bd7017231e41648c4703ea085c61482d506661bbc43a895d059e225418e414f981e311c3a9815105ae2f5c3a9807b042e053a0a8c0a7102603c20a7c2d5188e303c63c833f18ed01e66078079188d053611f83570101052e5c087f1175d033e28482fc81130c9419180ce80c7022403140818112020203dc08900f501ce06980728097130402541498dc60a7202bc32900ad051e069972c80370b04068400d803600320a2d14301a1050e75880d08283484c068413ba2ae034209cc11d259d04de08e908a826b1fdc53d412f81a61eba096c0d317d104ae12280d0825300d4bd14127a2920342091c0d30e1d0486069870a8013006c004411f80c24e1a08ec25b01a103a61ef834f0145007e00f8306811b12ac9189246810f))) (q (ReplayFast.packedGroup 6 0x2540178da91ca620cc84d815d000a1e04009800922163caa009c0031e5100260018013001200bc6d480050fbe00543d987472d52067cacd8e76802b01dc04a8007006a001400a80d9026a11bc791400f8006004c00480050fbe003c3a487b3012e1db400c82ef002a015a007c077012a001400987df02ba025c0048019044e0054177800f26ee015a00cc077002600140238007088500560018013008e1f7c002831b00120ec41d583af073e01dc01a80150032007c3a2806b0932141c04b818922b2208c02794cd225a010200fd383044e183406a4019800600141d783ab002600243ef876d01d203fa00ac00300ee00d400283af0756004c02387df0636002408b8029069e025c113874500d61ecc3b6802c8027001400a83ab00120a7c009809b2706010c03b4013802a1f7c0638009000a0eac14f87ad0f361b8436f9489002601dc01a809501ee052402081512259004e00980f3009201ca00ac077002a002414f802f000a1f7c01a801f004a0064a66833121f2052404f912d011202b406a4019803202540038057019e0bac23780b4804b007c2558009053e12dc374401f80120a7c00a8019096e00d400287ad0fbe03ec03382230d8e033c00f905d0629007e004829f005e00141138867245e0e841db807505d1006625b8095006a00143ef88d51a5200cc007912f013e03ea00ac009053e00143d6879b0fbe004c07986c5039612dc04f80728013001400e801500120ee403d811d15c1002600c800900c201b200cc07701a200143ef801902ba439a00cc019002a01dc01580070012007406980050fbe009c0798045004a01f403f80312aee0c8c00f83b9009500c600186c5024612dc3d680f3000e018c0d885bb0892181c30889f70ca24d64061807b007d009e00e8077000e00ac04b80848033034400180050fbe006418d8047024a1db43d987490062005400e807b004d00c600287df07620f7c07c8130804f0c441dc809706322dc200cc01500ee001c004801d01a600143ef80f30d8a048c0228025003201f403f80d1004e09b413f4027860e007e197827507be0c4200ac00300ee00ac0038009003a034c00287df031e01544f383b5074601b407986c50f361eb425b806f0a2a009c393804d003e011406880250032017c00a807b030a163401f401f8006002403b800500aa0e8c036800701e601bc28a84b70d8a009c3d6879b0e4e0134371818f0fbe439c38380e32ed60394018801e809b000c362818f003a073409080530d1a540c03d811d015e18ec026406f800600240368055000a1b8c3d686c507460ed403b802b000e00740378071039a04b406580790cd201ec08e846f009a14245c64079831e4a1c0984071800603cc0c780d3000a1f7c02290e70e0e06c422485cf2cfe5daa037c003031e00ac012801900be0614540406d80aa01dc01580b880ab015403b802b00d9018603b8007096e00143d680c90095015600e807b00a9015e1848c0480ab04745b8404f80061f7c069800506361ecc08d911d0eda00b4097810c8097072c1368336805b141c4114009803a01dc068811d001200b40258bb10056001c6d48f2b0f823c6c7ab9417092d013602a8004808700d4021404b80de023c01580071b52024c02d812b1e99010e3ef8042808f000c00287df02ad010e08b82a701a900fe00184b7076a0ee4188804d013a173a016c7df000a23540ae806e804700fcb2e400980f60072002c00500120d3c3ef80a3001e0072004c077012a0024068802b000e00141268da912ae394c418882900463d34234822e804702540158da9001203444ab8005049a080c79240098046025401a80050fbe005c01690c50066043c0858009014d00ce08a80df023100b60a680008047025400380050a0e141409a80a7029a03ac01180030199008e04a8505000a141c053814d01d6001c09a84b701661e1c64f862702ba3caa007c32906460202002c01d000a008c08e8b81175e1fbc5d64005800a057403b40098a1218240734005800a03443ef962f0011001606887df000a03cc3b380098046007412d802c800b000c03b802b001237540018009000a025c1f7801d00ee0344003800f20624fec41a88710282411407082af05c1003e1f7800e80133cac00687df017e001404b83ef003a01dc0688007006a00ec05d883510e200cc00482dd01a900ce01d80bb1066426c41a88711b82189c2d587870dba2bbcc0094c1213e197c290818f1e161d8473b4009802e05647aa4005803a008c0048043005a00240218023000a022c01982da800b010c3ef811706a20012021c003008e1f7c30786490a0e020a019c50900dd002608e802300e200cc021802f00061f7c1ee802300e20b4408b8351068e011c06b80070a0a019c08c86cb0d8a025c06080db01721e3c0858009027a047c2e7813121860422021c023171e17d45c3403380061f7c1ee82d1022e0d4407e80bf08ba01bc003803300c225443ec96ef14da169a019c45d03c618542d24023804601da014c353022d008e3ef8043004600a4283873f006a1d7431d8323021500a6014804f0129008e011802900860254019804b009f0474027404b81e6025c0158095000e00d43ef850700ce03743668b1101aa0344198804a8067000c01180290086025400380350fbe12642558777269a015c28480ed1622) (q (ReplayFast.packedGroup 4 0x3401c8095000a03444ab93fb106220a441a881b0076000c1b8846f023a050c09d93d301220f2419e806907ee225c49480590d6d000e0688077000a056c00180051e61000e00183ef003a001c790802b1b52255c004800f00163d4405288311052001c11481271e99002e028802b1b52001c343805b092e20c44148017034608a40058013024e3d82009cda9092e20b420980ab2572000c6d4845d096e08a400d89572496197c02d86bb00ce1ba437287930025003e1f78f21003a0024028802b1b52003c24b88311052005400bc0030452049c7ad4015800636a44ab845d2496197c01e87930396016c07981a30452006c009ca4d000636a424b8831105211744ab8035023a493c0a0813b02fe3c4c0aa814700ca00840be93c6801f0fbc00e8009005636a40038957028208a47a64009800e3c8c0158da908de056409a93c8800b01dc00180050fbe00243dc813f006a025425b811d017e03644a787b70e7a003c00980cf189a2e040e9905d06aa14d407980170089003e00180090fbe001401a87b9096e03648e98a2f012a0344006803b000e02dc3c0810507e611bc02d8fcf01423d1492785ab23c6003c78740138006001400487df006a1ee425b80d90f6e1cf44a780bf03b6311a007c003031e366c239805d22650026007827b00ee) (ReplayFast.packedGroup 3 0xe802f1b5200140018001002e117400d80d1092e20c444f89ad0cbe20a4093800904f60a0ca2b8fca800b000c000801b01a2255c0a0800e8003004400c846f000e493c005800d0006001c011827b000a007c2b2800100260054054857f02024914923865100421baa011c009000d003600c800700460032003c02f000d008e08e80228003000403b4021806e01aa00fc10700ed00160028102803708a403b4019800a03c200bc12900ed00569e48076802712dc03b4011802200147ac400f80223d32006c0051fd5002e0028f1c8007000c0068097028900260018144800f00146ee400380ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39814 : (runProg 6 (evenMask 217) (s39814,get4 s39814 0) p39814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h72 h80 h85 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have good : Claims4 f s39814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3302,Z7633,(R u1 Z3 1)⟩,⟨Z904,Z4468,Z904,Z904⟩,⟨Z1645,(R (R Z5503 u56 56) u120 120),Z1645,Z1645⟩,⟨Z2404,Z7014,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,Z4686,Z1108,Z1108⟩,⟨(R u108 Z1855 108),(R (R Z5803 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2592,(R (R Z7194 u16 16) u80 80),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u25 25),Z5117,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u72 Z2044 72),Z6767,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2845,Z7338,Z2845,Z2845⟩⟩,⟨⟨Z657,Z4154,Z657,Z657⟩,⟨Z1508,(R (R Z5369 u56 56) u120 120),Z1508,Z1508⟩,⟨(R u108 Z2256 108),Z6896,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3158,(R (R Z7489 u21 21) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3339,Z7739,(R u65 Z23 65)⟩,⟨Z927,Z4530,Z927,Z927⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨Z2434,Z7054,Z2434,Z2434⟩⟩,⟨⟨(R u72 Z184 72),Z3637,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1140,Z4730,Z1140,Z1140⟩,⟨(R u101 Z1895 101),(R (R Z5849 u56 56) u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2651 52),(R (R Z7221 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z488,Z3848,Z488,Z488⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5155,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2117,(R (R Z6792 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z690,Z4222,Z690,Z690⟩,⟨Z1533,Z5402,Z1533,Z1533⟩,⟨(R u108 Z2272 108),Z6926,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3196,Z7520,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,Z7773,(R u1 Z39 1)⟩,⟨(R u91 Z973 91),Z4582,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1786,(R (R Z5703 u56 56) u120 120),Z1786,Z1786⟩,⟨(R u108 Z2472 108),Z7090,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u72 Z285 72),Z3691,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1183,Z5060,Z1183,Z1183⟩,⟨(R u101 Z1939 101),Z6721,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2714 37),Z7257,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3880,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1402 27),Z5181,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2150,Z6820,Z2150,Z2150⟩,⟨(R u121 Z2975 121),(R (R Z7434 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z722,Z4286,Z722,Z722⟩,⟨Z1551,Z5442,Z1551,Z1551⟩,⟨(R u101 Z2320 101),Z6948,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3219,(R (R Z7572 u21 21) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,(R (R Z4636 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u52 Z1821 52),(R (R Z5770 u56 56) u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2544 52),Z7146,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u72 Z385 72),Z3746,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5084 u56 56) u120 120),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1986 101),Z6747,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2796,(R (R Z7293 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z593,(R (R Z4108 u56 56) u120 120),Z593,Z593⟩,⟨Z1476,(R (R Z5294 u56 56) u120 120),Z1476,Z1476⟩,⟨(R (R Z2194 u44 44) u59 59),Z6851,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z3106 57),(R (R Z7459 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4362,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1590 91),Z5475,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2367,Z6976,Z2367,Z2367⟩,⟨Z3265,(R (R Z7595 u21 21) u85 85),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3311 u120 120),Z7654,(R u1 Z7 1)⟩,⟨Z908,Z4482,Z908,Z908⟩,⟨Z1654,Z5508,Z1654,Z1654⟩,⟨Z2414,Z7025,Z2414,Z2414⟩⟩,⟨⟨Z141,Z3591,Z141,Z141⟩,⟨Z1112,(R (R Z4696 u56 56) u120 120),Z1112,Z1112⟩,⟨(R Z1867 u116 116),(R (R Z5812 u56 56) u120 120),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2600 52),(R (R Z7200 u16 16) u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5127,Z1347,Z1347⟩,⟨(R u72 Z2055 72),Z6778,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2852,Z7383,Z2852,Z2852⟩⟩,⟨⟨Z668,Z4168,Z668,Z668⟩,⟨Z1512,Z5376,Z1512,Z1512⟩,⟨(R u108 Z2260 108),(R (R Z6902 u16 16) u80 80),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3173,(R (R Z7495 u21 21) u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,Z7745,(R u65 Z27 65)⟩,⟨Z932,Z4542,Z932,Z932⟩,⟨(R Z1735 u38 38),(R (R Z5613 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2443,(R (R Z7071 u16 16) u80 80),Z2443,Z2443⟩⟩,⟨⟨Z191,Z3644,Z191,Z191⟩,⟨(R Z1144 u85 85),(R (R Z4917 u56 56) u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z5858 u56 56) u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u52 Z2661 52),Z7228,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z501,Z3860,Z501,Z501⟩,⟨(R u91 Z1387 91),Z5163,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2135,Z6796,Z2135,Z2135⟩,⟨Z2946,(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z704,Z4234,Z704,Z704⟩,⟨Z1538,(R (R Z5408 u56 56) u120 120),Z1538,Z1538⟩,⟨Z2276,(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),Z2276,Z2276⟩,⟨Z3200,Z7536,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,Z7803,(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z4594,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1797,(R (R Z5721 u56 56) u120 120),Z1797,Z1797⟩,⟨(R Z2485 u80 80),(R (R Z7098 u21 21) u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z322 u8 8),Z3697,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z5069 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1958,Z6726,Z1958,Z1958⟩,⟨(R u101 Z2734 101),Z7263,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3886,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R (R Z5188 u56 56) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2156 108),Z6826,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2979 121),(R (R Z7441 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4310,Z739,Z739⟩,⟨(R u27 Z1558 27),(R (R Z5450 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2335,Z6956,Z2335,Z2335⟩,⟨Z3240,(R (R Z7578 u21 21) u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,Z4650,Z1027,Z1027⟩,⟨(R u52 Z1828 52),Z5774,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2560,(R (R Z7173 u16 16) u80 80),Z2560,Z2560⟩⟩,⟨⟨(R u72 Z392 72),Z3752,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1232,Z5090,Z1232,Z1232⟩,⟨(R u101 Z1996 101),(R (R Z6751 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2802 u120 120),(R (R Z7298 u16 16) u80 80),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u108 Z606 108),Z4122,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z5309 u56 56) u120 120),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2203 108),Z6858,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3118 57),(R (R Z7465 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z776,Z4426,Z776,Z776⟩,⟨(R u91 Z1597 91),Z5480,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2377,Z6992,Z2377,Z2377⟩,⟨Z3271,(R (R Z7602 u21 21) u85 85),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3315 u120 120),Z7676,(R u1 Z11 1)⟩,⟨Z914,(R (R Z4500 u56 56) u120 120),Z914,Z914⟩,⟨(R Z1658 u80 80),Z5552,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2420,Z7030,Z2420,Z2420⟩⟩,⟨⟨(R Z164 u8 8),Z3613,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1132,(R (R Z4712 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u37 Z1885 37),(R (R Z5832 u56 56) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2639,Z7206,Z2639,Z2639⟩⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,⟨Z1353,Z5136,Z1353,Z1353⟩,⟨Z2086,(R (R Z6782 u16 16) u80 80),Z2086,Z2086⟩,⟨(R Z2856 u120 120),(R (R Z7401 u16 16) u80 80),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z676,Z4180,Z676,Z676⟩,⟨Z1518,Z5380,Z1518,Z1518⟩,⟨(R u108 Z2264 108),Z6908,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3183,Z7502,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7756,(R u65 Z31 65)⟩,⟨Z936,Z4558,Z936,Z936⟩,⟨Z1755,(R (R Z5647 u56 56) u120 120),Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7076 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3656,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1158,(R (R Z5017 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u101 Z1904 101),(R (R Z5869 u56 56) u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R u52 Z2669 52) u56 56),Z7242,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨(R Z2139 u44 44),(R (R Z6808 u21 21) u85 85),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z714,Z4248,Z714,Z714⟩,⟨Z1542,(R (R Z5414 u56 56) u120 120),Z1542,Z1542⟩,⟨(R u37 Z2291 37),(R (R Z6937 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3204,Z7554,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,Z7835,(R u65 Z63 65)⟩,⟨(R u52 Z999 52),Z4610,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1811,(R (R Z5747 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u121 Z2516 121),Z7122,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z333 72),Z3713,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1200 u85 85),Z5073,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1962 37),Z6732,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2758,Z7269,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z558 91),Z4070,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z5213,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2160,Z6840,Z2160,Z2160⟩,⟨Z2998,(R (R Z7447 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨Z761,Z4324,Z761,Z761⟩,⟨(R u27 Z1565 27),Z5465,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2348,(R (R Z6962 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3252,(R (R Z7585 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u116 116),(R (R Z4660 u56 56) u120 120),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1837 52),(R (R Z5779 u56 56) u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2584,Z7182,Z2584,Z2584⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3758,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u72 Z1239 72),Z5095,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z2000 101),Z6755,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,(R (R Z7307 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,⟨Z1500,(R (R Z5323 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2214,Z6871,Z2214,Z2214⟩,⟨(R u121 Z3137 121),(R (R Z7477 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4438,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1608,Z5488,Z1608,Z1608⟩,⟨Z2381,Z6999,Z2381,Z2381⟩,⟨Z3280,(R (R Z7610 u21 21) u85 85),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,Z7703,(R u65 Z19 65)⟩,⟨Z922,Z4514,Z922,Z922⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5570,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2430,Z7044,Z2430,Z2430⟩⟩,⟨⟨Z175,Z3620,Z175,Z175⟩,⟨Z1136,(R (R Z4718 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u101 Z1891 101),(R (R Z5843 u56 56) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7215 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨(R Z1357 u89 89),Z5151,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u121 Z2102 121),(R (R Z6787 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7408 u16 16) u80 80),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z680,Z4188,Z680,Z680⟩,⟨Z1527,(R (R Z5393 u56 56) u120 120),Z1527,Z1527⟩,⟨(R u108 Z2268 108),Z6916,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3192,Z7507,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z7762,Z35⟩,⟨(R u91 Z964 91),Z4568,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨Z2464,(R (R Z7081 u16 16) u80 80),Z2464,Z2464⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3668,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1173,(R (R Z5051 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u101 Z1935 101),(R (R Z6716 u16 16) u80 80),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R u52 Z2673 52) u56 56),Z7252,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R u27 Z1398 27),Z5176,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2144 108),(R (R Z6813 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2956 57),(R (R Z7428 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4256,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1546,(R (R Z5427 u56 56) u120 120),Z1546,Z1546⟩,⟨(R u101 Z2311 101),(R (R Z6943 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3208,(R (R Z7567 u21 21) u85 85),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z1005 52),Z4622,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1815,Z5755,Z1815,Z1815⟩,⟨(R u121 Z2529 121),Z7132,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z352,Z3719,Z352,Z352⟩,⟨Z1206,Z5080,Z1206,Z1206⟩,⟨(R u37 Z1972 37),Z6738,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7282,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,⟨(R u91 Z1430 91),(R (R Z5218 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2168,Z6846,Z2168,Z2168⟩,⟨(R u108 Z3094 108),(R (R Z7452 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z766,Z4348,Z766,Z766⟩,⟨(R u91 Z1580 91),Z5471,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2354 u38 38),(R (R Z6968 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3260 u123 123),(R (R Z7589 u21 21) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1041 u116 116),Z4672,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1848,(R (R Z5784 u56 56) u120 120),Z1848,Z1848⟩,⟨(R Z2588 u116 116),(R (R Z7190 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3794,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1307,Z5101,Z1307,Z1307⟩,⟨(R (R Z2033 u8 8) u38 38),Z6761,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2829 u56 56),Z7317,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,⟨Z1504,(R (R Z5348 u56 56) u120 120),Z1504,Z1504⟩,⟨(R u108 Z2252 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3144 121),(R (R Z7482 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z894,(R (R Z4454 u56 56) u120 120),Z894,Z894⟩,⟨Z1634,Z5493,Z1634,Z1634⟩,⟨Z2392,Z7007,Z2392,Z2392⟩,⟨Z3293,(R (R Z7622 u21 21) u85 85),Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3303,Z7646,(R u1 Z4 1)⟩,⟨Z905,Z4470,Z905,Z905⟩,⟨Z1647,(R (R Z5504 u56 56) u120 120),Z1647,Z1647⟩,⟨Z2406,Z7015,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1109,Z4688,Z1109,Z1109⟩,⟨Z1857,Z5805,Z1857,Z1857⟩,⟨(R Z2593 u116 116),(R (R Z7196 u16 16) u80 80),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3811,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1331 u25 25),Z5120,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u72 Z2046 72),Z6768,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2847,Z7347,Z2847,Z2847⟩⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,⟨Z1509,Z5371,Z1509,Z1509⟩,⟨(R u108 Z2257 108),Z6899,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3161,(R (R Z7490 u21 21) u85 85),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3341,Z7740,(R u65 Z24 65)⟩,⟨Z929,Z4534,Z929,Z929⟩,⟨Z1726,(R (R Z5594 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2435,(R (R Z7068 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z185 72),Z3639,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨(R u101 Z1896 101),(R (R Z5853 u56 56) u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2655 52),(R (R Z7224 u21 21) u85 85),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨(R u91 Z1379 91),Z5159,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2122,(R (R Z6793 u21 21) u85 85),Z2122,Z2122⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z691,Z4224,Z691,Z691⟩,⟨Z1535,Z5403,Z1535,Z1535⟩,⟨(R u108 Z2273 108),Z6927,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3197,Z7525,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3390,Z7782,(R u1 Z40 1)⟩,⟨(R u91 Z977 91),Z4586,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1787,(R (R Z5704 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u108 Z2473 108),Z7094,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u72 Z287 72),Z3692,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1184,Z5062,Z1184,Z1184⟩,⟨(R u101 Z1940 101),Z6722,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2722 u21 21),Z7259,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u91 Z544 91),Z3881,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1403 27),(R (R Z5183 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2152,Z6821,Z2152,Z2152⟩,⟨(R u121 Z2976 121),(R (R Z7435 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4292,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1552,Z5443,Z1552,Z1552⟩,⟨(R u101 Z2322 101),Z6949,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3233 u59 59),(R (R Z7573 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z87,Z3495,Z87,Z87⟩,⟨Z1018,Z4642,Z1018,Z1018⟩,⟨Z1822,Z5771,Z1822,Z1822⟩,⟨(R u52 Z2553 52),Z7161,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u72 Z386 72),Z3747,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5085,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1987 101),Z6748,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2797,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u108 Z595 108),Z4114,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1477,(R (R Z5303 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u108 Z2197 108),Z6854,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3110 57),(R (R Z7460 u16 16) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4406 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1591 91),(R (R Z5477 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2371,Z6982,Z2371,Z2371⟩,⟨Z3267,(R (R Z7597 u21 21) u85 85),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3312 u120 120),Z7655,(R u1 Z8 1)⟩,⟨Z909,Z4486,Z909,Z909⟩,⟨(R Z1655 u80 80),(R (R Z5528 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2416,Z7026,Z2416,Z2416⟩⟩,⟨⟨Z161,Z3593,Z161,Z161⟩,⟨Z1113,Z4702,Z1113,Z1113⟩,⟨(R u37 Z1879 37),(R (R Z5813 u56 56) u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2604 52),(R (R Z7201 u16 16) u80 80),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3817,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,Z5128,Z1350,Z1350⟩,⟨(R Z2058 u120 120),(R (R Z6779 u16 16) u80 80),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R Z2853 u120 120),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z669,(R (R Z4174 u56 56) u120 120),Z669,Z669⟩,⟨Z1513,Z5377,Z1513,Z1513⟩,⟨(R u108 Z2261 108),Z6903,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3174,(R (R Z7496 u21 21) u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,Z7746,(R u65 Z28 65)⟩,⟨Z933,Z4546,Z933,Z933⟩,⟨Z1736,(R (R Z5621 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2449,(R (R Z7072 u16 16) u80 80),Z2449,Z2449⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3645,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1145 u85 85),(R (R Z4948 u56 56) u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z5863 u56 56) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2662 52),Z7230,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z504,Z3861,Z504,Z504⟩,⟨(R u91 Z1388 91),Z5165,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,(R (R Z4238 u56 56) u120 120),Z705,Z705⟩,⟨Z1539,Z5409,Z1539,Z1539⟩,⟨(R u37 Z2278 37),(R (R Z6934 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3201,Z7537,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,Z7806,(R u1 Z44 1)⟩,⟨Z985,Z4598,Z985,Z985⟩,⟨Z1799,(R (R Z5734 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2488,(R (R Z7101 u21 21) u85 85),Z2488,Z2488⟩⟩,⟨⟨(R Z323 u8 8),Z3707,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1196 u85 85),Z5070,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1959 37),Z6729,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2738 101),Z7264,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3891,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R (R Z5189 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2157 108),Z6829,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),(R (R Z7442 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z742,Z4312,Z742,Z742⟩,⟨(R u27 Z1559 27),Z5453,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2341,(R (R Z6959 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3245,(R (R Z7579 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R (R Z4657 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u52 Z1830 52),(R (R Z5775 u56 56) u120 120),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2573,Z7174,Z2573,Z2573⟩⟩,⟨⟨(R u72 Z395 72),Z3754,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1233 72),Z5091,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1997 101),Z6752,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2803 u120 120),(R (R Z7299 u16 16) u80 80),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z4124,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1496 u89 89),Z5318,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2205 108),Z6860,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3123 57),(R (R Z7467 u16 16) u80 80),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z830,Z4428,Z830,Z830⟩,⟨(R u91 Z1598 91),Z5481,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2378,Z6993,Z2378,Z2378⟩,⟨Z3274,(R (R Z7604 u21 21) u85 85),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3316 u120 120),Z7680,(R u1 Z15 1)⟩,⟨Z916,Z4506,Z916,Z916⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5555 u56 56) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2424,Z7036,Z2424,Z2424⟩⟩,⟨⟨(R Z166 u8 8),Z3614,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1133,(R (R Z4714 u56 56) u120 120),Z1133,Z1133⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5834 u56 56) u120 120),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2641 u116 116) u123 123),Z7209,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z471,Z3824,Z471,Z471⟩,⟨(R Z1354 u89 89),(R (R Z5144 u56 56) u120 120),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u121 Z2093 121),(R (R Z6783 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2857 u120 120),(R (R Z7402 u16 16) u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z677,Z4182,Z677,Z677⟩,⟨Z1519,Z5383,Z1519,Z1519⟩,⟨(R u108 Z2265 108),Z6909,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3186,Z7503,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7757,(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z4561,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1759,(R (R Z5649 u56 56) u120 120),Z1759,Z1759⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7077 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3661,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1168,(R (R Z5025 u56 56) u120 120),Z1168,Z1168⟩,⟨(R u101 Z1932 101),(R (R Z5870 u56 56) u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7248,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨(R u27 Z1395 27),Z5172,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2140 u44 44),(R (R Z6809 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2952 57),(R (R Z7424 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z715,Z4250,Z715,Z715⟩,⟨Z1543,Z5415,Z1543,Z1543⟩,⟨(R u101 Z2304 101),(R (R Z6938 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3205,Z7555,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,Z7840,(R u65 Z64 65)⟩,⟨Z1001,Z4614,Z1001,Z1001⟩,⟨Z1812,(R (R Z5748 u56 56) u120 120),Z1812,Z1812⟩,⟨(R u121 Z2519 121),Z7128,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 Z334 72),Z3715,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1201,Z5076,Z1201,Z1201⟩,⟨(R u37 Z1969 37),(R (R Z6733 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2771,Z7270,Z2771,Z2771⟩⟩,⟨⟨Z560,Z4078,Z560,Z560⟩,⟨(R u91 Z1427 91),Z5214,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2161,Z6842,Z2161,Z2161⟩,⟨Z3052,(R (R Z7448 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z763,Z4326,Z763,Z763⟩,⟨(R u27 Z1566 27),Z5466,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2350 u38 38),(R (R Z6963 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3257,(R (R Z7586 u21 21) u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3551,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1038 u116 116),Z4662,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1840 u44 44),Z5780,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2585,Z7187,Z2585,Z2585⟩⟩,⟨⟨(R u72 Z402 72),Z3762,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u72 Z1241 72),Z5096,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2011,Z6756,Z2011,Z2011⟩,⟨Z2819,Z7308,Z2819,Z2819⟩⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,⟨Z1501,Z5324,Z1501,Z1501⟩,⟨(R Z2222 u123 123),Z6872,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3138 121),(R (R Z7478 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4442,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1621,Z5489,Z1621,Z1621⟩,⟨Z2382,Z7000,Z2382,Z2382⟩,⟨Z3283,(R (R Z7618 u21 21) u85 85),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7733,(R u65 Z20 65)⟩,⟨Z924,Z4518,Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5577 u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2431,Z7045,Z2431,Z2431⟩⟩,⟨⟨(R u72 Z178 72),Z3632,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1137,(R (R Z4720 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u101 Z1892 101),Z5845,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2646 u123 123),(R (R Z7217 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,⟨(R Z1358 u89 89),Z5152,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u121 Z2106 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R Z7409 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z681,Z4202,Z681,Z681⟩,⟨Z1528,(R (R Z5399 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u108 Z2269 108),(R (R Z6917 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3193,Z7509,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,Z7768,(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z4570,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1763,(R (R Z5689 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u108 Z2466 108),(R (R Z7082 u21 21) u85 85),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3670,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1180,(R (R Z5052 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u101 Z1936 101),Z6717,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2700,Z7254,Z2700,Z2700⟩⟩,⟨⟨(R u27 Z518 27),Z3876,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),Z5177,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2145 108),(R (R Z6815 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2972,(R (R Z7429 u16 16) u80 80),Z2972,Z2972⟩⟩,⟨⟨(R Z719 u80 80),Z4262,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1547,Z5431,Z1547,Z1547⟩,⟨(R u101 Z2313 101),(R (R Z6944 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3209,(R (R Z7568 u21 21) u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3449,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u52 Z1008 52),Z4624,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1817,(R (R Z5757 u56 56) u120 120),Z1817,Z1817⟩,⟨(R u121 Z2532 121),Z7135,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 Z380 72),Z3742,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1212,Z5081,Z1212,Z1212⟩,⟨(R u37 Z1973 37),Z6742,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2778 u38 38),Z7285,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4098,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1446,Z5221,Z1446,Z1446⟩,⟨Z2170,Z6847,Z2170,Z2170⟩,⟨(R u108 Z3097 108),(R (R Z7455 u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z768,(R (R Z4354 u56 56) u120 120),Z768,Z768⟩,⟨(R u91 Z1584 91),Z5472,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2355 u38 38),(R (R Z6969 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3262 u123 123),(R (R Z7591 u21 21) u85 85),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R u108 Z1849 108),(R (R Z5785 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2589 u116 116),(R (R Z7191 u16 16) u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨Z1324,(R (R Z5111 u56 56) u120 120),Z1324,Z1324⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6762,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R (R Z7320 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,⟨Z1505,(R (R Z5359 u56 56) u120 120),Z1505,Z1505⟩,⟨(R u108 Z2253 108),(R (R Z6888 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3149 121),(R (R Z7486 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z896,(R (R Z4456 u56 56) u120 120),Z896,Z896⟩,⟨Z1636,Z5496,Z1636,Z1636⟩,⟨Z2398,Z7008,Z2398,Z2398⟩,⟨Z3294,(R (R Z7626 u21 21) u85 85),Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3306,Z7647,(R u1 Z5 1)⟩,⟨Z906,Z4472,Z906,Z906⟩,⟨Z1650,(R (R Z5505 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2407,Z7022,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1110,Z4692,Z1110,Z1110⟩,⟨(R u108 Z1859 108),(R (R Z5807 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2594,(R (R Z7197 u16 16) u80 80),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R (R Z5123 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u72 Z2050 72),Z6769,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨Z2849,Z7356,Z2849,Z2849⟩⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,⟨Z1510,Z5372,Z1510,Z1510⟩,⟨(R u108 Z2258 108),Z6900,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3166,(R (R Z7491 u21 21) u85 85),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,Z7742,(R u65 Z25 65)⟩,⟨Z930,(R (R Z4538 u56 56) u120 120),Z930,Z930⟩,⟨(R Z1733 u38 38),Z5596,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2437,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),Z2437,Z2437⟩⟩,⟨⟨(R u72 Z186 72),Z3641,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1142 u85 85),Z4906,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1897 101),Z5854,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u52 Z2656 52),(R (R Z7225 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,⟨(R u91 Z1380 91),(R (R Z5161 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2126,Z6794,Z2126,Z2126⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z702,Z4226,Z702,Z702⟩,⟨Z1536,(R (R Z5404 u56 56) u120 120),Z1536,Z1536⟩,⟨(R u108 Z2274 108),Z6931,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3198,Z7526,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3403,Z7784,(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z4588,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1788,Z5710,Z1788,Z1788⟩,⟨Z2475,(R (R Z7096 u21 21) u85 85),Z2475,Z2475⟩⟩,⟨⟨Z298,Z3694,Z298,Z298⟩,⟨Z1193,Z5065,Z1193,Z1193⟩,⟨(R u101 Z1941 101),Z6723,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2729 101),Z7260,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3882,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),Z5184,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2154 108),Z6823,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),(R (R Z7438 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,(R (R Z4298 u56 56) u120 120),Z724,Z724⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨Z2325,Z6950,Z2325,Z2325⟩,⟨(R Z3234 u59 59),(R (R Z7575 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨Z1021,Z4646,Z1021,Z1021⟩,⟨(R u52 Z1824 52),Z5772,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2554 52),Z7165,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u72 Z389 72),Z3749,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1229,Z5086,Z1229,Z1229⟩,⟨(R u101 Z1988 101),(R (R Z6749 u16 16) u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2800 u120 120),(R (R Z7296 u16 16) u80 80),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u108 Z600 108),Z4118,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1483,(R (R Z5307 u56 56) u120 120),Z1483,Z1483⟩,⟨(R u108 Z2198 108),Z6855,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3112 57),(R (R Z7462 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4408 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1592 91),Z5478,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2374,Z6986,Z2374,Z2374⟩,⟨Z3268,(R (R Z7599 u21 21) u85 85),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3313,Z7661,(R u1 Z9 1)⟩,⟨Z911,Z4492,Z911,Z911⟩,⟨(R Z1656 u80 80),(R (R Z5538 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2417,Z7028,Z2417,Z2417⟩⟩,⟨⟨(R Z162 u8 8),Z3596,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1114,Z4708,Z1114,Z1114⟩,⟨(R u37 Z1880 37),(R (R Z5819 u56 56) u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2632,Z7203,Z2632,Z2632⟩⟩,⟨⟨(R Z455 u89 89),Z3818,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1351,Z5131,Z1351,Z1351⟩,⟨Z2064,(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),Z2064,Z2064⟩,⟨(R Z2854 u120 120),(R (R Z7399 u16 16) u80 80),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z670,(R (R Z4176 u56 56) u120 120),Z670,Z670⟩,⟨Z1514,(R (R Z5378 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u108 Z2262 108),Z6906,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3178,(R (R Z7498 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,Z7747,(R u65 Z29 65)⟩,⟨Z934,Z4550,Z934,Z934⟩,⟨(R Z1737 u38 38),(R (R Z5634 u56 56) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2456 u44 44),(R (R Z7073 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3649,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1146 u85 85),Z4981,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1902 101),(R (R Z5864 u56 56) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2663 52),Z7235,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,⟨(R u91 Z1390 91),(R (R Z5168 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2137,(R (R Z6806 u21 21) u85 85),Z2137,Z2137⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,(R (R Z4240 u56 56) u120 120),Z706,Z706⟩,⟨Z1540,(R (R Z5412 u56 56) u120 120),Z1540,Z1540⟩,⟨(R u37 Z2285 37),(R (R Z6935 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3202,Z7543,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,Z7807,(R u1 Z45 1)⟩,⟨Z989,(R (R Z4606 u56 56) u120 120),Z989,Z989⟩,⟨Z1801,(R (R Z5739 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u57 Z2490 57),(R (R Z7102 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z324 u8 8),Z3708,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1197 u85 85),Z5071,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1960 37),Z6730,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2740 101),Z7266,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z4058,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),Z5190,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2158 108),Z6833,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2981 121),(R (R Z7444 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z744,Z4318,Z744,Z744⟩,⟨(R u27 Z1560 27),(R (R Z5460 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2342,(R (R Z6960 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3246,(R (R Z7580 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,(R (R Z4658 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1831,Z5776,Z1831,Z1831⟩,⟨Z2574,Z7177,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z398 72),Z3756,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u72 Z1235 72),Z5092,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z1998 101),Z6753,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2804,(R (R Z7301 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z611 108),Z4126,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5320,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2207,Z6862,Z2207,Z2207⟩,⟨(R u121 Z3132 121),(R (R Z7474 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4430,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1603,Z5482,Z1603,Z1603⟩,⟨Z2379,Z6995,Z2379,Z2379⟩,⟨Z3276,(R (R Z7606 u21 21) u85 85),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,Z7688,(R u1 Z16 1)⟩,⟨Z918,Z4508,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5557,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2427,(R (R Z7038 u16 16) u80 80),Z2427,Z2427⟩⟩,⟨⟨(R Z167 u8 8),Z3615,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1134,(R (R Z4716 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u101 Z1889 101),(R (R Z5839 u56 56) u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7212,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,⟨(R Z1355 u89 89),Z5148,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u121 Z2096 121),(R (R Z6784 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,(R (R Z7405 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z678,Z4184,Z678,Z678⟩,⟨Z1520,(R (R Z5386 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u108 Z2266 108),Z6911,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3187,Z7504,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3378,Z7758,(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z4562,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1760,(R (R Z5668 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u108 Z2462 108),(R (R Z7079 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3663,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1169 u21 21),(R (R Z5038 u56 56) u120 120),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1933 101),(R (R Z5871 u56 56) u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2671 52),Z7249,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z510,Z3873,Z510,Z510⟩,⟨(R u27 Z1396 27),(R (R Z5174 u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2141 u44 44),(R (R Z6810 u21 21) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z7425 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z716,Z4251,Z716,Z716⟩,⟨Z1544,Z5416,Z1544,Z1544⟩,⟨(R u101 Z2307 101),(R (R Z6940 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3206,Z7556,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,Z7841,(R u65 Z65 65)⟩,⟨(R u52 Z1002 52),Z4618,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1813,(R (R Z5749 u56 56) u120 120),Z1813,Z1813⟩,⟨(R u121 Z2523 121),Z7129,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 Z335 72),Z3716,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1202,Z5078,Z1202,Z1202⟩,⟨(R u37 Z1970 37),(R (R Z6735 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7271,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z4082,Z565,Z565⟩,⟨(R u91 Z1428 91),Z5215,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2162,Z6843,Z2162,Z2162⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7450 u16 16) u80 80),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z764,Z4328,Z764,Z764⟩,⟨(R u27 Z1570 27),Z5467,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2351 u38 38),(R (R Z6965 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3258 u123 123),(R (R Z7587 u21 21) u85 85),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1039 u116 116),Z4666,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1845,Z5782,Z1845,Z1845⟩,⟨Z2586,(R (R Z7188 u16 16) u80 80),Z2586,Z2586⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3763,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u72 Z1244 72),(R (R Z5098 u56 56) u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2016,Z6758,Z2016,Z2016⟩,⟨Z2824,Z7309,Z2824,Z2824⟩⟩,⟨⟨Z640,Z4138,Z640,Z640⟩,⟨Z1502,Z5325,Z1502,Z1502⟩,⟨(R u108 Z2250 108),Z6873,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3142 121),(R (R Z7480 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z883,Z4446,Z883,Z883⟩,⟨Z1628,(R (R Z5490 u56 56) u120 120),Z1628,Z1628⟩,⟨Z2388,Z7003,Z2388,Z2388⟩,⟨(R Z3288 u56 56),(R (R Z7620 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,Z7735,(R u65 Z21 65)⟩,⟨Z925,Z4522,Z925,Z925⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5581 u56 56) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2432,Z7048,Z2432,Z2432⟩⟩,⟨⟨Z181,Z3633,Z181,Z181⟩,⟨Z1138,Z4722,Z1138,Z1138⟩,⟨(R u101 Z1893 101),(R (R Z5847 u56 56) u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2649 52),(R (R Z7218 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z484,Z3841,Z484,Z484⟩,⟨(R u27 Z1365 27),(R (R Z5153 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2109 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),(R (R Z7410 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z688,Z4210,Z688,Z688⟩,⟨Z1529,Z5400,Z1529,Z1529⟩,⟨(R u108 Z2270 108),Z6921,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3194,Z7512,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,Z7770,(R u1 Z37 1)⟩,⟨(R u91 Z970 91),(R (R Z4574 u56 56) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,(R (R Z5698 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u108 Z2467 108),Z7084,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3689,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1181,(R (R Z5053 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u101 Z1937 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 Z2703 37),Z7255,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3878,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),(R (R Z5179 u56 56) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2147 108),(R (R Z6816 u21 21) u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2973 121),(R (R Z7431 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4264,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1548,Z5432,Z1548,Z1548⟩,⟨(R u101 Z2316 101),(R (R Z6945 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3210,(R (R Z7569 u21 21) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z1009 52),Z4630,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨Z2537,Z7136,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z382 72),Z3743,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1222 u8 8),Z5082,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1974 37),Z6743,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7286,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z589 u44 44),Z4102,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z5273 u56 56) u120 120),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R (R Z2191 u44 44) u59 59),Z6848,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7456 u16 16) u80 80),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z770,(R (R Z4356 u56 56) u120 120),Z770,Z770⟩,⟨(R u91 Z1585 91),Z5473,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2358,(R (R Z6970 u21 21) u85 85),Z2358,Z2358⟩,⟨(R Z3263 u123 123),(R (R Z7592 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1106,(R (R Z4678 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1851,Z5796,Z1851,Z1851⟩,⟨(R Z2590 u116 116),(R (R Z7192 u16 16) u80 80),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3803,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1326,Z5115,Z1326,Z1326⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6763,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),(R (R Z7323 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z648,Z4150,Z648,Z648⟩,⟨Z1506,Z5361,Z1506,Z1506⟩,⟨(R u108 Z2254 108),Z6891,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3150 121),(R (R Z7487 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z898,Z4462,Z898,Z898⟩,⟨Z1641,Z5497,Z1641,Z1641⟩,⟨Z2401,Z7010,Z2401,Z2401⟩,⟨Z3297,(R (R Z7630 u21 21) u85 85),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3309,Z7649,(R u1 Z6 1)⟩,⟨Z907,Z4474,Z907,Z907⟩,⟨(R Z1653 u80 80),Z5506,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2411,Z7024,Z2411,Z2411⟩⟩,⟨⟨Z139,Z3589,Z139,Z139⟩,⟨Z1111,(R (R Z4694 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u108 Z1862 108),(R (R Z5811 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2597 52),(R (R Z7199 u16 16) u80 80),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1345,Z5125,Z1345,Z1345⟩,⟨(R u72 Z2052 72),Z6774,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2850,Z7361,Z2850,Z2850⟩⟩,⟨⟨Z666,Z4164,Z666,Z666⟩,⟨Z1511,Z5375,Z1511,Z1511⟩,⟨(R u108 Z2259 108),Z6901,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3172,(R (R Z7492 u21 21) u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,Z7743,(R u65 Z26 65)⟩,⟨Z931,(R (R Z4540 u56 56) u120 120),Z931,Z931⟩,⟨(R Z1734 u38 38),Z5610,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2438,(R (R Z7070 u16 16) u80 80),Z2438,Z2438⟩⟩,⟨⟨Z187,Z3642,Z187,Z187⟩,⟨(R Z1143 u85 85),Z4911,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z5857 u56 56) u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2657 52),(R (R Z7226 u21 21) u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨(R u91 Z1381 91),Z5162,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2134,Z6795,Z2134,Z2134⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z703,Z4228,Z703,Z703⟩,⟨Z1537,Z5405,Z1537,Z1537⟩,⟨(R u108 Z2275 108),(R (R Z6932 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3199,Z7530,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3413,Z7785,(R u1 Z42 1)⟩,⟨(R u91 Z980 91),Z4590,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,(R (R Z5713 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u108 Z2478 108),(R (R Z7097 u21 21) u85 85),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z300,Z3696,Z300,Z300⟩,⟨Z1194,Z5066,Z1194,Z1194⟩,⟨Z1957,Z6725,Z1957,Z1957⟩,⟨(R u101 Z2732 101),Z7262,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3883,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),(R (R Z5187 u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2155 108),Z6824,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),(R (R Z7439 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z737,(R (R Z4300 u56 56) u120 120),Z737,Z737⟩,⟨(R u27 Z1554 27),Z5448,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2329,Z6953,Z2329,Z2329⟩,⟨Z3239,(R (R Z7577 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3539,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z4648,Z1026,Z1026⟩,⟨Z1825,Z5773,Z1825,Z1825⟩,⟨(R u52 Z2557 52),Z7166,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R u72 Z391 72),Z3750,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1230 72),Z5089,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1995 101),Z6750,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2801 u120 120),(R (R Z7297 u16 16) u80 80),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z605,Z4120,Z605,Z605⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z5308 u56 56) u120 120),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2201 108),Z6857,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3117 57),(R (R Z7463 u16 16) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4424,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1596 91),Z5479,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2376,Z6990,Z2376,Z2376⟩,⟨Z3270,(R (R Z7600 u21 21) u85 85),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3314 u120 120),Z7675,(R u1 Z10 1)⟩,⟨Z913,(R (R Z4498 u56 56) u120 120),Z913,Z913⟩,⟨(R Z1657 u80 80),(R (R Z5547 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2418,Z7029,Z2418,Z2418⟩⟩,⟨⟨(R Z163 u8 8),Z3603,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1115,(R (R Z4710 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u37 Z1881 37),(R (R Z5828 u56 56) u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2636,Z7205,Z2636,Z2636⟩⟩,⟨⟨Z459,Z3822,Z459,Z459⟩,⟨Z1352,(R (R Z5134 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u57 Z2067 57),(R (R Z6781 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2855 u120 120),(R (R Z7400 u16 16) u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z671,Z4178,Z671,Z671⟩,⟨Z1517,Z5379,Z1517,Z1517⟩,⟨(R u108 Z2263 108),Z6907,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3181,(R (R Z7499 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,Z7754,(R u65 Z30 65)⟩,⟨Z935,Z4554,Z935,Z935⟩,⟨Z1752,(R (R Z5643 u56 56) u120 120),Z1752,Z1752⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7074 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3651,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1148,(R (R Z5008 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u101 Z1903 101),(R (R Z5865 u56 56) u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u52 Z2667 52),Z7238,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z507,Z3863,Z507,Z507⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5169,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2138 u44 44),(R (R Z6807 u21 21) u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z707,Z4246,Z707,Z707⟩,⟨Z1541,(R (R Z5413 u56 56) u120 120),Z1541,Z1541⟩,⟨(R u37 Z2290 37),(R (R Z6936 u16 16) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3203,Z7552,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,Z7810,(R u65 Z62 65)⟩,⟨Z992,(R (R Z4608 u56 56) u120 120),Z992,Z992⟩,⟨Z1808,(R (R Z5743 u56 56) u120 120),Z1808,Z1808⟩,⟨(R u57 Z2499 57),Z7112,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u72 Z331 72),Z3710,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1198 u85 85),Z5072,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1961 37),Z6731,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2753,Z7267,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z557 91),Z4062,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R (R Z5204 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2159 108),Z6839,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2982 121),(R (R Z7445 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4320,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1564 27),Z5463,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2345,(R (R Z6961 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3251,(R (R Z7583 u21 21) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1036,(R (R Z4659 u56 56) u120 120),Z1036,Z1036⟩,⟨(R u52 Z1834 52),Z5777,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2577,Z7178,Z2577,Z2577⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3757,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1238,Z5093,Z1238,Z1238⟩,⟨(R u101 Z1999 101),Z6754,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2805 u120 120),(R (R Z7304 u16 16) u80 80),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4128,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5321,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2211,Z6869,Z2211,Z2211⟩,⟨(R u121 Z3136 121),(R (R Z7476 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4434,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z5487,Z1606,Z1606⟩,⟨Z2380,Z6996,Z2380,Z2380⟩,⟨Z3277,(R (R Z7607 u21 21) u85 85),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z7695,(R u1 Z18 1)⟩,⟨Z920,Z4510,Z920,Z920⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5568 u56 56) u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2429,Z7039,Z2429,Z2429⟩⟩,⟨⟨(R u72 Z172 72),Z3616,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1135,(R (R Z4717 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u101 Z1890 101),Z5841,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2644 u116 116) u123 123),Z7213,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R Z1356 u89 89),Z5150,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u121 Z2100 121),(R (R Z6785 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2917 57),(R (R Z7406 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z679,Z4186,Z679,Z679⟩,⟨Z1526,Z5388,Z1526,Z1526⟩,⟨(R u108 Z2267 108),Z6915,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3188,Z7506,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,Z7761,(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4566,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1761,(R (R Z5676 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2463,(R (R Z7080 u16 16) u80 80),Z2463,Z2463⟩⟩,⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R Z1170 u21 21),(R (R Z5047 u56 56) u120 120),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1934 101),Z6714,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R u52 Z2672 52) u56 56),Z7251,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z511,Z3874,Z511,Z511⟩,⟨(R u27 Z1397 27),Z5175,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2143 u44 44),(R (R Z6812 u21 21) u85 85),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2954 57),(R (R Z7426 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z717,Z4252,Z717,Z717⟩,⟨Z1545,Z5417,Z1545,Z1545⟩,⟨(R u101 Z2310 101),(R (R Z6941 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3207,Z7560,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,Z7846,(R u65 Z66 65)⟩,⟨Z1003,Z4620,Z1003,Z1003⟩,⟨Z1814,Z5754,Z1814,Z1814⟩,⟨(R u121 Z2525 121),Z7131,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 Z336 72),Z3718,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1203,Z5079,Z1203,Z1203⟩,⟨(R u37 Z1971 37),Z6737,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7281,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z567,Z4090,Z567,Z567⟩,⟨(R u91 Z1429 91),Z5216,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2163,Z6845,Z2163,Z2163⟩,⟨(R u108 Z3090 108),(R (R Z7451 u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z765,Z4342,Z765,Z765⟩,⟨(R u27 Z1572 27),(R (R Z5469 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2353 u38 38),(R (R Z6966 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3259 u123 123),(R (R Z7588 u21 21) u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u116 116),Z4670,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1846 108),(R (R Z5783 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2587,(R (R (R (R Z7189 u16 16) u21 21) u80 80) u85 85),Z2587,Z2587⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3764,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R Z1249 u120 120),Z5100,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6759,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R Z2827 u56 56),Z7310,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z642,Z4142,Z642,Z642⟩,⟨Z1503,(R (R Z5336 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u108 Z2251 108),Z6877,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3143 121),(R (R Z7481 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z887,Z4448,Z887,Z887⟩,⟨(R Z1629 u16 16),Z5492,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2389,Z7004,Z2389,Z2389⟩,⟨Z3291,(R (R Z7621 u21 21) u85 85),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,Z7736,(R u65 Z22 65)⟩,⟨Z926,Z4526,Z926,Z926⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5582 u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2433,Z7051,Z2433,Z2433⟩⟩,⟨⟨Z182,Z3635,Z182,Z182⟩,⟨Z1139,Z4726,Z1139,Z1139⟩,⟨(R u101 Z1894 101),(R (R Z5848 u56 56) u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2650 52),(R (R Z7219 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z485,Z3843,Z485,Z485⟩,⟨(R u27 Z1372 27),Z5154,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2112,(R (R Z6791 u16 16) u80 80),Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z689,Z4218,Z689,Z689⟩,⟨Z1530,Z5401,Z1530,Z1530⟩,⟨(R u108 Z2271 108),Z6922,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3195,Z7516,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3386,Z7771,(R u1 Z38 1)⟩,⟨(R u91 Z971 91),(R (R Z4576 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,(R (R Z5702 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2469,Z7085,Z2469,Z2469⟩⟩,⟨⟨(R Z272 u38 38),Z3690,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1182,Z5057,Z1182,Z1182⟩,⟨(R u101 Z1938 101),Z6719,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u37 Z2708 37),Z7256,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3879,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z5180,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2148,Z6819,Z2148,Z2148⟩,⟨(R u121 Z2974 121),(R (R Z7432 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4270,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1550,(R (R Z5439 u56 56) u120 120),Z1550,Z1550⟩,⟨(R u101 Z2317 101),(R (R Z6946 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3211,(R (R Z7570 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1010,(R (R Z4634 u56 56) u120 120),Z1010,Z1010⟩,⟨Z1819,Z5767,Z1819,Z1819⟩,⟨Z2541,Z7139,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z383 72),Z3745,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5083,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1985 101),Z6746,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2784,Z7292,Z2784,Z2784⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4106 u56 56) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1470 u25 25),(R (R Z5281 u56 56) u120 120),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6850,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z3105,(R (R Z7458 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z771 u80 80),Z4358,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1586 91),Z5474,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2365,Z6972,Z2365,Z2365⟩,⟨Z3264,(R (R Z7594 u21 21) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,(R (R Z4680 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u108 Z1853 108),(R (R Z5798 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2591 u116 116),(R (R Z7193 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z429 u25 25),Z3809,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1329 u25 25),Z5116,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6766 u21 21) u85 85),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2843,Z7334,Z2843,Z2843⟩⟩,⟨⟨Z656,Z4152,Z656,Z656⟩,⟨Z1507,Z5366,Z1507,Z1507⟩,⟨(R u108 Z2255 108),Z6895,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3155,(R (R Z7488 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z901,Z4466,Z901,Z901⟩,⟨Z1643,(R (R Z5499 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2403,Z7011,Z2403,Z2403⟩,⟨Z3300,(R (R Z7631 u21 21) u85 85),Z3300,Z3300⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39814 ok39814)
