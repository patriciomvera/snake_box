import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s43555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590881) (lf 891797393312874522) (lf 57349)) (node (lf 846773498580074636) (lf 878304193998700596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925327) (lf 9298239987019668127816) (lf 1925327) (lf 1925327)) (node (lf 136904835899593) (lf 87970325725196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 401421) (lf 3309861) (lf 96768029491236) (lf 401421)) (node (lf 101716973625493) (lf 1144030866671910996) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960574963860) (lf 1112511163147206668) (lf 120960574963860) (lf 120960574963860)) (node (lf 110621361578709332299202606) (lf 8707863078881247084556) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12684845205) (lf 3342685) (lf 140752253354076) (lf 12684845205)) (node (lf 68723839311925) (lf 963886874261880872) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 12013830180) (lf 1826911) (lf 1826911)) (node (lf 2056403) (lf 127552879132686) (lf 2056403) (lf 2056403))) (node (node (lf 1008911880453079192) (lf 1116999920173121560) (lf 1153049056546455620) (lf 1008911880453079192)) (node (lf 141300197728441) (lf 8855274923874838855732) (lf 141300197728441) (lf 141300197728441)) (node (lf 107598678076773038304280612) (lf 135805658841156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889492573) (lf 9932668948) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597603) (lf 141304358969537) (lf 8560027928508030550048) (lf 1597603)) (node (lf 131404458745999) (lf 900827140340645946) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315628109) (lf 9150666041026793046100) (lf 7315628109) (lf 7315628109)) (node (lf 1941613) (lf 8117306059743079727116) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720644) (lf 3522869) (lf 8781442902787499622436) (lf 10182981059645284720644)) (node (lf 1515671) (lf 1135030260728823904) (lf 1515671) (lf 1515671)) (node (lf 6510272597) (lf 846775145766289422) (lf 6510272597) (lf 6510272597)) (node (lf 62129856946281) (lf 7305577264003856629774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990879889287708812) (lf 3178861) (lf 1062946276330995760) (lf 990879889287708812)) (node (lf 12953559221) (lf 1117018059967332392) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918371161194702) (lf 1153019921904435236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 7852433461) (lf 8781496933888400261134) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905692565667) (lf 107214061027368) (lf 8781695135152958406748) (lf 125905692565667)) (node (lf 581699) (lf 8855446060660679245876) (lf 581699) (lf 581699)) (node (lf 1099008067021611172) (lf 1071978769118249054) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304224719069) (lf 8560136008302017871892) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 9482770506747171569856) (lf 8191147090228696973344) (lf 13355835527)) (node (lf 35737416605737) (lf 1008913531800387648) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989263) (lf 9372063005305799114848) (lf 6375989263) (lf 6375989263)) (node (lf 110016824881924623227781164) (lf 6936768482219049484300) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14429659287) (lf 3522881) (lf 103365904662576) (lf 14429659287)) (node (lf 8120639541) (lf 1144046259834699888) (lf 8120639541) (lf 8120639541)) (node (lf 8120770585) (lf 98416223354900) (lf 8120770585) (lf 8120770585)) (node (lf 70926084153393) (lf 8707556835206096961550) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 105014166282383) (lf 3408249) (lf 8781695110963702595632) (lf 105014166282383)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 794717) (lf 15973376110) (lf 794717) (lf 794717)) (node (lf 2040055) (lf 8707854072781503954958) (lf 2040055) (lf 2040055))) (node (node (lf 15503515783) (lf 138551552344104) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 8412616123096857378880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 8117206980551277395980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 70927023726687) (lf 8707863083279293595668) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 112161729912970) (lf 3440913) (lf 8117459193125526880288) (lf 112161729912970)) (node (lf 131953275027628) (lf 1080973871060746312) (lf 131953275027628) (lf 131953275027628)) (node (lf 5839167571) (lf 806232303625043980) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 1044912086343778316) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 828750302635278484) (lf 3260747) (lf 140750105870396) (lf 828750302635278484)) (node (lf 94905178124558541550665754) (lf 8855446048566051340318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 1062947928685772826) (lf 14698569883) (lf 14698569883)) (node (lf 1153054011731837104) (lf 6493992582353198022670) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 4362346527) (lf 3211649) (lf 990900775847247940) (lf 4362346527)) (node (lf 70922862567457) (lf 9150666019036560490540) (lf 70922862567457) (lf 70922862567457)) (node (lf 140752589652128) (lf 1112497972228702268) (lf 140752589652128) (lf 140752589652128)) (node (lf 8389615675) (lf 6493974571253223391252) (lf 8389615675) (lf 8389615675))) (node (node (lf 59927477755949) (lf 1135014320024813612) (lf 59927477755949) (lf 59927477755949)) (node (lf 647245) (lf 9372062987713613070400) (lf 647245) (lf 647245)) (node (lf 66527500738601) (lf 8559955859918876213260) (lf 66527500738601) (lf 66527500738601)) (node (lf 9445881521099734106302) (lf 10335322138) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 155655) (lf 70926889394241) (lf 8707854079378573721626) (lf 155655)) (node (lf 1062952877763625100) (lf 963877534721294388) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925339) (lf 8855401042256591503444) (lf 1925339) (lf 1925339)) (node (lf 1117020816129425608) (lf 7305631306099873546252) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659219) (lf 3457321) (lf 120957285662756) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1035945575126450262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1112518859728715788) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 8781695091172493295628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14832607387) (lf 3277151) (lf 129757942218856) (lf 14832607387)) (node (lf 11658900736126696767532) (lf 1117009263874179112) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 69825364451415) (lf 846775147242684452) (lf 69825364451415) (lf 69825364451415)) (node (lf 1728691) (lf 792711604306575374) (lf 1728691) (lf 1728691))) (node (node (lf 15235080355) (lf 878296495940796446) (lf 8560280150977884684358) (lf 15235080355)) (node (lf 106115288670369) (lf 8412580087702768582708) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132963) (lf 1112510067527876678) (lf 130307766132963) (lf 130307766132963)) (node (lf 114852675792889672658419772) (lf 129752305074196) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 141304224751857) (lf 96767761055776) (lf 4630618117)) (node (lf 1071961176731410574) (lf 1026927929907249210) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832738445) (lf 9372081013107238862932) (lf 14832738445) (lf 14832738445)) (node (lf 59930565189677) (lf 8781388846397831544844) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 12147957909) (lf 3473719) (lf 1062939679261229092) (lf 12147957909)) (node (lf 1466519) (lf 1080989267981631588) (lf 1466519) (lf 1466519)) (node (lf 8120967255) (lf 1112497969141694478) (lf 8120967255) (lf 8120967255)) (node (lf 70926084202601) (lf 8707529813608332689422) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 990895282853150860) (lf 3309933) (lf 8191246178216592326704) (lf 990895282853150860)) (node (lf 16980123837) (lf 1135039055815114792) (lf 16980123837) (lf 16980123837)) (node (lf 9371954918370892693662) (lf 12617932860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16712114357) (lf 1044913185855406094) (lf 16712114357) (lf 16712114357))) (node (node (lf 125355869642914) (lf 109960491499560) (lf 8781713156148537688168) (lf 125355869642914)) (node (lf 55531042054213) (lf 9298239976024551850036) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 1112519965682810988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224522429) (lf 999880487445495828) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13423018118) (lf 3318163) (lf 846764695439769632) (lf 13423018118)) (node (lf 7583703085) (lf 1080971125838446656) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 9150666049822886068324) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639725) (lf 8191147079233580695564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429708439) (lf 3227973) (lf 122057602613296) (lf 14429708439)) (node (lf 3825541145) (lf 1144052856904466556) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1044933529773604884) (lf 1794139) (lf 1794139)) (node (lf 132507192107241) (lf 87970459942926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014032031887) (lf 3539321) (lf 999902477678051388) (lf 105014032031887)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 6510321697) (lf 98418102403120) (lf 6510321697) (lf 6510321697)) (node (lf 2039929) (lf 8781650056275731136526) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999397) (lf 878304193461829676) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528773) (lf 9298113881832055013440) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 8781289767206029213708) (lf 57731273498697) (lf 57731273498697)) (node (lf 115457138711701987074490430) (lf 8781713109969049321492) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 113811198828687) (lf 3195157) (lf 9445624766435030515744) (lf 113811198828687)) (node (lf 434227) (lf 1135017070347386952) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 12013633548) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007367613317292) (lf 8117459182130410602508) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10404369013426501148682) (lf 3260753) (lf 15570108484) (lf 10404369013426501148682)) (node (lf 1126004373065261234) (lf 1080959575597105192) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057755) (lf 1112479278651703328) (lf 68725987057755) (lf 68725987057755)) (node (lf 958563) (lf 8117306060842591354894) (lf 958563) (lf 958563))) (node (node (lf 6510092321) (lf 107212584583192) (lf 1071965570347876420) (lf 6510092321)) (node (lf 96718788228421268288241712) (lf 9372080991117006307372) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772475619) (lf 1062952878165819452) (lf 15772475619) (lf 15772475619)) (node (lf 16980599019) (lf 8560009907512451268628) (lf 16980599019) (lf 16980599019))) (node (node (lf 59926403915789) (lf 878307492130979886) (lf 59926403915789) (lf 59926403915789)) (node (lf 745551) (lf 8486457146985404858440) (lf 745551) (lf 745551)) (node (lf 62129453998121) (lf 5903651734897633214476) (lf 62129453998121) (lf 62129453998121)) (node (lf 2105473) (lf 130852219371546) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 70926084087873) (lf 9445795899922336022554) (lf 1204359)) (node (lf 11142328850567662002214) (lf 1035935128759353396) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8707583855704349605900) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161240211) (lf 3440943) (lf 130852890460196) (lf 14161240211)) (node (lf 516153) (lf 1144031966183538774) (lf 516153) (lf 516153)) (node (lf 122609976631495) (lf 1153057303689166860) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773452463) (lf 9445804899425009385484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684894349) (lf 3375461) (lf 140753461313646) (lf 12684894349)) (node (lf 12953559227) (lf 1117010363385823272) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424664121374) (lf 891811143516471332) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8121131109) (lf 8560081961807954444302) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528357437477) (lf 954870333990141982) (lf 8707863110767084290118) (lf 55528357437477)) (node (lf 7121298999747529801888) (lf 8412616116499787612212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307766132901) (lf 1071965574978715718) (lf 130307766132901) (lf 130307766132901)) (node (lf 114852675792886373586534460) (lf 8117360107336654782484) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1105927) (lf 141304224686273) (lf 120957017227296) (lf 1105927)) (node (lf 35737416622125) (lf 1135009370007896122) (lf 35737416622125) (lf 35737416622125)) (node (lf 647239) (lf 9371954913417183887446) (lf 647239) (lf 647239)) (node (lf 68727060930605) (lf 9395798028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954862087250813074) (lf 3440955) (lf 8781541981979301953572) (lf 954862087250813074)) (node (lf 1368215) (lf 1080990367493259366) (lf 1368215) (lf 1368215)) (node (lf 8120885273) (lf 1112518859862933518) (lf 8120885273) (lf 8120885273)) (node (lf 7584210993) (lf 84671925010446) (lf 7584210993) (lf 7584210993))) (node (node (lf 52229017165847) (lf 3457393) (lf 8191345257408394657840) (lf 52229017165847)) (node (lf 9298023808194401697964) (lf 8264925065921484406828) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338141) (lf 14765416540) (lf 6510338141) (lf 6510338141)) (node (lf 16443547861) (lf 8117459183229922230286) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368103) (lf 116561319460904) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9298023806540972556346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407277777063) (lf 5682236762817187397644) (lf 131407277777063) (lf 131407277777063)) (node (lf 139104127525053) (lf 8117459186528457113620) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 106507) (lf 3178765) (lf 8781496943784004911136) (lf 106507)) (node (lf 7583834161) (lf 1135014321366990912) (lf 7583834161) (lf 7583834161)) (node (lf 1071978770998018190) (lf 9372063014101892137072) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091597) (lf 846753700323491852) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330428900450345598996) (lf 3162439) (lf 140749300564016) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 9150539907251877609496) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 1112519959777230868) (lf 6376087579) (lf 6376087579)) (node (lf 132507192074417) (lf 7305631307199385174030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7010483411371519295630) (lf 3391869) (lf 8117459208518689669180) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 8412670155297269645356) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490653) (lf 1112511165563125808) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956185273) (lf 9445777878926756741134) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10920940896786378440740) (lf 963877534184423468) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7047028807) (lf 9298167925027583557696) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243881) (lf 6051198665889813790732) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304358985919) (lf 90170288537626) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 927837191354310794) (lf 3490073) (lf 8781641058972081029152) (lf 927837191354310794)) (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 846775145632071692) (lf 1744981) (lf 1744981)) (node (lf 69826572574823) (lf 8781541968785162420236) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14698143899) (lf 3211609) (lf 120959567364166) (lf 14698143899)) (node (lf 1548349) (lf 1080969471201902632) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043788) (lf 135800424005664) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2007267) (lf 8781388847497343172622) (lf 2007267) (lf 2007267))) (node (node (lf 15100813471) (lf 878307490654584856) (lf 1062970465587003460) (lf 15100813471)) (node (lf 96718788228420168508112928) (lf 8412616113201252728878) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1876069) (lf 135802974158916) (lf 1876069) (lf 1876069)) (node (lf 17114816731) (lf 6493992585651732906004) (lf 17114816731) (lf 17114816731))) (node (node (lf 130304007577765) (lf 1008913530592428078) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291233317385855844362) (lf 9150548940839411433544) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 132506789404901) (lf 693631312992616460) (lf 132506789404901) (lf 132506789404901)) (node (lf 70927023841345) (lf 7305703371390492999706) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335435) (lf 141304359002337) (lf 738678304382681120) (lf 1335435)) (node (lf 105015240155279) (lf 1135014320561684532) (lf 105015240155279) (lf 105015240155279)) (node (lf 630797) (lf 9371954912317672259668) (lf 630797) (lf 630797)) (node (lf 15906726115) (lf 6493992581253686394892) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182836929063844724740) (lf 3391797) (lf 7305703376888051138596) (lf 10182836929063844724740)) (node (lf 93696104730989123072213014) (lf 1080987065200279648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951382) (lf 1112479277443743758) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762365821102) (lf 81373390077966) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14832279693) (lf 3359079) (lf 891809487940780080) (lf 14832279693)) (node (lf 12685107373) (lf 1135030259721961512) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862815) (lf 1062947929356861476) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389566549) (lf 7305757407988951777294) (lf 8389566549) (lf 8389566549))) (node (node (lf 88255274414891845003001860) (lf 1116999920575774750) (lf 8707863122861712195676) (lf 88255274414891845003001860)) (node (lf 9445602264933327044768) (lf 8412670159695316156468) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9003074085041039229092) (lf 1062970470351863900) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 139105067180253) (lf 8781442893991406600212) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1368199) (lf 141303956119745) (lf 130852622024736) (lf 1368199)) (node (lf 62125695688745) (lf 900827140743299136) (lf 62125695688745) (lf 62125695688745)) (node (lf 6375989319) (lf 9150666047623862812768) (lf 6375989319) (lf 6375989319)) (node (lf 110016824881924623630630956) (lf 127552744914956) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838725143) (lf 3375425) (lf 9445723847825856102436) (lf 5838725143)) (node (lf 1515577) (lf 1117024658312331376) (lf 1515577) (lf 1515577)) (node (lf 8120868937) (lf 806234503185203220) (lf 8120868937) (lf 8120868937)) (node (lf 8657969261) (lf 7305604285601620901902) (lf 8657969261) (lf 8657969261))) (node (node (lf 88521357615247) (lf 3391859) (lf 8560289146082511536176) (lf 88521357615247)) (node (lf 4362592287) (lf 7379508371979579588652) (lf 4362592287) (lf 4362592287)) (node (lf 8657838175) (lf 15570722920) (lf 8657838175) (lf 8657838175)) (node (lf 991351) (lf 8781541969884674048014) (lf 991351) (lf 991351))) (node (node (lf 11745419427) (lf 125357412614184) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 9298167921729048674362) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 6493893502061884063756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9445872513899808129212) (lf 8560280123490093989908) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1171595) (lf 3293453) (lf 1044923081460056096) (lf 1171595)) (node (lf 132504104607919) (lf 1008916277022687304) (lf 132504104607919) (lf 132504104607919)) (node (lf 794697) (lf 1112467182681440268) (lf 794697) (lf 794697)) (node (lf 139104127590573) (lf 8781496932788888633356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780629) (lf 3293511) (lf 122058407919676) (lf 10805780629)) (node (lf 16711622809) (lf 9298239960631389061144) (lf 16711622809) (lf 16711622809)) (node (lf 14832853147) (lf 846775146571595802) (lf 14832853147) (lf 14832853147)) (node (lf 141303419347121) (lf 8707583856803861233678) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8191210140627843072142) (lf 3383707) (lf 8781541995173441486908) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 9150593961442522431532) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668572) (lf 103358656905267) (lf 140752589668572) (lf 140752589668572)) (node (lf 1121531563521933496) (lf 8117261028144852451348) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33538393350181) (lf 1026927928967725100) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 9150666030031676768320) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 666609715228344332) (lf 66528037642341) (lf 66528037642341)) (node (lf 140204578824415) (lf 8560027925209495666714) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 270351) (lf 3277083) (lf 9445732852826087604256) (lf 270351)) (node (lf 93091568025198314593337380) (lf 1080980466318344203) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 1112497969007476748) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438291503) (lf 8707854071681992327180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805797005) (lf 3195229) (lf 122060555403356) (lf 10805797005)) (node (lf 33539064504365) (lf 1026930672914726952) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305045) (lf 1112510064977739808) (lf 15101305045) (lf 15101305045)) (node (lf 2023651) (lf 9530015758) (lf 2023651) (lf 2023651))) (node (node (lf 12953329817) (lf 1008913529116033048) (lf 1071978764487606340) (lf 12953329817)) (node (lf 141300197744817) (lf 9298239972726016966702) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139018789) (lf 127555362160708) (lf 57731139018789) (lf 57731139018789)) (node (lf 2072701) (lf 8707601874500905631764) (lf 2072701) (lf 2072701))) (node (node (lf 103915460010125) (lf 1116999921649516590) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925325) (lf 9150611991234194735176) (lf 1925325) (lf 1925325)) (node (lf 132506789404873) (lf 8707556834106585333772) (lf 132506789404873) (lf 132506789404873)) (node (lf 70927023743073) (lf 8707655920994969059354) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 90117) (lf 70926889590849) (lf 1071941381092048922) (lf 90117)) (node (lf 1062952877965025444) (lf 878307492533633076) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695883) (lf 9372026963314640552008) (lf 1695883) (lf 1695883)) (node (lf 136905372803273) (lf 6493974566855176880140) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 401441) (lf 3375401) (lf 103365099356196) (lf 401441)) (node (lf 103915996881045) (lf 1008923970718318603) (lf 103915996881045) (lf 103915996881045)) (node (lf 134154714497172) (lf 1044933529236733964) (lf 134154714497172) (lf 134154714497172)) (node (lf 140203907735787) (lf 8781650055176219508748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832328853) (lf 3162463) (lf 127558247841886) (lf 14832328853)) (node (lf 68723839311917) (lf 1008922871206674472) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701911) (lf 792723697793630244) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056371) (lf 129751902421006) (lf 2056371) (lf 2056371))) (node (node (lf 2617548835) (lf 1135014318682636312) (lf 1071986461069115460) (lf 2617548835)) (node (lf 106115557105825) (lf 9297996781644673400884) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598382910851810972958756) (lf 140749501890628) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889492541) (lf 120956211920916) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 873787397950750854) (lf 141304358904033) (lf 8707601881097975398432) (lf 873787397950750854)) (node (lf 855780697969049742) (lf 954870335869190202) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241755149) (lf 9298239993616737894484) (lf 6241755149) (lf 6241755149)) (node (lf 62129722712165) (lf 8191093036038052151308) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10268876947) (lf 3359031) (lf 846766894463025188) (lf 10268876947)) (node (lf 2023609) (lf 1135030264486920288) (lf 2023609) (lf 2023609)) (node (lf 5839167561) (lf 1112492471583473678) (lf 5839167561) (lf 5839167561)) (node (lf 70926084202605) (lf 8117234003248553295886) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 990895282853200020) (lf 3195245) (lf 1071953475719954480) (lf 990895282853200020)) (node (lf 139101174472885) (lf 1080990361923141672) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 1153057305299779620) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980582645) (lf 891790796243107854) (lf 16980582645) (lf 16980582645))) (node (node (lf 125906229436579) (lf 107214463729704) (lf 9445777921807710224476) (lf 125906229436579)) (node (lf 1630403) (lf 9298167918430513791028) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1112519964743286878) (lf 1892455) (lf 1892455)) (node (lf 141304224719037) (lf 8781496937186935144468) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355901063) (lf 9482770506746634698944) (lf 8560081971703559094304) (lf 13355901063)) (node (lf 3288703017) (lf 1026927930309902400) (lf 3288703017) (lf 3288703017)) (node (lf 7449731087) (lf 9372081019704308629600) (lf 7449731087) (lf 7449731087)) (node (lf 132507057873125) (lf 792710504794947596) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10671546515) (lf 3547567) (lf 11811717168) (lf 10671546515)) (node (lf 4362543145) (lf 1135043454868357240) (lf 4362543145) (lf 4362543145)) (node (lf 12691792315561036808216) (lf 135799618699284) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 7584161841) (lf 8781343811501069385742) (lf 7584161841) (lf 7584161841))) (node (node (lf 122606352326799) (lf 3424633) (lf 8781713125362212110384) (lf 122606352326799)) (node (lf 8523341871) (lf 8265006130714777223212) (lf 8523341871) (lf 8523341871)) (node (lf 8657838173) (lf 16577839214) (lf 8657838173) (lf 8657838173)) (node (lf 2089207) (lf 8781641049076476379150) (lf 2089207) (lf 2089207))) (node (node (lf 1035923583015338118) (lf 139651063988264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 8265096213702441074752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8190993956846249820172) (lf 1908841) (lf 1908841)) (node (lf 115457138711704186634747998) (lf 8781650059574266019860) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1171471) (lf 3457297) (lf 8191246169420499304480) (lf 1171471)) (node (lf 1080969475564880044) (lf 1080973874818842696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107603027) (lf 1112477078286237708) (lf 6107603027) (lf 6107603027)) (node (lf 8855504637150434525356) (lf 1062926485121695756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 3178833) (lf 13288128580) (lf 1269787)) (node (lf 138001528627387) (lf 1008900880973791272) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846119067) (lf 1071955127940530202) (lf 16846119067) (lf 16846119067)) (node (lf 1153054011731804336) (lf 6936714440123032567822) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6509830175) (lf 3309953) (lf 999907975236206660) (lf 6509830175)) (node (lf 70922862534689) (lf 9372026947921477763116) (lf 70922862534689) (lf 70922862534689)) (node (lf 6913040483) (lf 990895284127760444) (lf 6913040483) (lf 6913040483)) (node (lf 8523833451) (lf 6936696429023057936404) (lf 8523833451) (lf 8523833451))) (node (node (lf 59926672416781) (lf 1144021519279570988) (lf 59926672416781) (lf 59926672416781)) (node (lf 745549) (lf 9372081002112122585152) (lf 745549) (lf 745549)) (node (lf 57731139051561) (lf 8707529812508821061644) (lf 57731139051561) (lf 57731139051561)) (node (lf 9445881521099733975230) (lf 120956614574106) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286739) (lf 70926621089889) (lf 8707863086577828479002) (lf 286739)) (node (lf 8707709976289488437388) (lf 1008905281906409524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794187) (lf 9150548947436481200212) (lf 1794187) (lf 1794187)) (node (lf 1117024664621465800) (lf 8117288045344570212364) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10403094675) (lf 3506473) (lf 122056797306916) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 1080981571400237142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151175) (lf 1071955127001006092) (lf 5839151175) (lf 5839151175)) (node (lf 140203907735759) (lf 9445777877827245113356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805747853) (lf 3318163) (lf 130857453863016) (lf 10805747853)) (node (lf 11658900736126696718380) (lf 1135023662652096552) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 69825364418591) (lf 98417297096740) (lf 69825364418591) (lf 69825364418591)) (node (lf 9224480056518695862450) (lf 7305703364793423233038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1017911383462019235) (lf 878300893987373086) (lf 8707854103567829532742) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 8855301945472603127860) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474425509) (lf 1044943977214443590) (lf 128108474425509) (lf 128108474425509)) (node (lf 114852675792889672658288700) (lf 130851816718356) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 141304224751841) (lf 103364830920736) (lf 2483200005)) (node (lf 1071961176664227982) (lf 1035935129162006586) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480269) (lf 8412724221582542372950) (lf 15906480269) (lf 15906480269)) (node (lf 68726792478765) (lf 9445471633052583362572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295441557) (lf 3522871) (lf 1071946878650187812) (lf 14295441557)) (node (lf 1564839) (lf 1117018065000661092) (lf 1564839) (lf 1564839)) (node (lf 6510272537) (lf 990890333842407438) (lf 6510272537) (lf 6510272537)) (node (lf 7584211049) (lf 8781316789903305113614) (lf 7584211049) (lf 7584211049))) (node (node (lf 1302559) (lf 3211631) (lf 8560181059691454447664) (lf 1302559)) (node (lf 12685058221) (lf 1135043453861691432) (lf 12685058221) (lf 12685058221)) (node (lf 9371950412022486253726) (lf 1466436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980549861) (lf 1062927584633323534) (lf 16980549861) (lf 16980549861))) (node (node (lf 125356406513826) (lf 109964249595944) (lf 125356406513826) (lf 125356406513826)) (node (lf 97926681115943860034904130) (lf 9372026952319524274228) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108203214782563297027211302) (lf 1153051258992459884) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 139104664527069) (lf 1044916484390289428) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1638534) (lf 3514795) (lf 7305757417884556427296) (lf 1638534)) (node (lf 4362477609) (lf 1116998270033264704) (lf 4362477609) (lf 4362477609)) (node (lf 16040845519) (lf 9298240002412830916708) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091621) (lf 8560081960708442816524) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7895918115861830975622) (lf 3260741) (lf 127555160834096) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 8265006119719660945432) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 1062947928283119636) (lf 6376104027) (lf 6376104027)) (node (lf 141303419363565) (lf 6493974567954688507918) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 122606218076303) (lf 3187075) (lf 1044938474622844988) (lf 122606218076303)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 1056865) (lf 135801497747504) (lf 1056865) (lf 1056865)) (node (lf 8658034793) (lf 9445732842930482954254) (lf 8658034793) (lf 8658034793))) (node (node (lf 10920724719606218145828) (lf 878307491996762156) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 4899528773) (lf 9371900858127027437632) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 9445372553860781031436) (lf 57731273498665) (lf 57731273498665)) (node (lf 115457101795695841518534718) (lf 6051252716781923729434) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 783713206178758790) (lf 3227925) (lf 8191345248612301635616) (lf 783713206178758790)) (node (lf 483379) (lf 1144024269602144328) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 16577036300) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 8191246158425383026700) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426299748362) (lf 3293521) (lf 15838576708) (lf 10404369013426299748362)) (node (lf 9224227824150620029082) (lf 1008908577555300392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983244) (lf 12013797408) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 111830139851395718072385586) (lf 8191093037137563779086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10625756967207516225560) (lf 878296495538143256) (lf 1153030364848504900) (lf 10625756967207516225560)) (node (lf 96718788228421268288241696) (lf 9150422825756193669166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504007331) (lf 1071960077420576828) (lf 15504007331) (lf 15504007331)) (node (lf 16980599003) (lf 8707583860102396117012) (lf 16980599003) (lf 16980599003))) (node (node (lf 59927477723149) (lf 900827139535339566) (lf 59927477723149) (lf 59927477723149)) (node (lf 876623) (lf 8855392028460266979400) (lf 876623) (lf 876623)) (node (lf 66527500509225) (lf 6051225687487578062860) (lf 66527500509225) (lf 66527500509225)) (node (lf 70927023841401) (lf 140747824168986) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1335431) (lf 116061638501487749844697152) (lf 90170691190816) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 1080962875944468532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 630853) (lf 8855446078252865290324) (lf 630853) (lf 630853)) (node (lf 7315742819) (lf 8781370831999322030092) (lf 7315742819) (lf 7315742819))) (node (node (lf 7748434236364146507923) (lf 3522863) (lf 140748495257636) (lf 7748434236364146507923)) (node (lf 466983) (lf 1026943873429831776) (lf 466983) (lf 466983)) (node (lf 118211661586583) (lf 806225706689396750) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762366017742) (lf 5682263785514463297550) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14832377997) (lf 3391845) (lf 846773491532791856) (lf 14832377997)) (node (lf 139101174472891) (lf 1026943867054456872) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424395685918) (lf 990890335318802468) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8121131093) (lf 8707655914397899292686) (lf 8121131093) (lf 8121131093))) (node (node (lf 55528894308389) (lf 1008913529518686238) (lf 8781650087062056714310) (lf 55528894308389)) (node (lf 9445602264933595545776) (lf 8855337974269622157364) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134705812644005) (lf 1112519963132674118) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224768237) (lf 8191147083631627206676) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 4764852231) (lf 141304224555201) (lf 122056528871456) (lf 4764852231)) (node (lf 3288719405) (lf 1135014320964337722) (lf 3288719405) (lf 3288719405)) (node (lf 778319) (lf 9150621006130030886998) (lf 778319) (lf 778319)) (node (lf 68726792429645) (lf 108861046964236) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1237015) (lf 3309885) (lf 8191345250811324891172) (lf 1237015)) (node (lf 2023591) (lf 1117019164512288870) (lf 2023591) (lf 2023591)) (node (lf 6510256201) (lf 1071955127135223822) (lf 6510256201) (lf 6510256201)) (node (lf 70926084186217) (lf 6493947546356924235790) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 52229017165839) (lf 3482023) (lf 8560280138883256778800) (lf 52229017165839)) (node (lf 1564735) (lf 8855220876281263800364) (lf 1564735) (lf 1564735)) (node (lf 70925010329693) (lf 16577691740) (lf 70925010329693) (lf 70925010329693)) (node (lf 16443547829) (lf 8191246159524894654478) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154452519) (lf 117660831105064) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 5903597691702104670220) (lf 128108608413863) (lf 128108608413863)) (node (lf 9445872513900345131228) (lf 8707754996888236507156) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 122891) (lf 3195149) (lf 891800691847757856) (lf 122891)) (node (lf 91882494649641645491191848) (lf 1144021520621748288) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 794703) (lf 9372081028500401651824) (lf 794703) (lf 794703)) (node (lf 139104396091565) (lf 7305757406889440149516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520954929301) (lf 3211591) (lf 12617023548) (lf 88520954929301)) (node (lf 16711622837) (lf 8265105198911463276568) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 1153057304226037780) (lf 14967087323) (lf 14967087323)) (node (lf 141303419363505) (lf 8117288046444081840142) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8191075032088930599054) (lf 3416479) (lf 8191246184813662093372) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 8412724198492798189612) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 1062947930162167856) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153058410315284712) (lf 6493947549655459119124) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10920940896786848227366) (lf 1008900883859898412) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7047028807) (lf 9371954901322555981888) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755017) (lf 81373255860236) (lf 66527500755017) (lf 66527500755017)) (node (lf 141304358887647) (lf 6493992588950267789338) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7600842271574514024582) (lf 3162395) (lf 9445723845626832846880) (lf 7600842271574514024582)) (node (lf 1466515) (lf 1026937269984591883) (lf 1466515) (lf 1466515)) (node (lf 6241820741) (lf 98415686483980) (lf 6241820741) (lf 6241820741)) (node (lf 62129856897071) (lf 9445624755439914237964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14698111123) (lf 3227993) (lf 122059079008326) (lf 14698111123)) (node (lf 35738222026805) (lf 1116998268757737512) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441812044) (lf 891811143248035872) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 2007251) (lf 9445471634152094990350) (lf 2007251) (lf 2007251))) (node (node (lf 106113677910169) (lf 900827138058944536) (lf 1153042459476590660) (lf 106113677910169)) (node (lf 106115691421873) (lf 8855392014166615818286) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430972003) (lf 120958292295748) (lf 59930430972003) (lf 59930430972003)) (node (lf 17114816699) (lf 738671707312914452) (lf 17114816699) (lf 17114816699))) (node (node (lf 103915728511117) (lf 1026927929101942830) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695949) (lf 8412724213885960978504) (lf 1695949) (lf 1695949)) (node (lf 136904835916005) (lf 8117261023746805940236) (lf 136904835916005) (lf 136904835916005)) (node (lf 70927023808625) (lf 8117360110635189665818) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1597579) (lf 141304359002305) (lf 7305649331493499338784) (lf 1597579)) (node (lf 131404458762415) (lf 1144021519816441908) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241755205) (lf 8855464092651374805076) (lf 6241755205) (lf 6241755205)) (node (lf 16846266603) (lf 6936714439023520940044) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981044251920580612) (lf 3424565) (lf 8117360116132747804708) (lf 10182981044251920580612)) (node (lf 1515699) (lf 1080987068958376032) (lf 1515699) (lf 1515699)) (node (lf 1108003719927611542) (lf 12013649934) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762097385646) (lf 6493920524759159963662) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14832607381) (lf 3408231) (lf 990888681219326000) (lf 14832607381)) (node (lf 139100906021037) (lf 1144037459110920232) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612375) (lf 1112518861339328548) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389566517) (lf 8117414147233648443406) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274414894044026257412) (lf 1135014319085289502) (lf 8781650099156684619868) (lf 88255274414894044026257412)) (node (lf 9445602263833815416992) (lf 9298113875234985246772) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1062977070778040484) (lf 1112518865097424988) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 139105067180221) (lf 9445525680646158417940) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1630343) (lf 141303419248833) (lf 140748226822176) (lf 1630343)) (node (lf 4362477615) (lf 954870336271843392) (lf 4362477615) (lf 4362477615)) (node (lf 7449731143) (lf 9298240000213807661152) (lf 7449731143) (lf 7449731143)) (node (lf 110016382146554406048989228) (lf 129751768203276) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268893331) (lf 3408193) (lf 8707863092075386617892) (lf 10268893331)) (node (lf 4362543157) (lf 1117024662070427760) (lf 4362543157) (lf 4362543157)) (node (lf 5704851481) (lf 12013699092) (lf 5704851481) (lf 5704851481)) (node (lf 70926084186161) (lf 8117261024846317568014) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122606352326811) (lf 3539315) (lf 8707863098672456384560) (lf 122606352326811)) (node (lf 8523358271) (lf 8264952087519248678956) (lf 8523358271) (lf 8523358271)) (node (lf 6510338081) (lf 15839158380) (lf 6510338081) (lf 6510338081)) (node (lf 1040503) (lf 9445624756539425865742) (lf 1040503) (lf 1040503))) (node (node (lf 15503515811) (lf 126456924258344) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 8855464078357723643962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 6936615359831718608908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9335178535360133824700) (lf 8707854076080038838292) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1269899) (lf 3326221) (lf 1062937480237973536) (lf 1269899)) (node (lf 132504104607917) (lf 1008916280780783688) (lf 132504104607917) (lf 132504104607917)) (node (lf 925769) (lf 806225706555179020) (lf 925769) (lf 925769)) (node (lf 130307497500845) (lf 891789696731480076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715631349909) (lf 3162443) (lf 127555966140476) (lf 101715631349909)) (node (lf 1116998273120764056) (lf 8265096195010743402526) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14967070931) (lf 98416626008090) (lf 14967070931) (lf 14967070931)) (node (lf 141303419314353) (lf 8781370833098833657870) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8191210140077751713934) (lf 3408255) (lf 9445624781828193304636) (lf 8191210140077751713934)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 123709958095008) (lf 103366106054716) (lf 123709958095008) (lf 123709958095008)) (node (lf 1153058410315186360) (lf 8707556838504631844884) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 26941055082509) (lf 1035935128222482476) (lf 26941055082509) (lf 26941055082509)) (node (lf 860233) (lf 9298239982621621616704) (lf 860233) (lf 860233)) (node (lf 62129454227529) (lf 7305577262904345001996) (lf 62129454227529) (lf 62129454227529)) (node (lf 140204578693311) (lf 8707601877799440515098) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 401423) (lf 3326235) (lf 8707908125872637149216) (lf 401423)) (node (lf 93091568025198314593337364) (lf 1080980471888609364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 990890333708189708) (lf 121510330785941) (lf 121510330785941)) (node (lf 110621361578709332567834702) (lf 8781641047976964751372) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12684894363) (lf 3244381) (lf 127558113624156) (lf 12684894363)) (node (lf 68723570860085) (lf 1035937872303685672) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980386013) (lf 1112518861070893088) (lf 16980386013) (lf 16980386013)) (node (lf 2023635) (lf 108861181181966) (lf 2023635) (lf 2023635))) (node (node (lf 15100813465) (lf 1026927927625547800) (lf 1153043558988234820) (lf 15100813465)) (node (lf 141300197744801) (lf 7084387492795500675124) (lf 141300197744801) (lf 141300197744801)) (node (lf 64328745918533) (lf 135805256138820) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889607277) (lf 8781388850795878055956) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 130304812884133) (lf 1135014320159031342) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679499) (lf 8855473093253559795784) (lf 1679499) (lf 1679499)) (node (lf 136904835915977) (lf 8781343810401557757964) (lf 136904835915977) (lf 136904835915977)) (node (lf 70927023743041) (lf 8781442897289941483546) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 155653) (lf 70926889525345) (lf 1153006175592677402) (lf 155653)) (node (lf 1062946280693858444) (lf 900827139937992756) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794243) (lf 8265105231896812109908) (lf 1794243) (lf 1794243)) (node (lf 1117024664621465828) (lf 6936696424625011425292) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1225005489071439884) (lf 3408169) (lf 11006410788) (lf 1225005489071439884)) (node (lf 134702859460773) (lf 1008923977362178134) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364884) (lf 1112516660705427468) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192090799) (lf 9445732841830971326476) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12684845197) (lf 3211615) (lf 129757271130206) (lf 12684845197)) (node (lf 68723570810925) (lf 1026937269984591912) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001951) (lf 806241101328810020) (lf 53332690001951) (lf 53332690001951)) (node (lf 1859795) (lf 130851414065166) (lf 1859795) (lf 1859795))) (node (node (lf 11208532131) (lf 1144021517937393688) (lf 1153051255569743940) (lf 11208532131)) (node (lf 141300197728433) (lf 7822284277342989189172) (lf 141300197728433) (lf 141300197728433)) (node (lf 107598678058756990325784612) (lf 140754065293380) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926889361469) (lf 122055723565076) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1409392645) (lf 141304358904001) (lf 8781388857392947822624) (lf 1409392645)) (node (lf 1071961176731410598) (lf 963877535123947578) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315496973) (lf 9372026969911710318676) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930667) (lf 8560027917512914272268) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516071190675) (lf 3408183) (lf 8707709969688055742500) (lf 99516071190675)) (node (lf 1564851) (lf 1144037463741677664) (lf 1564851) (lf 1564851)) (node (lf 8120885333) (lf 98415820701710) (lf 8120885333) (lf 8120885333)) (node (lf 7584211053) (lf 8191020979543525720078) (lf 7584211053) (lf 7584211053))) (node (node (lf 990895282853200012) (lf 3244397) (lf 1153018270220582960) (lf 990895282853200012)) (node (lf 12953559213) (lf 1117019159478976552) (lf 12953559213) (lf 12953559213)) (node (lf 9371954918371161194654) (lf 12013928496) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16712114405) (lf 990869989521653774) (lf 16712114405) (lf 16712114405))) (node (node (lf 125906229502117) (lf 107214866432040) (lf 8781713149551467921500) (lf 125906229502117)) (node (lf 1728707) (lf 8855464075059188760628) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 1112519965414375528) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224653533) (lf 891794094777991188) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13356032135) (lf 9482770504547611443392) (lf 8707655924293503942688) (lf 13356032135)) (node (lf 4362477613) (lf 1035935129564659776) (lf 4362477613) (lf 4362477613)) (node (lf 14966972615) (lf 8855473108646722584676) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091627) (lf 7305703363693911605260) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642899) (lf 3178821) (lf 108863462883376) (lf 14429642899)) (node (lf 4362543129) (lf 1135043458626453624) (lf 4362543129) (lf 4362543129)) (node (lf 12691900407449786056728) (lf 891811142442729492) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 8657969201) (lf 9445426598155821203470) (lf 8657969201) (lf 8657969201))) (node (node (lf 122608365609119) (lf 3449251) (lf 891816085010546748) (lf 122608365609119)) (node (lf 8523341855) (lf 8855301941074556616748) (lf 8523341855) (lf 8523341855)) (node (lf 6510321697) (lf 17181335680) (lf 6510321697) (lf 6510321697)) (node (lf 2023655) (lf 9445723835731228196878) (lf 2023655) (lf 2023655))) (node (node (lf 57727112241189) (lf 878297596391964716) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 8412670166292385923136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 8559928838321111941132) (lf 62129454243941) (lf 62129454243941)) (node (lf 115457138711704186634747966) (lf 8707908119275567382548) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 3154370575) (lf 3490065) (lf 8707755003485306273824) (lf 3154370575)) (node (lf 131954281685166) (lf 1117002668079775816) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430150867) (lf 806234502648332300) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 1071933684510654476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 50031738740763) (lf 3211601) (lf 14764703812) (lf 50031738740763)) (node (lf 138001528610971) (lf 864786790262095912) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675162) (lf 1112519960179884058) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153054011597586608) (lf 738668408778031118) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 4362346521) (lf 13086556171) (lf 1044943972181000260) (lf 4362346521)) (node (lf 70922862469153) (lf 9298276000423524368428) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504023779) (lf 1112510066856788028) (lf 15504023779) (lf 15504023779)) (node (lf 8523833403) (lf 720657308803399700) (lf 8523833403) (lf 8523833403))) (node (node (lf 33538124849165) (lf 878300895061114926) (lf 33538124849165) (lf 33538124849165)) (node (lf 876621) (lf 8265096218100487585864) (lf 876621) (lf 876621)) (node (lf 66528037642313) (lf 8781316788803793485836) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445881518900173848766) (lf 122056126218266) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 548883) (lf 70926621089857) (lf 8781650062872800903194) (lf 548883)) (node (lf 1433647) (lf 1008913530995081268) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 9298122900026426048596) (lf 1925259) (lf 1925259)) (node (lf 1117024664621449416) (lf 8191075021639542636556) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 14161191059) (lf 3522857) (lf 127554355527716) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1117010368419266646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054855) (lf 1112519959240359948) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735727) (lf 8781713105571002810380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12684894357) (lf 3342687) (lf 140753058660456) (lf 12684894357)) (node (lf 106115557187765) (lf 1144030862041055272) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186958) (lf 90167939989540) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2007157) (lf 8117360104038119899150) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 878307491057238046) (lf 8781641079862801956934) (lf 1351717)) (node (lf 141300197695649) (lf 9298023803242437673012) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307497681061) (lf 1062958375723958342) (lf 130307497681061) (lf 130307497681061)) (node (lf 114852675792889672121417788) (lf 792714902841458708) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 141304224751809) (lf 10737975328) (lf 4630683653)) (node (lf 1450033) (lf 1080971125435793466) (lf 1450033) (lf 1450033)) (node (lf 129757137707148) (lf 8855446079352376918102) (lf 129757137707148) (lf 129757137707148)) (node (lf 68727060930661) (lf 96766418878476) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 3359035) (lf 8117459195324550135844) (lf 117110136316053)) (node (lf 1564823) (lf 1135032463510175844) (lf 1564823) (lf 1564823)) (node (lf 8120885321) (lf 1044933529370951694) (lf 8120885321) (lf 8120885321)) (node (lf 8657969263) (lf 9445399576558056931342) (lf 8657969263) (lf 8657969263))) (node (node (lf 18144022454295) (lf 3285391) (lf 8707755012281399296048) (lf 18144022454295)) (node (lf 16980091061) (lf 1144052852273938472) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 2023492) (lf 1843297) (lf 1843297)) (node (lf 16980549845) (lf 1071934784022282254) (lf 16980549845) (lf 16980549845))) (node (node (lf 1026919682631049378) (lf 116553870016523) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926090784102505085681668) (lf 8265006138411358617658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 1153057310131617900) (lf 131407277777123) (lf 131407277777123)) (node (lf 139104664527037) (lf 1071938082557165588) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13423018118) (lf 3547567) (lf 8117414157129253093408) (lf 13423018118)) (node (lf 62126769446953) (lf 1116999922857476160) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972559) (lf 9150666050922397696102) (lf 14966972559) (lf 14966972559)) (node (lf 132507057823949) (lf 8707655913298387664908) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253401) (lf 3293509) (lf 129754184122416) (lf 1253401)) (node (lf 8120639513) (lf 7896161310237346398232) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 1112518860265586708) (lf 8255152219) (lf 8255152219)) (node (lf 132507192107185) (lf 6936696425724523053070) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122606218043535) (lf 3219847) (lf 1071960072789721148) (lf 122606218043535)) (node (lf 17114341567) (lf 8265042159511796252716) (lf 17114341567) (lf 17114341567)) (node (lf 794657) (lf 990890336124108848) (lf 794657) (lf 794657)) (node (lf 113643749955258445950943288) (lf 8707908115977032499214) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 89464347826477860678582308) (lf 900814492802809900) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259987013) (lf 8855446067257749012544) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 5682263784414951669772) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358985967) (lf 87971265249306) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 927828394254614662) (lf 3277077) (lf 8560280130087163756576) (lf 927828394254614662)) (node (lf 1482931) (lf 963886881576763476) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 806241099718197260) (lf 14698569875) (lf 14698569875)) (node (lf 62129856929895) (lf 8560181039900245147660) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671579283) (lf 3342673) (lf 15972810820) (lf 10671579283)) (node (lf 1126003273486450842) (lf 954868679756480552) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839366271999406669900) (lf 16577200160) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2023669) (lf 8560027918612425900046) (lf 2023669) (lf 2023669))) (node (node (lf 10805829785) (lf 878297595049787416) (lf 999920069864292420) (lf 10805829785)) (node (lf 96718788228421268288176160) (lf 8265006131814288850990) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772442787) (lf 1112519962461585468) (lf 15772442787) (lf 15772442787)) (node (lf 16980598971) (lf 8781370836397368541204) (lf 16980598971) (lf 16980598971))) (node (node (lf 103915728511141) (lf 954870335063883822) (lf 103915728511141) (lf 103915728511141)) (node (lf 647179) (lf 9150539933640156676168) (lf 647179) (lf 647179)) (node (lf 108807456308923179341512744) (lf 84671790792716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 70927023841393) (lf 6936768489915630878746) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 6493992592248802672672) (lf 1597575)) (node (lf 97318524477583) (lf 1080971125033140276) (lf 97318524477583) (lf 97318524477583)) (node (lf 761933) (lf 9150593983432754987092) (lf 761933) (lf 761933)) (node (lf 8255283307) (lf 9445453618654073847820) (lf 8255283307) (lf 8255283307))) (node (node (lf 1220629) (lf 3309873) (lf 6936768495413189017636) (lf 1220629)) (node (lf 516135) (lf 1035951072684589152) (lf 516135) (lf 516135)) (node (lf 122609976533143) (lf 806229005224329230) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762366017710) (lf 5903624714399380570126) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14832607393) (lf 3457381) (lf 7305757426680649449520) (lf 14832607393)) (node (lf 12685107381) (lf 1080987063388209192) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 1112510065246175268) (lf 140202833862871) (lf 140202833862871)) (node (lf 8121131061) (lf 8781442890692871716878) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894341157) (lf 1035935127282958366) (lf 8781713137456840015942) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 9371846808334429126708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079461) (lf 999920075568562268) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224768221) (lf 8560081965106489327636) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1171591) (lf 141303956250849) (lf 127554087092256) (lf 1171591)) (node (lf 35737416622121) (lf 1144021520219095098) (lf 35737416622121) (lf 35737416622121)) (node (lf 909391) (lf 9372026971011221946454) (lf 909391) (lf 909391)) (node (lf 68726792429613) (lf 120955675049996) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080579607) (lf 3326269) (lf 8707854084876131860516) (lf 2080579607)) (node (lf 2023575) (lf 1135033563021803622) (lf 2023575) (lf 2023575)) (node (lf 8120967253) (lf 1153057303823384590) (lf 8120967253) (lf 8120967253)) (node (lf 7584194665) (lf 6936669404126758780942) (lf 7584194665) (lf 7584194665))) (node (node (lf 52228882915343) (lf 3539313) (lf 8707854091473201627184) (lf 52228882915343)) (node (lf 4362592315) (lf 6862999537914772619308) (lf 4362592315) (lf 4362592315)) (node (lf 53332690051105) (lf 14899634270) (lf 53332690051105) (lf 53332690051105)) (node (lf 16443416757) (lf 8560181040999756775438) (lf 16443416757) (lf 16443416757))) (node (node (lf 6912548903) (lf 123154631229480) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 8855392020763685584954) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 6051171644292049518604) (lf 131407143526599) (lf 131407143526599)) (node (lf 9445872513900345131196) (lf 8781541973183208931348) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 221195) (lf 3244301) (lf 990879885126303776) (lf 221195)) (node (lf 106114751783085) (lf 954873085252239432) (lf 106114751783085) (lf 106114751783085)) (node (lf 925775) (lf 9372081032898448162936) (lf 925775) (lf 925775)) (node (lf 132507057627309) (lf 8117414146134136815628) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10268893333) (lf 3227975) (lf 108864268189756) (lf 10268893333)) (node (lf 12953526425) (lf 9150548914451132366872) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 806234503587856410) (lf 14832853203) (lf 14832853203)) (node (lf 141303419347177) (lf 8191075022739054264334) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8560181066288524214332) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 8486511174787770613804) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 1112519961656279088) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445854497302812360888) (lf 6936669407425293664276) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10920940896786848227364) (lf 1008900880973979692) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 598085) (lf 8855464081656258527296) (lf 598085) (lf 598085)) (node (lf 66527500754985) (lf 6493920523659648335884) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304358887615) (lf 738675005847797786) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2214715405) (lf 3195163) (lf 8707863089876363362336) (lf 2214715405)) (node (lf 1482805) (lf 1026937276360065108) (lf 1482805) (lf 1482805)) (node (lf 6241820693) (lf 135799081828364) (lf 6241820693) (lf 6241820693)) (node (lf 69826572574767) (lf 8191345237617185357836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539877081226) (lf 3277145) (lf 129755660517446) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 1144019866924613672) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853205) (lf 1112497970349654048) (lf 14832853205) (lf 14832853205)) (node (lf 2007219) (lf 96766553096206) (lf 2007219) (lf 2007219))) (node (node (lf 123705863954585) (lf 954870333587488792) (lf 1044957166320730180) (lf 123705863954585)) (node (lf 106115691421857) (lf 9298113871936450363438) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971973) (lf 122057803939908) (lf 59930430971973) (lf 59930430971973)) (node (lf 16846119099) (lf 8117306064141126238228) (lf 16846119099) (lf 16846119099))) (node (node (lf 130304812916909) (lf 1035935128356700206) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679555) (lf 8855446071655795523656) (lf 1679555) (lf 1679555)) (node (lf 128108608659657) (lf 8191048000041778364428) (lf 128108608659657) (lf 128108608659657)) (node (lf 70927023808609) (lf 8191147086930162090010) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335443) (lf 141304358969585) (lf 8117306070738196004896) (lf 1335443)) (node (lf 131403519221903) (lf 864793392365174842) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315497029) (lf 9298185950421209350228) (lf 7315497029) (lf 7315497029)) (node (lf 16040943843) (lf 738667309266403340) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980840614172431630340) (lf 3473717) (lf 8191147092427720228900) (lf 83418980840614172431630340)) (node (lf 1564857) (lf 1117015862219309152) (lf 1564857) (lf 1564857)) (node (lf 1108007568553853078) (lf 806241099852414990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372022478413690945710) (lf 6936642382528994508814) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14832607373) (lf 3539303) (lf 999895880608284720) (lf 14832607373)) (node (lf 16980091067) (lf 1035953265466703912) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099679) (lf 1071955128611618852) (lf 122610245099679) (lf 122610245099679)) (node (lf 7852564565) (lf 8560136005003482988558) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274414894044227608580) (lf 1144021518340046878) (lf 9445732885811436437596) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 8265105214304626065460) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 1071977669606621276) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 139105067049149) (lf 846758098370002964) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10134610055) (lf 9482770506747171700960) (lf 792721499911225376) (lf 10134610055)) (node (lf 62126769446959) (lf 963877535526600768) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 9372026976508780085344) (lf 5302181903) (lf 5302181903)) (node (lf 110016824881924623630434348) (lf 130851279847436) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10671562903) (lf 3440961) (lf 8781650068370359042084) (lf 10671562903)) (node (lf 3825639465) (lf 1135039056821846128) (lf 3825639465) (lf 3825639465)) (node (lf 8120868889) (lf 16577101844) (lf 8120868889) (lf 8120868889)) (node (lf 7584194609) (lf 8191048001141289992206) (lf 7584194609) (lf 7584194609))) (node (node (lf 88521357582479) (lf 3252619) (lf 8781650074967428808752) (lf 88521357582479)) (node (lf 4228341807) (lf 9297969755648862617644) (lf 4228341807) (lf 4228341807)) (node (lf 8657838175) (lf 16577822828) (lf 8657838175) (lf 8657838175)) (node (lf 974951) (lf 8191345238716696985614) (lf 974951) (lf 974951))) (node (node (lf 11745419399) (lf 131954482479144) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 9298239979323086733370) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 639588117464072204) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445872510601273245884) (lf 8781641052375011262484) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1155085) (lf 3326223) (lf 1071944679626932256) (lf 1155085)) (node (lf 105564995961004) (lf 1026930679290298440) (lf 105564995961004) (lf 105564995961004)) (node (lf 925793) (lf 1112470481216372748) (lf 925793) (lf 925793)) (node (lf 139104127393965) (lf 990868890010025996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416393365) (lf 3195211) (lf 129754989428796) (lf 12416393365)) (node (lf 1531963) (lf 8855392005370522796062) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 135800021352474) (lf 16846151899) (lf 16846151899)) (node (lf 1153054011731837160) (lf 9445453619753585475598) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1318945) (lf 3441023) (lf 8560280145480326545468) (lf 1318945)) (node (lf 35738221944865) (lf 9371954890327439704108) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214564941984) (lf 103362079522876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056315) (lf 6051252713483388846100) (lf 2056315) (lf 2056315))) (node (node (lf 59926672416805) (lf 1080971124496269356) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 9372026958916594040896) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 8117234002149041668108) (lf 62129454227497) (lf 62129454227497)) (node (lf 140203773386943) (lf 96767358402586) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 3288604685) (lf 3440927) (lf 8781713116566119088160) (lf 3288604685)) (node (lf 93091568007182266614972436) (lf 1117009268907638868) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206549) (lf 1112510063635562508) (lf 134705007206549) (lf 134705007206549)) (node (lf 110620845065368920025317422) (lf 9445723834631716569100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14832378011) (lf 3277149) (lf 129757136912476) (lf 14832378011)) (node (lf 68723570860077) (lf 1080973869248479272) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353237) (lf 1071955128343183392) (lf 16980353237) (lf 16980353237)) (node (lf 2023603) (lf 120955809267726) (lf 2023603) (lf 2023603))) (node (node (lf 15101075617) (lf 1035935126880305176) (lf 1062977062656868420) (lf 15101075617)) (node (lf 106115557171377) (lf 7822257255745224917044) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162274341) (lf 129754385449028) (lf 59930162274341) (lf 59930162274341)) (node (lf 68727732019293) (lf 96766955749396) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 130303739076749) (lf 1144021519413788718) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695939) (lf 9150620998433449492552) (lf 1695939) (lf 1695939)) (node (lf 136905372803301) (lf 9445426597056309575692) (lf 136905372803301) (lf 136905372803301)) (node (lf 70927023611969) (lf 9445525683944693301274) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 90119) (lf 70926889525313) (lf 9445624763136495632410) (lf 90119)) (node (lf 1062952877965025420) (lf 954870335466537012) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925315) (lf 8412679184486756958292) (lf 1925315) (lf 1925315)) (node (lf 1080992019110461640) (lf 720652910756888588) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1812111379) (lf 3424553) (lf 108862657576996) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 1026938375871692886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134155184283796) (lf 1062947927746248716) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203907735783) (lf 8707908114877520871436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832328845) (lf 3244383) (lf 130856782774366) (lf 14832328845)) (node (lf 11658630518499585720364) (lf 1080980466318344232) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 69825498701855) (lf 1112485875990003748) (lf 69825498701855) (lf 69825498701855)) (node (lf 1859763) (lf 140747018862606) (lf 1859763) (lf 1859763))) (node (node (lf 15235063971) (lf 107212987236382) (lf 8191345269503022563398) (lf 15235063971)) (node (lf 141300197728417) (lf 8265006135112823734324) (lf 141300197728417) (lf 141300197728417)) (node (lf 107598678076773038304034852) (lf 990900781685899334) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 68726792364093) (lf 127553281785876) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483134469) (lf 141304358772929) (lf 9445471644047699640352) (lf 2483134469)) (node (lf 1071953480082833550) (lf 1008913531397734458) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906611405) (lf 9298276022413756923988) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478821) (lf 8707601870102859120652) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 12147925139) (lf 3424567) (lf 990882084149559332) (lf 12147925139)) (node (lf 1466535) (lf 1035953271707844708) (lf 1466535) (lf 1466535)) (node (lf 5839167513) (lf 891811142040076302) (lf 5839167513) (lf 5839167513)) (node (lf 62129856946225) (lf 8559955861018387841038) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 990895282450497676) (lf 3260781) (lf 8117459201921619902512) (lf 990895282450497676)) (node (lf 139101174472877) (lf 1117024657037197352) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 16577331248) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16712114389) (lf 999877188910612494) (lf 16712114389) (lf 16712114389))) (node (node (lf 98967590576290) (lf 107215269134376) (lf 8781713150650979549278) (lf 98967590576290)) (node (lf 1859779) (lf 9298185932829023305780) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 1071986465699643500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224653501) (lf 990873288056537108) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1245318) (lf 9482761497348356702400) (lf 8781442900588476366880) (lf 1245318)) (node (lf 62126769446957) (lf 1080969473014235200) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639781) (lf 8117360102938608271372) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546503) (lf 3195205) (lf 120958090969136) (lf 10671546503)) (node (lf 8120705081) (lf 1144050657881211000) (lf 8120705081) (lf 8120705081)) (node (lf 12691900407449651839000) (lf 990890334245060628) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 111225898279995991999184944) (lf 6051252710184853962766) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87421577519247) (lf 3473785) (lf 990895278289092668) (lf 87421577519247)) (node (lf 12953575611) (lf 9150449846254446313516) (lf 12953575611) (lf 12953575611)) (node (lf 8657838173) (lf 17181892736) (lf 8657838173) (lf 8657838173)) (node (lf 2023639) (lf 8560289127390813863950) (lf 2023639) (lf 2023639))) (node (node (lf 57727649128485) (lf 878300894926897196) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 8855392024062220468288) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 8707502790911056789516) (lf 66527500755045) (lf 66527500755045)) (node (lf 115457138711704186634616894) (lf 9445777882225291624468) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 81605370723245044522893318) (lf 3178773) (lf 8781541979780278698016) (lf 81605370723245044522893318)) (node (lf 131954281685164) (lf 1117002671837872200) (lf 131954281685164) (lf 131954281685164)) (node (lf 14698586323) (lf 1112479277309526028) (lf 14698586323) (lf 14698586323)) (node (lf 9298226494919463764140) (lf 1152998479011282956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10404368998033136959498) (lf 3244369) (lf 14898937924) (lf 10404368998033136959498)) (node (lf 855787295844221082) (lf 1008901980485435432) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 806234503990509600) (lf 1810525) (lf 1810525)) (node (lf 1007733) (lf 7305649321597894688782) (lf 1007733) (lf 1007733))) (node (node (lf 6509830169) (lf 107215269134347) (lf 1062958370958917700) (lf 6509830169)) (node (lf 96716463925156082222497824) (lf 9372062976718496792620) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369789603) (lf 999902483382517820) (lf 15369789603) (lf 15369789603)) (node (lf 17114833147) (lf 8117288049742616723476) (lf 17114833147) (lf 17114833147))) (node (node (lf 59927477723173) (lf 878304193596047406) (lf 59927477723173) (lf 59927477723173)) (node (lf 647235) (lf 8412670170690432434248) (lf 647235) (lf 647235)) (node (lf 66528037642281) (lf 9445399575458545303564) (lf 66528037642281) (lf 66528037642281)) (node (lf 9408965512754617893054) (lf 129752707727386) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 70926620958785) (lf 8781713113267584204826) (lf 1138823)) (node (lf 61026184060943) (lf 1026927929504596020) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634058124478226382986) (lf 8412724220483030745172) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1925227) (lf 8560009903114404757516) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3359023) (lf 129753378816036) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1135024766928781398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 1153019920293822476) (lf 5839052823) (lf 5839052823)) (node (lf 131407411994799) (lf 9445795892225754628108) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14832378005) (lf 3514795) (lf 130857722298476) (lf 14832378005)) (node (lf 106115557187757) (lf 1008923970718318632) (lf 106115557187757) (lf 106115557187757)) (node (lf 105784551419033653416149022) (lf 135800692441124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389599349) (lf 8191147080333092323342) (lf 8389599349) (lf 8389599349))) (node (node (lf 29140078370853) (lf 900827138461597726) (lf 9445723866517553774662) (lf 29140078370853)) (node (lf 141300197630113) (lf 8265042163909842763828) (lf 141300197630113) (lf 141300197630113)) (node (lf 134706081112293) (lf 1112518863621029958) (lf 134706081112293) (lf 134706081112293)) (node (lf 114852565098911132447113276) (lf 7305703368091958116372) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 141304224686305) (lf 108862389141536) (lf 4630814725)) (node (lf 26941189365801) (lf 1116999922454822970) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 9150593984532266614870) (lf 1695823) (lf 1695823)) (node (lf 62129722662957) (lf 103363488743436) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14295670933) (lf 3391803) (lf 8707755005684329529380) (lf 14295670933)) (node (lf 2023615) (lf 1144039662764933220) (lf 2023615) (lf 2023615)) (node (lf 5839069209) (lf 1062947927880466446) (lf 5839069209) (lf 5839069209)) (node (lf 70926084202545) (lf 6051225688587089690638) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 52229017165851) (lf 3309935) (lf 8781541988576371720240) (lf 52229017165851)) (node (lf 16980091053) (lf 7084333445201925619756) (lf 16980091053) (lf 16980091053)) (node (lf 6510338141) (lf 13289021510) (lf 6510338141) (lf 6510338141)) (node (lf 16980549813) (lf 1152999578522910734) (lf 16980549813) (lf 16980549813))) (node (node (lf 125356406571173) (lf 116553870237736) (lf 125356406571173) (lf 125356406571173)) (node (lf 97926681079912863791333380) (lf 8855301948771138011194) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 5460875833932270125068) (lf 131407277777095) (lf 131407277777095)) (node (lf 139104664395965) (lf 1153002877057794068) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1638552) (lf 3383707) (lf 8560136014899087638560) (lf 1638552)) (node (lf 7583703081) (lf 1135012668542779456) (lf 7583703081) (lf 7583703081)) (node (lf 16040714383) (lf 9298276037806919712880) (lf 16040714383) (lf 16040714383)) (node (lf 132507057823917) (lf 8781442889593360089100) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2214797333) (lf 3342661) (lf 130853695766576) (lf 2214797333)) (node (lf 12953526453) (lf 8265096191712208519192) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 1071955127537877012) (lf 6241869851) (lf 6241869851)) (node (lf 141303419363561) (lf 720654010268516366) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122608365592719) (lf 3375485) (lf 1153024867290349628) (lf 122608365592719)) (node (lf 12819325103) (lf 8412616112101741101100) (lf 12819325103) (lf 12819325103)) (node (lf 8657838113) (lf 1112510066051481648) (lf 8657838113) (lf 8657838113)) (node (lf 141303956283625) (lf 8781695092272004923406) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10920940892388331929636) (lf 954870334929666092) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 598087) (lf 9150593972437638709312) (lf 598087) (lf 598087)) (node (lf 62129454243913) (lf 5903624713299868942348) (lf 62129454243913) (lf 62129454243913)) (node (lf 141304358985951) (lf 8781370839695903424538) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 927837190347636870) (lf 3326229) (lf 8707854082677108604960) (lf 927837190347636870)) (node (lf 1532083) (lf 1008922871206674443) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 1112485874379390988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826572574827) (lf 8707754992490189996044) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12550660251) (lf 3178841) (lf 17180917828) (lf 12550660251)) (node (lf 1126004372998078618) (lf 1008911876090232872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861196) (lf 1112485875721568288) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056437) (lf 8707601871202370748430) (lf 2056437) (lf 2056437))) (node (node (lf 12953329823) (lf 878300893584719896) (lf 1044956066809086020) (lf 12953329823)) (node (lf 96718788228421268019740704) (lf 8855301942174068244526) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8634112179769926238370) (lf 108863664209988) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17114816747) (lf 90169885884436) (lf 17114816747) (lf 17114816747))) (node (node (lf 97318390243469) (lf 963877534318641198) (lf 97318390243469) (lf 97318390243469)) (node (lf 876635) (lf 9298113886230101524552) (lf 876635) (lf 876635)) (node (lf 108807751488355205353373736) (lf 6493947545257412608012) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 70927023841377) (lf 792718201376342042) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204363) (lf 141304359002353) (lf 6936714450018637217824) (lf 1204363)) (node (lf 131403519221927) (lf 1116999922052169780) (lf 131403519221927) (lf 131403519221927)) (node (lf 893005) (lf 9298167936022699835476) (lf 893005) (lf 893005)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 3375413) (lf 792723698934480932) (lf 46732801155093)) (node (lf 319511) (lf 1080987063388209163) (lf 319511) (lf 319511)) (node (lf 1108007568553951430) (lf 806234502782550030) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8855513644349823500462) (lf 6051198666989325418510) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12684796045) (lf 3539301) (lf 8707709976285125509168) (lf 12684796045)) (node (lf 139100906021045) (lf 1117015860944044072) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025162911) (lf 999897534573559844) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389566565) (lf 846754799835119630) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274378863047984037892) (lf 1080971123556745246) (lf 9445795924111591833670) (lf 88255274378863047984037892)) (node (lf 9445602264933595480224) (lf 8265096207105371308084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008067021611234) (lf 1044956071842349148) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224768189) (lf 8707655917696434176020) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1237127) (lf 141303956250817) (lf 129753110380576) (lf 1237127)) (node (lf 3288719401) (lf 900825487919087680) (lf 3288719401) (lf 3288719401)) (node (lf 647183) (lf 8855473106447699329120) (lf 647183) (lf 647183)) (node (lf 110016824881924623630630988) (lf 122055186694156) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5838675991) (lf 3350935) (lf 8781641061171104284708) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 1144040762276560998) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510256153) (lf 1112477078823108628) (lf 6510256153) (lf 6510256153)) (node (lf 62129722695729) (lf 693632412504244238) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86441664369572614550765582) (lf 3359091) (lf 8781641067768174051376) (lf 86441664369572614550765582)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 16577708126) (lf 794719) (lf 794719)) (node (lf 9298276040562678857908) (lf 8707754993589701623822) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6912598055) (lf 123158389325864) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768226848834) (lf 8855446063959214129210) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407143297191) (lf 78074720927756) (lf 131407143297191) (lf 131407143297191)) (node (lf 9445872513900345000124) (lf 9445624759837960749076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1155211) (lf 3260685) (lf 999887084515262496) (lf 1155211)) (node (lf 132503030849709) (lf 963880284506996808) (lf 132503030849709) (lf 132503030849709)) (node (lf 925773) (lf 806222408020246540) (lf 925773) (lf 925773)) (node (lf 139104127590605) (lf 8560136003903971360780) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805780631) (lf 3260743) (lf 120958896275516) (lf 10805780631)) (node (lf 16711688377) (lf 9150593950447406153752) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 16577151002) (lf 16846135515) (lf 16846135515)) (node (lf 132507057856689) (lf 8560009904213916385294) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140627843104910) (lf 3359103) (lf 8707755018878469062716) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 8855446056262632734764) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474209) (lf 1153019922709741616) (lf 141302345474209) (lf 141302345474209)) (node (lf 1153058410315284664) (lf 693635711039127572) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1417261) (lf 1008913530458210348) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 9298185939426093072448) (lf 7047028805) (lf 7047028805)) (node (lf 57731273269289) (lf 6936642381429482881036) (lf 57731273269289) (lf 57731273269289)) (node (lf 141304358756543) (lf 8191093043734633545754) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 122893) (lf 3244315) (lf 8781650066171335786528) (lf 122893)) (node (lf 33538661720085) (lf 1035944475614822484) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704818709) (lf 891811141905858572) (lf 5704818709) (lf 5704818709)) (node (lf 69826438324327) (lf 8560280119092047478796) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805797013) (lf 3178845) (lf 130855172161606) (lf 10805797013)) (node (lf 68723839311931) (lf 954873077803057192) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 990890335050367008) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 103363622961166) (lf 2056439) (lf 2056439))) (node (node (lf 123708011454623) (lf 963877532842246168) (lf 1062971565098647620) (lf 123708011454623)) (node (lf 106115691323553) (lf 8855446057362144362542) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971941) (lf 135804584968260) (lf 59930430971941) (lf 59930430971941)) (node (lf 9372081034554964132026) (lf 8191093040436098662420) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 130304007577741) (lf 1080971124630487086) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794253) (lf 8855464086054305038408) (lf 1794253) (lf 1794253)) (node (lf 136905372803303) (lf 8559982881516640485388) (lf 136905372803303) (lf 136905372803303)) (node (lf 70927023808577) (lf 8560081968405024210970) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597587) (lf 141304358969569) (lf 8191093047033168429088) (lf 1597587)) (node (lf 131403384938639) (lf 878307492936286266) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167947789) (lf 9298194957620464107604) (lf 5167947789) (lf 5167947789)) (node (lf 16846282987) (lf 7305649320498383061004) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981059645083369476) (lf 3506485) (lf 8707655926492527198244) (lf 10182981059645083369476)) (node (lf 1515687) (lf 1117015865977405536) (lf 1515687) (lf 1515687)) (node (lf 9076798001593970114710) (lf 1112485874513608718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1974385) (lf 666610814739972110) (lf 1974385) (lf 1974385))) (node (node (lf 846764701211852940) (lf 3309929) (lf 1044931877553078320) (lf 846764701211852940)) (node (lf 106115557138605) (lf 1080989262411497512) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 1112519960850972708) (lf 140202699579551) (lf 140202699579551)) (node (lf 7852564533) (lf 8707709957593427836942) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413499043) (lf 107213926793256) (lf 8707908158857985982556) (lf 99517413499043)) (node (lf 565315) (lf 8412724202890844700724) (lf 565315) (lf 565315)) (node (lf 1099008066820260004) (lf 1112519964609069148) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224719085) (lf 8117414150532183326740) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 9482770506747171700928) (lf 8117360113933724549152) (lf 11208351879)) (node (lf 7583703087) (lf 1008911878976176192) (lf 7583703087) (lf 7583703087)) (node (lf 7449862223) (lf 9298276029010826690656) (lf 7449862223) (lf 7449862223)) (node (lf 110016824868412175078228012) (lf 140746884644876) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893319) (lf 3473729) (lf 8781713118765142343716) (lf 10268893319)) (node (lf 3825639449) (lf 1135039060579942512) (lf 3825639449) (lf 3825639449)) (node (lf 8120967193) (lf 846775146168942612) (lf 8120967193) (lf 8120967193)) (node (lf 8657969257) (lf 8559982882616152113166) (lf 8657969257) (lf 8657969257))) (node (node (lf 122606352326807) (lf 3375481) (lf 8707908134668730171440) (lf 122606352326807)) (node (lf 4228341791) (lf 7084387488397454164012) (lf 4228341791) (lf 4228341791)) (node (lf 6510338081) (lf 15972810803) (lf 6510338081) (lf 6510338081)) (node (lf 974935) (lf 8560280120191559106574) (lf 974935) (lf 974935))) (node (node (lf 15503581351) (lf 136352529055784) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 7822320312737077985344) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 7305550241306580729868) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2089087) (lf 9445723839029763080212) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9887797121270128132100) (lf 3375377) (lf 1153009474127560736) (lf 9887797121270128132100)) (node (lf 1080969475564880044) (lf 1035937878545055816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716473472877428808) (lf 806229005090111500) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 9298240007368016167116) (lf 999876089398984716) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12416458905) (lf 3244363) (lf 130854501072956) (lf 12416458905)) (node (lf 11585104751533025091634) (lf 9298113863140357341214) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070875) (lf 990890334647713818) (lf 14967070875) (lf 14967070875)) (node (lf 1085498367919587504) (lf 90169483231246) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 35736342749209) (lf 3539327) (lf 8781641074365243818044) (lf 35736342749209)) (node (lf 70922862567473) (lf 9298185928430976794668) (lf 70922862567473) (lf 70922862567473)) (node (lf 140752589668512) (lf 891816092325429308) (lf 140752589668512) (lf 140752589668512)) (node (lf 8523849851) (lf 87970862596116) (lf 8523849851) (lf 8523849851))) (node (node (lf 33538393350157) (lf 1116999921515298860) (lf 33538393350157) (lf 33538393350157)) (node (lf 15570903238) (lf 9298276011418640646208) (lf 15570903238) (lf 15570903238)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633)) (node (lf 9445881521099734106334) (lf 103364428267546) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 270349) (lf 3326241) (lf 9445804910420125663264) (lf 270349)) (node (lf 103916265447589) (lf 1135023667417153620) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184283858) (lf 999897532962947084) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332567638062) (lf 8560289126291302236172) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403094669) (lf 3293533) (lf 130856648556636) (lf 10403094669)) (node (lf 35738221977645) (lf 1117002666804314152) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344076) (lf 1112519960582537248) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056419) (lf 122055320911886) (lf 2056419) (lf 2056419))) (node (node (lf 123708011454617) (lf 1080971123154092056) (lf 1071984262045827140) (lf 123708011454617)) (node (lf 106115557171361) (lf 8264979113515059462196) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304280644) (lf 130853897093188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 68727732019261) (lf 103364025614356) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 130304812884109) (lf 837768496066019380) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 9150666034429723279432) (lf 1794255) (lf 1794255)) (node (lf 132506789388489) (lf 6051252709085342334988) (lf 132506789388489) (lf 132506789388489)) (node (lf 70926889590897) (lf 846761396904886298) (lf 70926889590897) (lf 70926889590897)))))))
set_option maxRecDepth 524288 in
private def p43555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c95a52d9810236fa96bc1ab05020ada8c9c4350866464a951c55525454b563ee8526a5a7037c02752d18fa61a62967c7230f754b363b682e8a5970e9c38552c985aa0e42962c53309dd4ae6719807d205d4ade06e82b690b703640244453916e216a1f6c3eb07c210dc21992b9256e04ac9628f371e6618f44908927129624b443988fd08a602040418dbf1da204ec75c83ed07d20f8407384ef010e3cc408c8ea0a58b4adc21992c5028643ca963c0811cd54b16041902e91f3253447c52b7a5724ada961c03d09354b0649392bfa3d613ba95ec4d30a4d4aee26987d30aa2149a95cd0d503c243d295bc437085e0fac1f483e1256e18f4493892d11fa114c04080831c124ae46df811309de3cc295cc42f256938267688e092567015c95952b7886e10bc79b92b580b24ace01a806ca563456c3e99158a55f1d1c3a1852aa55b0fdc1f992ab8e8e1d0c29052a9854e1c1c2dd52a78da21a5a2f6c5ed075d21e64968878a54b1b4c34c52a38fa6149a950c5411b811e5e3cb87a30e154a7e0f6825c91ff18f429488fe86f70dec1c682b6a53b0fd41fd929b84e609c401151cba39618f294cc5410a9a41aa94bc5411ce922564858894a4eb152c29b8541233948ae06e804ca42b04f40a082b6925306d48d54529921624a2292c52907fe1492561c0c509312ae63a1835324551f8e3a187e2953b1d7c39d87ed0cea1f12527c26d01520b4414542e784de0b9a525ca4f14962b0c4038ab882af49d40ab921515394a5646388e485cf0d441735293869a0e4a3abc7410ead4a463a58f10a51f1d0430188f08eb71d043ad528d844606fc3494abd85aa011a4abcabd12ad4a2e4a68922a3bf1d048ef5289a45a09ea943c2d923bd4a160c79080a5070d344128398a503197c10242e184d60b8293fc2a1053a054293ec95912ad49ee02b805900f249e603f8db8a4ef180c025527582ae292a939c4d1026a039a938c2ad073149be0be8396918f2534463526d91a22482935c0e7239a2142934c4650935499e42d88b7119d230646088c312a9226e4a2889a915b2564456526586aa088a931ce9b00ee3752930ce6100ee3ca292fd12b0792447a92ec5890e15496e550827aa4b31d0c28a87e3055a127a913c741244d495e395864b0f6548ee38087b695330d5c34b487190e22a6455c880f148d21c6438923b101628fa91dc80d101e2a628e9c72b2475228614c91d31105213642688a084f709a413d52558e861d9c3ef525384da0c8c167872f051549462f385eb14c12af64ac893e949f293c40187ff148d293e55e880d149d493e92081d2911324cc444524d84460a7c1c9524b83560802924c6530f71491e45e8943928a250a147c26d051d49163468226a4871d9c3da5241911224cc4a3523f84da0b3c145523d8ca6081a91dc64b0f692a8644c894082af055c5508803147d055e400880f149d054e0a982ad02ad48e637f87b2a46f1cbc3db52358e5e1d9c3db5233909a2302918c7410e4a48bc14f8754926f1d0439482d30ea9213e42789370dd548be2b285bca45b22ec44cc953113148ae3b987e29147213c4518298a45322f4443c945110d24664ac8918a44f1c8c3aa4931926624c2912c703056d488e3b3870aa44322e41b3521f842e0ada90ec7670f6607d43db48719496204454e484b909621c290dc26f0e861dcc385428984da0a22146c26d0519486684090cd03d238b290bc1eb21810b7e13582dea42b20245615213840a0c7c0d552119232256444142298ece1f82113c227055608a2907c86d013548360c281c290db232c3dec92d10d90a1e13682868f731ef437787b8a41709bc3b682eca41309bc1734b098e5a1eea57ac741161116863a281bb0ad616ea2cdc59b0de216821cdc47308ee3a8a1cbc39b053a0e5a579caf515de1fd4579520797a630f44068c40a40b2f6462787f118a1480e3988596a403209c1a687e2923f0e2c1bc82b68bdb23342f688499092247a8ffc05703fa10ac03051fd924a232649e88c895af0aac1c948f185ae1d6a448c8c7129a23c2341c213053222444a288a687830e8c1e0451b8aea1acc62444878e8e1a0c20784690a361dc424c82ad0fc5120624086f3090d2b56377870108fd2b4e0f7806095a32b4c5688ad509422b5a588c0ad09052c3e16c875a96130b643ac4b0196022c4458b84a116112c065808b0f094a2c0a580c4a9096a2c02569cacd15a612945674acd895212d456651fb80b201ba8fcc1bf0aca16ea8fbc7250ea547d635b91f3883a15d431d51f1859e0e528f7c4ef23db215c8f5c92d11f947a61cf841d0afa00bc1d751e78c2e103a0cdc02f073e0ebc0cd91e5919a22064858880a3c7136c38551e189be103a8efc7230ead477601781c70af2065a8edc2d5073147664a9893891a3252c46851d78026012a353c6a70c75475614c889723a7256445151d1869208aa8e2c3590ece47128e7c0d7056d47364a58872a39724a44858858a39315dc31d51c7866a09ac17a82dea38b1d0c28c88190fc5470e0518022a383112c34d51bf86a61dcc17551bd889e01ca8ddc2d502f203828dcc7430d2246de0df85c0a36b46d462685dd164946d62e285cb164d46ce2e285630b0146c615d8269032a0bfc13c51af81821262619c73d0e7e30ca5b5c335066e2daa8d6c2bb05e60da28d5c5630b4d) (q (ReplayFast.packedGroup 6 0x4d2e46593498f7a027a9a3c87907e14d162b88662a687185c3648662a6831b5c1ef533f889a149a06dc6cd04c24bfc1338217239e036a99ec4cb09d9473e06f91cea6771254065532589964c9299cd33707594cd62bc83cd26694cde46888c4a66b0ebc2d288c511a20eea999c6d70b22198a998c50f265f242446b532d8e5a1eda994d32926554c6e016931a818f1f4c29040c38186031c011532b810e039a315c7310b3d18a623c802d084218ac31484f111fa4b32994c87325994c9e46284cf11514c9629784eca3c3112c8f053238076008a990c09300454c7e47b84eca63b4bf4023531b8c7647f4966531988121a4a98bc7e7107d162e0c3858aa62b0e3c0c05313830a008a980c38f0da6099297bc02500bd4b562db920c929b137c4a652cd88f20ec295dc7d3108500368e684cf01ce003445440eb899e021c07552a98b4a0eea46cc3bb0cfa24bc46c52a38076011a939c377260149ae2ff8266a35b036402351ab843a47ea4acc4d112b1036e980804681a7034c06d82b6a32f0adc10b82648b17162c2d6856ea32708746b2c44f25b12c46224804100e52b4e2d881c2959b075c13345af8b5e0f024b1c449008201b2345c91b12161e2a2f6c39f0bd9121e345848692b30094935495383c235924a8c44f232d253622592a29297112c96a494580aa49ca494c73d125124f639a8b109277015c5694939897e2b32499c73d235516a639e85a88b571cf42d545a78e7a169a1d6c39f07590ec61cf83b087570e7c1d543af873e0eba3a6c7390e991f1e39d87c68f931cec3e447c38e761f0a3e5c73b0f951f1639d87c481d7015407540e980aa03a21dbc3a1076d0eee1d083ba81cf0154073427984d209e213ec26904f9019e029806687730e841dc492d866a46b202fc05100bd243e13792cc918710c48c948b788964aea449c8c311252236461888c914f251445348b5916e22d243dc8b710f521be45b886e90bb22dc42e48db929a236a432c90f10c92456499891490c724cc431491392a624e2485c95312a1240e4a98912915f254c457488f92b2223a47ac90b12c522ce48588b291e724b447a48e1927a23ca46ac93d11a922a64a588a891bf252c48146eb92761baa1f8c8e107e1237646f83f091b723741f848a991b60fc214cc8a90531229e4538298914b229414c528f883a4bda943c741250d48c641b928e953b0d0c54e4ac388d62b0a114c743045117ce2f99230a45f1d1491752018e8648028fbc74123ed23c63a088f0a3f31d148fc40f580b603d21e2c3a3078901ae02c806aa37b01648de407380b201ca3efc7430fbd0bbe13782ee85db09bc17647e78e861f9a3f0c7430fc111be1d2846e8eb31d043ac47558e821d523a9c7410ea51f963a187e4812709cc049428b84da0a2a2dec7450b7946de3a291b68b831d142e045b98e8a16e28d8c71f236116ee3a285ba8b7f1d142df43c387460f0a1dfc3a3077d15be1d3856e831709c40c5406d80b201b2030c05700c146be3a391ae892f1d1c24b449f8e8e127a24cc747093112763a3849c80df113c03746fd8dfa4aa2619c739186524264968908a4d70144043926b00bd4c462db81c2a61f1d2c2f7530d888e103a976c4d725d94c2e06f8046a61312341f883b911ba25344695307842a4832982c215056d24be485892ea6071f0433f530187124bf601b92fca5ff0ddc10d8264a5fb00e415b52fb8c2219fa97cd21103994bde1d792f5a3fa18ea979c78709dd476614c86eb23b22292037c059007e087c03752f18bea1a4a977c147056d4bb626a870aa5d7033402352e985aa0b3c05852e784ee027a455c299118622aa967c843259e211243ac94d10e94b9600e80b0a5c7183430585650b814b7e3a788469acb078c7174853929a214a6b1cd631aca0ada96ec3a5081d4b6e0eb91f2a29f451c3c0914ea37f09bc8df52c79482294c3fa8a4c87cf00b41f483e707c211e427883ad11fb23f449688caa5871dc43f14b2d8f0e18f2595cb2b16321fd459652c1853a089295cc0b1024d4ac601a8046a32f1f54110869885d709bc1a882eaa2a30fac1f483e10f0e4542587c741161d456e13782ea85d309bc1744071886201c224dc7470935455e06e8046a2a34b0431e493992721baa834c0130351418600981a69ac315c431d43ed8a8a13b2038c07122ae0fb4219915320c245443c0915b1ac21554834518d89da461e47c88e49ac301c421a843322a6455c1f6906122a21e04958915b086e3c6402c91591ac210bc834814325ba01b429284db2585248e491894d11c941860389061022641a6041904aa0c301c40408e5290d325344344e09908620f416b839090d724f4435487390e6252c4624d8d81c2362614f822480e34ae41f6842f086e10d42198e09258e41a4038808320c101c696d80570ef2050c038806d007e00f46c487871b1e36348ca9187232d36260a18d871b1246348c7918786f608842aa87d31082060416c82b6a0d3461c3c39190a0c341943c39060a0c700d48fd4e09a572044c95c8429086610d421b805d07da1de4217808320ca3b4483390631c121e0c0a692df20d14b8601a804a90ff22dc43f52df89a615443e984ff0a4249a63a39268a5bb050c95152db8f061e148c552d980b201c2963cf370f0e3cc295cd2b9258e10dc96d92d8a58f10cc96352db885e) (ReplayFast.packedGroup 6 0x2cda2f2c5e515fe173457d54a383e250baa40d10903d6436a96fd0a51c992d06a408e44967f1e8496f4b3d83d2420a59bc1e5211d2cd659a8b49167a0bcc5a04b35966a2cfc17d8b36966b0bdc1808b348d0706dc3414641817e02ec01146398c720f943204c59810201ec62c4c6d98ae31b2a50c57d0aee398243cc87911d1527e20e857507ae0ebaa4ec6cb285d526e933805e993b21cc0734c6d993a01dc6364c57810201ec62b549980f636f2a4bc3af23cb47940ce54958b124bb2a49cdb1010e36baa48c5b50789523e03d8daea91b445c726807b1b8d445e04080771e2542560f581e921294296852911703ca427a852c1df03b64292a45c1d91c4d5226712857d1d0d521e03d8e4aa90b020478853e9886614dc22f4bf9805a51622edc5db17f12ff60f181dd03c2386a592c40907ee1b2c32f45e98e2a4fa22f2c5e70ba22ff22e7c5cf0bca17a45925483886e3c2a973c7450e861a4a625c08725cd30be2ba85771a15302e35e8ff695a3312c5dd82fb174924e65688939181612ac2538c149817302c25b8c2e927312f449c84b11809177e2fa922e8bb7177ca4185e90bb62c82a41c5df164e178c62445df8bca17ac2ef8b1e97f3520c5fc8bf70bc22ffa5fcc5dd0bce2fe2a41cafd15fe176457c5481891a3922a3fc611086a22a2952c7d3254951f609584890a2551ee47288c726bd236e265843311b551e601983baa8ef47ac2795475891a130aa39c7c10a2151c646f88c4a39710948e5805ea8df12341dcc033077151b626f813b0a4503ae075809f05f613c2a35c78709e151a6267932aa8cf11d49925465889e4ad2480c8fd09e122d645a8900a8c721ec480546190a2017aa2fc47328bb0eb4a2dc8fd09d9516620983aca8af0f7c02754478586511a9efc42b27bd51562279062a8a700d48d55451836a172c0e8544f834e06a42fe89368cd31f943ef829d0dde1d5a330c66107f219a2a26c689037e16eaa25c76724031454900544980464a6c0dc82b6a88f074ca22d22906dd1da63b4876b081d510e32685ff0b2d0d0e1a187c4a883004c0d652d98442050496c45af87ba00ec2d7543f8eca0b82a1ec17d06420e529b5c04126d550ee3af87c4a873205c1ab868d045150de19d836aa86b1a1c3f25433865a293aa18c72f149d0bae07782eaa85f185c332542d8ece1f8a962c4cb258950ae269844b081d50a6298845ea3831f4c8e054278a8e1ab422f542588be13a62748636a847222444e541f839a507c2c054218812198aa0fc903110950762a880c78896031a1f8c3f1283747ac27554198e8218129c8c6690cc61da49c8541783d24372a0ac1f104cd504e1dc93db0956026aa08c44d028601b2a07c38f04cd217642e88eca81b22a4471540b91c6117a88ac4372229502622f940791aa239a8a9c4cf11b544562188433086a412c8ac91151e32454c8c9c14323254cfe0a1933ea3bb00bc2bc91dd23ca0ebaa02c4450781500e30b8698a7eb1ccc9fa5401a7aa02f495853ff88e60f2c9f5515b8eda456a0cbd1e5032d4ff698293fb829a01b29fcc01101614fde226806c876300bc2be83b0a7eb069414453f38fa61a4a9f8d2b306aa418a9f7c44d029e4aca9f5c41b27d60eb29f6c41b08f24d7c9f5c8fd26794fa6160874ca51f15d49474867810e00b49d3886d10ce0f8c8e680e6a7cf10741d653bd810e4ef29f2c77306a61f829afc02d26bd4f8e226814b25654f864858788a7bf07dc03053dda3d60fc29b6c87526d94f6e25984a107710fb623983eca7ab00d49ea9304a7b3051c0a493d7856e4f5606e92b0a7a7032424e46a78c221a9a266c4cd05c14f462468891875a224426153cf8db2199298fd1cd263d4f36268843f11514f0e01a93c325614f2e0458023030a0adc0a4821900d5241e268812f0a1e2414483887511aa039c00483b8a60b01b498291faa7930f7c97053c785a20a2a436c477274e21b41d65393a72a017a437c86f120111ee23d9392a78b05340a782b6a78701b48fd80dd01aa4c161aa9304a67b14d499e53c1892211ba9dfc1a300454ef609793bb89a2039a9dcc44f00d94aa621d92a8a5df052497752f9836a4be449453b786a61dcc17453b5802606aa9d9c8a32763220c0e953af892611ba9d2c3a327494e9e23b93a6a75b035415b53ab808a0ada9d4c08701354e9e067809aa3c3016c8f045af888e16ba9d2c61726190f0e2d983c2a7071ca49c153a3891a4e629d0c04b273f004c9c7539d8286113495a539b889e01bc90a92b4a357113c8d55399887616941db53978c9619641335395a4ce0eba9c9c61b27231864385538f834e06a42ca828aa71b235447d538b891a0ee29c4d2ed0e16186c207537f80b2113c36486170b224dfa9c3c8db12094e163828498a66b10ec99a538385a61d5a9c0c01d03514dfe2c59376a6fb1384385537ba42a0e2413253799236240c2c05377884e197c9bac7ab25bb1e6497692dd0e154dce1a7890ea6e304ac995534f8c2e07c49a7535f88364d7a9b7c44f25654db6482850ea6d711248fd536988ee0eb29b3c3cd26c14d9621393638f4a197a9b0c579075d4d7e23c83ac81b707c406d535d908e21143b387e6a6b70d4c3b987e6a4bb163c92e53598aca16ea9abc8150f6d4d561f984010cc54d4e036803d056d4d4630b934f8d9a198a9a6c6d70b39))) (q (ReplayFast.packedGroup 6 0x164ad992b1253603749ea95c12be31d141e255ef87be012aa8dc1f52a354e262139388ab530fccad455ed886a1aac22f55eb886657a626888a8abcf1b5ca6153fd889a00d49fe40e989a204bc07455e58a92153c88055e38a9214fc87c519d8a7e153c8ce55e180da051c98255df9106223c10955dd889a4df60a5806c89c7138c9be55db806a216aaecc3f72baf102433355d58e96131aae9c021034d574613f81aeab9f022c07a55cd87e6100433355cb8dde1bfc2ce55c98082258cae3d5c107894d4e90a9352ab8b087413055c38c3216eaae0c74701920adaadfc0ef066156f63d3942ca8331d14a0c55bb859e549a9d6d3ad26394c0e21f9302ab7352bc13355b78e561672adac47717f156ce06a92b0ab6302f498255af817a0382ad6c283035d065e0178196a9b307aca6c5329805a4ca2436c02d10d94c6e210931a801b0154006555f8e2e557aaaac8032aa951fe20b947ea84f10d4a135335805e4cd29d3c02d274d18a61f78628ab3f07c4acf5559883655da550c2c1154154ce8fb9532aa231554a88546f8ffe556290bc43d28dd42560f190948bcb078c90b45cf8b9e179259ec1eb167950f636b9414a6cf0b3ca1e533b805e4d9a021c04326754cce0f89332a59b00b496655ab8856562a9b9c34b26e555862e29560aaa70b04aa95539867654e2a3cc43d28f154ae1a0952aa9ab172ca6a54db8e2a536aa48c44729210ec620e83b0a87f0d04a1f52d9889e4b62a8fc42325ed253609d894c9253172c49452f5883a4bd41d754338642547a144c323051149a639794328c3b0304934458b8c3a162a561c747158556a62008664aa37109ca8d55a78706099aad2c4d92619568e94a83aeab3f109c36b8591035e4d3c0d48185030e19843d295a30026567aad1c3dd0b824e0c302559fab3e0132ad0c1f504bd567e943860cab3b1bcc3ab559b8996143aaccc4e10931565e239959587965332ac9c7330b2d2a6654c8692ab234a5422f558f809600e4ac6d1cf009d32d664880771969562e0ff8060ab1314ec24684390a1d561e995847710ee2324a66558586aa0892ac1c5910351560616c8756aaff16942f643ed88360fb2abec47509d955ee43c93bcaaf30f248f4557788e64c92abac0a500454b2e1d292ca929f213c4a7557383fa199aab8c7270ea555be1d084cb087222a2ab6c6970d2a0d6430f956b8a321f8a0cbc197075d55a62328496a51f0e7c947556787a24aa29b9c173295d1a6e18d93728d2b1a6c20086949543554c55085e8a99f14c4a3f88f7299d55961d1804526254e2e21c938aaac71c5c3b0862d0f1102b639a80ad278d50c60549430aac306dc3398932aabf0c0c31a8788aabb1c442f0955b85961d32a94c66b0f894a361a09528881b10342018059251a089aaacc70f0bce1d32aabc1b3039909ee38d827aaaab0b1c38782f70ec20dac4608788aaa71c5413c4289859e1cbc1445551905a0b5c8ef554f89f61582aa6c0651d91552e6e380791c21505e84194171c5d552603a8edeaa8f05cc023554582f2011aaa1c17f008d55060bd8046aa7f19d43fd8765068554f63b082e0aa770d5c3f255398fe254de3af87c6a45b0d9c9168278aa6b0d3c34c5533803254c69c181aaa43b1c8c90e4a319172287693e87c493ff28744ff8301146154be36d8266aa5b0ac4115552b8eca1f1aa51c6cd294554a63b285070f8d548e3949522a9a7229ca69552786960e52a22c2c3288a0732a92c2d30515548e1698758aa430b4c3948288aa3f1cd4057923eaa3b1b643d38664a863016c02b811f02f650c4093551b8f621992a8cc17b09fd545e212805ea86302a420583fb05a2045414594310e6a13faa8ac3a3074a52b2949c2d710424a4aa89c3f300d954463eb81450a4d543e587804eaa1b0ac4112550b961e011aa84c325072d541e1ef8048aa0b04e49b747af8f5e1c2aa81c27f034d54060fc8060a9ff101c34e54fd889201044b183bf0256122428754fb85a20a1aa7cc08320b519ee0c580228a2301044758511125e0fbc33d54f78076012a46dc41511b553d601a94f382da01aaa78c54d08bd53be8c384eea9db17fc2cd54eb83ca017aa06d40d08bd53a600985a10781539e01d83c08acb15942dc54e5819a14b40c054e38506069aa70c185034d537e04480d501611a062ca858d0e15144622488eb11c624bc46f85110a1a04ac2448073078a08342d18680a9bb05c44b15179886a10cc8bc542187ee5082a6dc2c104f953663c386112395535e21a841326be4a54a1348ab84d60cfc45554d5836a16a62b185a8a54f113c10e92a6a9a725743e353438b2210ac0fe9342a9a3133c07345358a6a533e265842125e5533620f802907590f861f583e103d218eaa65c3ed11ee23ec8e688c901ce00141d654c9875a23f427554c786920892a62c0c90931530e2c88660a983137c248809108dd050e0a18962a97f23eca5ec8c9075552ee3d38660a9730df413354b7886a3e2a1e1c04507854eae02193aaa96b02f429154b3869a52baa58d42304f94c361d1930ca3b3158c8ec54af85aa0e52a56c0c1093552ae0c88193061552a600e81aaa94f4ed402353f9a7f2011a1dcc43d0771529628c83590fc95016a028ee51dda15d47775405a80a15e42be8f4ca80b3cac2bb8f28966f126ca02849895ff126449c4afb83d6) (q (ReplayFast.packedGroup 6 0x231c8f480ff2ce158ce214810700c2075cb19468b88261a2cb2d566ba6de02f40aa80ff2ce95976b2f80352cee597415682b1017a59aab2ed65f2cee104c1cf96792582038408c965b11c603fcb2e90c92bd23f72960c29f258159e624e965f2cee4b840c685c3019a104c01a805920c601ac1f983fd07fe100409580612536075cb2e9675012a046407f80a9014602ac8e196470ab6596c0aa846f034206140c388e511da0d441ac85c1251621fc31d863d02d615ec3bc87770e161cdc3018b15174230dc16181b52962074ab3ac41301c20a74b3a8154acef104c227936f27e202f40aa80ff2ceb041cb2d967511c9053604192b1279200d402c844d27c64fbc9fd92b320c604ac0a696792cee0894b2e81b92cfa075c03083f5238559f6840802f0afa4bd2b3dc57d299559e601a806f2cee037415b929d00c2045c101567788261534b3b843108be1a2e47288c723d256d47b8414d889a418c9f784132cf605346c681190152089415396690ae25974345892511920eac23990c6829b1134959812b27de4f8c01a805900de59e408c814d1a9a1c2437a929b08e611fc53d56798a9a104cb3c567ba5c217fcb3d96632cd3113483192b327de3634b34814c9b1b113483193fb27de3632b3dd2e10bfe1134959812b27c6104c037854d2cc259e6b3a88e508be10c4b3bcff110ce3e3ab3ac8c72ce756d47be5661889a4acc9f7814d015259829f9c40727e559c6b2f909d21323f4c29f9641091a238c46f88feacdf4fc41f9844f00c2075cb198105040559b6920874cacd708940355669815206e40d55667805e15f40ee92f4accb045c684566384da598613881aaac67104c1cf963323d200bc2be88c925ea239c3089641227958ce84e90a11fa659043089632acbf10c42199128acbb1844867565b88be59042a49130acb34fc40aa92b2ac9b593481b5349919609dc043934891df11cc44884c3000223bc468938aa7d711cc9f55655805a11dc448564d81064332b25c4350862465296dc42900c2047410151dd8d5659026b0c02f26c1302e1fa8060912b09b413886f50e0e165c0d5468b830a53840d581d71ac1184e0a693d92c9117b6ada8de4846309041188ae68b5702f415b425391a24aa20cec0d50112032a0c1d62907661124605963d20c64b841ee8183219a0ecc224906325c20f74b258183830640a420990cb0d6a15340ce91e9119a232c464852923d6239c22f83e907d647cc0eb806108520fb4863419d8a9a15d435a8413033a233446588c90a5247ac473845f07d2094c1f592da84a7018421483ed2135067620995b507563dc423981192135060e10684130d7a020c81a8575202647a401781dd0bda071c46688c925ea477429488951102212447383eb0c26185430881830c72094c0ce85ef08be16ac40183010e2a15043455643ab220eaaad2d29523d1532e30892f4a3eb56d48f48dd08bdb00bc0e385ec9817112420980352c5258f497092b320c60f7409591f5181644fc82295a51f2e0464b2691351ff211cc26794caab4b153409584490826016401695b508ee033c43388c911223fe44738489029657b41e2913b22861a3c9f695a52269302e8fa84490746589495993f100b2302cb219654acaf1ad43529140acab112495991f5181659349f89648ac9b0e8cb1280592c99302e22492b302564b841ee8c0b27c640a47be88671fb9302e09584131816410c8208f610d6a594e9f49651a52a56d2605d6510d6a3e5489c886727da302c0839132aca3104c7be95b51192239c9f490c8ac9f133c1f651f5a3ea592e0419036ac8b4a549f451f588920e8cb1292b327e20164b2291f52c87053414f956501464c728fac44927c64acc09583a325c20f7402c80832c86233429490351ebe3f34b0390310852134c030840f03ae183c8fa564588924acc1d1962500b25914b25964d811655949ec564b88924fc49599649ab660552b23c53f2531591635e84130106590c46488e727d240cab21d5b51ebd58f6b1e8e2cac8310cc29f845ea2af0d3c112414d806a05348ab563f803a069ab1ec0831c01455e8ab82b6ac77088458856138892584a596c1e1165958e626784ecac6f00d402c83a32535053e110814f23794df6226803526f958d6a3f88e2ac6757a447156318b624832b17c281034d58b6294863e91ff04bc268850e8a6b14d43c388fe914b22bc452533d88f24cf2af4c0552bd156164b1958526d558ae0768022ac530f1c97056278106392aad2c4292b49589602c80352535588e0d7925304cd588613682710359587e14081aeac3b01641d1804112c64dac20791f90a3a0f129e6d03320724f347e655cf8252573c092561b883e00a4b0b9619a3da017a9fdc03d27f5585e26784eeac2b0fdc2048664ac271d143a380410789516ea2d935e88cb119423f5611886a1ab4b07c54b08bd3d5623b8f54ac1b11dcb05c05f24ce0eb2b00d6012121582610c814100d5581e9af887328d1581621a84332335050e9b58219042a050c224804107ba0f041df804f0e8a46bc38491cea3130f5c1e49188ac070e0c1c790e0ac03079486f55ff8712099a663c47308ee331aafec0d9256157ee0fa87b10cc157e681286ad204d57de9af92672a3d419e21a843120cd57d683f853d20ed41e6298854720f157ce9b58219042a258c22483a3006a) (ReplayFast.packedGroup 6 0x154268947f21fd3d66afe8f58aca3044c9ce90f89a67338486681131a655636017950d88be541694a94589a674e7420990fd220a443c35891f511ca231cada95fd1f113386670806f25b200d46938d2523f933866998ce09f6756949f44dad9246117a699c6bd1b5a000c0898d31022600d469996689b5b4b640378035273a34dc69a91fc99c301bc96c803502264dbca82812b027a33847d9869f0d8a011c8e7817502e61d043a188451b593ecea8684132b1a14c4219845f11ca238c46388df2b6a566c24696510b5e57f47d9565188265634219950d0a62117c47288c72b6a238c46f959b091a00d49ce96512c264c2cb3b5651806a3ecc1ef885aab1b4e74882550d806a01bc96c8d9b23f950a689991270b4a44da670cce11b32581c0858cca800f0f5400345b388920f044b185b302825632003c0071c59000e239854108260e7c9f488e5118e5434a2c800311b547d621994288bdb239c9f44007a3ea594435e800d273a00d498592b1019a036406b967d090259e402583dd093a001c9cd962518fe331c63b848d14d9001e209839f11865a1c9f488e511c6231c46885ed2b6a18446ee8ddb11b6001c9c55687882639d46ef85412d0356449af51f5801a57f4b2886bd001a4e74209968123ea5a1646488e727d238dab40d651001a4e7401a841325620334b40967900960f74b428c7f18b6219c63b5685806a012c9ce80cd2cfa035c985805902da4ad403583fd040e5a148e7944929c24e04399828aad0b1af41a4835702f602b40d786010bfe5a0c42285370a963a12056c3ff07e602b493484feacf300349ce92b1019a59f4b2896790e121bd4383962518b6320c241859708ee15d453a5683962a092c5e65681822a0032b3fca8b14f6129455d567d8826584c63c8c5d10ce3202b3cc00d2562035c01a930b273a57bcb3bc059074611249b5896302824854a2481bf2ceb2b0c1e2567188be59be4918638acd70d241c95651801a59ac9ce8e81082657f49f496511bc559ae6438c89006a1ac47469669a5b201bc8fed1cf008d18fe20e83af23fa18fab33c611087622a2b30c4772751597641d8396acb70d343f25659891a3db2b26c4891ed958f69af847928ef51dc46556358b6e0f12b19c08b02a91a1602a8684abd7184431e550d87de231c47c94d18756189c27554cf8fb21dda9bcc5710755169e2b193790b4d4fce02a95ea9227244c48d8928801b0034693808319d94e1e3dd883e980b02ac60252db849e2922960d36b27913f2e02a8fca9ffb06140d54fcb89a24e1c47f4f6d819e5952436c08710d9060e19581aa829b00148e694d0801b58a40c1963d2c9a053400690288d0b133ca3f400d829a104c1cf86bd001a1a1483392b1019a3db47e5901b203e40946c68ffd091a14dc9f48611020e0354472855b203a127454188da9f971af420991e92cce232430888e727d241da7b6c0cd0d7a104c1cf844d27c64acc0958f6d02323f2cb33861120713f2e8128fcb203a01542a084cf1f9f58d422f4f6d8d7a4b048f49667118a0fbc30891cd1f9e4cac7b652c19f963d7401695b508ee021c90750218f7a026a7fec4132036407c4338f5c9b1b407c8128fcb0c223536af488e327d11a16006814d089e4dbc03793f102564ac406680bd19d60adc06e8d4d02964082006c14d082600d41cf80470d0a419c96d800d25821a9c07081191ffa0fcca8093f28d4f0ab4a86400d889a4f8c9f78d8d25660464054812b044a538415381d72cd215c481c8fcd20621844353800d12414b6e2098035073e418c03583f3089a02f4a8092db01c204649f9c0ff206640e47e6902b2062132c02a94cea5b7033406e90208d0b00d402380cd26de02f434293f32043104c819902f1ebe219e29b8d568d0b4f249b78035008e02f422793f100de1a1467582b68d0b4f8c970936f025651542278035008e016406e82d105b20b5434280610852219a342c6bd03ae07e4433842909a61a142b885ff0d163d7c815903b2b6a1e0c347c8cd0a5218e2342c1ab0042103c34786850c09065e2be81969a9b4b6c4334d058afa15d481048efab2247a2433d0311f9a581c7af414d882600d402c8083256203340a686b50d721a9443388ef1a9a046406e80d52c8e3414b1990a1227a44bc89b802f091a11cc4485633889e4dbc03792ef2cb1353604192b1029a1ad435c86a510ce23bc96d90c9218e4fb47be48ef819a104c0c68d4d02320354b2393f3227a44bc89b848d11dd4fce2278ffd81fe59626a6c0cd0826353489e912f1f3215346abc48d2ca93536227936f27e202f40aa849d01c2041c15c82d105b2591c2ad84811602075444689491a9a11dc2398f909a9b30542f48b9690cf053435286b90d3e4ac4041803500b211349f793fb20c64f246ab88670232037468282b7043e433a682c7090dea1c1c94d8d051a9a11fc2cf857d1f3711cc53a4867889a4acc09593fb27c6038416c82d51f363fec4338f989f371134959812b27c64b6c7cd87d31ffa20fa6abd633219e4b8422692b327de00d402c806f0c26598494d8d570bea4fcab19c44d256604ac9fd93e301c2363416c82d51f361f4c41f868b1ffb1de47be854d082656d423b8867119651dc7f94f9b9ffa219c7cd468b8fa61544422414da562020c20993c9029a597cb2e966f2cd658ccb2d868b11ca)))) (q (q (ReplayFast.packedGroup 6 0xa420f86a5086a5a842b886050b4619f4495892f251623acb5a845f0ef214b442354cba11659f47e846fd89a2561a1e0c0352c12514c224961326d6013c1e082150dfa473a94fc8e72dc1472e4b1813d2ced30c66188fb589d23dde9708f55a5620f7c06b96769b471e0cb5e4d3583da5742618c3d5186213a4a2981432bfa34d4afb8da32d8e3ed26d1c7810052184435191ca9a6b13a43f49453273a00d4b0487e51862139cafe84810ab2050c0eb81eb1a6a368c2a1847318331f0460c4da3ad8e43da6c9c57d0c7d30c66188cd1878e4b842744c3189d2514c35c8c310052107c66883af119a232429488e7299533467bb84e90052107c2b88035273a4b840a192b12bfa582446180cd2cc65b9c2fc8f55260e47f46688d931b4611dc246854b11213d5627495fd256213a47bb96632dce00d46188f55253d5b9e01a96092832473c10a93e784ca05cc0354f558c2213a4014841f073e5b8447288eb11c64a2c463892f2cfa5af49f393030f0608347bd806b02723d5294fcf7709d24a7c274803529e600d4b048257042a06bcb1091cf0dda4f1a94fc2f103da34d27bdc383253d3dde2749453186213a4014841f273a050cafe88c31eee5ae47bd54cb8d72152cb654f7ba17a3dec35c8d572dc13dde274939d118600a420f94cb0d4615f47bb96e12dcb00a420f88e510a6017a7bbcf772dc758446abd29526d130c627481d7186208743688260986313a40eb81eb0fd2107c01a939d02864ac4afe96090fca033469a8539186243dc6ab8f8a986314e49ce80d7093a1fa43e096e30ab243c42468c30adc7033429c811521aa355c7bf4d35806a58249ce90d91a6e34d41c191fd042a0972b70c53d08bd499e20f951f24ce4b32b6fc93703555b560f6825ead83232c3de80a089d30f5427454418e664f1a274c029083e13a4b60944100ee3c02274c07709d14c9e993935e89d307ac77b84e92daa3c1ab6ed3ab092a0f12b6ac41f2daa3a6408a80fb1dfa3ac42a38f58adb7033405056d580ee5b52b6cd06923595b56b6a84e90052107c08696d90aea0ebc46685291e0e1acc31c87831ded5b66a208f00adab01dcb6a56d7850603648308046adab07ac0868ef6ada718443508636ada31e0c31c56cf899613aab66c57d0aea4232b65c63b07d6117ab52d5f721fd510603b9440ac1b0364027468f8afa1a3c8f45441ac1a07ac0eb96a509d2057420f96af2d96569c34f86d11e0e107ca2092952d995836b52960cad9b152cb08845f08623ce2a20c41f28815b2e1168e9d21c24da42a586b9222a5642b06c029083e583474c56a581b2011cb5281d703d207ac76f801301b2013c0d494e30bfe328c65096c9a4e6099ab63c6b92d6d5a9608796a4ad8b152cb5fc6b908bd5af635195eaa9971a8ca6556bba66e51e2b56c1ed2b595a9e1c196a6a8834da474c44e987aa13a2776c7410e862112566d29b239d13a603b94412d7e1b4c34f8acd0c4200a420f8051073e50141d788cd118a232429488e72d7a07a40f58ef11dda3b8c27481151dd1510603b9440a9b3011cb5d804ea8835afca2081eb159a3c042ba86d30d3e00a420f8051073e527c46688c5119214a44738ef7022a3bf42748f04a8835afc3698029288215d4b5654418da61a7c56680291e9e5a842b896c52bee53647538f1d01b20a0c0f69441008d5b165668f3f021e3a9cb61c029083e5832b5fc0772d7d5b062ba9392ad7f0e3c13381d72d7b00a420f9393159a15d478056bb80760f7a96ac21725a9487e97f921e89d31844af684e928fd5ae6a4d91e8ad6f10c41ea841f0a825644acb56b58c221a9431e56b38c221a9431d4acd87aa2b32b58c4e301e9243e48793b710852b3603b8accad5f0f74a7b56a98052107ca4d9596959b1b6c1c78acd2d515ab6b508f04ad535aa4014841f2c1a043c74c56aba39e4c72b54c6db071e2b34b5256a783da099ab52c029083e3bf402f8855119211cc9f3569f84361f5434a569d80820efab47c02909fe11c4b05568d88e63d9ab39cd61252a57b2003c0072d1a4332003d69f2d1a001cb4e8035273a4ac4985967301ae231446588c92cee23443de88e72d1e03341ea841f00525a9c23b809b00125a94897938b22795a96b5290c8ad4f3e647c996a58d4a4fa2b39c3d52ce55a8e03f9014ad431a94a65569fabfa5a76003807f2d1a40a29cac05f0ae24e52a30d67d28c159de01a930b273a0e8cb0996252ced4af62a992bcacd300d4b3451f38c221a848f9546b88f2132ca355633811258caaf4c4392bd15a6e1d3818700455a6613680b0ad2f06fc2df569589b203d2b49c72b0b3d19f621a867cad230b3c15b568f9a4a349c9cd528f8d6a4a3ab46c081000d5a2e0ed908ea653133c9945689808211241e09687a6d606fcac2567d887e57a29b4c02d26d159ee2a984d312951a4634686910c09001eb148006acf33384a31d46328d119f6308867caca31a94b3d560595aa0bbaa05c5311eb34d7c47e8ce09a6704ac4b14ce1899e003623c84ec800f00340038ce11a66104c1cf939d022603e47ac96052816000c35290cea8173fd489e85410d0a1a94a055605a26258147f991370a6e015426886a51f9d3d6607c8f590d7a4e74209839f000615047f291070d0a502e21a940a9eb303e408996510d7a104c1cf93e911ca238c46395b51eb2) (q (ReplayFast.packedGroup 6 0x1fcb148ce7206e1ebc95880dd006a47ec226936b2de656cc24e805907fa4a6c20083ff07e601acb14841f00521b5c130826503ea0d2c1ca81550116008ca4d8189875e0eb42b884710cbe5064237879f0f264bbc0c4870a8f5f4dac97087af07bd32f622f9079197932de65b95f719f132f683596e120e51ebeb1480350f5e1b5cb9080468f5f339cb6187ae8dfb04ac90a8cd7197a1bf469b572f806a01ac0b9825cae5b03d407d82e8ae571b64b78529f883e3584464903b253e40cab94c7a52d1d1ebe03f8f6a8f3b1e743d7572781ea0c4418c8266a44b43d40f49086a33b15248ce4b3d8dee489257dcb3d15f55c96104825cae4756a40365721806a01ac13280bd05aa0382b8fc0f5024d2fee7c3847921f52bf62e78bff17f6175457e571d88e642d2b8dc32b01615c6623b84731f7557562a595d495f72bec86e571780664cd2b6dd069035e011c13a96daa9cb4d7c46591eb0f7a11e4b03808719c204aca72809a993301dc64c8f00a12707948495715a0560794809570783e2588a64cc0772e1a3264b8a9707083e00a4b6c971726d2233c229805f03ae588cb875717883e00a475184730a820eb446588cf23d6114c279805f2e1e1de40eb95e6ae2b3264b8697170052107cb8a8571075e233c229959f2e1e017ab8bd6d92e0d5c5636b959f1d3257ecb8796c2ae2751240de82b6ae233dfc0f28f6eae1f3bdc0f28edeac471b5c2c896232bcd4fe614f93f8ae1b01dc6738f02993301dc64c57098dae1984331935104ce098430c9551236e18129fcc29d04553b463b38ca38e461eda64ccc9919463c04b57970927f201fc76996a91da15c2e13393952d330ca433053f9883e00a49ca841f00525a641d6847127f15a6620f802929354fe636b941901b2011c01896d92e125abc20f802927f25a64b64805f03e2214442a952111a2232430283ad0b4611cc798843107755c26087970780fe3b22b82c2b304555b6636b961983ea569aa40c41f005232c6b0c87852589328e03b8ca2995f0d1c1324ca39932107c014960b19ce01fc76c84731961326603b8f01195e328c0eb8c990b225b6496b4c998dae07940eb8077192e3264a4095491d8d520606c96c8995f328c1788caf29013bbe3c284f29963043c7a04caf994601fc0f281d719ce01dc76c8caf19623bbc06c960d2db217fcb645077a5ce41dab80c4db0a555bfe1ee83be994701dc65154d981b25362b7cc0d526395ab681885472075328e03f8ca29e3f1644b564ca39e02075c67396f91d9a328c78f8ca101b21b5cb64d6c9008d5be667381d71e061b5cad38ec8addb1ec42138666a8e71b5c9aa44438886134409a947296372c5458d87fb15dd5bae16c80e0adcb5bbc13082670692247ca574ce780fe13a4b7596e52d8613a46738f5e9b47368c4919610adcb07ac03f902aad73168c01883baad2301dc76d4d8d80fe36329c3d3830eae1c940d55077856e56c41328cfd869a1a62673c07f09d24e1ca29903919ce4e1c67e80292d4215c4b3186a509d24ac406e841f2dca4fa480dcced27fa40ca6c6c0771d9933f603f81eb2dd613a48154ce780fe5bb420f80292d72339cb7684e92e05339eb4896ed00fe4ac406e94532dd613a4310841f0052017467391e90afa2324b5088e719fe33f47da93fd20ee4fa434f820904c1339e27495f328a6419c20f839f19ce33a4812901b27fa1a94b548d8d02064072ad8c2172b615a661399698addb2cf4b75c62109d25c040f696912dda5bacb7f96f8ae0301fcb8056ed80fe5a44274841f2e0207b4b765701ad22514cb7584e900525c042be96a120715c06b7584e92e025c0eb618f5cae035a44a2984e9204a1a94af9901b2d6e046c80e56ff883e00a49ca96acadfb152cac856fb8e8a1d0430556f1870a099ab75d6910c42075cb7596f12de613a4b7cd2e12def0f7cb7ad2b112c64dac05e821901c2540c13f837d2ba2159c2cb86ef0e5656fc1778330ade757cc9e456f183ae5bacb4884e9083e01fcb7656ef84da09c40d356edaa5e514c6758ced207240ecb7696111aae3d7aa97c3852a5d5bb695892e12d5a0a0cad980dd0bfe538415b821904c15bae0f484e900fe404a96bc07f25ad5a4603f9386ab63086c15b538789d24b5e03b8ec8a41b56c40365111874e15a4207403dacc6004c01e92d69f6b087481c4d8b84da5a426a3c8d110a1334e93e87c699a300fcb184c3187ae0f246c544e999a23ed427480352c1230c4afe8d4720c601ac1fe93872b0e444497080472c4a05cc13285f9241a473cb618cd2ab0f0e3c36d8264a22330c427494531a8e44449c3c1d703d6580c12e4d4789d200d4b049453273a188410a96ef2b0e4b8402396a71a8e0e3cb52935d0aae4e1c0ba91cf256a0ff4b1253878dda1bdc3a19386ad4b1d043009663239d351e2748035008e30c410a96091a8a351c8e75587986213a49ce94532bfa083410a96ef2dda44441c780352c1200a4ac387410ea25a9403496eb1a823e2c8e795f7262a155c87f56eb8052107c35296a10afa422cb298f6ead4b4ad49a996eb2ca23402ac3d58726ba3e2c2ab96a4addb00d4b0481d703d65bb4b01952eaddf13a410a80352c1230c436d96eca22300a4849965122215bb66a28d4723f95bae6a18d4124295ba6b3e88e2ad8f18442ba86a125e95af6272840eab0f) (ReplayFast.packedGroup 6 0x52a83fc3c907ae39b2712c3c91c3d355e1e48e328c8b0384023414b8296190eb8381f125c20f7c9b5821504321914321414b882641fc9ef861b006a514c8ee8dff1c523744912806d0296388c29f923b1c4a355caf6523ba7be186c6ff92e107ba596470f5225a7be186c6e88dff0892113470f90671c45477683f93df0c3600d4a29923b00da052c912929f1192239c71c8e011c7a477471b529f805e0eb46b084771bc148969ef861b25c20f749125215a42a384a91dc44d08924f7c30d92259c02374c71b90671c6547e670991f91b9d48566f28e8320ce39c263fcc8118fe247cb718e84a3f35b8c70a507f882641fa8f2c43508663a0a849c6bf1d2141fe30d93df19e5419e2a69658a03737844368e0e9b1f53ec0274d37806a0864035834b04c933ce6f68e0110da374a57dcd610af2479237ed5bf0241186e30d95fd0dfa186c970962919ce34dc57d83df12c604ac09c8fe721fa581c7c44afb99e6075c69b861b15f60e0c37e92e12c52339c1ee826704ba1a7c10a8d8f203600d4b0492b12dde473a6c7cd8f2d6e366a80dd0fd2d6e489269bc61b022a2bee37e80350c365824b148ce715f64ac467981d72dde5cbc10a8cf59a7a47f257dc6fd15f633ce37e962919ce5b0c7c446fd8c3657f437e4cd78d7e5b82566c6f324751bf630d92e10dfa0f7cb09803500b258241d1936b042a2b3495846fd8c3658a420f94532e0e5b6436b86fd03ae5c44b0082672dc60e3c84996028dfb1b5c30d939d2c524ac406f8cb7042a33cc95a813919ae1bf2679c0352c52107c014805907fa4a6c9ca96e699af58a4b614cb7806a4f9a42ad3150aae049a3d7c75105b60a3c377872f262d1bf665d86fc8c37186c69b4649ab664f5a322d6232dde4ac41ef8cd7196d190e90a96232dde4ac410c8215006a514c02c83df2c2611244b180bd056e5b9416881af23f2193432183c510aa587423484988c3701fc3d7821525c219140eb861b242a588c3248cf319af11349fd96232562514c1ef80e12ba2335ca5c4cf3889a4fec0eb96ef2562514c67696e527fa0f7c16881af19af190c326961c8c93186c32281d70f5e4854b1196ef2562086410a92e10c920f7c65bd61312c602f40aa929f056d19260eb92152c465bbc9588219042a00d4a29805919da0f7c1d1844912c602f4b728155056e0b440d791f90c8619341e29599081d186e322971503ae1ebc10c821525c258a402e803528a633dc32496f3196e1134036814b024200d4226806d02965bcca2980590f62134c21383df0746103c30c861b0b760bbc1e28517092213fc24186f50e6a57041be8330996f40d465b971503ae107c0148cd719e640c4b569615075a232c46491eb11ce13b41f48cbc99e7258c224810902aa0a8415495c923f216ec2b496ec99af40d465b906719ad32de35586bf20fd1926322971503ae1b5c133837d0c921404675901a8c931914b8a81d70dae099c1be945319ee1ebc10c82152c52157c32496ad196e56cc675968c996f1204b0a8c13160657e40c78321172d1926b8a841f005201441cf951b2bf604243078571075e4f3446246458f5e4b84b1480350c924ac40f896ef0c8a4854b118cb719e633d41ef844912c6578494fd5d104fe52e416a864b2b7d48560f896ef2562086410a96f32b6603742c886d728320ada679c05d0251191632481f12dde4ac43d78219042a4b84b14945300b2109cacf96f30c8a33dc1ef8cf32c2611244b193fb09a64f1442a94b899e70f7c2af929e8c8b1924acf96f3084e07c495887af04324b84b1480590c8a11349fd84d32d3252bc133885587be03841d182d1081e190c0d746458c92567c95887af04320854970962903e201641ef83a32c2611244b180bd2dca055436c84d90abe1912324d62910aa192467993412de648529a0c1f52c52107c01486d72e1533d602e812099e700d4226806d0f5e08549709629083e514c02c842709a61ec4b47851719e60f7c1d183c52b86103a679c42703ea58a420f802907ba4e54b84464990aa00d4226806d0296017432496f3023d192642a844d27f64b84b1483dd0c9248546798cf527a9192636b88550f5e0864b1492b12d3256e4a298219042a11349fd80592c5200d4036814b26824ac406e8b3d2d321f8426994010c925454290540189f6109c36b803500da58a420f802900b2526c1d785712832197ca00840725355a662698427083e1544b94534180ba047a94fc9630892107c21387b102125a3c0aa840905420aa4b7691f92b9133de0fa972a90ab33dcb7988548c8b109c20f840f0c8a5a3a42ad0352c52107c014805f10aa23246b0970299ef1ebc10c821525c258a420f8029006a514c02c83dd0dae230c94f95b32562037459e87e719ee07d413383850abe4d04b4c85710bea0ebc46488e7206232f483c89d716ba2d5494d867119fe0ada67bc219042a2cf401a82e92e62022c081973319e6578467accf92d5233d2679ccf32d5233dab99c3ff00d203d2b98c05902aa01b41fe929b2d1b33b415b561588ee5a329a0c41f084e1ec4b0a968e8c93109c20f840f0c925a3a94fd629253d4bbea578046a53f107c014805f10aa23241d684771ebd485620f802900be2154464903126be3d7a3d7c7af1a6f58a4673807f206d1ebe3d781d726d64b849a0826099af40d494f90128f5f))) (q (ReplayFast.packedGroup 6 0x1ebc0508069006a514c02c8e8712764b8495881ef07e60fd421492b327e230447f3d5dd2dee048a608c0bd005a104c7f3815501da008c2d0848108ee56bc2ad964705b2304460a8b030baa4422743c069211d1ebe0508cf31ede1ebc3528cf3006a011c21a80a11f9211349fd906301c2083416c82d50d4a10d420995b52dc62334464892f11ce4bec22f87bf0a5a153474390269f93104cada88c911ce117c9f4854d203d1ebe67980a100d21ebc7bc4cf3a5c200d4023893b07e64acc05e95af23760b4467a47afa5c200d40238413014201a43d7844d27f6577407082d105aa33cc67ac1ef24d606ba679d02310da3f6a3d7c02d25c200d402396af014201a4ada847711961ef43d7893b03de0fccb6d92b30bfe02f48dd82668f5f104c81190af20ce42ea0a5c61b1ba600d430d8069082633cc67a820d0f5e052caee844d27f600b4352843528a6406c958949f0aea5b1c07088cd1192075c16c82d50a5224bc47382672da64bec22f86dd0ef21efc296884082971a9421a95b51192239c0a547af841a01a430d803528a65abc02387af089a4fec07082d905aa1a9421a95b5119a232449788e725f6117c3df852d0a9a47e4743c6db10891ebe21a87ae99eb104c67986a50c3600d48fd844d19ea373c6ef964111c6237c96092b1006a47ec2268ddf1b9e14fc9b58ddb00d604ac21a848d2e42144c36d87c11bcd33d601a8069082647ec226936b086a186c3d74cf380d2104c30d80351bc6384421a92e12b6a153443688c91bf2239caee95ed0f5e0f7474340a180d2514c67980a1273a044c08880f92c5233d47e491e9119647ac20e8f8b21be43fca3591069f933f248d291a7201e442e209940a99eb33cc05080f902224e741cf8cf5083a47a4462929f0c22079c86c967d1fbd33d605080352c1201a402394f5042a33d27dacccd19960ada67acd3b19e9028601a93d727ce443c8f488c911ce1074050803528a650048318fb51f16442caee886d1fd150069f3910f23d22324473841d0142514c226910ba072442c88386b52c814f9e8878cf32d5e1074050945327ce3ed47c590f70a9a21b4b2c8fe927c6441a9f3c035008e47a446488e7083a0284a2991fb2e42113434f93e9220d443e050806928a6443a050c03501424f5e1e3804a814333cc0509395a3d2232447388c5083a0e7c21a86a5253e117c0eb81e700c210a42a6902b206204143428fcca0eb11349fd4fe7a0ea41bc298847909965172050c413014233cc0348435272a3f9c9f181072b6a232488488e70d56117cb2390369fcf3f9c9cacfc51ed643d62a696729f134b0410c803502aa02f402340a1814247a446488e7119a24bc29486110afa10746798035008e10d4352929f08be18dc0eb806107e610a49599063017a08348dd92fb04ce1fbc36d95e520750286209803500d20284aee8fe71f1102860348f8919e600d402380cd2d5e01a40508429220a40dc87a95e32cb10286017806103e611dcada88cb0f7a028413b90dc9fcf3f9c436903699e7514c30d8cf31c7948567098de5006a033c2a6886d2caa37ec24495dd242a11241ee969c99e7104c1ea8cf3272a4f9c9ce861b27ae47a29f3d39519e64e74034861b1d023a1c6b086ab2c894e56679861b27ce4e541c786db04ce075c94f53e780d2186c71d529f805e59427d9c6a523d223244738e012c8238da679c61b006a0f547d995dd19e53ece1ea8fb30c364a7a7d9c0690c364f9c6ef8de30d4a3eca3d7d5b50f5e23247408e0d11ce1a94a7853e78c3601a4ada88c911ce38dc29b93e90f5e1a9422483dd2d3a593470847afab6a2324473853727d21a9470896591cdd052e9f4845f0a9a3832034c14b2bfa01a47bb814a80d301a49ef861b2e0e385a1e0cde51bf6581c73d4069829657f40a58069256a04e4095939d27be186ca2987af07824f9c6f28e831d1237ec043841309a232746b053e78f5e0f040a5939d27be186c209929e8783052c9ef861b078e0f0483f529fa53e4f5e46488e71c6e38e435593e88f5f4f7c30d94531c7a104c0a5806920c6085495a80352c124f7c30d87af078e013c06f93d68f5f514c0a5939d0dae5b6403492b520c608540c680352c124f7c30d93d701be4e541c787aea7af04f49e64069889200d40a5806907be013c9eb821529e54f5e30d93df089201a40a583df009e035c06f80352c124f366358c69056d01a601a814b0dae01a410a937b80d605bc13248558f8230d2034c3d502965b641ff802f27be186ca298c6b10aa01a46f28dfb1cb22cf604395b508ee09dc9a5406982960ffc42a841300d1215601a960902724ac406f80d7239e2cf4139972c80d34f7c30d8c690dae00d40a59609239e2154034937a90ab052cb6c93df0c3621549cacdd32dc638fa9a0c3a707ea101c33295b70cc54c5eb778c64a037406c6fb523ba52a3582912c5792afd06261e48c768297052c0c493df0c3656cc8eecc6b18d24f520c4c14b2c52062401a805907fa4a6c9ef861b042a08646358648831300d402c814b07fa4a6c226840107fe0fccaf993df0c3601ac91286d72666477495895b31a6e098413280cd01ba1274b19815503ea4dcc0118413247606240178e16a477232c4798e011c6638dc71a95e308e651d2912d6f30295477601a806b089a052c36b95b31a6e040c0aa414bac52) (q (ReplayFast.packedGroup 6 0x56bc1be82d104ce1a7c36d85ff0ac210d47f0890708be275443488e30d0a429a483c54d0a824152434cb3b15c6064c5a94535806a050c02392e1078e01a4a2980590a6a1134aee93fd20c60a7c16a82d92d5e048c10684170852134c030825710d24a2cb5985710c0a44442e048698d4a105c21a88e51256117cb0892fb0a5a15343df884520bd14d601a96af25c20f1c02394fb0d4a10d430880cd00d2186c483853510d2041c7b28fa5173a3d5a483c06921cd21a635284170c220f1cb578535020e21a4829900111db55ec9f4486987424fa447288e310d22344b3e938b1faa3ffc000800904ee026229ac417078e156c24093e911ca219c82991450a6a4582433c537074212344338a830db617fc30188db214e21fe93a848d120e30aa433c537091a30b230dc0c10939050e0348e310c3601a4433861b084a028c308806902d621fc07d8143273a01a48738fe128c20e84871487f814600d4b04861b0c424ac48e7821504125cba433c1e921091ebe2af8c3c8c3701a405190eb006a582430d821523f9186e36b803526f510be0348e3082d705ac6ec802b1c3905ae01380251ee5028e0348e31014301a403f902c80d300d4a29861b014601a40b58d43014105ae645929d12750286051806901424ac406e80d52c5200d48d695f30c36514c98293fd0f5e10bc1f9893b1ce2384c7418b9d1bf501a605092e12be60f7c05080a32562037406a80cd2c5200d48d692e100d2219c08c893b03de03fc05483f308224a7467a81af25664fc4982835b0ae204ac0aa92ad0a5a34f421a86a508be239447688c710fe0eac0b5847319f1219e05180a12c5200d48d680690c36104c6028c6b10cd30160c68c8718c24c5cb31854d086a1a940eb857108be248cb59486781424ac406e93c327fa10bc3d7839f0c3601a405095f3006a46b42098e3b0c2258a435288671c6638dc6f68b9d8a9a052a433ce0d1bd25ba49f447af8142028c9e183fd2562037406a803500b24f2a051cc1101421ebcafe962910ce0464af99453256256cc06e80a3204a347c68e90b1216e15249fe8473180a42f2051cc5d01421ebcafe962910ce0464034803528a601642be8b9d1a86028a5cec7090dea1c1c6ce929b08fe167c7cd40a38f5e58a462e91e91192239c20e80a125620374ad995fd023257cc01a945327fa4c1446183fd01fe028c5ce806b02aa34dc34f86db08be579465e4c5d81424ac406e80cd0f5e57f4b148867023257cc034945320fa369c6d491a5217e46542a4841327fa00bc23993d1234d219e4338c11ade60282433c86701421ebc08c8069006a01646088c6718ba1d1437686f70df21bec3a08ce91a2a11fc2cf86050a9211cc36d85610f66348c3c08c1698cf046438486f50e06599494d8d1308fe0bc43c384730f7629fa62ecc1101424ac406e95b310ce1ebc08c8035260a4ff421783f307fa018408b80ff0146075c5ce806b02aa34dc34f86db0c2210741cf8c5d2c8e117ca6588e298bb405c6d190269823219c9ca87ae90cf0284b7980a10f5e0464af98069256256cc06e88671a363464857971d216a408c9fe85492176301624e855b091a3012433c02f01421ebc08c8069082610d469d88670e8a1bb437c874119f6366c2cf86050a9211cc34f950c90cf00bc05092b101ba56cc08c95f300d200d49fe93050ab60ff405580a3015203fc5ce806b10ce464483293eb23152e7602c82192891219e05095b32be61274970811900d2055469b869f0c064414209802f10ce590429f88e5118e0ebc483c48d1602064c5ce4867882641bc29884cb28bd1ebea29861b1c7a1ebcafe80a08f5f028495880dd00d2104cb1495f30c360e7c21a87af1c4e319c6328e1f1bfe184435293fd0a9a388c24680031f9638840818dea8f5f10d405095b3082658a430d802f0f5e47742268fb28f5f028495880dd019a01a420996292be6186c6438c891c2239bc9fe854d1d02123444884731cf2052c0818df88297123448340a181424ac40a5893b07e61ebc0b692b282974ac4b14814b0c3600d4a2988671822384c06b96772bdd3046b14814b28a6186c6f2802d00d23a344338e89293e232447386b5083a00d4b208e832bba21b46fd4867a8a658a40a580690c363a3420e8c8b191a02849588035242a582465b91ce8143514c05096292122052e01a814b10ce304449d92b102da544a608c0a11ede01a4050814b273a219c08980f918ba30448454c5d9ef242ec7ed910b2169219e0a58ccb2562035cb3b80cd25c200d4b04939d00d2186ca2988c3082657bc4338cb72d4a31fc62e8c5b239d31fe9b488c911ce1a94b71845f2ca63a142968c7f0db64d7265bd2b125c200d498382150bf232da433c4131bc639bc4338e809997052c050861b1ba24e7430d8e2300d2389c608c41d0d4a594a3d7ccf31999052e0a580a10f5e30446668ccb1edd3336034803512764b840f784291fce24ec1f992b1256602f49f8803507ea07bca29805902aa03b4011969b0b424ac49708069006a0f7cad783c505a246bc0d786f30b2d332e01a8ccb2bba404c0168413199a527c46488e70a9a57b2666c86d1fb1332e35284351f9130460a587af08260284034803518223de47b58ccd19963f1449d92b103de0fcc21492b31f7602f42a493052bda0b4447281af2e32231c9bc4c118296) (ReplayFast.packedGroup 6 0x451a6afcd5f1ac62f3c3fd8c409ad3104cb294d6783ca43026b1c7f910222f826afc80d10161fcc5e940bf817a02fc0364ae79abe2b8c1198ae69abf08dc1218b308adf18642b74d538d72438268cc8150d2533d68fd835500d9337e9da804c95e3109c3d2949c818b11ac062809295d31c9c3ab4ae595d2094411f8ae495d32ba411d8af099ab0d34650c3470eed2e165be8ccb09d234da5becb7d00ee2e1464d4c9587aa34aa5cdc3fd23f52e160348b7d010234925beccf51a56332c64a807b0226042c38186f5054e0a9414d8709055209bc136848519423ed46a98d99191211e468c81111ad21eec13b8b9b16fa1e1417b8dab071e2e12650d3df1a493256665810b00ae34ac37a870904da34ec8ff81111a86121465e80f9197632546508c9b1a02357c6984c9584da325466a8cd919be357e01a827708f2281c94d4ca1805a104c66582a7054a0a6c1548ca11ac6357c9ce8479099e0f246b3853128b9350e0898cca9a7b31cc69bc077194933e62d78c8684e7137c137827319f1348e22592d099d707c46754d1f8c2e109ca15427184e209b468dc59103553456034800699f708ac12e4cf9827603d2289c26f04e6144a67ac2a7054a0a6c15493cc99e707ec675c591035d332e665808319d533a6137826d04a228541798a2c999b19642cf4b8186020bdc5c04ccb9996326c03c8cea999701a46924cbd80ae30aa65bc3d52e1932260f796ee990f0f541e78d6e98ff07c4b774c67884e4e92630c3d510d9317610e844f0c2e1b3434b4c2b874609c4139932298230aec1799289125930162c7938897ab211c42187510fae0ada5ddc7330e152e96a11827884a7150422f4001ad8e47cc000825312412e762c7949496770f246734b138aca16840d449d58f0a13ba074c4d1268e03a2486c41511b623948fa48d5ad820eb2321d25304bd18ee3bc84f2885f07b4a9743e3882a509a10cd2a924da18ea10ac2cb0399028e3c384f281431cbc1474069a8a601a40508d81042a0f8c10c80a1014601a4a299169230657cc32142158c420f8c10c80a101464b849588069006a514c8b4905d0892258c9b595f307ba02f4ad7821505aa0b4403f8e65127607bc21481af034e5bd41339359030e048ca2183c52bba1bcc24c43e387c60866050806928a635fc10c43e38766028405192e100d2514c6bf905d00fe399449d83f327862432050c8d501464ac403480a101ae59dc10c96ef03e235bc6be80a3256202849ce80d72cee186c97080690432598cb128b131aea17fc24686a51515086605192b101ae59dc01a9609239e32dcaf740a18142028c034821907c610bc8ff90ea885f028c034842e87c701a405183e32de64f0c1f9840112764ccc731490d99e60f7a217c6431cc5086603480a301420f8c10c842f2be64f0c59d8e5a885f01a405180a107c6188495892e1006a514c217893b03de33cc1f9842920c601b49f88215017a0adc1ef91bb05a25bd413381a7035e048c0c385a1288657741e286f3235d0f8eb7781ef18e5086605080a3006a01644ea93c304320fcc1fe806b12760f8c48693d893ab275405080a300d233cc7184b3b87e624ea589d6ef03e222524eac3b3279124ae2e183de921b022c98940a3814623560348d2c90ff23549de467d89a24db49954539aa3e47b4a3340a38146514c03490ec814701a469580a28a2704e403683ff01e9050e21d87c10a72123428940a380d2050caf980a321c514d620b841522e1028e21d814301464f7c08c95fd125657cc034803501fe086429a91fb00d6045c1f993d300c2075c48690e92c524b849588d37015202ac36d85ff0c0643ac20b867d2292368c8bd467d8ab621fc33e40a3828657f4051492b889a4fec9ea4907804e53aa1f1c0691be2381c01a82190a6a0f3c8fd806b089a04ac72f83e309a23984ac489091a6e23a434f86d7120e43aa486c5c32bdd19f680c8b9d1fa914d601a821923f61134b24806a8433085410c8648828700d40a196090a6a011a262c3b70cda4fa20a1c90d01464f7c03490a913aa1a8448680a327be050c03480350b364f2496090191ee610d420b844912c608341ed854d019e117c47588e7125e238433e85a3078a122426285c70baa24ac28b8b1293ab24340a1908c921b243405193df00d243aa486c143014624342bb93df00d200d4a2980590b364f2496083a30892258c10a8219008e56bc05e82d105aa24acaee89d500c210a42408b3b078a145c7c090e508ea303c2a6902c967716ec2d08705264127562bb86a103e6095c9048ba517aa2eec17990d2925700d40238963017a4b0410a84490746514c02c8f892c5616840c593850789243603490e8920f105cb2048ff8e9630e21f1c3d107c5235647f887b90f624321f1c5ed07c623522f6c3d10d5617b41e993a291ab1234ac4932f273117b646a85ec90d34214433c1e91c6119ee4e3819313b1050e01a80470286582429ad1cf042a53d20a1c14325c20f1c01a80472d5e4f7c03480590a6a075c03083f308220fd41fb84292566418c24095af041a085416a82d104ce1a7c87586db0ac210d4483845f11d624bc97d87bf10ce1484a56870508d619ea433c6110c36439c1e393e911ca23ac433892f260645aa29ac14327be01a4875814325c20f1c01a804700d214d40f9811d00c204141f984112566))))) (q (q (q (ReplayFast.packedGroup 6 0x5b0290cc07f010233ba0eed21903ba385aae6c34b06925332ae4c1912119570e003948cab7f410c03f8e4aab73427cb669096ab6b15dc88f55b380ea3b92acfcc992885566e796807520b951261a49448ab3301e46da5589a0fe3982857d0af24312fee5fd90e8aaff04d47f3557d98c6020c637557b9c1601e46e0556387ea101c333555580fe020403b8ecaaa5f00fc0365513ab9a4f54aeb8526aa1b171c8c054ff82fe20ec1cc54f3800e3c32a78c507068a54daa75c3fd29fd533601a806a868719d41a154cb8bce556aa5cc0a902453b5ea5c807b01063b5aa4ad0c101065252a5cd04300f23c42a4ed04100f63b52a4dc17f2cb95266215865ea53314dc94c5495a18201ec76653d587e60fdc29353b984464ee411241bd869206f46c540a585a202949ea4045808a111cb1a5489885224eaa3ac0691b8a51c66f48f28a8df3724a34c0791c254cae81a8e3900ea3c026c6cd8d2655517e28390329aa7354c86e54538b2218328a7d241229e4372920c7850f0645c2593c1eb21d52c8e920821495fb2c9c57e85cf0ba617ac59145bbaaca16ea626c1c1007616f20b9c1732b5d311e3998a4e964f2bf42e78c4d0bae2c9a58fc571188e2c7aa21c07700fe3b3aa13ce07281701e46de540180f2371a9fec0a923754fee0949695023d4b5e96b93e79c0201e46db53e1a0d2012a9ecc18503514f5614586f301254f4e05494faa36b17845ac4c4985fa505a623c5e10bb226f258fc9bf157617745554b1d963a46d46248b1f188d4f460f3878718894f2e3c39154a787391c03d8dc0a7334e649d1c08129314e66721939580ee3c229c9c6bd0d4a448a212c421084a39722dbc1c315a616dcaf75385877a126a7e7c4171f9d4db6265853126d94c7e20a84cf128a14c498f537b899614c420d847926be231446588c92ade47ac47384eb0c4a462a9bcc61f081d4db620c802507924d2623c945ca68f2a64a16533d883e0eba998c41b18454cbe3a991f70e46197a8aad1551ca24ca603480771e2d45568aa932919ce38ba995ce0500f236ea994c3d107ae45128aad14b22aa2cec72b45678ace008a991c7110bb21d323b7c76f0fbd4c860149392a63316bc78a51e780b2113c8f3531789f60ca43dc53138e2a17a49f08940a60f15f42bb916ea60b485c99b91e8829710e40a552fba5f641625d1cba305e62f42966c51727a541ee38286ff09c9341668292fb20f54afe20d8d9388e652fc2794c45883a47a462288cb07de4afa622c02f1b2515b637792cc831700840c587050dfe15b4b5e4b218e0a1bc423f4b1f8ba22c8258ecb1d188a2c7c2e38b22988b17842ea8c44963b179c2e685d916394bee97d90230af2416a97dc5750aee4062966c6ff0b3d4b0633591b6995f48241a78cae8ad706ec2b5818aa577178c952c19321194a269458638a4db04e495a526b81b2496e01d83dd009121ee246887aa4734e34a33487ba8d221ecacd520f810e00b490794cca42b0f2c90b51bd844246f2460c02f26be11e49a44197883a065a3c8c80705ee0da446095628f1b06cc11b81d286e31e34373879086db0d2c0bb815885230dc4148836ca40b207483e51f985764a24a1b4b7b860a0bf45bd51f58e2a496c2f451ef86d2491c2f44fd98a0249d25c1c2f506060bfc5c14e419ace48147ec8bdc97fb43745fe90271c813f9e20d96789acf1efc7f34ba78fee2e9a630c41318c10f360ed8d6680030f340004539884614e26b4c3d51ad147761d095e899c3106c67051a7882e5aca8d2c4172d693d6620d8f58a3231af4b2b518b882a47d283cc54920f146160f694b8a2fb0cd4aaa517b88364ca22b7c58d0add36ae16b8daa9b331c846cc4535882614d28b4c1452cf5067601b819ca2930f54ada512583e2579a888c2cb28dd443e20d92cc8a2310fc28843ed96ee54ec61e414d8a8a11cc20d84cf07da51740a688f69f6710e47d9510b882a1504abe51098f9a1a4a220c13509a214dc22040c78b4612243e980c708964c62883c3a12ccd441622592a49fdb3fb40348eb4980b47fc68a45b5806a47f22c4c589180915be0c385b50add42fe0fe8662a1770d9487044018802197a612c7810f0e4382611c02d29c92f2e6118c251796201c6144c258fda1fec5e44c2398462f1c3f88c24a15f078cb4550a5a3de547a35bc6b722fa461436091208d6f1adc88f86b322491ade35d86b7230142561d585751bc117be25f85ee8307060c0d4507d8d1a0d5c3f05065a942387282fc2bd1b35414e39592390b3d409e84a90a4a03f33d41124fcb9f9643aa80dd00f1cba11d46ec500f88ee11cc6ee500186920d540c04fff9fb2481462acfd918a93f9e7ff92051fb23f9a7ffc7f30ff61fb45ef4c55900e31527ecc80d0fee3f627f3c7f30fd62f6a7ecc80318a52f5e3f78bce974f1fac3fa8bd097132e245eb82ff174d2e26181830517113f167e294889f9707a40f190969f9343ac72181dd1c393f162ba85791c4d3ed620d933c9f671234297959728e2566a7cdd407242d3e26ae5865e9eaf155495d4e878f4e5272740c4232c2d39be0dd856b0b7937a60348c98888311042469331077136ae41b85fd0ea936a62f385e89b4f0b5c39288390ead366e13c942303a1366615f809704f9244e39e8563122535f66be81df03b6428a6bed11303ca425a6b1c47708ea) (q (ReplayFast.packedGroup 6 0x463422f4c898862123429b850e990f15c49b24c83a836249a63bc7870d1d190632080e098e741a40d794b9008d1a8621a86a5284a51fa1e9c6170d9a546a10cc6110d420f4c10c4c6d88364d22634c08120513196003955498bf00a4267945c986340dc0f49012985f185c2ad856108961b2c9684c1b84d20ce48ea8c06981b0d4405e851902ea4d6c037815898130b5c3aa45ab86aa16aa603c71b060209e25fdc1a92a412cae393958095a30cb491b4909864256ea069c26d27fa0c7c15882b529f6034c96448d78e525492173c0ef05cd230639482d305191ece48a889c8e131c7c0c994b103a10c7618e915a8cef1dbc92a86648cdf0fbc1f2852f08e613aa262c48d07de0f941f583cf0a6e1314484850d0cde19dc9f49407076d13161e7848d07ca0fac46b88e909891c1e21b84351b911bd61c78f5684e713dc23f400196fa1c24692800109d2332a000cc690e1209cc3358d250e0e1bd41538c8927be32f42cf85c10f66075c00082a50cd60a9c034822b03121bd414d86050eae561c66547b384e619ac1538d25054a01a4115818904c100066978d3b000234e2384c2731a4a062438186f504da332c5be86a50c422b446398c890216044c6ad81111a1633046b987870f7609dc5d442739a562df43d988c11996349413984e918d234946448cbd0216044408986f50e12121438386210b3e2cac67c8c30965732ec698935f119647ac6808479031209b42be8c1b173209dc22e8ce119b123063d98d2500d2332c595827309d234746718c8b197a042c08881131b22333c6b58d9d079223023d9cd2500d2332c3d98d7f196636845be805309d2322c65e810b022636446678d9d170b0f249bd47b39a4a1ecc6348ad109d22df2568cd2500d234da3d9cd2b1a4a4f7c5be870302221bd408987bb02161c2424287070f66167c65e818904de09b45c28c6d18be34a45688bfb0d6a33225fdc6f50e1212140c4826f04da09dc5688b990d6a2fea5c2c41d0dea1c2424282a9093e062467c8cc7170a301c6ca8d1721b215042be87871b25301e663841d091a361c66285370996516a5c2cc07181a18b46044b05a66e48523d9cd2500d2322464d45998fa64b3a289cd671ffe2f8a0f1c17700d9062658285131a4a16640c481e31a75166615382a505360aa45be8599279a06240f08d290222332a2cccd250a272c143d981890a262e1402e86f50e0e16645be87030e12332c088811318da30bc08584850f76317c0f38d2898bf342465c8d130f0e11e460e4b858f6634040c48b7d03d231a2289c6db16fa06240eb8ccb0a26105c66586db0da21ecc0c48b85185e31940858c770226079c6898d1d1a4232e462f94d698cb31940f38c708a270e0c2894c77999604440858d6b21c232fc62f96e2985f342c63981e71ab52e160f484e91a151ece0c481d72ddd144e38186f504de09b419881150f6506262898069031122562e592a4831330bc44a8b7d0c221884665851303122e1427496af19050626617889516fa332c2898c771a7a13a40c4929e98ef30bc2898c77170b2e146394c77912a2df43088621082e332c28984e918ee319464183c92dde07b436d8c711b46323a617cccb0a262df420b88950d3e32f40888c89185e1b6c6438c93253e34846d18d0899272df420b8d5b1b46360a617ccbd1996044c5be8611021630bc8468d971af23324649931a985f2df461791a71242249446888c9192a329c6b78c3123d23442653c0332acd225644a8d4096572e146448c8a95e72bcc59587f1100620246204c93985e324a652c1b51b35325e44689492ab532566528001194d316e32987eb14a1144e44a869f1a4a316c5be86210dbe351464a851316fa32b464b802d2d4215c4b314c9796fa32b494f807b192d32b603d8ca48a2710d45be8621082e332c0038035273a35d42898cdb27d214dc02a84d111c6441c46f8d6f07ba53f262fccbd190d316e69288950d3e332c62f810f0226316a62fcc5f1975316e0408c5a98bf332c62f8cad021a588e0408c70995b042c6654c5f9996317c0858cac98bf332c62f810b010231ea62fcb7d0c22105c596892101022df4665810b01ee317c342839f18e535166bf800700f632ca656c081191532ae0c68202992715f46bc4c6dad9a30bc6bc4895960a225462bcc57192631b464dc2a7054a0a6c1548b852799320e64187070dea31cc2cb83d7251e00bcb318c64992701a4b114c5798ae0204b144895912a2c163108b7c912b2df46a28c9b199601ec44a8d151a55225608987070dea1c246568cab0b2e042c6528c93090a15d423c8895160a071c64b4d45993658d4b238d4316fa34c46448cbd0d3e108469c8d451a0234bc21883d10f02151c2bb96709ab7332c0888d5aac8f58d464d86e4ac6b1b4c69256239a2a352264dc6d12c46326c01a936f199658ce0b680469937349403d8c9aac570f3c22f56238d921b44b158c6d1a2a588ab15cc6d2c533454639562381023522abec51f06b203243f18701093d486690c957cac3b430c0f18e30ac2f01e46dc560980d257341cc4dcfac12373c03b8e94ac1301fc03c8daeac071ddc965534da69a167aafdc3f50cca167a76ecdcb00fe3b72afcc34904b20e6216fc33d05bd57ce0da81d2abd304aca6655e787aa430aaf2c34d0fc557761a688210731575e016910f08f2) (ReplayFast.packedGroup 6 0x330276ed0ef1dba01a4868808301023852877c07700f2385281dc3f500c24f7ca845007840601827f5c735051d3ede27c80ab090115ee55489b90bce2aaa04ec57b21a2027481d807900d23c1a17ec2fd05ea0bdc4f042fd93960bf45284e8f8d3a272c17c8a028d3b0bd417989c685671d1415782b30e86088c34e4c8f87ea0c9403045b580f63b222bdc09d010640ea04ed0ef2cca104cb3385b50002434420383f5002a170c6478c990af64f7c99986d7192238ac0178d2f21c23a3c1d688cb0f7a011c06680d929f6379c13b809d140e021c24080fd1bf93a3e2da90d1000215ec36b85c32cce323c64c93df080e0fd49998e2b005e372c209847108e63a3c73e4d2f880e0fd40fa8d2e9d1f0e8c7398c91080e10141fa83a700360ff49bb85710b1e0ebc96e88c509fe23442a983b9091a3a122bdc57b0226042cb26857b022616d4868811121c21ee41fa893b0222042c089801526161204143804714fe281c0bc8301147515ee2e185b521a2599c6478c990002101c00a83fd0746372c6488e731d1e3edc0eb930b008e036406b8de7005a452423b88c511a251e42d1857b2d423a44368921f0d2d15ee01083a50ae215f42bd8e2b03564e1c49e8a7d13623efe16593069f6f3edc2e185b521a2599c6478c991d1e00841d280150352011c71580d90afa379c4ec89b908ee063c53a8a0f0e6a120a7dbcc8f0b8616d4868966719320e9c00a8fb70b3e011c02587310e4a0364a768de704ce11dc0bf96589f6f005498585932ba646b4025828b0bfe569a647c5b500d243422dac0812cce3edc21885b51cce044c08580f922e63ebc8028481099e150423a8c8b14e209440be8a3a8b6b16d4647811302163efc2a08feb00f64e747564feb88e615642408a70991f16d40408015235a379a2dac0811fd616d4742939d00f6372a2dac0811fd6323c648801507fa01ec6e58cf50b6a01bc74886b11ad13fae00a83fd02263fac03d8f452c6601b27f5c0f92cce044487096571fd53ede1d18e7322d6044c07c810b231e401c0888fb72cae4382b33c3a307aa0f3c8b5487990f2462ab32c3a3002a57bab2ec6112d9a4bd2b2cca71097e29f2b2bc41b01d700b40755653802a542a25fc3a5074612fc2548975295a29b2b28c72b0b2d593623b84731f7d592620f968eac8f129425e8976a6f3113402c84dd26f158f6209841721d5067e0cf8022ac6b00ec01b849aa4e30a84938562980765bfaabdce0b2af6020c0348e469f373e6c9f455bb979a08ec5bb556fa11a07a40f38e56aacf016c26c8c669ddf133c885453b8a8e3bba0a5c53b0295555e2c88e388a67106c26585332991553e21996e099af10cc66b55258d7e4342a7ec41b2991531620d963ca97b35bc917869296cf20b46044b6189ba1a025aecb6116ce2d743f98b58a9631624796547fa1c2077c8685471a8e23c425b3c7f910162d9a5b0cb6116c61fd45ab4567874e159a2b4c5bd0b7e15a43ee844b0d31516e058971b2a414e162ce81f10b2d03060609384a20b086c882527fa4fe549a46cc65310521ee221dc43b11b150963b38723102a1ed2a11c34b02de0e4213dc09704f5506e3b687baa80f1c942cb537b8a8240fa9a4c9fb100627e29a2c81704514c6e02791d705a2069a983d66d03a92376a5e88dca5a317d42b252a5817a0d6428c81550206157244fc2d5069216ac15b80c10a550a5e15f871f0326178c13e8709113e0a5c42580d0a51f02d419c88a2a4f30b240e894231b31365e38d818f04f2508c6cb52258c5e43728fac321247d463616b87568f6709e43d991b2a2e30d1c7ff4fcf900e09341b4435189fa2c2218ec4351f9d03be07783510639456e38f8278a2131c443a6510786320b9a857c23b066e0dba7ffc17925913d5e19b83689b570b3c18f83909b430b1c1b792472645367692791109b2f08bcaab4d958e4a36aa6c8c727181132960c98ca484f70afc13d4d878e3e360e0c98d9a9af30b3c18f83929aeb1d140df82b69ae717fc1ef4d6f8d2606fc34c4d6b9cde16f41d380229ab70cdc0d982c327651ba630b86c90d25161e8b89307214d160e2c186e90b0d162610790ec83bb07748578e3a83bb42bc0ee440b8b12102a6a2c3ff23cd350661c8c3b10062f3269ec5570db6211a69dc3871ead310e1e5936897a7071c9124b698aee18e25b2cc411886200c5e94b4b8d9a50ba5a4c17b2a9d191e3238657081d2d1e14e82a102e203bc0aa45898b122d243f58b468b131fdc3f88b6488172da45a5880316cd0ffe26a840b07fe162269cc3db0a8257b269bc5471eb134c616781aa9a5f33e43324d2986022852690ccf903fe558a68ec0150095345e16091f49a27101c1d383a507fa164c2fa91090e153446396847e9a1356040264d018f261e7c9654cf98f361eb49654ce3919647ac46685290f0e13c431bc3ef0c6d3386397828a81d7021c267847926be231446591cd0f7a47ac075451d8a3a531266dc1b70cf224ca66cc34b02b1333e0d9823503991a8630886a099930f5c9474cc788f20e7c27688f711f622a4464860f268a443a662c0cf098d330612b91fa997f55bc47b4c47a7c2475c0278c47034d32f63dc8c25183932ee41087e0997349e47654cb3864a0e52618cc311c0132b6116905b00f6001c76c4c9b80f63b6264accf502a9324e2a08c8b882a))) (q (ReplayFast.packedGroup 6 0xd2c4d089c329d601cc33c94b09a431ffc4df46c1a1d217ae18385c325021b0469085eb0ca6192cb4a83a700420e8c5598aab13be16e434489bf035227e40c8822f212d5a5636085eb0c96194c0c492810b860c1c20383f5074e008400d83fd07465a542f096e10e861d9c9ba8cf9246e06b4b7f970b8d0e16e2b7fc3f51afa276ab70c189013a270c3fb89a713760e9c1d187450b7a33e456bc29f15ad5a563258189013a0e9c1d18aa70e8a16e42de868719f20a7c1558aaf07261fdc52145eb8d820e8c2e183a725023484b4a85eb0b721a242de8021002a16da2f5c3a3156617842f58aa71ae6297ab4acd210d824a042e1809d13760e9c1d185b90d0e26fc4e087eb138534862e183a7074634842de829f0eb548164e087f1138534862e189370e821b040c492810042284469086530c961c8c67c81a913b626ec5b3818f2e162912690c5c32502027455a8d21156e1fc44788a449a434a0455a87410d8206242e18307002a0ff4b4a8a45252636546048d210dde4814b7f5695813a0e941d18809152a2c3cab8897d14ee129c54496778a2a125aa85cab30bb22a9a360c09d0d7e02742e1967725020c1c1d3801507462ac42de82a7053e0aacb4a8b1f0d8229241cc839319f2550cb475281aa164a04b8a9172acef101c1fe92e72dc145ce8b99676ae2b170cb4a82d7149217444d35281aa16170c20383f5265e4a02b72c5c52dc94a06a8586c10b8e171455d46c186b60c1c04e97150b860e9455d967115561b04b3986591a92352c94057158e960272b88c7432e071d9c9654c078576301ab73ca550b9229d2a85d7030b860e8ca8585cb2dcd542e2e180151372171ca8589beae170bfc85157038b860c1c04e83f5002a0ff4327864b2dd20184b8189c1137e1fac4e186e327321a348fd57038b860e8c1ef9702ae13025c7b957038baa175c5334d7d80c235f47288e4303b23872b7fd1fb27315bde5338a690fd629aab7ad34913d15bce69489c0add30e9c010944f0e4a1672b73c5d707be2972b72c5cb13795b861d183a70b7235c46bd8d810b4a1aa455856c1804224dc0d356bd95661fcc55b56b593ee27e43ff89faad3b101c1fa866504aa59c29c8c3f5074e0e94ae9859d27215a5620383f5244e1d54392865eacef2aec2ea89bcaa8f0f7c53154ab80ee3cb242cc859156948764ef89db0baa267a183c3072cc934a64d38803137d2166559880314891f6e51c8a67100629a2183c22d0dae0c1c69680011a5d0c1e36b809d080e10141fe830705460abc3a0874325ce36043568ac115761f043fa87f71aee2a6c52492af02ee0e52183c3070dae101c1fa9333013a00543ed81f71ca2216432f921d1a520954b5289f71b7a019403c89972a8e381a694cabf2ce22924a908d28a43b005490e967126531804025521d8d5a3994203801507fa095434b88b38bea012a42cc307013a1f6c0fb8e51080e0fd49998e1d045a000436b83a70042006c00a83fd26ea196472e854710b21ab473288b304aa5a94a018ad31b7a0d3403c91fd1c0d22ce7288e1d03ae101c1fe922b116609dc6ec93290d321a6c90e89a70326290a994c405003e1d9c9db932d243a02c4520817b2ced48ae04e92372a421d9cb3948b3813a5a54501485983ae02745548859149222cc55d87f715821d9c9db9237243a2852459d5210e462854965876d2439216614489bd032628523edc3f500c238c2183d329060e101c1fa933300ee01a4772430788320c1c42c8906860f027418383fd07ea08b400083a7080e006c3ed93752456079436b9333116652aca90872325961db4b4e921d0ac2554452054ab813a0c1c1fe83f5045a00041d3840700361f6c9ba922b0ef2079436b96ad0cb2158454f8a9b152626dc40694aaad5b101c1fa83a50cc659ec3b3925ca457151c2a790548fb70c1c11680010dae101c1fa83a50cbe163c92e87db013a005491596711a131804684522b802a011c16a94af055a03823edc09d080a0e9400a83fd074648acb47855f2ce2011ca5694af26e61f6c2954cd5880e101416b8cd507294d0655f8a1505f60c045168a49068e4d02b38d671157e2aec4018a48ad4b00541fe825523f548ae300922b0ead5a3eb528a9f15461ffc54d430780ba1b5c20383f5074a0054b47865f0b1e0c1c02380d909065ab4b59c405003e05b4b8f56ad880a0fd4a8c56a5ad4a2afc4058ac4ad4b20144008aba8613296c534880514c50c1e18388b310b210644834307813a1b5c9db967905ba079418483070f0a09dc872810f1f015a3e1fe83f5045a00041d3840700364dd420c877903ca009c36b9333013a017c42c8857116647ac87285471d023f8407b8f812d1e09dcb4e521d813a0bcc4e48a2d0ff6203451a921d145d5a763bc809d138e0c2c50a96958ff6203450d921d142d5a3e3bc809d04ea2b44144952106161d9cb46d67315821fdc55d568b941a1ff450d567b93c627743f989deace759cc3fd880d158d59e6b3c87fb100e2b22b3ccac10fe22afab3bd1c52b9d59ce52987f3149959c6b368a510ffe2932b36c80d100e2b12b33c80d153d5936a52806ca6830b5c65952dda5ba1ffc403817d14994b76562817d101a2942940d3410ece1a0290fc40507fa5454295518f865e101c1fa80210bea060c94051738b9a17444df50ef8e5e06aa660c01507fa) (q (ReplayFast.packedGroup 6 0x8e40c48ca31a36101c20283a5055e0d341a3877724b9346e11c8ca30bfe0c1c173801507260b540264ca39946346c11c86c9060e0b9c56b97391afa531c5cd4d7d844e16244f989e5032601ec7724bfb84720b9c65186530c96455c1448ca08bd708e40c482e7194600843a08d950bd6194c67c915717f6328633d90848bd70b9c16b8ca3004208e40c487410bd64b2c9c387291b2a1b241838ca12cd62e6c2c489f324562792650c2e70472365420383f5064a199a2f5c23905ce365420383f50cce0b5c3649739060e101400a8ca1061e07fc3bb92832cb650449d1423985ce101c1fa82390cbe163c8c685ea99430b5c2038405252632841c945eb8472101c1fa866505ce0c1c192809d0aff49bcb474239860e02741fa823922ae17ac2bf82a3053633e46be96ac8aff0b9c144973919460c1c12789dd142a08bc0c789f71a16343c2bf45eb8472328c8ab9739049e0b9c16b874105125ce4651830713ba2854117818f13ee342c2bfccf92cd508e61739551060e0b9c1938ad719461964a0c85eb0c42027420383f5074e008400d83fd0746181411c85c128060d24b358d7905360ae4698937518b615fc5578aa90b071fcc555457f874a064c38f8583214e245c426827d012a11d42bf872d0909316e50a8a170fe6286a2bfca7d14f61fcc540423999461964a0c82e7064e5ce4183840707ea0e9c00d83fd003e0e8c1a68767237235e41c98d1b05360b549ba932d0162316c11c8aa9142a25fc2bf8a7a98b7007c05889f313ca25b44f6857f83265c22173d7392502328c04e82e72a5e1b046c18c5b0e8615fc524967104721abc67c865913d21a446bf457f99464a046c18a4d05961ce404e952f18b61b042f583070c42194c32786c914a2290cb9588010e1e2634520958325b641f4a9d8a450ee614540da8563143e28f42bf826b2495560e00a83fd2e6227a26c1c6c105ce54bc1789281194617acac186530c9e17dc5288a43148a06d46c196738656280a6c1c2bd0e36360aac1c74105ce1884b8a86c1080e0fd400a865f0b1e3422a97d7392502328c997c24313950b9eb9c928105ce272c360915721a6076484251578042560a173c30705ce455c100524b867e245405c8298a2af4a04b9c8ca322ae08dc4f45157a4960694203915707ea197c96d9281249606945218ca30bd606343108583148a245c4469383149a0b2ca2852db874e0e8c34491b6a2af492cb9c9281194617ac310809d074e0e8c32c86531486292411c86af22ae27a40c68583122224644948a4523725d0a925c2e7060e008496d865924954b6e04e840707ea008496d81ab1a36193c9979670a5b70b9c183820085cf5ce49408ca305ce4b6a915c1932109455e04e8407074e006c1fe826d2a4259c4b39865924561d0c9bb42e7a502328c2f5830705ce5d1450142e78c9e290c3298a5103fa0ff40c9908d21461b24b9482fb044e287c8ab82e72a5d5d160fe8293802a4f4c02341d5832627920e7c1d50526073aba1d38318b519ee33d818f0322283aba0ca51013a0e941d19671149217cc40287ed148a290452983b52cee28f2b9fca392e761804b38573d879e4462b9dc5ff0bfa1f6a940d2812e730c1c86157378102381ab99d73315921ff4551573390121fc455256ff9012203c562568dadfe2b144078aa2a503092c65151c5894a2a1268dc0211a3535264db88110ffa26f4a1c89c2994747146a487230e825ccc20383f5074e0e9400d83fd003e477c9c19287053625a467c93751346328c23f89a5136202c417980971f3935268e28d490d820e9c1d192812d1a50e48dc8604ae6b09cc53d568d813a5cccb4689be826f018c09b568d8fee270a940d733238a4a0404e864b2d1a47143608621074a1d0c3b38b7d24b95cce94089a684e71cb41395703958e1fc456251c59a924a04360809d134e2704b799205100e20244de89b70d92180c83e953b13561bbc28a9581136612bc4b44d49a5021b04183809d002a0ff44d389a11a9227049028807101226f44db86c9294a5cc26a4c09d060e1b0494089a7238a1d044d087232e6626f43fd823d13863524b815733813a0c1c3609281134e47143a080210312194c3258cf9133e2fec86982ff134547164d089a7002a0ff4b7989bf101e1fdc40689b7138626f48e286c92e6301cc2c44ca38e82101c1fa83a700360ff43b693751945316e526967314a6316c524422986b208a2b97c09d2dfe200c3f894a5158d5cae04e8a51149a1fac4008a53294a2902b94c01507fa27a48fd85899df21624861572193d209444fb571dae36444c1b29048ae370d7c1b0903cae2b2df467c52818d820c1c1d3802107465c54b8d971d03121b24329864b133e26e40d482891346065484b8d0f19f20e4c15585c125015c76b8e89c32e2a02744de87f32e3f55444df571dae365c541838743069a0e4c6958cf8ae37005455e57158d820c1c04e89c12e2a1b24b8d89bf0fd620044e189b7069a1f9428a89b32e3a0b542588968ae3b05f4941571b8d82027418397150d92101c1fa85f70bfa0b5c4dd8667064a0e4cb359293250226844e1867922455c564e0840707ea26f432f87ff100a26fc6d389b69a4326f469089c0adff200c4048a9eadc326044018970973700545cd569593f627f43f589f8a96301b49cc5281937600541fe8349069a) (ReplayFast.packedGroup 6 0x294c5208e8103065cfc2f88a45076a414e51e8515235e13044b84e81813a08e43bc89fd2ce243ac3c08a4d0fd6294c8b78b27148a1754b7942fd813a08e48a783a705fa3284a03809d0472453c0108182994300842fe818285fb027411c84cd229e1de49c189fd149208e417e86b703da5b0217ec09d00420bf4b9f81aa85fb0084ba081aa83f30bf40fc4927a1521e0485344cd8746459c3c09160884b0e941d1967685fb027411c90eb0f0243920fcc1f904721ee41978021065a0bc4650809d034e414c17e8021034e4a4a17ec9df138e267c4ec82c70fee203438a867b0bc2278c4ee8279287222744e28889199d07e66508239013a101400f966d2dfe2b1455190eb0fee2b24ac1812d05c207e40f681ef28b6049409493b713064a9407a41f99382075c0c680212e365c74195831903f2060c50c8a33084a15c4aa983350c72225c49388ad23d6092c88d8e4309de3a0426642e1adfe2a8c0bd945b130504b64f0818d013a2b143fb8ac90e860b1c39c89fd2ce20624b7f8aa304720e9c01083a5138206a40d382410e66165c965921b0b8617c43ae8a3310b209ac19a82fd036a07344418887115a228c45e82e105be0d9cb7a812d0d1a52944cd558384720fd46ca9281a5022782aa6c3a7031e064450c8aad2a871ccc2cf4d95813a2b143fb8ac92dfe2a8c4fe96710472516c4c1817b2a5e36549a4921313360d6405e851902b1365612b8d94aa5f00541fe806d23f61a34a52545b819a302a95dc32b0525328665092bb2822516ca93c32b2a41516ea088a190576286411c9341155a1c7c04e83a5074627040c990a9214e516c16c8b2b14fe1d6ca568a8f094611d4534827d0c0617ec44b8abf156a531e48c86a31251516e1d2945b29631c9c23f545b9306007c53f945b2e114d061d39340a82308e41d38015268a34263928d090b2d4d160109530a5774aec0109383034d4d06392859ea57732844f082392525328611c87b9065a0cbc010872324fe06b49498ca1133d4a4e1fa928180c221a293fc3a72ba6167a909c1612a992c7e0c4879d284927f64fe8b1f1f9705fc605c015008d2e6e55d8ac10fd62afa58fcb9b013a49fc9098b1f18163f2c54d8ac109fa1fbc55f4b1fa4fe484c58f8b9b047202743dc914f157e2a8c3fc8ac89f9727f40b7840507fa49fc909852702f22c7c5cd810f11ae302c54d899712fe29ec50a8ac1012e141c7d44c0b963e49fc4fe810f11ae044c9098239013a302c7e5527f973627f40bc8b1f04720274b4787b909fa49fc22e8a9f12f212f4538527f95362aec25a8a7aa4272c7c11c942505ae0fd45cd809d080a2ba427f914f231b2afc8c1c45d1545302e58f83fd1736101c34c869322ae08e404e802107460b5c2f983930356095443489d70ff2278a58fc9fd07060c94605801507fa05bca5849fd973659942e1823913fa460c58f918d2d4a07cc6bc518d93ba0c848c64b1fa3062e6c11c83f5163e460c5cd89fd04aa27dcb5283f5242649fc49d928105ae5484a939341132e019478b52819736460c9098abf013a005455d87eb15820d34977527f93fa5a94b3285c31af1492e01082d7270d484e4fe96a52cca170c6bc82390f72460c5cd89fd04aa27dcb52809d020e4c5c93f8a9b132e153caa650ef80421cac87751f1864647c28c6cc8f2ba621a643490eaa307027435c823921d5455e20383fd19fb0d2467e4fcb8d721ab48c14fc98c5a2762731c0ff0202040c1ca9527068e573a4fed509173608e404e8407074e00541fe83a31cc60e641558349069a0d2c34c80730b1217044fb89fd13ea19c489186bb2305398e1cb8b9b0472027401082d72a060ca464781dd1b1327846bfc9df0ffe27725cdcb9b17f62e6cb328d7f2a122e6c6c482392cca346c6bf8397013a360c4ef832913c21fac4f18d958d1a1b826c4c01507fa47ec5cd9665273235fe2e1801507fa09648fd8d79802a012c1e3959f284d346eb32801524ed2fee1fa8c8f00c2096c1cb4b9bacca08e468d82d70bee2e6c12d8bfb191e4a4cb3594eb0dc12fee5cd82391a36096c10380212cca17f49094b9bacca346c301874103122e6c1bb958e973708e4b328d1b0e82180c6bc8c0b0042513c2fb82d717f64a4cb358b9b138a53ac2c44d7983120dd4ac74d1b847243ac04e8d791816346c6bf4d83ac3a43aa6bfcd79181608e404e8d7f1736078c12c83492cd60b3cae98bfb13be275c3fa8d830d1a278a6bfcd791816599411c809d002a35fc36883770bd6277c6c1954313ad360e3fa880113c64d144f04d7f9af2302c9cc4d798472096c1928d790f72044c1034d79864a096c0c496650472027401083a50dc205f46be8743069a0e4c6bc82a105aa081c0858113040606ac2c992cb090a1f6457f4d1b87060c94194817d2c3a277c4f0880113ad328e28c8ab897f73f2c7e44b27874e0e8cb854b1f80c217ac4ee46c18102398a2f5ce31164e434a2bdc9c114d22ab495d8a18860f2aa431a8abe85cf2c7c2bd42398d8208e465182e72e72323c9d1423997f617ac11c86c905ce0c1c68d8b9b06923624afc4d1b813a346c0f18d7d9afa35fc55287eb154535fe3fa8801159135f65628ac70fde2a7a0f1c01507fa078a68dc0152822596a651cbfb0bd608e436482e7060e027465182cf072659ac1a68b9b0b125a52651c2e717f6)))) (q (q (ReplayFast.packedGroup 6 0x21644aa81831556172c8a54955874e564a170c927013a0bf44fe823903f201f42b996f32d1a59c41498ac5025a1fdc19581a505c22b24556971d2a5e17840f79260924f027403e82fd047207e42b989fd2ce20a4c01085c3124e1ccc14281a912aa0b84b8e81ef198235e24aac09d00fa0bf44fe823903f215ccb38968d0526249c14286ef2de643ac40187832e0641f4a97824b26923c5c88980650da22552493c5c30472027417e89fd03f201f42b9967121d60a4c0c683a7074a5bcc1618927034a17c4096885910061dec0da970313be486c1208a2f039a220c45691c692ab5cbc4cc4927804200540c18a4f008d21a6a988607874e1c942fe85968b0b181c40887fb15490bf6a08829383f20bf4149952102362302149c2fd00fa07e411c809d07ea0a4c401857325764a022b9c09d09f60cb42c2429385fa07e411c85730525161639792430bc515ce08e832b10d2277a149c29305fb01f40fc89fd0472027417e85730b0a59c4b4690eb124e2b1450b97030f0654bc4aa90a303265bca4aac115023a34a40c990192b663872493c57305fa15c42c281f9013a01f4b4684f90e6e27f41d383a510061fdc50c8ac9243628cc17989271b2a0cc2493d0a3032627022c2c57300fa07e404e84fb0b0a245e3da966715351ed6408880f1575161604e807d0ae607e427d85e30e8613f417e83a7074a06243ce8703101e285c3da81930b091ed62f190a306c20bcc80c8a2f01fa46fa381ca71153e12f425289792a2a2a122f1c5e3154a1fdc54f45e3901e1ff45634585936e203c4df457380fa07e411c809d0ae613ec2c285e3284a18ce4db87fd1385181e56087fd1535178e3a081f9074e0e943ce829b23bd16162b9872303f213ec17e857100fa08e404e85850e06342c3da832f0cf516163918741074e0e943ce92cb284a1db4b45819321460bcc513857b8ffa28d22b9c2fd0ae201f44fe809d0ae6286415d871f0c6629a44e0857b0326178c30385f7156a06d42b18585122e2134446827906be0732303c3a31382064c2b883a72cf22afc303824d2372099484b4633938201f415d8239013a064c8548633211a180c2fd8abf156a093435192f88c67027435984cd157d15ce17e807d03f208e404e86331a3615ca35bc4cd009515ce38b8809100e59e450a8a9b084a09a4180819309f22a2c8548d0d2146301c53d84610ef6045444b889d109e4064444857306ca073a319c07d013a201c4de807d013a20240fc89b7240a13e42668425136226ac25189b285fb01f40fc8239013a0bf4313c3a709f6161cb4986099526203c5554587874e0e943a09341152620443fe8aa9163e2aba17ec07d013a0bf4556880710062aa455584cd08c62972266c3a30967180c1ef4463802a4f5a17ec9fd0472027400a93412ce253b4025407d93fa08e404e83a705fa01f42cf859b26821cac398973f099a293203ec9fd134e27f4521807d14a208e423190eb03120bf40fc83a7074a161c19784b30f3a19ec687458785fa27f403e8a5103f213ec52085872456280a2c3c9fd0472027439795210f6a29343b387f514a501f611c846321d60bf40fc89fd013a1e0c2c38a4d1002290427c8a3b134e01f4851819314064f4c25e89708b0f27f411c846321d602743c182fd03f2269c03e90a32a42064c501407da1d618d44e58115023a4a9480c8e1d00ea3b94660807d212d118e17e81f913fa08e404e8a4908c62944b38862d2152269c0c981911406549c4e54463874e0e9427d8a410ff2202c5298a4d0e865094695879c85fb008417e818308c512ce196832b14a218d44e5446393fa0bf4521818d12ce07e411c809d073a0e8c2598a510e2e161c87587830ef6189c31991451ab2357435b8a4d1002290427c8a3b134e17848a58463148a17e425c8a3888c71a7c2d185630c1216141e38911109e10c4231940c8f1f00840d546b785fa4d122c3c9fd05fa02749a2967089670bf40fc89fd0472027427d84fd148228ec2598a490ff2202c5299425149912ce4fe8021096612d4b6f8a4c896727f425984b5149912ce30184b314710bf60fc89fd047202741d382fd0b0e13ec39587b51482165c3b38a530ff21fd452485fd1499161e4fe8239013a0e9c00a85871a1259c22c3c9fd14a208e404e83a5074643ac3c191450b0e5cfc2fe85f1149a29143f58801076a294c8298a408b0f29448758783074e452c2cb87250e96293217ec18d03f2139c4fe8239013a0bc417e832f06560c640f68a511406287c4d3871b0ec20af413c884d12aa1e3c35b86e514a2161cb9f46b793fa08e404e83a314921adc35d973f2e82446217ec1f913fa08e404e83a70746272c17e8a512ba60a142cb973f0b0e2924ba0863122cd161e6508a4d1002290427c84cd897228ea17ec32d2ba507e64fe8239004207e417e8a510f720cb419781a713fa0bf452882390f720cbc94989ca85fb27f411c809d05fa13342cd8a430b0e1e0487544cd813a08e417e8927229e27f426693411486269c0c9819124b13a062128a3c899b027411c82fd124e13348a789fd013a29344008a410fd6294c11c87792ce243ac69492a514865cfc2f88e8114894a9631a819324b359cc4e54e81878e27f411c83a50746168c1da8609147a15b492c42fd813a08e4266914f0ef227f401083a505fa2934b3887eb1002) (q (ReplayFast.packedGroup 6 0x290c11ac3a9147104de03e809d06b604dc3df87f10f1e0a4cb3c84cd114e22c45348a7f07522ab209bc35b013a04dc56482c52ce22b1417e8aad046a170c2e38b2710b108d609b8ac9013a0b14b46835b158a0b1c17e8aad084a2a3cb3883a5046a1a3426096f5123a223425884a5130629fc49e96f31432064c6674235826e2b2404e82c52d1a0d6c56282c705fa2ab42fe87db084a2a3cb3883a507464f9451984b1094a0f7c4c18a7f0bf224f442c96f3046a28622fecac500fa0ea42568a7e898359c4335868d0d0e5bd442c81b7126512b61d184c1130612b430e8a8e85fb0bf468e45f38be22c9a17ec2c5013a0d6cb3883a31ae50b1609b8ac9013a0e9c1d283a3058a1c942f988b11382486c55a82fd157e0b0c12681b514661cf42e884252b0209ac19a8a8f130602dc9d942c5826e01f404e8aad058a0bf455f88a714fe1c741d48a692ca6170c2fd89c127062ad4161824d036a28642b18193039a507ca638882858b04dc56485a9156a2ab403e83a7074a17f430189c114d20ea453f872724360b1451945fd826e2b242d48ab5126e28645568021138206ac44a45a98bee2c9a257c6032ae10b165958983058a08d49c18a18846b172c0da82f31b0d057e39384af126d04de04e83a70746202409b815f046a5ccc17e91b920fa22c454a86ef0ee62a4c51389b718360bdc16181b50b96180c52d89fd1b0e2834257c2d3015e0a2c650828c846b057c09b807d114e08d42d484cd25b617f4212907d0dde1d743b995810ef624544ba84af14d924561d4897b094e2a1a3bdc9ab14aa29744b98a571442297c16181b50e3202dc39f846104d60cd48ec45a9846a027440383a7074659e453d8aa9084a46e438c8a8b15621cfc23096e50ac626f49c18a1504d2064c6038897113a213c48a877b0b0108d604e88070e4a5604458967914f625fc21284a71515057e09b809d00fa057c2d488a7046a59e426688b10bf908d604e880700fa101c1fe83a3084a328ca528b1f0dde1d74ac08d0b046a17cc45886969a170ff4b2984cd0bf655b211ac66b046a298c4d58a5514ba295c51086870e321184135891314bd08d649386871a1a0ea44f989b9154e25ec5438a29046a1cf42eb8d0a9a1b27b44d88a7712ea5b9c5368a23046a1cf4685c0b71a1917f65358aaf07522a022d4c09d10120e8cb9989f12afa2a1404e82fd2e6626dc60d82c3036608d42e185f70bfa180c54a8a9314b60ed42d4891d111a074a0afc137013a20240af973305fa27c44c989b71a1e306e6858a93116322c460d4d0f846a027417e9733074e0e942e185f70c062a5452d873d13fa2cac3938979243602d45138d0d84d6356a685c571136e008449b8b270356283444a8a9482bf342c0af4c1b8bfa5ba20afc137013a201c1d383a52cf227dc4cb8425066e2a2c39f80b918362aa439289bd2b02486c16181b3046a25fc516815f04d60bdc94792209837027440389bd27060b0c0d98a150326306a685cd1b026d22c63278606914f0e9427c94b090fb0c649db4137813a200c1ad801507fa59c414988b1133204dc517877320fa01cc1ad96f505260d4c3b993b705de03ec9094137916202741ad880305ee04dcb70887d05865bca43ec09d1a1a09ac1ad89992ce2342c43e89df04ae00541fe806d044d21f604e82932d1a54ec28a8a8d01720d6c1d183a72372216443e83392de606d412088a7117a05841b34d0bad1a05ec4cc835b002a0ff46854d0dad1a05ec4cc829306b659c400a83fd0d1a342eb7a8073242504de135835b013a200cb46829310fa22c44cc83392ce20b1405a8137114e3424343868d10b206dcb7a4d09836202741d383a30b8221640da96f290fb0274b3883a707461cf439f8859151a1a1c2e0851505561f9209bc09d100622c44cc80b502be0b1417b833905260d6cb38887d117a0d9c1168d090d1a54ec1138501026d34261ad823b2de922c604e82932d1a0d6cb38880307460d640b8972f19461464abe94350d1a28bc546885918665bd45b5826b05ee06dc6848981058a02dc45388b12a7a038ca9781529a1302741ad96712d1a0a4c28c8359017a54bc0ac4b1f86b255aa4fec07d013a0bf453885fd12cf0ea4549492795520ea453d48ad8e6a12123c7d73314a629443f78a408d77161452987f91491178e393848285fb0bf455f881115450bf6403880915350b862f192c685bf01dc7214293ae06200c3fb8ac884731cb41d2847e83f312944b89515147904b635d800080fb27f411c809d03f201f414982fd05c204b416f84fb0bc61d0c3b388ad153e1e3c3da48ad813a08e44fe81f900fa0a4c17e82e1025a0b7c27d85e30ece1d0c407880d15361e3e0c490ef25950b7e2e1818d004259c4b4690eb09f25bcc0d582c32e7617c442c81b505be200c25c8a7e85bf285c53e8ac50e321e0c6cd412d85c20bf4149818d00fa07e44fe8239013a0e9c3c785970dde1cacb3890eb025a285c56297030f061dec603907d112e4d2445682df145e4edc1a9810905dd04b611c809d05fa27f43c783a70b2e1cacb3890eb00fa5a34b3692030ae20a4c1d188030fee04b453f8ac903ae2c9c31c96f32a5e216449085d511a2459479484b9094a0ee23c7c2e10f1e0a4a170c2fd052601f40fc89fd0472027401085732ce243acb79892705c2200c3c19703164e) (ReplayFast.packedGroup 6 0x1cc14b816f2bba08b4000834d0e82101c20283a507fa0e8c04b88f1295a1d5c2fd86ef2bca1f842918697017a56c204bc23505ae2ba405a809d00e60a5c0b7834d072a025c1908a0d100a285204bc275016a08d416b809d00e60a5c0b795dd0e820d341ca822d000234bc20283f5003e13fc05882fd14e225e454d809709461e0465982cd2ba64d047bc81951525128e7dd862d0d662a4c3008fb885fb201415fca7b096e25fa14bc235002a48c40254293836606d44fa423580e604dc03e809d074e0e94529823514060bf41498a41100a292445885a9067e290c5228971057e0a5c1d485c914761c9c90d8a1f134e0bec0da8d86852f04dc17e809d052629044028a49067e25c411a840507ea28e425784ff02ce0a5a149c2fd026e08d4501871b013a0a4c52484a31472594c30085c30bf6269c5218a45057a064c0da862d0ac6507c35785a6894704dc0398a53084a28f445384a314750a4e4538a3b052601f217ec09d026e02d4526880114820bf42af430d826a3f3217ec137013a29344008a4100e6294c05a8515147a129451d84f90ac108d609b809d270629344008a41026e01cc529815f1476293421284a51479057e1d280af09f222b205ac13704fa02d404e82fd1482201452488b1148601f4186893702be180c11a8a3a861b04dc05a827d013a0bf4520880514920cfc0ae8a03061a0a5a19fc8b1148601f416c8b2b14760ea451c86030eb50a5e501809d100a29244b88297096e28ea14bc8b114860e9439384af090a28e404a8297134d0c3609b827d016a027417e8a41100a29244588a430e2e01cc52985a9148a10141fa84ff022a03f459584af237e25c451c8a1f057e269c2eb82fb19490bf6039813704fa294c05a8425147a229c51d817b094e25c2166c9d7100a277213ec0152a8905be5608805154902d604e827d100202d4a2d817d02f225e205ac09d04fa200409b8a4102e204dc13e809d1002290417e8971061a287c13582cd00e6294c0b7822d0e72263405a833f0982342419f80b504d60b341168739053222244d382cd0e96074a260d6710cd61a3434396f510b20194341430d80e604dc5298ab90a2a0c3217ec09d04fa200409b817b148105be09b816f013a09f44008a4102f625c404e8801026e290403982fd14a50c362588a3c85fb12c4740416f813a09f4400801507fa3f2c6be968f02de264c036924513e2019477a8237136d0b16273848484fb0054023813702f22932039c137013a1efc13e8d7d058a2e6c03987eb149a0bf40be809d0fd6285c26684c10619133638d822d04b609644ef89f9137e0c140d982bd031e09e444e8889039513061888396861b02743f5830d072e0c9404e87eb145e0c349388a1705f60d0438d82690ebe1cec1d283a313be13344fc834925b657e4559829f05720b542608225137e260444b866b036a49f43e588a30a0202dc24f8a8c899b02743f5830d13be285c01089bf034e08bc94244c1857209e40c789be861b285c010801507fa096c12c89df034e47ec5fd89bf031e404caa48e1685fb09f409b809d00e61fac52687bf058a2e6c0c48d7d004205f417e8a2f06424d9c93784b904b61ccc4ef8bfb2ac606a462442fd859e0d1c186839480e7027413e87bf1afa04dc528817d013a09f43df82c5173635f409b8a5105fa0b3c1fa801507fa57e4190890924de01cc12d806125ad12e62038405055e0d1cb0144ad98160ed61d2893c85fb59944e082fd14fe09f45628a190e2a0b0409b8a51013a1efc1628b9b0b860ed45568193095a17e455a856328a2220c44289191206336c494858113f619ac31082590dc112b656284ad2ded1186444878c876b0bf453f827d013a1efc6be83a50e6213e423f42fd84fa2b1404e87bf058a2e6c03e801507460bf41da8d7300950ed64e08a1900422ab40d583a90bc2064c53485f921190bf604e827d0f7e0b145cd807d07460bf46b996f704fa12e456242fd956a27040da8ac50baa28641608aad08ee1c22162c7f30fda2b1213ec07d013a0b1417e83b5114e11849c184c114321c844788da70b862ab41d4827d14d1130604e82fd076a229c23087190fda0b1403e88f11b4e170c4938a6304fb17ec13e446194fe1fb453d427d80fa02742308aad157e28644e08ab5057a064c3388929123611dc44c827c88c31cec3f6875f142a2aa44de8ab104d20af40c98563036a1304a8a8a8b08c2213c44b891104f21e0c2c044c1942a49e44bf43b5876a1fb43f78a9a876b2afc3fc8aa285fb0b1491888b105fa2ab416282d700fa29a41d48ae914fd0bf6458809d0fde0bf454988a7099a29d452e83b52a2a128c54343b5899a17f217ec2c5246202743f782c505ae0bf426083b515d229c21dac2c505ae1efc01083a3114e4e0c50385fd02fe2c3cafc9515270e17dca7589ed136229b453b867903260ed485845fd802a0132260ca5b114e295217ec09d0fde0b1416b873b00fa0e941d183a914b623c42e185f714be26ac0da9383140a09a415e819305fa295c24d9515259a02cc4b9898f1b320d148ea42fd83260af40da809d0fde01f41d48a5b0e2e1d7c23082fd109a22342538279039a25cc178822d29350bf62b1873b123a1bac66d826904d627ac5028a2104b20c34b3542c58f7e04dc03e809d14a21e3c3f688a7149228ec149c8b1099a))) (q (ReplayFast.packedGroup 6 0x28cc55181b5066a05a4a2244ad9072460a230c259158a008414c952303550a6612c8ac5080e0fd41d38725053211849c28597279e5b02230c259158a0cf600a9328853309645628725074e0054994859c84b3270411682cb0bc209643f4829913f606cc19e8abf04ca09842f3838507164fd450c924f1b510cf63f4822d074e0e8c36986d90db615942cb859b156a1c340c685d51646556a14cc2590bc2008414c86d904ae1b6c4aa81a70b350a6612c89c105961d2411683a707462afc2f3833d04aa20fc8dc8ab5036a493c4e08abf0bce1fa416580150e9a17a43898a19053229fa19ec9c1157e179c12c87e90bc20b2c116840707ea0e9c4f08665067a1184afd870d260d118612c89c107ea101c33289e1067a2afc2f387e9059608b4ae984ad14fe1c4c9834299876a011a12cc5e10e92027409b807314a22b241a6829904b20954b47969d08c24d9cae94461880e0e9c2b695fb24021cc454784a514fd0cf60c6954c853304dc528807315920d343a185e113820b2c39c822d074e008400a89fb016a06cc9f287e114661bbc135833d05324d3412d85f3031a574c0e18ab51b16175405988a104290a664fd8073159202d49f28a33067a09ac09b8a51069a1f944e081b3013a0b2c39c87492d1e2afca5285150bce266c54780b908c20a622f0c7490bc2027403e8137016a01cc5288ac9069a1f9435d825b2d1e145454784b1094a260c7db8a7e8d772704556840707ea00841d189e100c206a433381911c2e421c59d908e8bc3270435d89fb03662ab42f086f48d77270455685e10e9208b41d383a30d761fa4aae894712621c240d881b5156a170496d91b90cd62afc41f86c704aa18bc4f04709955a27043a485e10d761bd63f4955d128e2224165822d03a51aee55689c1074e00841d1813700e62944564825904aa46e430289e10352572235bc3cb20cd128e15484a289730d3425c46b38a5a1aea357c72524fd12fe25a84be8d53105469c468d8da61bd2341c1f52a3919ee21595728c6b0c0c5bd42358ff608d230ec18919d105be1ea816e81b7033c06d461380524cf20b9c7ef29e102ee16a8172814b02ec05245fd90664c5a2fbc21f19a1177e3918b668a3b11a428e40978ef2025a2ebd5fd0c2517267768bd481d3015407445a988364c9a2d3c4172d95009601294608b0300b446a44f9805e2bea257c41b28b900fe20b8da2807b00fc01e44a385425b72184c42128d50b36b7d92e2846b1a7c62a419d884642920bbc3db2ba905be20996e280070f54001410988422cb206dc02d2cc102de63f80da816b025c00a813714a202d455f840707ea00841fe83a3016e199432f82550d2e116c53485b70bbd02de04b810913f600548d580b7026e29440398ac900fa02d455f834d013a1ae422d970d02de323c0be92ee82df371ca0080651c2205dc4cd4109802a46ac04b80b7026e29440398ac900fa08b400080b5157e1d0c04e83f504aa018435c845b2e1a5004708817f2d9102de05a8097231902d63689664812f08d404e8097016e35f43a180b52d1e302c16a9283031213345fd92d6816f08d405a80b718160b542af810904b64a0ca7f834b243d042605b8235016a302c16a95f91a3a0e8c00a802107be17e40e18bfb0b8658242b0855f1ae60e94a568189078e01cc03e809d0352558c1848743069a4a0c28c94af056e1b4464c82f1021206743f086ef051a05bc166857d09810c2655789e30c6a1304a4642b983262aba05bc09d016e1ffc03980970612516c4bf8425151612947db8a7a816f08d404e8073012e0c241a680b509465ad405b8399053e12bc1d383a30b8645cc2de8ab2816f08b4000809d012e08d40398309069a1d0c05a8015016e34bc97740b7845a027404b84a32d6a01cc1848425151a1cfc55d8235069a02d41fa84f9191e01846599367295e0ae46908a17130221f40d98269016e28bc17d833d21ba228c35993b089f334741e3807d002a128c1fe91fb2e1a025c04e96b5157601cc1848235080e0e9c1d184f90b861acc3548dc71d1a019434b89990b7a1464158836c89f334741e3807d002a128c1fe91fb012e2aec04e80b50d721302251c0971576027403983091a3a0f1c11a80b500fa0fd41d3801507fa0e8c8dc8ab309460954b4e91731afe018431884c123565932266c01507fa0b5490644c19932552a251c097046a02740398309069a02d41cc82cf142e1c6c1d183a723722acc69081b522e60ae41cb82f11b36063c25144af812e08d404e807306120d3405a8399059e285c69082b9072e0bc46cb84a3aa123622184cac70ffe2b0204bc0150d6e08d416b8741016a01cc1d383a3012e33541ca82a505560d341a3915725964e0c50d8a350b821c3439282fb052d025e04b823505ae02d4039807d013a101c20283f507fa007c1788d1d078e594c2fd860127061d5c925865f0e1a1bbc14b834d2bba2c7c65d8697254e0954b868c8f2e4e0b3417ec67b1372268c0ca899e859b389c6ff8deb083a1e044368e210236374214bcac113862adc5578a1b0c5a0af40c987b282df27cc4dc89d9141e0af46cb4097812e05bc59585fc82df027414b8097061202d411a82d700e605bcaee8741069a0e5411680011a5e0084166934103da538cae9872523e90b3603e809d124e20144b38a70812f02d411a82d7013a) (q (ReplayFast.packedGroup 6 0x25e425f89808bbb1c9c4bb85dd12e91c9e39385dd095629c2393ca85096e29b224dc405074a0ff41d18497093603242934721874a0e8c064849e8e3310141fe813b0a4d19ce5638503153d182e38d870f142d177625384a112f115b66478ffe82cf15b40b28167148115b64b8816912f1142e80f82268a0b2b148848aac899b0b1c1b788bd12861d343878711155912b6923836e86db0e8c88c857d22590d161e48f08826f04dc04b8a5080e7025c0398ac8860f117454a40b9817227847e489dc81730c1c318862f155902d6335943a8167302c05a80970bba0e3c1c284ad2cca1b6c2e187e9045a10141fe951501661d0441c88210a42000426680bd01722a945428993068a142ca9b90d912ba221c04b8839070a08b40e7818d2a42283415e830503a6275c0d9825513e102e605c836c817b02f466c436d88ba265a05cc1631d92019468e83c72b3e11741fa8a8b13ee141412a80611c1902ce05a80972cca1b6c059951501720db4260c45d153d0db611680b52cca170c04b86db095a5454059883d017217743a18001099a1c9c0d981b506da27c425489ee86db02d404b85dd071e599436d85c3080e0fd41d383a304aa46e4030866513b6182c6bc8631078e130205cca9b151612a455d40b3aa2a177425680b5012e599436d85c30fd208b4413806901662aec560871905961c3caad875f017a24fc4a3836d24fa222428081d3052a1f1a059c0b52cca12b42ee8069012e0e3c2e1801500960f1cacf882706f20e2c1c286db045a101c1fa8021016656bc05e815106da03fc2a88d791b1a55ec3c384c10cbe19942fa8255038619ca059c0b52cca12b42ee8097104e54542e187e9045a02cc15881b127fa1c9c5468ac71332285c39f875f01720d142858269057a534a059c0b52cca12b42ee8069012e0e3c2e1801500960f1cacf88270db608b420383f507fa02cc6bc867304aa199426086310c5a1a942b689d88ce7101c1d383fd07461a642e082930e4e51bc4fc8673156502ceb3280b5095a177404b838f2a2a10141fe88270a56156c11683850db6170c20383f5074e0e8c49d80610232041c9e98fb704aa46ec65786990166170461982930e421c9c4fc8999142e28bc54e82bd1156257a393c2cb1b391c865638a91094a2a0238ec673156d1c6604b87e915162aec56089970e1e556c3af83450a16334c49f4709831a18842cf46f5945e304450b45dd816a025cb3286db04ca12b42e187e9045a0e9c1d185dd107e46e43848a4915762ac4161870f0dea556a384c5dd2cca02d404b86db07460e9c132883f2372099c25685c3045a1c2443e86a385861aec45e86a30e32367451746a385861a8a38cc2c3052a06d47e782f714551c265268a450596444437ac1b5249d1aee4a188872222074c0da8ab28d470cd417b8fce8bbb0054025822d016a025c3f496650db612b413382650bba207c3a08001074e0e943a7870b080e10143bb85f3069e1d742e183f5002a0ff41d186010bf601a4023865f0d2608aca8a82b103621a8c5228a3d14a6290c33887170c5a34fc489848b23291a8e1338097103e1a8c19d8339220e2672351c22d0586074c44388bd012e1fa401094471f9e057417896eb195e03fc1048a4f035517ce2e18a4915820cec68e85fb156206d4a238161220e265a2eec0b5012e59943a786db04ca12b42e187e9045a0e9c1d283a3108646e490d85dd1562292454d8a2d036a05a42f0c335288d17761d380b5012e59943a783a50db6210c90d84ad045a116c22e8a5b1482289c30082c3066a1e445494565866a0bdc1b444adacca02d404b840707ea00540348047095a15944d3817b0bba4f7c9998cf70bc236322eec565134e02d404b96650db6099c25680150096011c2f98097002a011ca8a89b302f63edc2ee89b1103e12944df45f3aa2a26cc04b86db137a0fd449d81f31f6e4f4c4d889a30602437431684a5137218044df45e1a7a60c044d14565895a0054b328047016a025c36d89bd0b860e3c41c8827137e270c2b285dd012e0e143f483f5127601849e98255134626842f489571539177603480150b86012c1e3959f012e1b6c4de840707fa35e4260862d0d4a26e42b6d2f128dd159605a84ad012e209c4e180692cca00542e1804b078e0e3cacf86db137a101c1fa83fd27be197c2fa89bb0d2619c4a3744adacca02d404b86db137a0b4e22e89b68533268c18089a682b3537c0ac425980ee3c9205ac3a70746270414c8aad05a612b412c908d0b96177455a8abf0b721b4c05a4259895a0a645568259158a27040c99523143112b62e182d305322ab412c8ac51382101c1fa84ad13c2018433381911a3a0f1c3018abf0c5e42a46f48e26895b0b4c14c8aad04b22b144e084ad03261592256c2d305322ab412c8ac5138234742568565aa4e2862256c22d08c2220c44288871232240c45e871f045a0e9c1d286030bf62afc55a9561236624a44fd86a30ce2095404e8ac914a21d3c90d892d146511862e181ce85a70a6412c8ac5004206ac169872908c21d5c36d8259158a008414c81ab0e520b4c4e0818d0352598c0f6828b08c21d5c2e18741074e0e9438583f5127608b42038405002a0ff455f84ad14a209942b28ac90eee32bc22d95e114d217ec55a86930ce200548d6959f28dd15963f483a7074646e49db881f156a) (ReplayFast.packedGroup 6 0x2cc1d38d17154202540c68295191e0b3412787890ada25a413d89b1058a4374230862b13710b1604b87e9080e0fd41d286210cbe163c1628370859b02d414b80b32cca170c3d98269042a0a5400a89bd046e27dc2b68046852b025c3f482991542063414a82cd137a090c10089dc859b025c3f48aa1031a09241278201133d0a664d1824f14290a5604b87e91542063420383f5064a19940ee899f049e277210ac9bf049e2aea05dd3b7220e01b49dc8d6f044d02d638f966504d202cc00a80b51382268c4df860b042a02ec17882fb0fd902ee4e08097137a15c40598d250b860e948608c8f070e02ec81e8cef1c060a543ae876124ba2694822830f0c62267a14ac7ff1a2e0b043a6894112161e2c989863124cd02ee4de89c10ffe170c68b8095012e02cc86080bb104e270c3af93130c620c944cf40bb802a26dc0b180470176261a10ad6650b8609a405a89bf137a27043ff89a30582182c3a689492466025c0598d250e7620fc4238299134e47bc1488f57125a0ce40b289a1134a261c4b48c0d0a322d1c2d540b5842a1c7cb3285c304d202cc23180b515762b1450b8a67031e17d44ef8295149a0c0486083190d450a5613480b52cca1c7c2318a670bea2acc56280970fd2285c15e8abb0b8602cc203801507fa0e8c14a8ac70d261d7c338912f0d76257402387c32a2a1234546429584d202d456280971576209c26040b5acca170c05982690e3e10942bf860b2ab62524919894711120b2c00a81d3052a06d405a804b0bea29145088ab106023f3a05ad6650b860b2c05982690e3e118c212857f0c16556c4a3888903a606c4183893f24fa027420383fd104e02d42fa86930527142c14940b5852a06c41d18a6b016a0b323f7c0071e290c1eb3280b304d21c7c212857f0c16170caad894711120b2c00a81d3116606d4183457f816609a4b32871f08c6109416585c3157e28645348da90bea12c64a38ab5111257ca212c7e92ce25a3c04b8073069a109454784b90962260a25cc17f23b5085638f96650b8609a405984b913822afc50c8ac508c629a42fa8ab5036a0854442888d11322524aa985e905e21fa4b38968f25ba0e5a25cd6650b8609a404b860b0fd215fc04b87e92cca170c13480b3002a12e44df8aa105e20bec14c87ed934a0d1c30044b9812e1fa4134860b09721c7cb3285c308c63efc15e80970fd2170c55d8a670bea2acc0da81cd110a223444c893504f21b1c17882fb0ce228bc9db8ac68fc3001c72144b98e3e02cc69296650b8609a400a804b097201f46a590970fd2344c9c987e08973118c05984b92182188413480070fda3b8403b8e19191e047408b8105026e211c29687ca8fdb107400a871f0ae2118c05984b92182012cb32826907ea00840d3950103ae4c843f683252ce11fb66378d250b8602743f08d130fb71a94727457f93463efc50b44b985e209a4059857f0c421c7c0598d252cca170c13480150fd21f6c2c980470972073c44689490fda28642f48ac48fdb0bc43058fbf142e0bec1808a2f22e2293225cc2f1053212e47ff47e1937a2afc50a8abb0c160af498347db85e202cc1fa9097000e3b8403b90071c311c7e059840707ea008432f81ab0e3e080c059871f04d2599430285a30c1a0f1c01081ab080e0fd432f83a7002a0ff41d18325026e20fc42391b90a5a47ec8c7811d022e04143e587db1fe23fbc7fc8eb32d7647a23edd0c71efa3d6486147cba12e3f4c84d8f591ee11c7e01081ab080e0fd432f871e8f6727041278abe8f13093c11f89a085330a644e0474f93f2293490989988e3745cc4dd8ab10bce2aca300cfff008d15fe04e857f026d09a6134833d8e4a005402580470c022bd2134c26905e202cc20383f50042197c0d5833d0e36082c38fc0b905fa427a38dc0b3004206ac20383f50cbe09a4178900688c311840c98a150c5a2862230c9c10c5a26f219ec0210356101c1fa865f04d20bc40598203004206ac20383f50cbe018405c82fd0102389a134c33d04d10b4e203801b002a0ff400f83a31ade35ac3494297852e26f41258a48852f093c12889a684d300541d1804b07be170c30084610bf60a5c1348097049e09444d3883905a509a600a804b07460f7c2e1860108c217ec1348297937a2aa450a8ab103261c5c0da905e84d3005402583a307be180423080970e9e1d041d383a501663494385875d0fd2101c1fa865f0bf6011ca8a8297134626ec4d989b904d21c6c39e85630c5a44b43c4848b129d0a5e00a804b07460f7c3008461012e02cc20383f50cbe17ec2e183fd08ba1c7c5088a0f141a1c5c316881f052e1a4c33891428e3f1c7c38d82bd012e2a9c54981b5103e20e40e982971486221c19d88bd1f9d1c7e0c9862d213d11864e08abf14322ab412782bd0e3e064c5d28460867b5994010833d03551e464ee830514291e3e4e38aa113bd174e2e185d32a8d142e00a83fd0a1515b61a4856c8f1b0e9caa1477b874e0e941368bba8ee74374813948b25bd1cee3a08743107d17162e2873b15751d5e555897b09622a1a39dc5c51562171c55445c5aa1617142e68aaa8e73001c9c991208e6701e482340759e2a411c03a8e4e88b31ccc54d845914c51cce22d845d14b51cc6b90823b047e2922183c30715611c9e52089f12426264a25fd659097e12f425b8a9e897f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc14c82c50596179c395872f15262834166c193260d0b163f9880b15490a662f3869f08e20e9440d9711013a01f4395872f21de202c5498a0d0752064c52d908d0c0a12fc25280c1150909a609b84c0840b0e9c1d182d30b71080e3b6834706260ba20e9c1d10e3a2b020e8c6750cf22ac20c8d6011c7904deaa8807281a727c411989d68177034c03983a7074a04dc4e187430ece06444db81d103121c2c39180ba83a326dc03989bd10165c7a0c8c073026e270c1a680d30fd21d0c1d383a5002a011c0bf94af0972158411680010f3904de06987e900e604dc4db817380e600545a48046826f1fa403e87f50ff226fc4de88b10bbe26e430183a91355034e039809d106620b44db80bb896a26fa05cc2c50a0e261a05acc570f2d02ce6808202812f316464f807718dd01d61258169207d01ce00a804b00ea0e8c2598075002a012c1d18d73012e00540239515151a26fc05c813700e601d401083a51556172c059818d035624f405a8a7d039e12844418a9f123249f441d882329aa2934563848d2a7102ce05c8563012e26fc2e581370e2e06d400a80472a2a2a3439e8075009601cc06980b3074a05cc0e8819306da064450b848d13be24f405d8a7d149a12841618a9f03a6208c4418ac724fa54e20e8c3a3213e073c84c8d03212e22342458d150dd63b843bf877d00f2430484d8115202905ce04b89bf0172172c09b8717036a01d400a804b00e6034c02380b3048608dc12580b513be27e45268a170ada064c82f82f1041502d60598243046e092c4ef89f9149a0d2405a40b9812e01d400a804b00e6081406980b3004226ec5598837067a180c5228aa72a46092c05c81ab2b71025e03a8015009601cc10280472a2a04dc3f4870f04d2025c0b981d503a108161d185f907bd075616581b50baa325c0e941d1952a12a4544417384d20054023951502e5025e1348015008e545404b8173936612a44db40d387461b541ef409784960b2c13481370e1e01cc3f48015008e012c03a80b3059a59942e185f90bfe556c4a38889048608dc04b89d7152a2a4c14c945103260d240c680d31419025e03987e9026e1c3cb3285c32ab6251c4448015009601d42ff85f90daa09a402382cd059602cc11b8173036a07440c681d50ada025c10289d8812f06340398075104a1d2409b87e90166064c04b89c7064a081a0eac18d138a27cc05d81d482e704dc039817313e90b361348015008e5454520827b895228f2134c1370e1e0054023951500e61fa40258075074614b441d88231ae60f7c2e186d50d9e17e4134827b0596556c4a38889049628f45218a4528a2064c50183b50527129451d427b826e1c3c03987e9002a012c1e380750d3e02cc1ce89651366269c4e1823b058e1d7c19d89a10e9a24fc93e95390f8a089c2848d15063a43aa134c1370e1e01cc3f48269134e270c4dc82c70ebe0cec3a684cd128225240b0890b2466261caaf8565133e441c4d24269826e1c3c03987e901660b2caad89471112074c0d88292826f01cc3f48015009601d41d189c1026e20d441d8ac514a20f7c6b982cb0496170c2fc84b10a0904de00a8047074a2a8c09b80d92a2a2a3c25484a1158a178c53f4137954601cc00a804700ea04dc40e8ac52a2a12a45474137954604dc52881691382092c059840507fa2b24134849b0a42410209bc07300ea209441b827b158901ce00a804700ea02cc09b807305aa05e494142c58a02140c39089b2853327c441d89e882e71fa403a92db148a276c4128837156e2acc387955b127e49f40b98995053254ac8838a2a853314042818721151109ee55184a909362a3a134c5010a0e140c4cd8721151d070e04185b4812f02ec4eb89df13c6557449f927d02e62624190809681770c7c10140b9817256d487540b98af215f489f4097859e508a03ac0bb012e02cc1d28015008e118c49e80750172448420980cd04ea02a47cb84770b0102e600a8047012e0b4420383f50cca0cac13d4075802a01d4a8a804680eb188413481370e7602ec04b826d01660fd400a80b9107e0b144aa877b05321f443e680610096011c2fa967f0c42008400a8739044e070c8e786a500e902e604b95230b8609a409b80bb002a012c19e85fb0172270455f8a8f14a22ab453f8ab5058612840da8aa303a6207c4418ac9123219c449440b9867a02e404b9523002a012c2fd826d04d204dc39d83a7074a1ca4385875d0b861fa405d8407080a0b344de8a8b14f6128454d881f0be61dda166c7e90c5a26e45218a8714ea2a9c16184a1036a2a4c0e9881f11062abc93e833b0ce21f12162c2c5059a0c143168a8f094a2b12182cabb094a2a2a166ca7f0c5a29ea162c3a515562a1c3ab84a5127a29d214cc1a50f190a564ba8165147509a604b8321012e09a404b82cf01660e4415693fd181509ee20383f50cbe4fd43324269802a011c06b93fc842b570c89040bb812e02cc00a8297017626f41248789133e0d2418f860081770a5c121824f046e27744fb8349052e02cc04b80b5863e005430040978166101c00a83fd016a0a5c3d98299012e0bc417d8215049e08dc3c88a2d017627da10ac0b50f660a6404b82fb060a0bc414b80b3080e00541fe89bd133e26943c480bb868e02ea04bc0b505321ecc04b87e92cca170c13482150bd225044858899052e) (q (ReplayFast.packedGroup 6 0x273a03ac0bb00e60b5405a87e901c60624b8882e100ea4a1c0b3407580e61fa407180bb03125c44170818305ce18cc45883130a8601d2189c07315260c3c189418391620084a27818324910c4e80a8193141a0cb4a90430f8476092c6a489a085cf02ec14cc015067e011a071c0bb00e6332cb8880b98d66161452040b5817202ec03983a7074a027414c87a701c63bb405a40e380e6062441482e701c50a6604e80b900e60a640c4882905ce0c3c91e89de85bb1c84546429985aa02e404e829919960b7418c8312863f091412889dc8633332c0398169061e11744ee431381760c1e22e8a4885bb02ec04e8eed00e6340410342bd8cd619c48db8a44853302ec03983a7074a00545208a9f0e8220a454d82511a4a4304385876d144e0bcc0d98a0c81730b5405d80730e920a6404e830719965c4442280e3061e02e491e89d681c70e9c1d28ced0f2d02e616a8299013a0c1c66580bb0e9201ccb888845057a0e9c1d2830f062602e44e4876d24321c2a05cc9e3025204940718073080a0b743b295cf017222bca1f869d24d202bc4b584bd139d0c4e16a8299013a332c05d874900e65c4491e884481730b1c4ad84b5017228d419d87c70a02140c3908a24817322ec4ad833506d60dbc1798313017254aa189ca1b015e2a0215ec073013a02ec15e830f247a272a187c30f19de380c8608d0103d64112187c08118c6381468081e119590af603983a7074a1e5c677808118c50a663a480bb00e60b8415e97111016203c14c430780e602ec0b381e30e920b4216ac0bb00e61cb439182d502ce0b44173c0bb149a05a454f42d580e61c8c39682d505ce0c1625f82d1acb2545416842e7817602741708073149a2a7c3da943913f208ec2a1903e85ab01cc39787230e5a007c3d1812901625964a8a82d105a72a7c2508a8c85a312d48e242bd8176290403982e1153e5c44406818915350ae638885c70e990a2605d8073013a0a241708a4d2e22202c14cc18914910a26943807284fb1d043a182e08173092c05c89c284e74b2402342698e465c420e8c3a504e505fe11c807282c70e94b9a40bb80e60e9400f832904fa0a2411681d1000202ec27d85fd02fe40ec1349367295e344405840bb82c601cc05d801514e2078c02341d182c601cc05d83a503a10a260b1827d00e60ca405d83a5072e074641981d114e109a61948407080a0fd41d3801b07fa0abc1a3834b26ea573a0b1cc0b0a5a09f403983290176078c1348163105a59620b1ca810a5a10141fe93730a4e058c4c84269903652ca0f1c0ab03a71cb40e641d18e5a13f423f41cd874a13f4242416382c6517a05dc015017601cc0d9d269008d04de06a93fc8177073409b8073036602ec0398329003e074460582d502f24dcc1ca8bfb068e4fea0e8c015008e01cc19482d502f24dcc1ca834d03a102ee0398329039a04dc238801f01620b540bc81b326e60e5405d834d17f6074690f81d0836720c44168a9b096a2aea05dc01f08e202c40bc82d500e60ca409b80bb080e10141fa83a7003600541fe807d26e60e54731839700da0abc152834d024a4dd490f81d104b606cc0e941d1869a0d2415581cd026e0e9c1d189f7132e455c5608a9b02c617040e895f483a7008400a83a3034e012c1e3970d1bd6387c6ff814b1c4507362388073080a007c419832902fa13ec2fe817f207604949748e62836700840d383a705fa1cac2cf864b142a063c4ee413780e6554409b417f80e620cc194817d09f617f481d8128826f078c2e180bb049e01cc09b8001051209a414c8a17036605fc4c041b3839a36620bfc0bb00e604dc41981e30b86093c000828904d20a6450b869f057a06cc0bf8329295d073644e8889039d06ce1d383a305560ccc1a4915706960d344fc85c1133206cc0e980652bbe073214cc073026e005414c82ad27fa011a14cc83326cd09a60398137106602743f980bb049e1a7c20383f505321cac13481d70cc617f2134c83304d20d34a2584a52c8e274416a817f064e0e5214cc833013a1fcc0008298851320cc04e869f074e063414482c505721cac2cf97110cb2316c0c7967a858b06341d38a170326063c55589df0e5633320f1c0bb049e01cc09b8833000202742ef81e3031a0a24162872b0572285c0c98aaa857306341448833013a1a7c3f982b928960b440c984a5150d0b462528a0885730ae462d42c5831a1a7c1d397110b3a316c0c98583155d078e03980bb0d3e093c09b88330002177c168809d058a078a168c3a7074a1c6c1738745040a1cac91141e38d3e01cc41984630bbe000404e83f5211a43bcb888ac705a60814b5e8671228224ec74480732e220b4c6d2883300fa00541fe8ce7193246a467a81e32d4a47c49c842c58bce1fcc84690ef05335c44134c4bd130a1294a8a8a90826f02ec1278073000204dc13485e705961c4c14c82c5260e1a7c03980bb049e000409b826905320b4410282c50e260e9c0c682892b6e093c0ea8aa703262842168c269096a02ec134871300e6093c000813705320b14a6589471262222449f927d0596179c1d38aa505a20c14183830f152a06d433881cd0e121b1a187c69f07464b4422c43078d3e101c1fe86930bea1162182c69f074e0e941d194190c0a1c2c3ae876d0686289c4f883412a5246da168c0bb04d21c4c039824f0002) (ReplayFast.packedGroup 6 0x205c1fa801f00c20cbc05d8353121d09a61898a148277302c04e817f04d204ea0bfc07307ea007c03086210ca62df40bf426980e60fd400f816900c20e9c1d1875d0eda065413482c505760ae41758a2d146a0dbc45c927d06861f144f3866b0ce246dc51542c588ba285215cc16905760bcc1b588b908ba49f4560952b0936140c545426982d201cc1fa801f00c20cbc46c82b9051209a450b42b980e61db418c413b82d201cc1fa801f00c20cbc05d801507fa1eec391813b142e09a451780ef0d3601b43a780f9241509a615d8ac705e650dc45c927d2a564a34280867305ba266209dc0730e460a2203ac75d0275007e03a8073003e0ae418f83250e1a1cb4391872f04d20c8404e4269845a02ec03987e905c250e412e924905e20c6c13481690586203c5b58a17058a48b2192c01f031201d405d8073002a5c44190809d05c249dc05d809d0ea60b82190c6db2cc90c7e00f818900ea02ec039801507460c7cb8889a70c66027436d95ee863f0ae403987230e5a26fc25a89b08573007c05d80730572059c0f182bf80e61c0c41492868573007c03a8073057e28340e9872d0e461c0a0e9c0bb14820aec0c4822d00e60e9c1d29711154a0cec15c870b0eda289c1798367117a226c18f81d3013a0b8445889b71526064c8ad431f8ca6192c4eb91b115250afe00f818900ea02ec039872f2e220afc36c86d7013a24dc17042bf803e01cc39780bb148201d40e9832d0f71074e0c49711154a0cec11683a707461fa436986db1052165c2dc8a9f1526074c54a42b9948208b41d387450e8209f454a8a9f013a0b1c36c86db06de165c45e8a9312860ae2057ca3d094228ea00fc07300ea08b400080b9013a02ec0bf83a5074e3bb43cb801f259e1db43ae80af060e01d400f822d000202e404e80bb02fe0e9403983a71dda1e5c967875d0eda02bc15f8319893608e451284a114450afe03a801f045a000405c809d017605fc1d28073074e3bb43cb92cf0eba1db40578169057e0a4422e88b9158249f429b952a857f01d400f822d000202e404e80bb02fe0e9403983a71dda1e5c967875d0eda02bc422872305e60afc03a801f045a000405c809d017605fc1d28073074e3bb43cb92cf0eba1db422e80ae8627286c173c3a707460d0c3e289e50cd619c48db8a1082b3126c11c85dc815f01cc11680010172027405d88450e460e941d38eed0f2e05fc5208a9b154a289c0ca813b141a49a4057849b0bb904ee179892d21ba22e43528a1c803f04ec0398075045a0004b88872f074a02e404e83a701763bb43cb817f0ece2c2420283fd003e056429182e70252545405842e7880a0ff429180bb2a2a06020acc3a500ea08b400080b9013a01cc1d380bb1dda1e5c0bf8767161205640c080d9276e5aca0acc073045a0004b88872f0176101400f81292b9e02c4a6f80dd06a6465c9ad413b80e601d411680012e221cbc1d280b9013a0e9c05d8eed0f2e05fc3b38b09002a0d6409d87e723560054b198159025104ee173807300ea08b400097110e5e1c341d280b9013a0e9c05d8eed0f2e05fc3b38b09102a007c077813b0252025405882d10de904ee00f816d02764ae2173c07300ea08b400083a5017202741d380bb1dda1e5c0bf876716122054134ca41149a12d451d40b9817601cc05c8269030505fe05d80731dda340203ac0bb02fe01d405ac307148101d605d80b5013a05fc776807300ea0cbc17382f5a182020403d8c711ca236ec680800685d702ec039873104a21a6c51642e7817602d404e817f1dda01cc1738d010c3a349215fca1524d202bc15f42e780e601d4197820680eb02ec05a809d02fe3bb403983a7074a0c7c69287971a0201d4397941b05ce277422e89d685cf430417a8a2708ba28b203ac17f063e0e9405d80b5013a3bb403983a71a4a1e5c8608d0100ea0574010869d05ce1c8c357941b035a0bac4e442e7863e0e9405d809d1dda01cc1d38d250f2e430434e8d0100422114b88872b035a0b5417589dd13b20b9c19c8da085d70bfc3b98a150c5e283a173c9c901de262216aca1705fe277a144c1e305a107763898a0683a70b1c25682b8832b0cec19a8a3482ff01cc00a81b3051201cc1d38021034e05fc17e872b05a905fe03a80b5051205fc1738021034e027403988171052062405d83a503ba049c0e987190dde1e7c18982eb030246bc18c90270ee606545fe431993be273c25289d083bb00840d3809d074e0e9417887a70f2e07743a2921d0f1d074e05a817f05ce0274039801507460c4c0e9941a862701d400a96b3008d0b9e03a801f01b202c216ac64b0b3d0a261448072815f02bc0e64289865e48f20e9c6d52bdd06560f08e18816b02ec03980210fd202d4170876715a2060c071943924ae06b40698a431396280c4f4819504664202069c07301760b840c1943903125c44069880f142e277c12281d281a701cc4eb80d3141a074e0ee82ff0f5a43020c1c917148229344058a48816b01cc3f480bb016a0a5c18780e3030502d603987230fd202ec6929711017222c405a418381764cbc4d340e3865e492205ac0730e4602ec13e87e900ea005405a8a410512011a05ac723074e0e94692870b0eda1fa403e8585030602d4924952121825a2c17f869d139102d6692810d065e0cb467c81d305fa077484d8f7108f2))) (q (ReplayFast.packedGroup 6 0x6c4178819040a170c00f8ac106761d1416387e901760e9c1d283a304da1cbc385875d0f2a01d449f894924fa48cc3e280210cd646dc39840758e9a1c4c56a8a7a80430dbc0b2926912fd005600f801b00e6206441787e900ea027403e80af0172008450d89a306760054507955d1b4224fc0b0927d131609a407787651401005600a88b280431d1405c801f058e01cc3f483a7074a1c542f48949246624b4010872b00023404385859f0eda063498389a480431fa42f48941113202bc05c801f003601cc415882f01760fd401081ab0c1a0f1c069806104ce0bf455094db212e386417f95f709f6426a069c0b9003e1fa42f48949246624b438a82c700e602cc34d89a5059a28a2059c02103561d1400d8073105e02ec1d383a504ca34943cb80b28173094400f40af80e6006c41780bb052e006c0398819003e1d1439783a7074a09b4385876d032a0b1c3f480af127e252493e923306de1d1439783a7074a09b4385876d032a1d741d1816524d226141a187c5258225b205ac0bb00e649a414a40af80e61d1439783a7074a09b43858795003e0b1c3f4801526461d343898ad5116629d203ec075003e0b1c00d807310321fa455b8251067601f450880af06de22f44a1874d0e26074453b409d80ea007c163801b00e6206441787e9040a2adc128833b00fa2844397809d129248cc1b780af82ca49a44be409d8fd20e9c991874d154e1c4c2cb8a770f4a08e203ec2c70bd247bc4a482f3246628ac1b780ef02c2265203ac01b00e6206441785c30bce08144dd401f81761fa4039801b105e292440c8a53003e20ac526807d074e0e9404e870b0f2a01d425e81f8813b1fa405d801b00e620ac526882f14921cbc501872b14860b042ec870d052e0b344d3407d84da09bc5018a1f0e2a01f44ae89432996269a03ec76506820e9c1d183430f8a0af44f4401f8176006c039881914a620bc524840707fa1d149738a450ce2360400f8d9f017601cc2398075847228ea00fc0bb003601cc3a38a3d1056293427b8292803702ec039801b00ea027403e8829003e293203ec0bb003602d200fc0bb003601d404e8073003e1e543d08a41074e0e940c4870b0e8e09ea03ac0bb003601cc03e818900ea0b8452697110e5a0c1203ac07d0fd201d203ec01b0176292405c812d16f901d605d82990037006c1d38407003e02ec03a827d07fa0fd403980af06c20d7c000937501720bc43f4807d01a6018408980e31276095c660862702b234140b386d105c208a40c140e386c20d7c81440d380360e9c203801f017601d413e83fd07ea01cc057835f00024dd405c82f10fd2008407180d302d215cc170876723a6081c0d641838e9e203c393416980e6008400a8607036606aa069c0e300360e9c203801f017601d413e83fd07ea01cc057835f00024dd417887e9074a082c0ac80d31d1e1c8ca12870b2d161db417f89c881c7006c1d38407003e02ec03a827d07fa0fd403980af06be00049ba80b905e21fa4071815902ce0b84039943901765c920b3c01b074e101c00f80bb00ea09f41fe83f500e602bc1b0835f00024dd405c82f1074a1c8ca12870b2d161db4179857b03a50566a90857281c7006c1d38407003e02ec03a827d07fa0fd403980af06be00049ba80b90fd20084877971110d20b82057c0750176007c03984fd015e059c1b2816900020afc05c40af80ea1fa403e80bb04fa007c039840707ea0e9c1d2801b07fa0e8c057879d01724dd486e80e3218205648258b3b1c0a24ec80b857d0c4d056686e801f00e61fa403e80210226043c274815911ae181ca12863303565a2c2c381931c35056686e87e900fa13a400f8073022602ec010857305c21d9c8e986090afa06ac70d40e380ea0c3c03940af803e00046658113022a588a03ac01f00e60e9c1d2809d0f421e54057870b09fa01d2057c01f00e61e946a18c5680eb027403a87410e8e0b44169965880eb01d405787470e8224e2057c073003e1e543d087a9074e0e943858001199608b430e811305e901d600f84fd00e5007e039801f04da1cbc934971102b1007e03983f5003e018419780bb00ea038c5298743027602bc0e693df0ca6060c04e8d010fa60a9c692850b0e61073605d807500e60fd400f8061065e038c529813b149a1d9c144417f81760a5a057c3a50746125c05d807507ea007c0308073065e038c529876702fe02bc520417f817601d403983f5003e01845208653060d04ee3b3872326ad038e3df80bb00ea290424d8a3d01c612a452640e38176290403983f5003e018419788d9060d02be03980bb06a202ba03ac07307ea007c030832f02762834071809d02fe01d446c8a9f039a0a261a8830483c70aec179892d04f208b465541cd8276038c04e8073141a01d440b8aa507ea007c030832f11b22a7c38a86ef0eda289c1798305017601cc0e681e3012a059c8fc407581c602740bf82bb00e60fd400f8061065e2a6c1288289144e0cd417990dd0d6a47bc54f8723102a1eec03a8aa48513038c04e817f00e60fd400f8061065e02ec3b682b9259d038e03983f5003e018419787e901c61ee405c8a9b27be0944692413b80e60fd400f8061065e04ec3f487fd101e20440718ac11da22aea09dc07307ea007c030832f013a05fc09d8767102a205c1a8845d15760a2425f42b980e6) (q (ReplayFast.packedGroup 6 0x11cca8281d0854f08a414a4299aaaa380c03d8db2852f31a4701429598d23802114c229205d09e620b827884fb504c22f42798d6a4722114c229020a3f3408e8117205a40c47af8541047108a68168279039a09f421481071f9a24ec08c93df20560f2480982291ebe00bc46288cb010e09dc144c8d10f7a0ee404c84a7013d09f613e8279052a0a240f780ff205a311c1e3902b20623d7c3c3841708f200b49af88cb0f7a47acb6d84f30ae211746714289a05a0a2413e429584fa105c13c8fcd205a0f2414481ef18e615c481590310527133c3c3847312020eaa144c3c9206240ac137901284fb09e49ef9036839b0734764426f8f0e079c137427b8996322a13cc1cd04da3b22137cc4508ba1a3a136c07b205109a690895f284a70f3c220423987923d62114d02d206e55e480941cd80d2073210ec015020e113c9f8803526de015c68f8155017e011a109c01526de10ac07891e684171dd41764205899614c427741cd839a1884003902c83f30834af441d1882a094a0e6c1cd205e56ac8ff902d202640ac20983c9005e074408c81071ebe3f340438277188611dc9a541d1a3fe404c017903103a23f340f1c4cf03a507760178bd283a711cc2a084ae83a34df407f90331ebe132c2988c6c839b345482d41c188da1a020ddc4cb0a6212ba0c1c0150c2e10ac8f386c9089e015c68f818307fe16b4a4c9365268e1ba20d9c6170dae113c62e92e70b5a060a0b9c1f119d6449436b8173043a190a0cac4d32839060e00a8617089e01642138d4526ed05fe3c384170c7a45446d64173889e1b2430b8ceb043a07c434c825f0ece3c7c40d923682d31024643416788d211ac9d285ba82c709dc5cb415fa23a001c787415982b2446c23b8f9082b311cc23a8f8c825b0f5422f40ef810201dc84080e980d23b7a071c08100fe319481e40d39c0e380c03d8d151b6502ee00a81bb0382008a05cc01506ae5c4a05ac5db245e2bf2059c3a109964c22057c0771e15027603b8f1080fb2d545a985cb15c501d60f3929e80e700bc6e840219e3a045c753401f85460abc1c9401b883a57aa00ac01b02e601cc00d882f1056005403e872f22e602bc136801f00ea0b1c1fe84071032168c34987e9074e0e741d2809d067602cc1b4836f05e2057c05a87130e9a24fc4a3927d1262008433887c50f921b1c3ae87650ec6115422b807f0e1603a464686210f76041c67240b3917249f445e8943003e0cec03a82c7002a01cc00d882f0fd21d3437387130f8a19c40b140af80e6006c417817e813b01f400f8075058e006c0398819105e1fa45608251013a02bc4a4923306de05949348984815f01d400a801b00e620644178ac10b9a007c16387e90e9a1c4c0e88a80813b01cc00f801b10320ce404e819480fb01d400a801f003601cc40c882f0fd201f45608a1b0b9a09442f48949246624b451a80af06720272057c5e9129248cc4968a35058e0dbc0b0809d81de267203ec073003620bc0bf801f067601d4163801500e6006c41787e900fa0274057895d12be250c91985e906de17340598a2c815f007c19d8075058e005400d8073105e1fa41d180af145a02cc1b788bd1286174c2f440b382c203bc4cb40af80ea007c19d82c7002a1fa433885cd0f9217a4280894924660dbc0ae801b00e613ec2ad409d803e01d41638015003601cc40c882f0fd2285450085cd013a09a4373874d129248cc1b7816101de262a04ec2c712ba257c4a192330e9a0dbc3898165140e3edc4b7407d803e0cec03a80150b46006c039882b105e1fa43b2809d142a01f4173409d858e0e9c179892d23de22f42e185c511361cac2ce818d2aa501f6163895d12be250c919892d06de28540b285cd12de1d347db81dc80eb005400f801b00e62064415882f0fd22aec56382510ce20cec03a8a1700fa28bc3b28a31125901f600f801b00e620ac03a8a1705762064563833b002a20bc55d867104a20ff420385a30d261fa41d383a504de1db404e831b0d3627e40db807d0e161cac5559561123a48cc449836f00f2084a04ec76d04de285c15d833b0fd2101c1fa83a7074a0b544ef8369117a22e444d927d23621f1455586e70e5609e4385818d1aaa35b4341859e80eb006c039881910562b1c00a882f157619c400f82510fd20e9c1d2826d0e5e01d4517876d062e1c2c03ec2af05d101d619d87650f8a257c91980af058626fa00ac01f003601cc40c882b105e1fa41d383a3002a2aec5638ab304a20cec04e875d0eda28bc03e8a17137e0b0c03a80af86de05949348980813b006c039882b002a2acc3a283a7074a027450b826d0e5e1c2a04ec01b00e620ac00a8ab30e8a007c4178abb04a2206456387e9074e0e9413a807d145e09bc3cb8d010e161cac555809d0d360b5491289de813b005400d807310561cac555801f105e2aec1288819158e02ec20383fd0d3227e433a90ef04ca26fc0c990a080fb0cec1d383a3125a1d9403ac8b924fa54fc3e292c113f1005600f801b00e6206441787e9074e0e8c00a8ab11582081419d85c300ea285438a85e9127e25044a4927d113248cc03e809d04de0a9c51685c10eca54a204ec073003620bc50a8745003e1fa41d383a50f2e3404385872b155246c44ee81e3145a0bac34d80b280fb007c00d8073105e1fa405d876d145a0a5c496407580e6) (ReplayFast.packedGroup 6 0x61c09282a9830e18f402c844f058200d415482a500da0c5c0aa463d8c120ecc31bccb90b63020c11441878c12061c08881150b624e6422792b52bfa04ac31b8081218518de2188e5d0a1637c46ec853110f516c63108b7d0d92185c2d8862f889e4b64037803525ce47f22d8c609030e044408a810d097312e40408eb31e1a180493144b98792104c9e18daf1b6200b4a728239070e12e2243c0810b61061e30484870216044c0788ef90226042c1e48efd030e18ba319c02f057118be75a8e9d0c5715047ac41879d62133cb2b8e970a82061a305ceb31e1a18ac74d44878c12121cafe93990792043c31793c31b6a182c6d8462fabfa4e6404080291d66078c7864487890e049a315d6572181121e30484872732104c1e486271b5e36d4a498dbb005a09dc23b934b26d1189e0408ee124c6430430fc1e52d85187612781588c1318242c886c904e2506430e81f12e0e50f41308349026d187603d80770c1247fc71646098c124f7c30483b300f208a4b6c80771c62187403c8077076608a407b83b3045203f46e98413079238d4717847926be17cc4658e3723d6253429d8e3e8c3b18241d9807904525b6430e80771c6118761d98079045201dc30e810f1bda01dc70b83c900ee00bc0f18e348c3b049c3648609076601e411480770c422df430b84270c1a187c30e8df5160a452230fd2ff08960bf4973800f00324c2c02380d7239e56c4569461d879201dc2208e368c1b01dc6e94609876601e4114860901f201ec861807b076601e4114811121820f241d980790452042c03d81130c1a431cb2b8fdc84d309a4494460d879201ec7b88f531f22182e01781e28c1301dc303c07b1c59180620983c9184608e41c3854721a1176e868894d16810b568eb804f25fe5bec06b80df239e56c416a430b86be1e1496281b3916a0c2a0b9c1b302e50c362a285da860b0c14324421d82260872099c133061917f69bf82c08beb351c9c543a3828a252a1a1c3a3068503c61098425022210ac07883188be748e490b459dab961672236c40b04822f7c5eb8be0831713940c5846d0045167683d84e50de616722f4ce87271d178e09285dd80b6022c01145cd8b9a4b0a2edc473095d061e017839b095d00f60c38059007a5a6c05381aa8bb3254422792e700b200f42ec80a7002917660d585d51cde34622eac1ab1cde2c72078c44f00b200d4a2a92b3043e03c4091939d027a062c01185d388da024a2e6c2ab245e2a62230c461227d172e36291a28b8f447c0038f108b8b48fc13345bb81b2515a151c1f1016e57bc151939e8b7301a4a3a83c91e5111f6b3486f72cd2113c18c939d0df649b4272447b88fa11ea15fc2bf062d16c63628dca8b5b07ecb7645ab88e615d41d5459f8c2e1b2c34944cd83f613321d3d169071e3bb40ca88b70d1604fc3a895b12b8216c41d345999b6e464c71b458f83e21b3430b80b70dda1bdc973940f2d4e1edcad44361884e1b2c1b045879b863204b3445859b963244b344583882a14c4b67457f9b6e31acb3445638766158a2bdcc7d18f659a46e04573899e4bca2b6c54b1cf9159620984151cb9158e1e895888a8705bc6ef4527805a377a05dc0bb1ad5146623a8cc48a1736f49ce8e5e8a131aac3618e4e8a0f01a46e4450582725192281c0691e4113de4608846899b1b2ca5d44c180d23d0a25fc359237912e62a38dca896b1ae474844b380d23baa258c0691dd112b60f28ef689533c3c18b8f14894b11cc78644a195e2126e08a8200892f3cac9ce9176891755a424b84d509fd05060a094cc890f18845be82c087530fbc1d44091812203d2242c7dd0d3111fe4a6913a88e344d48ff909a88c715541d1838f0da61662230c6b50d56450a22cc5490451115e60293df1d511096ad58122881f1b6ca07440780d23cfa202c0691d2d0ffe83495ee87fb4f7c7dd43f5a7be402a1dac2392cae308c2a390c1070e43421d4c4170a8211cca6843a388960e8a117c22f16d90e9e36991c0874b07ecad641bd802600dc0de81a68747137430f82e686731e1c31b92f2855f2a842634151856a0abc0a892ae8583113c21386170d9206cc18c92e705822e7419c439d9ba6040c6f643718a9e14fc74243618c2e4d8a0c1c6170d92060c22792e6868f0d1c868836121810dbe02b93ef089a046401a9063044a0a7c0dc836d8642011a1b5d2b320c64fc4353815486d30a7c19243678d7a1f6a1b2cf0100d2432a1aecee500d2425a1a9ceaf1a2a3f521a8d0eb1a2a3c0a1a3c35d21750d0e22592e723c60b9a185c1d904ee1e14185434180aa454a19fc3d726c10cf601482b886731ec432f433583da5bc20cfd1eb0a75005600a819e865700549bc4327802a191a061c01501850c9600a971286430054320431f802a512218dc0152ae90c6600a91e6862f005468f4313802a4efa187c0152c490c1e00a9388860b005494d42ff802a1da217ec01528550bd600a91e085d7005424342e7802a103a170c0152385008e00a802285bb1f4c2ad42d5a5fa2b4a169c22b05624ff4a7042d1a0f241ca166c1fb29850aee01a8cf3008e192413f95ae84530aec6348229058f01a496b413783e21644675961f026e4c72162c06903e21b5c2c8943d04c24f648e842c1802a1b2421391e707fe0804a1042bf87be298215ec1e526410aee1148e008573)))) (q (q (ReplayFast.packedGroup 6 0x2be04080ae876710cc21b8f32830f31e403b8ca881cf0ecc073818727911a0e01a8cf50542191e05f931c8bb706f4af740e781ce0ecc114808300f23bd407383b3045201fc9ef93e68b0f086c1bc82648a17132c21e44418aaa142a073c0e723fe185c3108b7d0882018c2278069273a4ad4b34812b0e8a1d0c973859f0d3e176c21383190992161c0408d268b0f0f3c3108b7d0862161c63a8c910a7a104c22f88e311be32222edc44f0c422df4b3492b50256018c9ce806923fe191c0408d4b1aa23ecc6a744f9a52a335a220c44109f215ec30b86cd2a361a0a27cc44101ce163c2bd44b980ee3bd2220c441022a039c22091ff030e163c0869399278615942b185db00f613e425c45db88620ecc6dc8e4b24c64d7c30088c5119237bc46888e70772181c2ed469b80f636da220c44101ce47fc03d86478c422df42bf444181ce47fc323868308821a2e08792628883191c34180e723fe1a2c6f780e723fe4e6401680871b7200cc0c3856308620ecc1ef9149088223144658e4911a21ef418b855328262962345c0fd0c8d1a0e073818707660a8e2dd82a28c8f039c8ff862116fa191c03d857e8c8f039c8ff858f1c59142e22586170d96348c3e9859f037e400411144f980f6371436193992786158c21880f7291e00b415c443d88f200b42574199899e322a073c3b3030e066421e84f90c8e4e74282811100c619d4285908d0d0602046e980e70d8635a4711468386ba3dc47e98601022a426a33ac3c907a2158c040911e8a170ecc0c38199087a13e4323844f256a04ac9ce8505022219d40408dd30056039c209850b067e23246f68e3711ce581c66b8e35094238fa285c44f256a04ac9ce8505022237dc73f96071cee128474583058d8a35a2073c187033213e408883b3087a191c0408dd3089e4ad409e812b273a14140318df10a16398404386c301ce109c25083191cce135424f83df2a1e0c12073cdf109a2397443c80e68ceb0ecc0c38199087a13e4323844f256a04ac9ce8505022238b47be90cb21863f748648419004e0cfc339c08709a2327227cc19909f2044c08580f089f310f40cc8187076613e4323c3df2bb513e632380811ba6385c0408e2f0102158c0ec82771c7238c40e3841309f1191e8608e2d2102079486590c30792190a21ec0690333061c21e81988ba3030c15b443d81b20ecca2b4271862e154c505845d142506ee9858286833309c436696190332061c13893df0b7236dc76f83d103750afe256864285133b7c0ddc4ad0c863be20ccc2710d9a586413882bf27be01dc717818727be01dc2b18dd3033238740cd80fd1c41066e209802d08f24d7c46591eb0a7638ac4a681bb1c4506669ef81870c8e01dc6e98563087a1b3401582770512066c0eb8e310af24cec46688c51196232444088d10f7a239ca3c85d10332002c23b809e8ba31744a07845f0cc7152c71f419b84ee4f7c0cd8e30851303f42b2419b805615e420983af03362314465800b0511191e0c3860d80ee38e215fc27127be01dc71793df00ee37b40c393df00ee158c3068e390d9a0afc0eb8e17010e1b3413b8e310826595c99d8e35118a109c57891cd26a22d2c71f89450e561afc71b828f14260c5a15fc18700ee38e470b8087030e01dc2b183b3005609dc71884132cae15e4a4b933b1c6a23148e688d1128a51e471b85d1057d190e2bc8641883e4c82138c1870bea03e4088810b022609c41e786408c17182c78446419dfa3a647588ef72cae3be2138c3b300f6430413883d10c7709d47be42719f2a497c1388ff68c6f0e1c2ac46098d961e9c69d46078a8e1afc22f45f58af6175e3038db68af701dc26cc0811de912a63278b92860b1d2c2468bf085eb07ecae842bb8cba0aa617f923684eb3f74138d0c72cae430a0c3c6c9030e1644138941904ea07c4b83943d04c2086c09b4275830e1b242c8941904e247fc30483b304ea18dc227806f26fe00d40368cf50bae0aec094427584ea03dc0c391ff04e21b242c894192cd24e6413a80fd082618241ea82a91b7236bc9e1900f229210c401682b91196121c8f5894d264a370a154d1ff04e21b242c894192cd24e6407e841301023a6c2528f0d22921504afb88cb03ae47ac31d94c284eb061c30482710d921644a0c966923fe4e643358275235a003c018906903ae15fc1ea8029083e0204b548f0d00be17d42544275830e182413886c90b225064b3491ff27320f5413a8db91b6236bc8a484310826232c46491eb11ce3bbc2bd8361090e372c2a5812c84eb00a420f80811d663a6c23b9369010e483c46580cd0f7a011c04f82752769061e0c393df00d24b5c0c3822d000201a43048ef90d920b541e3806927be170c64c8db6830f18241d98617030e0aa4215821301f2041c07f82f50452020c78483451e1a3c3c9f68e9a8553061c02d86c90766185c154844f0a0a4df4037803525ce33d41608305054e020c03f8e431c8e375472483c927d90c1601a83048583109c26c83188553182477a8609010236da0c3c2c12b56061c30483b324320aa431b8121089e00d467a806f00b20c12160c6c90c2e0b0402b8641089e0874078806f006a4fc497383048c830b040c38609076608a40418f091d663b841a28413005e19047868549099e1294257464180ae18243358119095218f635b8e9a8583) (q (ReplayFast.packedGroup 6 0x341c01a844f00b24ad424d91fa83c701a484b80291fa6078c84d421380d21414b51413d8c422df4060844f027a10ac109821d26de51549f8831901e204ac10f84c902160a9c97083c709420c3428e85b7ac26192228ec06301060732186c069061a410c899814d1fed0c36017806920520c3486344a1843a03c4085902d07b3020c14a42a7a8aa087c10e80f1089e4fc430b86c925ce19220edc5af223d04f609e807f027a02040ed4297992a01b20edc2a7027a03040ed83d900d20a5cb0985af0c422df401a8069089e016495a91fb093612842db86428937319c28e849a8c8701a486345b7804e143e2678288894301a47ee42a7827a0304040829580d2430a09ec1db0b5e0f64060806900b204f40ae8295054e0c5cabd83d52c4e104c6b088cb23d6020cb278dee854f04f406081db07b218845be815d2c2600d4227806d19ea1a0c0aa4295827a030404182a6827b030409e939d1c0104f60ed85af07b203040348e31052a04f470785b71c0504f6b0985af0c422df401a8069089e016495a91fb027a12842db850f1ced16de20983d71ac21b0cb4244a18826392c7248e4707ae358446488e719ae12848684295852a16bc22792b5025616dc01783d50c8639fc6fb84d10511190e2098d610d86232471b88e7231516de0348e4b1bde15e48bd859dabfa3752287cc6709aa126424dc4270c2e52441e29375289a126ca1742a780d2390a0edc0e7018201a40ed850f054d076e1ec80c100d2039c0ed859d082616dc04086428d3b0f1caed4643889e4ad4095939d00d244a47f889592bfa3e3a2dbc0e71c6516760348e5b010244621ecc0c126fa16dc1ec80c1058218845be859d0c86020c2d7850500d256fa321c02f08260cfc46591eb010601a4321807f1c8d190e03f9613006a01a42278e491f6a374c0378cf50c9116761ec859d018116de1ec80c100d2020c03f8e428b3b039c287c08300d201fc72243d98182141414ac06905290c361ec830c8337106c0cd40c18182143c2ce8ec927be020c77a459d80f203042878587a7be09b22b5c56b0789143e06092d683b7076c71944e581ce02ba138c271210d067e03c819e894f0f6c1ea916484e31a74719419f80fe36fa09ac0790451030609a842b0222042c08980f927be015c30b8621033e16bc98684c9018209c484685d7210a0f5c253847100f63ba2253c54108e610f464584371d2d09c60e38271094e136603d8efc894f00bc144c3d503a509c601784132182056486883d5075a232c3de91eb0a763fcc6258f90838f430c0c5c07b1df1030630b930d0b5e111c01d818b09b615543e984410096167c0b680c10a49062e3658617261a111c2ce865f0f26062c27284690089067e09a93df01ce431403d8efa8337443c47e800c826b066c08a813482b737146da8dbd1b86372c017857908260f5cad18cd6826b04d435785af02b6067ca42939907ae02041f386431dc1067e0ad81350d5e16bc0cf84ad1e51067e1ed828882b704d40cd86af0b5e37146da8dbd07ae15e42098d61119a21240ad819f1b72372c2eb81c7261d056e35785af026a37146da8dbd08260f5c6b088c911ce066cab3862116fa09c40ad8e3f19ae370a09ac19b022a1abc0cd8135033e16bc9cc807707aa521c2eb8413086e01ec70c90d1005e5bf419f419f84022bc209ac6af0c422df40cd82710b5e559c15f8437007601dc09a819f1c7109c636684470076185c18b8017003209c406b813f008509c698592e720ee56c42db419f8d5e16bc1ea819b057e559c0ad819f03771b1c711419f882600bc19f88c911ce38fc35f960e82b71b341b085570f4a0e3c0ad884705421c943ac415b8d9a0d842ab87a5071e161c423815b0e4a2bd498a413580ee1b3470e8e511bb209dc09a8e5f037609c209acdf1086e14dc09a819e857f00ec8d6419f9be213447288e1d1bb205ac13b8087277621dc43a886b120a027c04c84a70a1d066e0cd819f057e13643669618857f01dc0cd42bd808a0ada0cfc19b0d5e067c03b86eb057a1aec1f385af290a00a41eb86430dd90af620c84ad057e0f5c7748f1b0af20af215fc029095a0f5c15f86ed83c63aba375c19b0c4f01dc77c43e7879a3b8c0ef8ee0833f1abc0cd819f00ee16bc01d83e70c4d1aee0408f0c8c4f52148d683d70c4d0f9e07b84ad07ae0f9c7748f1b0c3e3a8a256c3d51bd10f9e07b83d70dd6075c35d84ad1dc63bcc20287850d7e0f9c19e46ebabee190c74b45d78d8654920cfc19b2732106407b85d700ee3c947728f171d3e3cbc4838475033e215a2ebc0f7129a1aec0eb80771e4a3a7c29c8f268337066c2eb46e7886e1ade267847319251ace03d8dc283b30764716419b8d9a586471885650d5e0f540cd83e9086610dc6da8dc31b7637042398541005e53243bc87850c671a346e5419b8d6600ec35b85af01ee0f5471b894d0336395c72a8e1b0c6643820cdc94d07aa1b9c710819b1ba11b9e2b28e35005e11cc15c83ad119647ac373853b1d151b9e35f8e3e8d6700ec2d786b28d8f42347158dd10d7e35a235dc6cd281d1ace2b286b30d6d18ce35f86328d6f46b409346b381ee38bc359908d1c4237441eb819a8d6700bc1ea900f075a232c8f595591c691abe0738e3301ce01dc77d46a3a45e1a5234ec1e521a9076e0ed90c4815f02bc6df807b1c89) (ReplayFast.packedGroup 6 0x1486060805b0c9a07ec13345138182165426f805b0eb2193432b884724ea1c742c78249a1a207ec120824904a22d0a26fc03b09be4c2c2ad44df8182195c326859509be1416172884684832f345ab82411629137e06084df00b607ec32b827f06620a74326842b088e00ec3868617157247dc35d82db0dee037437e896289bf016c060864d2309136e5e78b8715de2f342f38aa088db0c5426e446b848243420e6c4470922136c291930d0a42003c0e6440b89b62d821dec27f034617421bdc64d07ee111c30b8d6f27aa1a6499f926486370064a2781568623153c83c853d20d50af620582b315e60af42368241174e20045f142fb8a623a1215ec5470a7a44c2093c7cd0faa1a049d58023011e11ac15e40b182420c44b58405b818247fc02d40919fca43e47c2965721cd016e060856f01221654058805b0c9a03cc09342dd82f24a8a02dc0910162144c02d82dc85cb2bd4951405b888e00ec38680c10b2a15bc30b86f726160a2c951812702da03cc1fb865b00b50b7605881288383111c01d870d1856008c0e093a4848b0c4c2e993a480b7016cb1f82e4841700ec02640b1816200ec289820b0d9646b41cb420b888e00ec30b8cfd057e09ca058c03b0182024428980b10346011c8d6831b00b20a62058c03b018202442ca85130ade091416e864d0c9603cc09280d90416005c0588ad505da0bea105d3a504160bea16ec0c10076185c2b780910b2a0914a7082dd235a049217dc4a105f50b76223803b0e1a016c2ee808b18561bac2824245834246b42f14213908e0b7441f40f3888e00ec386805b185603ca065c4930195029e053963e81eb1fac61e40f380b6084a048c245007604a498580f319c202443ad80f506f503ce0608245024e03cc0d7406d888e01b467a868881e70dec32980c10122091402d80f3088e00ec386804709022c3c392437b812200ec122812926161d6c223870d0dee049c289837b19c2011c025817902f61c2438e927528da0ef458e86ec86f703040948481024e016c223803b0e1a1bdc17d8617008e52a40bc816d02f60b9426f92750e120dec5778bc30c3a2f321bdc48106be0564609880d18290bee223803b0e1a430437d808101061bdc70240f5808e012c0bc816d02f60f1c07a40f3818200ec00a804701e60292175c03b088e1a1c17583c48553194c32882a9035d024606092a3088e185c36592e7048a598c09480d701220dec9fe8ffc8123091436592a3018204a4223861725ce049c0bd816d05f61e7c3c9809085f71b2c59288471086235c3ea87cd29525cb2174c6af175e2e2c17d8bda812315bc22386172cc6138c38582e9012103d61228481024e1b2c223870d0a26030439280f32bb24e0407a93b72a2649d415987110e321c6a079c05b0c2e195400a80f326191c9602d81890ade185c0d787370caa138c9864721818a008a172c4472aca03d49db82e90d320b941114355888e0d54b1d471fa76e54d4904471d9a821c7461f880d17a11c7640388050ffe2f3a38dcfc723023a2cafb91a28e332b8c8da8b528e2f2d6c5ac880316851c4e5758aef162e45f458c470387b61c0a388d47f1c7d1c3e014960a83a701dc040802903a63c32384d0d100f602046e54245857e091228ed0e10a960aca26ec4dd299d073622386870399091628e824485672d945d38c3f0fe22f3a122c2450566144c384896305311c363a395f08e130304140803b0d120a62159c2b30a3b144c01d844719ea0a62159c6170a260304159803b048a0624092805b01161774ab2851c8567111cb0982b28d130624223936b00de1a24ae34245807646b412242f3948e0bcc5094245888e185c122803b06aa46f428982988e070f548a546ed8a9615048d14245807609140548046848b0afc376423f847e0924122823316dd08fe11f8b3304762d1211fc251047e2cba37dd0c100f602046dd46f7ac6e59a237ac6f517462ee237ac6f506020bec5d646f596fe0bdc5c346ed824a016c61584470c2e4b9c060808b2aca00ec28285dc85330a64aaa80832c2d1bae1aa92e72d620b9417446c780de4d4a35dcd6f04461a62357cb8117520bcc5de468387aa447a324c44706aa1f74044435586b20d5434c464380762af231ac0c103e21b3413345138182163c289446588ca032a2b2c4190ac9172e00c81a68b6f1f4c2aa88448a57357c9038c390fee2f3228fc6cd0436500c3ea92348a27144c0924089888e1a4c1de852a8023004400e8089034e0a0415b95b12621141628284c88943128459a8635171a0be45d845138182163c28f42359ace144c72082350ffe2f8228fc12900b6111c30b86cd25ce08b400080c103e2022cab282630a3e0a049d6451f888e03040f882630076177402d808b2aca185c36692e7045a000428ec4c900761416055804689934b94a6f92b689430d6c5c18b3484c71b3410d9403069a098a168d19d05a1126e8688d371fed0c36868874b22650ba69db953505d10a9e30b86cb12a2382210fc54b21a108762eb85cb2265081620a82048427138c9d241e3810244aa0e6c51f078904f60a68dee81e3122428640c1818201a4227806301ce18845be813d03c60874a2a93f101e2042c10f85b7039a020c84c41e3827a030407381e30102385a0f1c62116fa01a484c8e190b5e4234109909707ae078cb5180690b5e))) (q (ReplayFast.packedGroup 6 0xa6200ac011084e185c223803b0e1a03042b79375261a135c26a86810cce0d84976805b2ace4c2c3ad807d002a0294023407d802213d439b405b8086111c01d870d01820044213856f0c2e16b408e859525da0c6408a82988087111c01d870d01820044ab384270ade185c36681f127be0f4c0348c7f016e4d3ca51804304be054c2ca879926ea1c2c00b801900b656c49c780d50195016e00c962f023d0116698839722d20e4a021c427088e185c36681f107a64d3c9738cfd15e216541ca856f05360b3c97685cb18cd0046022829d055a010c008803b0182016c1d28644808b030402d8011008607ecb1093d9088e00ec38682f5035e0adcad58047017e0cb433086cd0531010e060805b03f60044b1084cd088e00ec386856f021a011424080b1017a01f402184470fba0514047870b09225c02047c6170f360b8c26e404383f658849ec844700761c342b78617239e0adc09f8043003a023c0d681270e1502c649b81ae811308cc0ac407d850a1eb439b40458182111c01d870d00b607ec008962127b201141ba91fc808b0304008805b03f606bc30b8045065a199a022c0c10022016c0fd81af065a011420880c10022016c1d284cd24ea15640fd81af126e111c01d870d0dee163c088815d0c4219840588ab90d0e0d5ca7383c5078e122403e8089019a4e64573965524c502c693a8559126e057415e90d1062a1c4c121824b16850116060805b03f60044022407d8e2e01f438d4089890202241188159182e30548be8bb281132f3c5e184bd1595011601d80c1088e1c349ec962123f90046223803b0e1a030402d81fb00223a1c02280b10ac20222058c05b008a02c407982ad053a0dcc1a5963b02ea00ec322410186220b42079c0c100b607ec0088e870162011401d80f3157a0e62079c0c100b600440588329294503763cd82e3066102c6060805b03f6004474380450aba15bc2ca80f3088e00ec38682f10c2e5bbc8fb927501ba02c4156826302021e6c325868106aa2a640908871274a059c233893901c205d608b82988243111c01d870d2dde1a048fb90d10482048451f824713a504862b7818d274a07040b3846703462c0412684da8203111c060805b03f600440228e870ade165407991f70162098c15692750aba00eca17810105d60af4090821d0661048622380c100b607ec13180111d0e434493a80450aba05d2058c0c10ade165407980dd03f65bbc223803b0e1a185c058879b0c9656f43408d6f0d320adc047806104ce1aec20683190626119ca6f8120816303042b7859501e603740fd8e8724ea157401d94a3285e02c4080828303460db206ec27f05b603748ff8120808b004402d80450182111c01d870d03f6185cb77840b261a005c00c81a729c612049e08681024f1e6c236408983f6185cb77840b261a00640d380890c960734236868081130cb4332404580b601141ba80c1088e00ec38681fb2dde1482022c0c100b607ec0088e870ab20304223803b0e1a1bdc2c7805b03f600447438617008a1994044879b054a1f8c35d40458c96030402d81fb00223a1c93a8595008a1d542c7856f01e600ec08082eb0566434409382ad041608761418244841749d41988175869e2b9a093c58f03f63a1c868844700761c3437b856f0b2a03cc0588283048a0ac41118ae68203274c51f89b5063611aa058c1fb034e0cc400c82ef0eea4e92044c0c100b607ec008844700761c3430b86650f361a0402d80110c2e03040fd86650ef23a1c93a8595088e01143aa803b0e1a1bdc2c781110ae20924438852b274a50b4233846906ae04341df83c7273208fc2098d9302b208746094045a3ee02f2008c0c10b2a111c01d870d00b6185c1fb864d0cae4a7400880b1008a30bc2b087d31ade04043ac8213070a227c1058089278a4992080c0110162030402d83f70c9a195c01d929d008a15842ca838105ca084a022c617088e00ec386804b008e19240ba91cf0112145402240bd84fe0dfc06f82da8163185c326805b0022030405880bd00764a741fb81fb088e00ec386804b008e192408080e1056e0614a714101892a52d205ec0c100b60044058803b253a195c2158595088e1c340fd856f053e0a74a81827f157a0cc405e84c90202581205ec33109021bf409093d52982486a058c03b253a0fdc1fd84470e1a18242c783a306f647dc3ec86810922011429191cf077a04fc15b837f05b5004602d8251002218dc2ad40118182165426f87590c2e111c326825119fa00ec94e865707ee0fec38685d100220e6441e81270f9a00740c28681056e124c23796f9090100462e884df0c2e111c326825119fa030401d929d0b2a1c3402d81fb00d202c4141801129c6538415b84c901aa119408081528163030402d84df04a201a42e8859500764a7421583fb088e1c342b792a3017a0c8400e80b08ba3030402d8617088e19341288cfd00764a7438681fb0a43011c289c0d727fa53848e744df8c86094207acc3901ea30ea128c0c100764a7432b864d07ee0fec2ca84470e1a016c26f875904a215642ad883f021a049c3e687d5090200740c28681275e0ada128c5130182165426f805b0eb2193432b884724ea1c7401d929d07f6111c38681fb05e2185c29090d104824a8c128828301aa538419882b7157254d2128d0d1031a0c840d1825109b5) (q (ReplayFast.packedGroup 6 0x18845be859100b600d402380d5097e47ec15b82d90d21016e06080150d9200f4008862101ce2df40b9934304a208d402d4251807a005422786e9049b17ec970403d8022039c01e8617002a03042139333268602ba01ec01501824d0c0738011007a02ba123d19108c1091603d8486801b106c0064243882a181a0c1c1830bf908ce21085aa8463151428c422f879e3e6a111c3d5067902d62e180b4825b104c096421d87aa0ae2093c055024d02c68fb80b08417107c38741d983ca07620f1c4210ae50736209833e835b111425141a5861e59a20abc6d32d3d054e21883b2829f106c663413f8842338a09bc6a50639049e1cf85a8823f1fa48a740bb855615a205bc4150a7502361c78d3c80fb105cb6240458846317a021cd0525f500f601e80c1002a16440f8912519d651cc191851f002a030467585910d92506489292530c422df409b403d802a03049a180b6802f394c6f49144802b01f401e804501820054365861701ce004402187a7034a005c3cf8157006a2c742ea8e6f035217649e38046807b01f40088043002a1e9c36580c10c2e1d0440a8045089e25446b786931cde16f40d5803d11ad011607380110c2e030400a86cb00fa0694022407d818247fc30b80150d9618845be80430cae03042c6879f0f4e1e9403e844f063211f497384e3024901f600880e7008b02bc00bc0c123fe03040f88011008600543658617008a206c00b93550d2639bc0d44017802a011407380110086206c3658617297a113c0c380150c4200445be80431036185c36594bd0806195c060838b06f207c43c98681002e4bf434a80bb1cde02342f44045818207c400a86cb04cd005606091ff0022010c060813f002a016418b81ad02a600443108b7d0086005409f8059062e06b4060807d0416059a00ac043027e1ec4213807d0bbe030408f8317003200549a78044802b0c5c31080e700222df402187b10182196432583df094e07344e68015011d047e0738011027e109c060811f269e02ba08fc011008604fc3cc807d2bca1ec43258127023e2b5c91782230d29047e0088043027e03043d882a3023d04fe03e862116fa010c060813f00b2082c10e81e3029d0876060862100222df4021807d027e082c2278059035a08740b3c44f0c2e33f4973966902cd087632981af06460aa20d6c64b0cae06b2105c6cd03e2571209fc0e7002204fc05741e38c2e16342ca864b0cae0d0a09fc13f089601f400880430182185c36681f119fa4b9c2c7801723e21a5c73781a6839b185c2c685950cae0d0c5329251135104fe0738011015e01f402180c10c2e1b340f8858f023e4d540d78cfd23e1047e06081f10d9a01f407380110086049ca1691f1034e39bc34a8187002d01f606091ff023e04fc0738011008603040e684270f620c5c9a7808f00b201f4a9983df094e273451b8a650ca6203453041cd823e04fc0738011008603040e6820b00b2078c0ab844b043a194c154832d035d087658e85d51cde06a40fd82ba8417039c00881cd015d078e49b92270e460bd40d787b70cba0caa0e6c13f01ce004406086cd03e201a40d481af1cde24dc58e84a700290706118822f15dd047e060813f0022010c08f81538ca60ffa08fc13f0022010c0608617034a054c0e0844f25ce07340ef8d6f28061a4c2de82210de21bfc01e87b70582047a0efd42d06b20d5c6b241cd83f616b43cd8ad1035d070630b80c1027e02dc0d2c42b217d054e3108b7d0c2e18bc05bc635016d04fe30b862101ce00445be80430c96195c060858d0b2a04fc1a1805902a60694057413f8182004407380430c96069432b813f035b185c22783190b9a52f20d2d397008505d69da930a829f00d49ce814f02cf0e5c17a839882af078c73641538c2e015c2158342827f47fc057412785560d341a486a282434bf4af740f399fa4b9c1c686c681ab00d467a82a1056a191a065c93707be2c3c66f4043818247fc02140bf889e185cb34847d0caa4b9a021c0112792010a047c08f21a9010e02180b780221392047d0c503be38ca03ece7300ee3cea02dce7301024342021c0110182185c36681f12b521984973858d04ce005c34b8e6f0b7a31340d382b107be4ff40244017818207c400885da802b39b464c9164802316bc3108b7d0022005418b80c10086111c3cc87ab002e134c01d870d0ade1c2c27e93c08087004400a831700b2109c06094a300ae0a6400884270182528c00a831700b200ec9858043088205b445b4043a2d2154c08a84270182528c18b805700b254cc1c981570e1100563108b7d002a010c01d8011088e030430b805b00fa1b2c5788cfd03f609ca03ec44700761c340608011084e15bc30b83970b5a04742ca92ed06320a6202dc2dd002b016c0608015003201f43258653035101f6008805b018200543d280432a6613ec02b805910e21c2202dc01500ae016402182990022016c36580c106c216542ab850480db14dc88e405b8182016c00a805900ae01f40368019007606aca18804680fb010c14c406d8182165400a805b00860044ab384470c2e1d4c03681a50c9e1c7c52590d121c227fc88686c305e501b6060801900764c2c8d6938e802b010c223803b0e1a03040089567084e15bc30b9375261a135c26a86810cbe005403e8297054201b203ec4d700761c3426a86810cf6) (ReplayFast.packedGroup 6 0x479401e8e831cbe388c73a86ad01cf00bc10e403d804615943f4822d0002007c00a853d007a1ab43e08559187a02feb2d953b04c900f67328e291cf600bc02d8e892db239643c283d508e614ca011c01500ee008c7938f491e7a00a43568027886a0872011c0770aca1fa41168001003e005401e9619004600a40138ee9012f016c044c3d51931016e1eb84f90399009e01486ad08660872011c0770aca008c12c8f17004e0794658403d9e5a3bc42608029007a140cb6c8f4f0d7e0f5c0e69295231500f60f2948080470d7403b8e1c803f47fc01e87090046043c01180d9003e025c01e805b0112043456680bf050215641c982ad28662bfa05fc0d9294d0226011801f002a02241419237235a1dac007803b08a20c9a044c559002a00f42c880f3003e196402d82030046025c92a8b5d021a0222011c0e7003e02fc01140898df6152c07a4023803e008c04b801524aa022207acbb705f22e82073c01f0046025c00a92550cb2022492981a700265512044c4fb0125008e00f80890045030603b8f0c8047025c00a9255004602fe92993b52a89022600f8097007a005411392550b22196407992750ab212045bb8b5d0112304a02dc01f00b6025e04b91df270605d204bc5910cb2489c49b81248127357c2958093101e1ff462840938a56357c5ee87f517b1016e00a9255004500f60f88015007a5052026c4cb033500f61bb803d2e0a098201ec3770712023a011d2750ab214aa00fc015003e164401e84270cbe1dbc30c8409298607f404b82cd224a1c24011804d0c0a08d456b85c0809b4e0c9da930b008e2ba4a8c403d803e530c00a9125044e07f40eb82cd007a596c02d80af0df61c2493a8559009a09145bb8237162901362ac9275273201341e586ad17ea2ddc61e80f50bf619e461b405b8b22025c011404d9c9e44dca40913c807b007ca6181fd224a164400a82270e1249d42ac871d0cd24e0c58d93b5261646b45748bcb02b2093cadd402387ba00ecb14804d28a6037cace91ae803f016c089805b084e00f400a80232cb6024c0608709003e039c05f8d9107be4e641ea80f30241039e213840909ae1354340865e81830b7401140bf82fa13fa049c023007a0e2404983df03e2475c2dd938e812707c401195a906ee00ec023870d0a25008ea0a870900b6109c00a80bf046a292c3a187e50ede1f7c33b82ad0cbe03f438086ef0dfe068418384510076008c8d68092817f032c00a80be80b747fc00a80c10202016c0738709015e596c33a80f307be0482092d0612615039e49b8c090b2a039a080c0c100b60e241bb81012bde32d497e410180b603040f88661002a1654604965b020204a41ef81248253555c03b85b8824b1afc1e8812197fe300c3f58c0082030ddc1c48187011d03068ff805b007a030406581f1002a089c0eb845127321bec384823514961f943b787df05561dc42df82e70cb62c74080835f15ca091411b8b6e820344e489994811c95032e8fb80ca81e71b142eb86ad2281039e9da95ee8183016c01e80150cc2099c06087e506b219dca9d829d08224e6411f90d1002a230caf7801300624e3c06c804f03020f1c29680af0ae2039c04e955681cf1afc22f88e511c6231c46886132552393a060c267016208d48688015044e08fa02dc03b2a8a005402d80bf03e2089c93a85590e3a4344add824f15c902fe8fb8097126e00ec0d585a10ea61d6c1e286f30542126205ec7e50fbe0a743778754812f0fcc200405b802a19842ca82670ea649d42ac871d21a2090411381c1168608f4598403d80b6044401e809680b7045405e837503f6016c1bf92fd0a26541a05ec1fb0222016c01e8015118619842ca8571017a0ab414e82270eaa5b5c05f823514964d6c3ef867706621c0420880fb0346024c0118031015e4e6411f926307aa00b41d788c51192234447383bb2852090c24d40bd80b6030405e8120818307ec33085950eaa540c00995ee80b7016c0fd95a900761c3202dc11500b502fe11f90d0811f144c98e405b83f6016c1bf83752756148202dc03d03f619842ca875324ea156438e8248807b07ecad3401580b60054060862116fa00f404786170d92004422792e703064d0c9be8124811f00f49ce801080b7185c00a86c9007a0044047862116fa113c97380c10bee41d402d408f889e0884242405b8b220bd415b4011802a00f43108b7d0d92185c22792e7030603040b9858b268616440088cfd00b6133405f879f0f261c2c0478391059e06bc32e831909c2049205fc015018218845be803d02e6164402d84cd0d92185c227801119fa4b9c0c194c3011e0e446d582d7276a156c05f82a6811f185c00a86c900b618845be803d089e03cc008405b802a1b2401e8011018218845be81730b22059a008c015007a18845be86c90c2e113c97381830182164402d8011099a00d4047813b017f1a448fd408f802a00f43108b7d0d92185c22792e7030600440d2855b0b3e0934422401180b6005401e80110c42039c5be86c90c2e113c9738183018205cc2fb8059268616440d28101045215740ef9403044202fc04783471686197415d82ff03564cb42648128817f1e6c5688cf280b7030400a803d089e185c3108b7d0d924b9c0c185f72986016c4a880bf04261d4406a82b680b7030400a86c90c2e00f422792e70bee))))) (q (q (q (ReplayFast.packedGroup 6 0x1f941ac816115c1022e29e87e901161f04094408b811603c2049c01f0fd2157401e853d002a1ab40988069226e393c82395ab21820e5c1a3878517a249540499287256104c635680bd01e31ccc78a40bd8d5a022e9ef946e807b007c00a803d011602f4034816700fe0376219853d0452025e096844900821f04219853d012d02f601e801f00d201fc81e409791c603c428888df041a168c588947d0789022e01e801f002a1ab40c3403d8116007c01e8173017a01fc02e829900521f0421384190a7a1fa403b80dd03e2025c76340dd802a19dc3d740bd803e510a01ec05d003e0a6401e86ad003e0054acd408b8a7a007c3f480150aba060c3e086ad187a02fc3f2935b2cb61f7c92a953b055a0aac1998359176e1c7438086ff18762ddc570826b017a0bdc0458b110452127c2e08363026204bc6168c372a7a1cfc0db88a4811714f43568bb718760bdc3e08c3d06b22b843b8874300ba332c14c9125011604cc03f95a11d99022e37f86ef053a5ac4ae7808b03ea0a3406e4183803e00540c1818780d2059a0c1c01f02e7005403f969082cf01fc823403d8d7e116c64c401f803e00f40c381131c6d03be2a5812c803f03bc01e801f01f238da00fc01f007a03bc0b9816700d2060a0b3c0810272059c4b1806922520f24a6b80f71f25060e040913082e703e472f808102e503be01e801f002a068407790f921b2060c8738413034608b42a3819b02163e140488fe504720f1cb4490f2833743643c28547086a104c3628df5099e13bc8f5819b11d2377c34e845e83470d7c741919b201a042c8ff85470f0a133c7e190bd036613ba077c03d21f2005400f803d0306439c07784350a8e3f9402a84cf1c6e10ac0858f85219207dc0a741838102060a0d0c03d0222061c71b419b84723f9c6998e6a830f020400f803d030701a48644175896642720b9c0692239059e00a80ef80d244f201ec16702e6104c077803d0d5a1f0400f801502ea044c0408d572a9e23ac471892f030610fc26291dd0cfe0834a6681391bd9060e040816f2bfa376a0bac22d0d5a14f421f8041089247ec10680f108be0f1cb4440f188920104356853d087e1f0447588e30a2224bc46f85a326060f141f780f082e7007c3f480150282059c077822d007a1ab429e87c1003e1fa461e811301020454728835f29ba2f7472d8183091a0a8424e8c3481df00f400f87e9002a05cc0b380ef02821ab43e08113022a43040c6820103b22d8a0b9c01f02e601a4840417382e600f400f91ff00d2390c0b7859c82e705cc0ba8167002a007c01e87c10a7a1ab43f480ef218200d49858183030e075c356853d087e00a420c805f10a623940964187884e19dc61e8b6317ba0c0c27d8c5282eb0a5400f41418fca54ec0a04173822a059e01e86ad0a7a1f043f480150ab204a605f8c3d06b64954334871c801b547c8f6800c807b00f400f8015025243b40b381130d8a02040b94167802a059c08583051f1504a60ba8128830757341c941758102424436291ff02e504a685591ff025105ce6b495fd1bc9059e21986c50102056e017813b843a39ea094c0811cc900f601e801e824b00548674103878e0f24b44912e81df01a400f403d802a01a4867402380d2448a00fc01f1dfe01ec01190c9003f00f4089803d0fd218845be801f01de01ec088810b0206104c77b8edf1dfa0c2c74c41039e4a3b9478b8e9f082a0c2a077c0231dea14f401e80230216430c86380ef2afe3df2077c0f91fb900f6011803d01de1acc011803d010203be0778f0e807b00f407ac0810d3502fe61e965b179900f607a8015004602fc01e8e431b72104c017805b1c96104c356816f045e498c93580ae807b03d400a8023007a02fc20c80771e12045486083d52c2223944298906820301dc727403d804600f40808f0f0102370a080c07b01df01dc724403d807a008c21980ef0d5a03d401781010206020410e8dc082071ab42198db904463c32080c07b01ea00f4017802301de1ab42198077043a391a07ac0230fd218845be801f01ea3b840408db481eb008c3f4862116fa007c03d80771c3103be00a80bf817e3c540408dc8817f01dc03d8e4e807b4e64011d3df007a005401187e9045a000400f80ef01ea040405f8e83021e150a05fc0150fd208b4000801f017e0f54081810f024305bc6d741038d5a14f4209954f11c6237c221816f073902fe08a87e91b92396405f83d5021e379413b91490206231446892171ce20f746c78b9482070f5429e8d69229211dc3f988c5119623444799217098e39c4066925a820303d401784130fd2056c0808e83024239fa080c02f082614f402d8e890d5a0f54aa7816f11c6378446f8443020637da07ac1150fd2397c73286ad0f8202fc0878e511bb209dc5d5828f050e54843d582cf046903be00a803d00461fa41168001003e38746da8e291c46104c35687c101de02fc1ea822f18060f7470f40ef9c3a1fa408781ba807b00f42e180890c4d00f600a80230fd208b4000801f007a03bc07a8101024a01dc7a3412580521064090c3d7039a23244739610820301dc7a440f580ee3baa077c0290832025c077403d807a01dc793403d8fd2109c07a94ab0d5a1f0403b803c81eb1dbc3ef92551f1100f679487e90e963144478875b27f20992011c7e9045a000400f80150046) (q (ReplayFast.packedGroup 6 0x83c109c0791e11083e03c80030d4a1ad43f785af0b8d04de29884cb207a3b2c1cf805300060f5409b86b5208e16bc76b41a1834206ce00390c2834308a40e0807903423c220cec129017a0034088819c8343001c77a8003082e10cc02990c5016706cc01980b2833b044c86081a1041e5abc0ce911b22661ad46b4810b1f2106768618787039a000c239819d0d6a160c00285c71f2a23dc07b91cd128a3fda107d6af03b70f6c34141a1822607040d091272236001c7868253242e3fcc46980f7118e3e440ac8bf8834306840c681c12182044c20b843302ba017486884cb0a621e1c085848102b2076c2c1808523d6218442f88e9110e49f422f86a50d6a073c58589af160626b4419881907e22bb4586861506761f120edc1db1f1a17cc88c41db8f0e07340d98f8e8343430408981db041e068486090c3000e06dc770420f8226083c88d81bb2135083e107825301f23fba107c787082e06ca0edd119224e06dc84c41c187aa5cf20d0d4f32235067626587870381003605e800d033a1f8414c419d801a038a02fc0070d6a076c39c400d8252017c05e819d001a06847218003041d068635a81a0833b04a405e805f001a0674107c1151c8d067609480bd00be00347228e43000e36e40298b85021a498a006c115033a083c8e5807700a2105c21993991e1a498c1cf84cb0a6211e400684ed0c524f72107c03b10b60f1c1ee91cb00ee4e6478694710d6a000a0cec10d033a001c88d8f8d1b0614e20cec077273202bc786936d24c5017e05e90d10252017c107939923964e6401a8d4b033a155c88c806d091a011c0d2861b272630b20cec19d041f038c721419d9c86179486093952236132c3c38531033a57f47c6418388ea09ea02fc0070532060c05e90d100be04a2103c02d010e527c0e9c8731289017e003805f040e074c05783c9015e36e420e8b410772234c463810f26d2498a103c0071c961ad40878d6924c5017e003841d073e00a42f2807701fa3acc02f885110a64fcc47283d527d2188c32041d38aae16bc1ee836701b9060e0038299000e02f409481831c5a43042f280771e1a3acc3c385312c35060e00381830d4a1ad422d81d3040606860d08e4a840701dc98c947083a743040e980af083a4f0c6dc87870365074e03b8f0d0996074a0d0c5af06cd060e00390c107aa060a04ec09d1c95060e0c18f0d02e71e1c0b9418380ee4f0c0e680f724c502f60d08183017a1b0408994f881a7078486940bd8306068406981131996020c03d810704523b3c22480bd06d5034e0c181a10252020c040939901a602048e58e5b079e31d40d28e650c220e8420b86bd086603f46a68df083ff584c6b841fb80f63b3a0c1c183000e06840fd81f6830701ec0c181a1000e020c0898ec88307001c14c81a1022a060a0fed2950259060e00381a102521c2435e85570a6e060a06ec53701b907ee08995c283ef020c64d41a1834201ec1a841f58d860f5c5fa41d9883611cc90a83cb267106860ec90e503b206840d1c083205906860d1811100f604a429881d90d7a068477c41e583c63f820ecc1d9000e13620efd5a50259076609486bd0005073618488fd26bd0706239852f29f906ee1e59304836f11cc1d888fd02a902ce31280b2836700cc029843907964854059938d0cdd068e0d181af810238c20d1c6bd0252001c04080032785068601a804702ce05ecb41419b80821124ac296872cea55920c3c56307b639b20c1c953040e2d5a0b9d18b230e08120b3d5cd1ffd055626584210a5e1e1c27541298252432209fc479027e4d7a094c07b02523bfa0a7c4730a8251dc8a44131a9fa189446e4129800e439a078ce5f000e370a06ec3d517e903561ee92e0817f078c9ed84f0817b113c9b793f1020e03540aa408b811601fc03b80691db5022e70980790a0d00f605e808b003e1fa406e854f017e00f43568128807b0374045803d002a020c89e40bf81ba153c05e808b007a007c3f480150aba03c43568167020a03c4356854f08561fa40b381ff022e2a5c21a80831fea447489880bf1f2503c62a7842b0fd244f4362958b02cd037601e801f206502fe267814e817b022c01e80bd00fe020c72440bd803e022c01e8e0d01024102045d3df007a02f4045807f017b007c01e8e0d00ee01a476a408b80f201a46e1403d807a020c045842b00ae00f4362853d003e1fa400a8229017a1f0405f84490f5e1dbc3ef877105cd02fe05e87c1003e022c01e86c5045a14f43f48015017e157408e80dd06be525206ec22d072e2f74a9d8b6f041e3b2205fc42b0fd202fc61e83ed06be19dc10781ff1d9902f600f808b007a1b14116853d0fd2005482e80bd023a0e5c828835f0abe2f3205ec433002a41c48ff80e72049025e03d8eda811700f400f801501061b14219853d0452022cb9b8081012e384a045c22d053100f600f803d011602f407880dd205214f43f48129823a157c0b340dd8fd200547278e030f820372078c06927be02f401e801f0fd20054a3787c11c0203762af853d0fd203c205ec03d003e005435690cf00d2005405e409383ae1992045c03d0a7a007c3f480150aba024c045813100d203740b381292b56393a0b3c397068e2f3206ec01501ba411a098c53d0fd201a4721903d224610ac3e08c3d017e19dc0ff834682531f04078cc3d017e) (ReplayFast.packedGroup 6 0x93e240823f1df907d609382430226004408584810aaa4e7428080f907be09240fa8f131e12171c25286b517d507d6240853503ea125c7918f251d6e3a7c35e8431048907d60fa824f07362faa0fac2590a8207d2093c1272d5e090c0898011021612042aa807b02b20944890911b223e150435a8c1284a3090c089810b00f6056409382471f2200b48a488cb0f7a03e47f980870136033495142478486044c008810b02b253dc1e384810aaa04e4123894d04a21ad47fc862b1f2d09467fb862b1f29093e36186bd233d049e21b82430226004408584810a6a155407c826300f6093c0ac812722423fbc7c6911b048a3bbc9c988f7018f23440634127874210dc2aa826b11a62394a3c83b9018e049c89a91371fe63e44352802d2292021c60988cb09564082093c25103a21a943368ff9024e3e5a135c8f9118e2fe47cb8f911ea60ea41a0426380f607020eec2630826077475c8f311d42595c78c42638d621b0c7a741dd84c63cfc7a181dd1dd1098e12c825f03ba3abc74b96571dc5097e7618eab01d63c8212ccebf1d4e03ac61183871e3909261e7824884a33e641da8ffa849f44648938ff11f1e03ac61183872181031ea3c80c70771090e1218e2d00224e7412184b8849b0f541ed917e84933c8c1eb8f34848b150423a819884870044120d39d01e908fe1cd8138844311d409cc541182502fe1df94e90e4102f64218847237e548c17440258f0e0e8426783411152234c47b80be80230034008802501f247fc0858113022202f41108f83218e43fc358813884431204110823da1823df4af38274847700ec113963312c508860d082210d6205f62a08475182605f4a6e8bc7044e08ec5b94221882a43b47f490df07aa03aa0d0d4b71f161ac406e40bd804a0444089810b01f202f486081c10c75060e1ed854103050676298827a817b003400888c3004a0444089810b23fe03e405e86b100da05a67c18139a1ca35a487c406d80da436429890d51fbe3dfc11c90d280db1ac406e806d21c604de016821c80db10540368fe121ce015477784c5197d03767c080e71edd01b61e4806d012102f606e90ff1f1602f487b40dda1b245348af915900da3e8a05ed0ed079201b4b2b900c80db14c426583c9087901466f28e891cf614dc1ed84750d8609ea022c537017900960128e2d00a2009400680110c422df4022842700da399c7328e5f0aae1e9435885372732024c72d848d091630b2036ce3708260e7c0878e3d0d620f546b493e91bce238c2ab80fd01ba37341ee93f3098a376a022c025001a00448f2862116fa01440228e651cbe3974358853700da120480d8a792732024c72d80bd891a0f3c26280bc80db03649589398808b0094006801123ca01147418e750d620874016807b1bbe57f46e14045873e009400680110c422df4028806d090201140498d57203604dc3588d6914f237746ed84c512190116008804500db0364958869a80d700bc10e93c280a30094006801100a2390c7258e4f1c92076c20985090a6e57b46b488e51baa23e408795771c8d0146012800d002201440d08e671cbe398429b83db273201ac2ab8f5517e901ae73083db1cbe14dc8f28e5d2bfa406c13d4051804a0034008805100da38dc209806b1d223a2c2f691cb1ce501ae2ab95fd00d61ac409c406da3ca01b47418e752bfa1ac4094c527043901b60368f552bb501b61ea901b090201ac358816880d7379474486c31ad10146012869a808b01143588d69291d011603d8dc8804b0034008862100a22df420c857b006a01ac04988c301020704868804500da44748919119098a0e8424680bd22361e9407e810f1fde3e3433e819d004902f61d084cb121a236c4698905076e19c428640458c422df404981c1008a155c3d2811502520f340eb94c3210101163108b7d0126070420c8221226244a42a084732b2e01144658ff523d649b407b8f932bee02f42794221805218845be80930442449c2658288844314dc014862116fa024c0e08419091a57f40ac8891019a4ac2049c03507ba584c2d9406b8af61064006801100d6020486881db2bfa03f4049806d223e44748918f8d1fde57b42f684d111ca446443a937112c5024e2ab84270f4a03f400895fd219e432404986ab02733d5406e4093873e10647ca9149118a233c229809280d715ec01a800d002202040ed95fd02b201ac036911f223645e488e91230d5609ea035c15903b600a4a2c88c911ce01ac89e91310d5244e2035c02902b2076ca2c88c911ce232c8f584190a6e4fa4035813904421aac8998ff71eb23e52110cf9928ce44da035c1db00520564a2c88cb23d612044b1806b07be5a5c5f495592851068635886c322fd06760eb812b2e4505a67aa8bea81273fdc7ca967d25ee183c04941379bca3a0c73d81338a62142a094c7a5084e59240b48640817b1de40eb95a8801b02f400690cc800b14c426584af000a4c7a02fc48d1fe100360ce800d017a04a409b81a1082e04cc03c822122363c2408c80d5020e017c11acf8d03b623b47f7422180f2001c78681070232083e7598c611d3504ce81e903f000e3b2c08c8f61020e45247e681330ce5068621982290a6e068400391192236123408c8f8d020e21fc7f741a18452084c114841700f23c3478581190c7904de05e81b3025202f40ce81a1026e))) (q (ReplayFast.packedGroup 6 0x1a7c1ef95db00a204a46b48de10bda376a028d1e500a23a0a04ed3a3028602742b280110d3e020403d948f005a03cc0b8869f0b5e1b3c6df870908620f242a3968081e700b403d808100221a7c6e283d726be2324473918b1b8603cc00a81718e0e0872079cdc500521a7ca4686df0aea253409f8db10df60e1c99840b78a8e0bea04ec10d028602dc00a80110d3e020403d870707aa027205bc14301b24a8c008869f00e2020403d8d57013b1adc07b8db080d708ec9b540298dca00543714011816e01ac014801500221fa400f939d088a05c408981150aa605fc04e80f30d5a58a495191230912033406c841307aa152cb2a8f98813b1fa4b5780f10a9623fc04e417f8fd208040bf80f30d5a0f748918e4f2c020f542a58b4c82ff38b410080770a960f9c5ab417180d600a4008801f273a02dc01d80150fd205fc07c95ab0216089c0ac8481043e05c435690ce82e32dcc609817b02e2012456e83c700ca182a0bfc0b71c5a00a4008801f273a02dc00a817f0d5a04020bfc0110052007c9ce9399016e0044014801f273a0054060c0c102fb088c21a8100816f00a4008801f273a073c00886c500d600a400f939d002a02dc8ff810b044e120403d817d0b123a7c792847516e505f6362848100f605fc0be816f1d4505f60be81a082ff3d0c0be8eaa816f00440148241003d01ae0bf80290022007c9ce806b23fe3bd403b8e2c80d700a4008801f273a05fc00a806b02264e64080816f0d1501ae0148011003e4e740bf80150fd2087c0e0806b01f256ac08590c10c16430c0ac87cb086e104c0179459119623248f588e7016e117c356913680d707049cc80af0aca10c408086ad2c222394463806b00ee1294aca406b80d63862080c1011e2905fe0148011003e4e740bf81cf822603d20bfc0290022007c9ce8015010201ec0bf91ff0aca4e6405793c31b920f540d2854707c6523c47280f711f236c408684cf13aa1bea0bfc07b0052004400f939d002a05fc0858f051dfa3bec74c8ef9034b0f24a6b417f80f6020400886c50052007c9ce801527321c1c0358db4828702049e140f1961e4e0c8fb94a681df105c0bf915107de53bc22f40d1886258aa065c4370866370a049c4371b7d00a604990cd0126430c00886b9012600a408985350fd23454065811121821ee43c180d100765abc98581db0eb6313c18692910d721fa410f843708be239447c88c701dd034608980110fd21ae408890c10f06087c0c6805d02ba0f5460083df0b862ca40e7888b10ca212c042843708be239447188f9118e2344077912722920ee47c8848f01b22b6416480d081df044486081e326be3f7407b8f7c8197345400886b9012600a408980cb1dc23c3401785470f0212941ea821d07d253f2065c437012600443f480290226087c35c85352bce117c47288c723d2426c35b935f1fa603dc7b84093812643ac04980110d8a00a408987e91a2a044486e87b900f63d043c280ee81270044362802902261fa408887b90126047c065939d01dd032e3f492750ab2032a049c029022600443f481110f721b1468a807b012603be594823704962de45ed83492499032e3f4811f0f7230ea049c7810f063c6a014c0f1042a03c469280110fd21ae407780291c86352c06580771e124e7495881a50126057c30d91230282446424688548197004435c87e903b6447c3a580cb05be472c784402981de004435c80f11a2a00a46dc843707aa01f447288c72292375407b8def0d6e043c72340299a2a004435c841700ee0f542a581430b8600a40eb85e52dae3a6c0b793690406232478588e7086204b2014c54b07aa00a435c84172d5e3c2c218845f11ca214ca8b4143802201dc2a583d50d721fa4788874b019600ec985875b2a8230e2077c0f101de430a093c14303f24c0a077c0110d7203c468a80ef1b7238641ea854b086e077a077cd1500221ae407880ef0b8601dc77081e907aa152c94f8121040602ba077c6b903b65b3430988cd119214a447380771dc20f840774121882e10c41e495912af103c607886c101e2570a065c3df01962ffa078c0811c62049c0088d15010207d401d80f107ba16bc03d885b02423722078c1271a2a02040fa803b00221b143f4807b1b8a152c3a5930b0eb6146c61c822101e2154c9e1878108e6313c6108b212ca108866b491ad291d07d60088d57015e10c403e88e5118e4524086948e824f06bc68a812703ea345400886c5010201ec6dd83d50a9600fc1af87831b9216bc0388dbf00fa239447588e32516231c47a88d10c72452440985711b5e1d2430296b92359049e68a801103ea1b14040807b1b8a36ec2a585750e960d7c3c18127102507d60f086fa804b107401286230525049e94489608023004409381f5273a3c1a093c1f50486049c085811101f20054008855502264e7477c848107aa182c77e8413047e1ac412f41f58486042c08880f9022601ec11e4127802215541218113273a1404085812703ea0884b5782388443120478484971e4a3a7c35e82208473004412180f9024e044c0858481273a0f5411c8f0b1e1a3acc74d86010c1508e6008939d0486155407c810b02263bf411f85410d7a3cdc75482391d8107d60938243022600440858555273a07d41278f09048e3c32127c48104a2093c79282211d3d094636186bd1e99) (q (ReplayFast.packedGroup 6 0x26607e80bc8053021c0148098848f152c7154245a82e079c70b42438a82153470542418a9a150476941b98a8206e211fcdeb0d6e3882059c053016504c62a0847308260e7c017857d0262087211ec54f2d7d08ee2099369118a232c46488d10f7a239ca09812c82ab132c298878708260e7c239800302aa0fc431194be8473079c34741e988e615042678413073e1e1c35b83f10c464afa020c4d3084e113402c82e70c32584c4b180412d0e11ec0f483c4816f02dc71f423782de4382113c5531c520e9c71540c9a1be09bc84840c3808211244b18297019215ac061422589022f9a110d0d91d4a03ac75e421f9d4605bc7a242159c6e04cc6e9420b843a38d2101c087005609dc4a2887710d6027c25d80988403079c13c41ff83ce435a0fcc7a90d1907d63a8935c83d714dc73f41e989a6124428b83070f5613fa0eec6db0aa2247c2e441cf871e155c421884726b6548437a41c18d3e07043559092838300f474541bf86e2383429e8e14837314dc8cc41478a6e4a5a076c0410892258c9b5958519ea051c0768368835f139c2a4937a834b1a9c22480412c260164112829f037e0f145618324801b1a7c35c800c83431aac65383d12811062e3c3818983ce2da20bfc41507c657b4745417d8f0e03be0f380ee82e31de43c0863282d307ac6db416790de4ea20a1cf39002a3cda093ced9002a3b6a080c03502ce011a079c787083615f41d880f3119a0fbcb1640f3883624041d840c1889a00d402c93e327de418c2128225256206e417040af886e0912014c4b7013d009e3c3854101dd004601390c30052472c0608027002202bc36a90d1005257f49ce965f0826005434f81c10a96117c47288eb11c6231c49788df26d23e4c7c78f99098a049a060d3c9005102be01381b3005300a401390c2805300a401380110d3e02bc08980c10daa03e48ff821f02165abc0ac8413038203ccac687ca818302bc08880c081e710c4a4140c180525abc01380af0226431c05780c10216009c008869f01e6592c09b8f9681e7009c057810b21821e1c209814f1ef9030601381c1218202bc08980290b86004433586cf21a21ee406080f302b212045f78d730bf2180c60e8c1f184e2c2c165826881e7042c0574067886e019c42e845e81831e0c3c29134815f030408a80110182009c34f81710052009c008869f00ee3c340be96b70b5e02ba060c029004e004407980150daa434406081011c9e05bc0c541018182009c008802901e61b548688015020201dc0b7814281830f540138011005203cc36a90d1002a1a7c06087071c9e391ca6b817f1ba9030600a80110d3e0302079c02700520044b1e83d501e605a4b5781888317043c6ea41898d3e36e47228033086e043c07e8dd51bde00b48a48087118a232c46488d10f7a239c13e4169a22e179403b96c30287043c74d40f387aa0044b1e802721821a7c0798db91c9a391c21b86b70f0e37bc0a780f71ba903ce07981eb222d03ce03b84a5041500a601390c301e6009c0a18029004e05a407c95ab021608f20b4c02701e600a400a87071c8e004434f816900221a7c01380f31c8e00a400a87071c960f5c0bfc0f70d6e37ba014c029022a00a40798011004e1a7c08881719b72391c21b810d02d304dc6ea402981e6009c0148143822638b2014c0272182004436f80290d3e0f540a18f13226a10dc0b48f9708f2595c0ce847f1ff105a601381431e2610dc89a83d500221a7c07b86b71ff1050e01390c700221a7c01390c107aa432c2ba813f028600ec8d68f7c8287009c2dd8f7c828309dc1ef81299b1e2e42079c4b9004f009c08981af004e044c008869f010203cc9ce8007002a04a4afe86d501a504a67bb80f28213452494a807c81e7020401381130d35034e05b806a80df01bc6f240b79c7a05bc6e940a58afa5b42038cdd71bbe14dc37a406f9ad23a0a036cd691cfd01ae7428d691bcd01461f2843a804f01c4872807100a2009c07c803500ae00440c4806b23fe472c088930b21d6034c696939b0dbe1b8402392e121c6035ca7a85ff0c060e84876806d063e02e40bd88410ef2469449086851fc101b605294a880d701c4028802701f24e7403780152b56042c8bc806b00d901be0388051004e03e49ce801100de1b7c06a95fd022245e4036c06d21d901be07c939d006a00440c4869f25b201bcafe91fd1aee07fc6618cdd08660f3c122407180a2009c9ce80110d3e001c6028015021601ac0b4939d034200b4461821c804f01ec77c807b1dfa00440288071002a03e48ff95ab021601ec0d0802d08261a7c1ea802704bd01c60c5807b1dfa01c401d801100a201ec29a835102221a7c8d680f307d20fac23985411dee1e1c641810880e3062c05b8051002201c400a86d50216136403d8efb07923c1474c94d71e0d01c626c805100221a7c088807100f6042c079c21d005a3a6205bc18b09b200440148051016e005407c91ff2b56042c079807b049103ce03d81dc816f0044028869f0b760444038813700f63a6204ec3db048901460d7809d273a004434f80512bfa02046ee8d691ce9014604e91cb013a4e7400380150102004434f80512bfa1b540a080b701e604a42ac84811ad211cc60c8de682533a146ef81a51cd503ce7388e831bca0f24a3d918a80a302749ce8007002a02048f285650022) (ReplayFast.packedGroup 6 0x24944648417075e4a7c03c802d080900fe034803180f23be200dc011003600ec222870d006245a40428115007d021601d822d00024c2c96a96aa807f00c400d85af0022154c089939d0b3609f401f8fc5048a08243318b52807f09ec70e8dbd20ca39447308e6703ce10dc3c183db052d00c600d96af022a006c01d803100960f1c023930b088a1c340878113010a031c05b8e651cce17ac01f40858022043c11680010226134ca8896ab1c6200e40eb8dd3005a38e4b638e3c807306140d4944129c100c608980391cc20f5408a803080731ad40424031a11a3a24ab7929e8037004411680010aa6044c9ce84d30a02006c22591692556043c05080390da2029407e80671c6200c405ac6b91c7d00c6008822d0002563c1e380310169019e368808f045a00041c4927304aa58c4b554031802208b4000958f078e105c132820d042e5aac8e7930b030200c409580110b32152c033408f845a000413395ff011d02d67398dcb1bce37f42188033005a072201cc01b22d2154c269844b25560044116800107be563a00dc1150022028401c8113273a006c07e810f0e0e02d47388e650a0e37946fd8e9107aa00cc01680870d7208ea05ac0b70169031e11b8dd6816b396c7288e670bd60f3c01f401b8022154c089939d071e1b6cac38b3f021e4fe414580ad1c7a043c0898e311aae006c6e940ad855a54b200dc6a50022103c0eb8553071e1b6c776822d000200b4b508571035606140ee8779003624944649148807300e40898e38807302842e195ef007202b436e85c307be03c405a40ad822a02842e181132bde00dc01c83df25a64f34008804f0aa6134c0a295110fae14940568c472c6a4ed4379870527090286008822d02ba139c03a4085822a043c2e1859b010a4e740898707021e105c07e80a107ae358446688cb119214a43de88e708be38bc01781e7054a47cc13b825a8143105c732816b1ca237646f8861104ee08041ed89250a5221ac47580292bd902160898011082e38a46e88e1d0c2200b48a484770aea05bc66488cd1c5614a41c796d3022a1de470d8b8906060a3c39a8bc480eb0004114801100ea1a7c35286b50d72021405090fb2202029697f838f2b0e155477685b7042e1d44b5540a18d721a7c00881130aa602841d38e3e8143044c008827b022a09f2042d0ff022638f203ac2290022000403a808521120424063811101421b4416a81ff078e439434791e90ef223343468529014a435a050c011022245bc050915d23121a3c3c187790d1a468a063d39d0022397473b8dc11cd21b441e781212af209fc29680c71189042604280110aee38d408890e5005e0f5ca4f88cd119214a447380a10d1e4bd43bc83eb0d1a07e4052c0a52201028608881fe810b00440898553010a042471c86d1074e0b541e3811500221b442a9810f022602842be802f23d2233446588c90a521ef4473814125ea1a3c2d383eb01fa07e43c181951bcd07e603e90e0832b09dc3c180291bf905060f39416814337647288e6704ee1e0c2a58ba1014230ea084c011021e044c335939d211a374470e8db50da2389421b8109044d02162a981130022170c2cd80850aee07e40ca80850b8600440899155028241fc34787790f061a3471f41418022170c0899155010a15dc0878e5b1bb20f440a041f98aee170c2cd8553022600440f39155032b07e41ef83db1c7e152c5f940858b86043c089939d082e374470e8db51c3e00b483f949f086e231446488d111ce0ee422f8489032a091a03ac229010a086412b810b0222098c03a829b21ca0f5494f90fe853700440eb81e7081e3e7c8af90e102de451a03ad16f234245748c4807484c700440888417214e42dc25890ad211a3dd484183c902de11dc8a4848121722334462838f0db61554207852911a2304c5e381d7234a0ee418084ab0b01095e0088e5d1cf639dc7348e2102420f2494f827f03ae103a10cc10f04320a84089939d04ae0a6c72d82630547355c94f429b84ae044c1e7829a8543044c73095891d124a7c08a956e853738c494f8e3c84b700a46fd42578022044c0eb840f016e219a11bce59046e394210cd39d02261c1c6e88e1d1b6a387c0168d57006603f4108cdeb0393021c11d40858452170c2dd8084838b072471040858b86166c114939d0022105c04281c50aee072408882111256363c1ed848117222f9c13b8d6284233e9c7de8ea32e2e3ec20e4ce5d1cf63704b8b8e68838b429c85b84b1215a0a6c7ba40858b86166c114939d0022105c08982a129420a8c49583db17ee2d3c15286dd04b6095c01587e915f22f045b882a70392071419b90af117222fc4478863010a00cc10c8210854f396cb638262854b37646f2802f2d8d0a8e08985c30022079c08a9154854338747148db51c3e374414dc02d293e4cdc653416788ea033c0b38eee84fb082413e4297acde01f214ac27d05270cbc346428d84520a0e03c8efc815f0f6c05742818d6a08ba13fc5410ad909f6369940e84f71ad435c8e8a84f31b4c19a40bd871e02f213acde30d6a3782139d08d0d6a389a137d0dd0d6a395a135cffb029644f2134c7a50aae13fa131cf3900ee39c212fcf9302963d4a12ccfd302964272128c083049f01e477a4051806610d42d280510341092e9ef860c84934f7c717852d0a9638fc3d286d9071e)))) (q (q (ReplayFast.packedGroup 6 0x7bc11680010222042c62383df00761c34023930b02f605e40b680392d5609741ab93d4806301e482a402b801e012405d802b00d25abc0188228805700ac06cc11121a500ae06c869f0d4a1ae4085802b045a00047d680a51f5d00ae06c86b90d4a1a7c2a0841708ea012c47d886b01f208b4000908504ee00ac04f80872006029480240d98a8201a4b578093082e03640f1804b1fc203dc06e40d9ad5e105c8f588e901a2438a05dc0492d5e01a4116801b1e4a01e403a40b58d6a1e1c94581892109028e20b88f90a82012e23a80a28093003c00d804b0092010e03480650d6a0f6c021807d020a045c05a8f6500f23a7a05ac069045a02b4767835d1d6e00ac0b340ad886e01e404e8fcc80871e1c2a0806900ca1ad411680ad1d9e4064021843703ce59bc0e840ad8f0e01e4077835c80fb042482440659e5201e482c404980ca00ec8d6930b02221204143854100fa0f1c1ed8703009242347d5827708ea05ec5cb407d8a820444034841700fa3eac74f86b5086e117c49180b480fb1504088841708ea02b403e88e511f2028c86940ad80d208b422a84371e2e05f41ae407d882e117c03e86b52302452c846855502c50196088806907be58342a08065015a0f3c25340ad812612041ef859b082e117c47288e32516234405a847517ce2f9405685550f722fbc05d9479280902ee8b59241228902d67d58f9d03163dca056cbe717ca15543dc950f17de2fb408f950c812710c421b8f2280cb08b4000869f0d4a1ad435c917f1af64604ac7821b0176055a025c01b21c900de23984c2801f0b1c00796af006d003e718801b001e00dc222803b0e1a0434807811b045a0004034841707aa012c7bd96a7008e4c2c34f80d72b621c1c2a0845f11ca231c5fc9094809738c41ea801b001e0434240900f02360e7c03484171f8a166c0328a73119a231446588c90a5247ac47386a100960a5413f827b08be0fa421b817109d5012e3838e291d1200bc35a821c806f046c0078e3100d2006c20b80931aae00dc086900f00961b44b5395a700ca2324473829304fe02d422f404b821a403c6ab806901260e7c20b804b085e5a9c13f869f08be239447188c717f2379434280fb1b99012e6ab80690126105c807804b04fe019446488e708be1a9425a4065a3d22fe46e8404b8902403c1c1815d00d208b42aa9587081e1b6c07d80ad03ae012c09c86a508ba3114714404b8fd2170c1cf8001082e1de442185c90f9e1f5c0d882ef00961a9422e862d0c4a0f046fd8a6f1766039446e404b978e2c1c2f08bb4806f355c1c1815d05e208b400083df021a403c2408bbf00ca3dec0f696a70096475c9f08af7006e069c142859701b24b4c37c95b081b30b0c0c68b130dba2fa40da87e9039648a414840659f8a166c8078224801f0504718822d0002006c09b844b001e00ec2d7870d1c6a036404291ad04360ddc0a287dd201e120498087b9184a03c45ba8bc915be30a461380650fee161206cc01b1c6204dc00785af07aa38d4034820904fa3f142cd87b9184a09ec5af8061282e10dc0b4400f80d2024c08d81371c6208b40008d57001e1b440528e2f016a05aa049c4310125003e7188d57023604dc00d842d07be4f2c025804f001e0364807848117de118c3dc41379c6201a400d8707035a00ecb5791ad07aa38d40d4826f026e375a0d6c0690e0e38c46ab811b1c5e06a60b586a51c7905ae0b580f70d6e37b20b5c787082e053c6e9411b803638d205fc0d920024c72050c05503d1018610e802d005e374407b823e8037006c050811b017e015c21482fd0c1e041c08c806103ae05ac00381a90b5e3b5c664802d03563a540418e9a835701e403d8f60835308a40418079041d05ae8168083218502fe05f811b8142006c0b580570852041c08c893b00c2075c070811b00f206060348180832b31841a941819d62318474c411b85fa183c11485af202640d40178cc881c301a40c040c7882e08f2050c01b0142031c070811b000e065404bc083012d065682380790fdd046e82e80832245038607080070852041c08c806103ae070c08d96af2bce3b5cb63802d1ec201e474d411b882e08a403c8f0b1d363acc1a2886c81c30dbc81680830425031e00d80a101c102fe00d80c7003602fa070c0bf018f001c14c40bf9c0e0a6404187e08143028408e801b0116028405f801b018e11140ca92a307ba58a4a7384950352046c07041a980d20df469a85f127f25b520cac0a1017e031c01d84450e1a07b400d819f0236011c0ca80e0833f0ab415881ad0b424d640d4419583da01a414f829d06fa33ea063c01b00d208a4a0586a5082e067c08d80c6817f006c04586a500d2006ca1380bf2d5e08a4acc819f0a9a048205fc01b00d2509c3528707082e4cac1eb80b71bfe4a7c20b80690d4a509c61880b787ae01e42a68db5247604b2050c069003602dc01d844502d6015c083811908525abc030893b017e075c1e380a11e0a01e481c40a180d2060435296cd2cba028494f802d1eb9060677c8079205902de05b948902d7006c0a0c06927cd031e6e7854d01a24a5462140b7803608a403480c7006202dc214806103ae04640838069028201e477d414180d2105c1e48079253e3a644368352821301e478b40c7845201a46c6940b2b32079c151808a816f01e478240a1a34e) (q (ReplayFast.packedGroup 6 0x451c7ce84cb2215027604e90e4806f43a4034803f0d6a00da01fc433086e3c9a01bc01b07b6044420b845f11ca439405a90d28037150429b916c801f044c20b81070232003c006911d046a40f2007c11301c100260038009003601a477c8135003601a40a9800f07be0444b06803722c645948b08fa50d6a060a01bc417006e00fc35a845b22ea17cc7d5409383de311a01fc4170a8208bc06890d91f52028c4724037882e45bc140916c80370f7c20b800d223a446411792e11e11003e089803e8013105c7218e611cb6397c03486b5045e36f2003c037010600dc004800f0036001c12740378012003c008802bad5e08a200dc011038e430c04180d50451003e004800f000e006c013803700560f54041800700223b5c00380578aea1ad42a4841700f212941d588cd119614a48f583392c7243040828eb2806f006c004800f000e00dc013402b801e002400385f4804f009c00885b4804f004481f83d5035e3b2c8218233086e1ad40fe400f8012006c86180832186003c0088e07045200ac222805727c64acc7e6812b004e045c7b294631ddd009e35e904903c2009a02bc01103f500de04180791e1900ae1ed9058801f004482a80832235002600d800f0056002449d83f707e607bc02b809f006e02b4049802180420f1cb5784590452170c0c68069014e02a4082842f00f23a64a628f590f023b12054c069082e11cc03c8e9d26be033c2c094c511961e0447982ae814f00841e396af08b208a40348787298a01e474c4037813e24ec1fc83f303de015c1168001082e012401083c707be00ec3868047019a026c08b80ff014e0b8405480ab017631ccab284c90ae2150423983ab257e232c3c088f321c200dc882848926b20f1204dc021078e07bc03484170136152405780c50192041403c8ea71d260e6cb1c88fd0465032603480c780f23a72062c54900d2105c9af843d298a01e446483e90f02239c22f869f0d6a099c78e83851ea102be2a480690f0e531403c8ea70aea4afa04dc02107be00ec02380cd078e01a4b0a80af01363d8c7b48e95020a1ad42a0843703323f3204dc02d26be232c3de809b010e3f340828108815f1e1c0578f690aea150495f40af8f0e105c0a7409f813e5abc05680a50451024e08b80ff012502b649d83f303de015c08880f90216311c0098047018a05ec9564013802641a40d385930bfe171204fc04900d2019e1419030804307bc02b931b188e013c8eb81170641002e0348f59298a01e43c38eaf020a420a004c00f00425abc015801b00ce08a40528459013e0f54034807927a2002408b8ef680134f448f488c911ce01e446591eb11e61ef446288d10afa5abc034822d2c9e02840828f191d3a10c409080cf274e08c4a6280c72bae002c00487150c62065c0ea83ba814347a446488e72d5e01a41168fed1d7207cc2188121018e1a7cb788ec4813f0f5404f9083020a045c077409f80d21e1ca62809f01fe01e4773835308620282052c0690505019e00780212d5e00ac116800102ba044403380ad005e02bc88a83d5043a1a7c3528d53014a0322057c0e5015b0f54088908301f201a476f8053086e07a47e8406782ba0084b578066813f01e420240218b3600acb66800f00d2006c056809f01b60374057802f01f603cc078809500f20082078c54909020f5423992bf01e218c45a840f3805e03ca07dc02f01f6045c084c0f3209d03ee01784812c2a2d442a083d5257e18c407840f38d6a03c610e83e9051102be06d8069211a420c35a8105022e02bc077c079032a1012057cec71eba02bc7e640ddad9a01a40eb81f321060f542a091e9119a232429488e70b4e1ad478e8079209d036e06e80ff01ca1e1cb668069211a1ad41eb80db1d8e1b9c7e640dd81ba03960f3847301e503763c396cd211a1ad41eb813f1eba036e2a492be813f01a406e809f022e03bc826409f81ca0f54b66848101b247a446587bd01b6585404f8b5081b701a4077810500f23a8c06d8eba81df01e478d409f87aa47a446488e711961ef44668849005e01a48368ed32c2a3d9c82686b5086e04140968fcd010e027c04d818f0bdd03960f990d681bb0f54b6680d923d2079c46688c90a52239c06e80792061037603484070d6a09042d340d9896201e480e407589020bc4b668069051a00ec02394fb00e902b62cd802b2d9a003c00d8111015a5364240854108e6303c2aa8cbc815b003c088815d0056006c03390d700764c2c08882bf0b3602b2062c3f7261608b4000804701ae05ec0bc816d04ba4f5429180c5017102b6b668481050e01d67c1908908ee09dc5cc4067845a01d2015c00f003600ac06e96af21ca019c01fc03f0451024e623822d000201a40a8812318e6029c2ff826704c20d240de804705c20c4c05581850991019e03496af012607bc08880f9081e311c1e3854100ce027406c40678d3e1a9435c826721da36141bb8066813b105c22f88e511f2079203ec09d020a01f204ec06900fa045c07280ad1d9e3ca474f8eb7019e11d404e8eef086a23ec79688e104f205dc79740e58d3e1ad435c8335230102b60328079015a3d9206ec04901c102ee0f782f1188e0f7c01d804712760fcc386804900ae08b4000812318e652e405382e10156159ca7084c90b2e594437782ed09420de41a5834d0ac24f52024c93b07e6) (ReplayFast.packedGroup 6 0x43c708400d8002437481b8007005e00040898de3229209dc07e88cb1bf2002e3de80288013408c0898e26800f43ac000c001000e00240718001000e345465b400989d20042003c00701020002003c00100fe001c004903d00d23b3a004c007004e0042003c07700030024b57800f000e00040d98ef4800f01e4000801100560022001c07b208d00060008009000e01a4001800b127610a40138013001a045c0108efc801b00340128093078e07bcb5782290a7e009c49d8429045a005c639857100623fb4097814c80631e1c95f4025ad5e08a449d84290149004e0048001000e01a4001800b001a24ec21481ef0222042c207809300263f643dc8559008e05e4133825d0da2180ca9d82b31e0d003649d842900d25abc0a984171e4e3ccc79e83c9001a116400b8ebd00aa3d64752811703d24362006c11101f2042c110400b8006001c034800100125abc0068027006208a429f8037023a045c0058ee71e623a842be804c8017045c082811d05e214fc03483c9001655e409080a1118a1a7c35c91cd004a4ef4756400b80d212c40058e96806f001c004800100060034b578069004e00c4114853f006e3b7c0218f1907aa00fa021c53f00d20f2477b803fa7a23bf201bc00700120004001800d2d5e009c0188229020e04640c0403180d204440898efd01d206dc77b402780d23be2012c1f32de100360348efe80070024b57813500060004006893b085207bc00496af000e105c088810b081e024c00987b90ab20f1c023817904ce097434f86d10c0654ec28e8173045e43c2001c0092d5e000c09a401781fe0082001c007001200040068003127610a408880f9021643641ea8090800707bcb5780030d3e1ae409a826104ce0d242078d85011d000e00190e6801b001c034800100125abc0a9800d002e04d402996af0226044401280270062132c1ea813080635abc8784027a15a420c1ea8154804b06ec1e4811100a6420c0aa81132111005eb5781352d5e43cc08890d9001a044cb5783d521f21e1c029806902a600cc00b857d005e079c31f83ef0261005e08890d902265abc1ea90f9002e01a40a9802501f23f5a00bc3d50222436408980170f0e08e48454017a166079c018400da1ce01e4b578229001a5abc871400d8006116c22e81110226439420b921704a6234c47c90d31fc203dc0258f8080075abc8718417045d00067188d150bea00047188d1502ba4b5a000c0090056001c0048e311a2a38dc11680010196009c00680171b82000c352857f0a0d005eb5785c300a6355c20b80370d3e00fc0aa80b32d4e005a01fcd571cd2485c12988d31be6231c07b91491bb900de20b8003045e39a2006ce311a2a36dc00380091c623454065800d0d4a38f42d78e330376385a013c0071c62345471b8db7001238c408796af1aae38cc90b825311a6231c8a480fd1b9900361ea85371ad200340ef801ba4d63742006cd57082e077c1178e1e8013001c0048d15003600dc008800d007e009c76b807900860f5c04180571e19010e20b83d72c822394463949f005a01e404181191d35009e0038009003600fc01b80111a2a3b5c0088ec9004e00440218011023206aa021c207020e3f3201fcd15006e00fc03c808302bd00fe008949c806f00dc01f822d206a01e41b2403f806e3454021893b085200fc032806700da045c81580791ded01b649d8429013601b2033c93b08520f5c35a817300cd01b67b380791d45019621983d70d6a105c016949f25325642021c3d70d6a00dc68a80430866019403e806d00ea045c94c81df210501d621983d70d6a01d429881df1eba01e474b406d823a0464063806c80fb1ad46b4406d823a40aa032c0430866166c1eb86b5006e3454032806d2532077c0b980d880eb10cc1eb86b51eea3d9c29f81de80db00dc68a81191d3201e47af406587ae02540e680750d6a105c1eb802d293e23244739641020e3f341038ec8808700dc68a803f9dfe01e481940378226044401b803f0086042c04983c700ca45740998fa080cb3e1c0e690fa8087044486d908d036e044c87d403f806e04440898d150d6a03e4085803f000635a47cf403f87ae1ad40b98f831dfa081c7f14037a206044408980f902160f5c04890d88063422c63b90f88037002468a80f50012345400085f50036002468a92d6803700c400d869f0d4a1ad47448c8525fe563c04283de8037536400d800907aa345400380cb082e00fc2ba8037028e403cb21403f9b8a01b41178de1057e39b201bc01b00120f542ba8d15000e032c20b853708be239446383af005a043c6e9403180123f1468a80070196105c1ea801b0062051c01b88c911ce117c35a82731b8a39dc02984cb026100de8f483ab08e63882018c01b00123f142cd8d15000e032c01886b504f609cc0f58dc500f2383c2ab8115021e395c13a847704ee303c7f58b9e80630f5420b8031006e02dc9954037882e14dc4778dfe80630f5420b853708be239446391e9075e00b40878dd08037001c71b400f845a00442d84009801208b400881a28013001c0048e312186003c20b8069007e006c94c80650d6a0f6c22f88e511f200c40218037040a1e1c03e4037a0ae01e4793403180623c9200dc069001e00ec088803703de03e40858093008e0f1c0bc82670d3e00fc20b801b08be239447c809d21b2))) (q (ReplayFast.packedGroup 6 0x4543558e6904fe0142001c07900ee000400793df000e001400a80030002003c9ef8007000a002a007c007000a3802005c6b12051002600080151c261aac7074005800200449ef80150012003c0a3800b000a39947148e7b1d0600bc26581d907aa10f4738926b1bc900160028013005e004400093df07aa006c93580f7003e0a2428784cb1be9007e7348e7504a637ca00dc2151c69004e008800127be051c21b80531c42388c265804507aa387c21e801a8017000400893df002a002c71e400f8d3e002400780130022000401e93df1c7d004e0008427002200541c795870aae1e940878b3f10860d5c3f387010ee2120c134400f8002002400893df0d3e00540e081150f4a002c7418e590a6e073a005c6ab1c710026000801127be005471e8005000200449ef800f00c61ab40058e3f00220004b6c869f00124f7c00a838f0aaa561c77693f900260a1c717800100224f7c240900f08b611745e18b97160609dc1808193257e3772009c0010c422df405f400b8d56002a007c00507aa0024000801101fa04549ef810f005e38bc6f68b3d1ba5002e000801127be38e2003c007001609b4003800b00024f7c70384131bfe383411484370a6e0f5409688e5118e3584b578e0e8017003c005800100224f7c002801307ba1b5cb068481201e0f545f54013886e000400893df001e00140a3856507aa117c47288c71c2e00bc012400f801600ec000801127be018c3108b7d002a003c1ee86d7009e583400f80d701be004c03587a5071e561c2ab884306ae1f9c1158d750e022cdc1e14013801e0004005801107ba03f436b801f2c1a5b649ef8e1d1cbe39446ec8e671be214dc2ab820317e9003e0028413000200449ef8009005e004c010800f00b638e2010c00100224f7c00a87a50db20e3c2ab8843108e0454087935b2a4235a40384013800200449ef8e36801f0f542098e8b2c8a3582005c00100224f7c21b80150016003c0098e64801f000400893df001615940138437001e10dc0298e5b1cba011472f400b8022000401086d7003e4f7c0028413004e355c0058e73045e3a12005c01100021b5cb6c93df0f4a0e3c2ab808d021e03f4a908caf001601c2013ce1f045e388a010c0050826000400893df002a0084741822f1ce100860028009000200449ef84131c6600cc99a824a8013000400893df1c2d001e00396af0011005e6ff80e71c15002600480010b0e3802004c437001200141ea8021002d00966b083ad08e639da010c02f000200449ef84370415005e000801127be01847104009800200449ef8015022a043c07e8e3107aa00247148e591bca37ec0178b3c8013000400893df022a03f471885530012374c000801127be0f5407e811500150026000801127be386c6e8816f1c561e9436c80bc800f0004114801127be00146ab80070011004e000801502b638a2004c01100024f7c21b800901ee08fc007c02f04150026008800127be10dc00480611bb9002621b802d0415001e000801127be001c0028d572db2043c0048e1f1bb603f4005400980020014008800727be03f46e98033000200449ef8d572db210dc004800b88ee00b45fc88cb0f7a38bc6258dec801300b41084007800200449ef843707be061c0028413000e04540868481201e2fac36c827f025a2394463914900e60eb2003c001002a00449ef80050826061c21b8063000e01840e28e76800f0044087800500024f7c0c383df0012002c0038e32801700446c7800127be00547148de51d1239642bc8277025212a459c4009802200049ef8009000e09c2004c01100024f7c00a8190800f00441ef810f1b1e154c002841300024f7c0c38437000e06845c7908d1cae09dc6f04007802209240004005800200449ef8e30800300040038d15000a08b400881f6800b00140038d15000201e478140058016001c68a8cb70016001c0008009000a003c08e81050222045c7e6906f1ed6133c0168288801f00047088007000207b4b6b8de3005a5a9c34f8d151b8e10dc0074005801600240008013206e024c1e3800121ba042c07c893b0852001c20980012e32005c0dc8021004a115c7ad80051f810096075843d09960fd2010c0071a2a00047a0900907fa466404381d32291005e05680488013002c00380010012117422d8017002604740828117022241bc7e68f591ed5005e22d845d002e000481b40178d3e004c00b810b000e11cc089800121ba104c2408021005e0eb446591eb01f2001c017850f08e6104c0008f5b04ee053caac87790f0a402c8088555071e13dc5cb4021800e104c0008f7901d603e47ed40178002044c87e4013800238ea004c00b0012001c68a800100263b647089023086e0474017821d20dd004e0038d15000204446e38437000e0004713802f001f087408a8e788017000400890448013002c004400d88265a02005c001000e34541ea854100160fa421a8431086e10f40a18127057e3aa2005c00700020874016802f2046389c0858f788013001c68a80010012371c7a081131db1002621b800121ba001c20983d5001241bc73c90b5005e002c09688e5118e0eb408597188017001c1ea8413000203e4804810b005e5c641fe83ad04ee002c4654009800e10dc0008009025a23944639149001a384408c8f6a801b044c0878de280130004004800d0232) (q (ReplayFast.packedGroup 6 0x340038001002a44dc0078e4f180a035406090a1225e44f401793fe800b0014040801c800b003c0068009002201fc0024011800e170c2564009801e00340038001002a00240ae801100d2393c06a810706de040c135912e802300340018001002a37249ef8f14801f00340018001002a008c7964009801a000c0008015001200149ef8dc8801b006c03f8007001a01a40088012801b006c03f800f001a006a007c00f0036001c2e18088801b0204006401b800e002c0348011003a006c00f80d50452020c0008069000e03541ea8011002a030460280210d3e1ab4868802501fe009a012c0110452431412c802f004a4ffc864402780d2004400080150182156c00380d50452578cad58101084a12040ac8bc302ca05845678adb029207d4ad7402187aa004411495e3082610d409688e5118e4da401080ff218a0964017821d004b44c40a58ff280433e440ac819d1f25007e00c80830016001c06a801b001601a400e8e4708e6007c72480110ab6090c21a8e451682011453795691505007e00c801d0016006c04180691c8e0f54034803527ee4df4095813c803b002c0348011000e000400a80190036007406a8119020e0dbc041841307aa153400f886d1eda017c7fa401f84be3e3a00ec0190016020c0348e2c803700641ec800a8033002c00bc0690022001c009c22907ba000400a96888017004c00582508027002c00c400d80060044765400b8002000c9ef8db6800f001c005800d00d201fc0088001002a0204823400d800e000c00080151e09002e003800b002e0034041806900220164000862116fa005467f82290026384a006c0690019005e0058007002e020c004c0690022000400a82290012384a00bc00b00d2001c006c1250001002e0038003000200546e493df0022025c78a4007800e020400380830016001c11680110d6210d400d800d002e30147004017886a001c11686b10016006c0068011003900360088229000218845be8015002e007c224800c803f000c76380e71da50076001800123fe36ca00dc007003608b40088229089200ec000862116fa00549b58cf51c020dbc0d2401b800e08b400cc01100063b22005c0070102002c003822d0106004400180010c422df400a822919e23b3c70380590027030400c80ed0185002e003822d010600440018001002a08a47678e07001311241b7810706d5001e003807f0002002c8ff80091c59002e00380090016153400981db02ba000400a801b003a030400f908d226644e401793ea803f104c00180010c4257b447288f9118e3584238955902e9002e003801f00fe002a00fc019003d002e0098413000e00240ed80031b72392c2a695ed11ca231c8a48dd5003e002400593c8803f001c00f807f0039007e00d8001000e002493d815d002a0dbc08380c32791007600984130012076c0038e4b21ea386200dc013082600240ed800700063c4487a8ee0803347fc0004013a1860026003807f00024f7c00180691b6d001e0038008801b030483193f10349002e02c80010c422df400a8041033500260089028800f10d4001800100d24f7c00983d528ea1aac00380091b66088c769400980024f7c001806907aa51d43558435001a07c4a6c800b001210d40018223043d003600093df00060f54a3a86ab29b200049ef8069086a000c00482231d463ba40b7861f1e8a33dc78d4009800636bc6e092a10019001e003800300d23b22003c11500d200049ef801929b207c4005800307aa51d4355800907be001c74c800302de35a47a540098012000200cd4d9003200049ef800300d20f54a3a86ab0826006c74b8d611192239cb0893e91d5a3a9408a970f2d31006e209806900064da44678453022a5c3c97b401980024f7c001806907aa51d435584131b6a358446488e72bda58442968dcb022a0e3c36c87a5013236ea009c069001f000c77c4009a5a64e82001c0770005001600080150022411a001c07b000600048ff8009000a000c0008015058a393a004c003000247fc0008015000a393ca348005000200540048e7b0a82000c0f88e891cca093421b94d90016379474886bf001900260028001002a018ca3780090002000c0f88005002a3994a6c800b000e070403740098002000c0f88005002a3a24732843701160f7c58994d900164b4c8eb950f1bca4e3c2e7802d022a04ea002c07900ee0012003c01100761114023870d01ae004a002c00300c600048ff85f5000600048ff8005086e0054162800707aa006411480091c1e00ec23981d1008e003c47380cd1c2a23840bb4019800247fc00a82c507aa07c420a84e70016536413f900f02fe239447388c711c24d7c1d58de11bce15c40bb906925d500160018063000247fc2fa8003000247fc00296af000e00ec00a81f1001e02c400d8019003a3b747078e0d037e157c3a587c1188254ecb2d825c803b000400191ff0076003cb578015038246b4069401b9c1639f48d6816f1bb9006600196af000200540f8803b088a1c340cf91ff1c02004e023800103e218845be91ad261604549c78039003a00648e78377028a097405c92bc801f000c023800103e2018c00a86d904c2099c1bc82d280171b64a0740078002000c8ff8e30800b000c00091ff00c6005411485f503e20b14a6c818707be4b4c9f091d72aae4e3c7bd8cf7041a) (ReplayFast.packedGroup 1 0x1403f8017000a000c0068001002a3cb402e80110be9001600c8083001601a400c815d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43555 : (runProg 6 (evenMask 217) (s43555,get4 s43555 0) p43555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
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
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h40 h44 h66 h68 h78 h84 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3276,(R Z7353 u98 98),(R u1 Z3 1)⟩,⟨(R Z1142 u85 85),Z4424,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1896 101),Z5784,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2687,(R (R Z6933 u21 21) u85 85),Z2687,Z2687⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3495,(R (R Z7489 u21 21) u85 85),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1347,Z4620,Z1347,Z1347⟩,⟨(R (R Z2165 u98 98) u108 108),Z6084,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2831,Z7028,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z703 78),Z3749,(R (R Z7622 u21 21) u85 85),(R u78 Z703 78)⟩,⟨Z1513,(R Z5382 u84 84),Z1513,Z1513⟩,⟨Z2382,(R (R Z6350 u21 21) u85 85),Z2382,Z2382⟩,⟨(R u121 Z2940 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4112,(R Z7765 u98 98),(R Z828 u72 72)⟩,⟨Z1645,Z5594,Z1645,Z1645⟩,⟨Z2563,(R Z6564 u98 98),Z2563,Z2563⟩,⟨Z3172,(R (R (R Z7217 u21 21) u85 85) u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3297,Z7407,(R u65 Z33 65)⟩,⟨Z1194,Z4476,Z1194,Z1194⟩,⟨(R u37 Z1913 37),Z5811,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2753,Z6953,Z2753,Z2753⟩⟩,⟨⟨(R Z485 u14 14),Z3570,Z7510,(R Z485 u14 14)⟩,⟨(R u91 Z1381 91),Z4666,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2224 44),Z6126,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2860,Z7044,Z2860,Z2860⟩⟩,⟨⟨(R u78 Z719 78),Z3810,(R Z7649 u98 98),(R u78 Z719 78)⟩,⟨(R u78 Z1538 78),(R Z5405 u84 84),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2429,Z6398,Z2429,Z2429⟩,⟨(R u57 Z2956 57),Z7126,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z916,(R Z4260 u84 84),Z7838,Z916⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5634,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2593 u98 98),Z6682,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3196,Z7244,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3313,Z7429,(R u65 Z127 65)⟩,⟨Z1212,Z4528,Z1212,Z1212⟩,⟨(R u37 Z1973 37),Z5851,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2779,Z6971,Z2779,Z2779⟩⟩,⟨⟨(R u91 Z548 91),Z3619,(R (R Z7567 u21 21) u85 85),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z4720,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2243 44),(R Z6194 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2877,Z7065,Z2877,Z2877⟩⟩,⟨⟨Z758,Z3859,Z7683,Z758⟩,⟨(R u27 Z1566 27),Z5452,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 (R u40 Z2446 40) 44),(R (R Z6442 u21 21) u85 85),(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7160,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z982 91),(R Z4308 u84 84),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,Z5711,Z1814,Z1814⟩,⟨Z2646,Z6895,Z2646,Z2646⟩,⟨Z3219,Z7284,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3394,Z7455,(R (R Z296 u66 66) u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4574,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u57 Z2067 57),Z6042,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2801,(R Z6997 u98 98),Z2801,Z2801⟩⟩,⟨⟨(R Z614 u108 108),Z3666,(R (R Z7587 u21 21) u85 85),(R Z614 u108 108)⟩,⟨Z1470,Z5294,Z1470,Z1470⟩,⟨(R u101 Z2320 101),Z6282,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z2909 u104 104),Z7083,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u8 Z785 8),Z3888,(R Z7735 u98 98),(R u8 Z785 8)⟩,⟨Z1622,Z5503,Z1622,Z1622⟩,⟨(R (R Z2487 u104 104) u108 108),Z6500,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u57 Z3112 57),Z7190,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z1110,Z4364,Z1110,Z1110⟩,⟨(R u37 Z1873 37),Z5751,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2662,Z6913,Z2662,Z2662⟩,⟨Z3259,(R (R (R Z7322 u21 21) u85 85) u98 98),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3280,Z7385,(R u1 Z9 1)⟩,⟨(R Z1146 u85 85),Z4440,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1901 101),Z5792,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2697 u84 84),Z6937,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3512,(R (R Z7495 u21 21) u85 85),(R u65 Z434 65)⟩,⟨Z1355,Z4632,Z1355,Z1355⟩,⟨Z2170,Z6092,Z2170,Z2170⟩,⟨Z2839,Z7032,Z2839,Z2839⟩⟩,⟨⟨(R u78 Z707 78),Z3754,(R (R Z7627 u21 21) u85 85),(R u78 Z707 78)⟩,⟨(R Z1524 u14 14),(R Z5387 u84 84),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2394,Z6358,Z2394,Z2394⟩,⟨(R u121 Z2944 121),(R Z7108 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4196,Z7783,(R u65 Z872 65)⟩,⟨Z1649,Z5602,Z1649,Z1649⟩,⟨Z2568,Z6580,Z2568,Z2568⟩,⟨Z3180,(R (R Z7224 u21 21) u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3301,(R (R Z7411 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R Z1198 u85 85),Z4492,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1940 101),Z5816,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2760,Z6957,Z2760,Z2760⟩⟩,⟨⟨(R u78 Z497 78),Z3577,(R Z7528 u98 98),(R u78 Z497 78)⟩,⟨(R u91 Z1385 91),Z4680,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2229 44),Z6136,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2864,Z7050,Z2864,Z2864⟩⟩,⟨⟨(R u78 Z723 78),Z3816,Z7655,(R u78 Z723 78)⟩,⟨(R u78 Z1542 78),(R Z5413 u84 84),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2433,(R (R Z6406 u21 21) u85 85),Z2433,Z2433⟩,⟨(R u121 Z2976 121),(R Z7133 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R Z4274 u84 84),Z7849,(R (R Z932 u66 66) u84 84)⟩,⟨Z1726,Z5648,Z1726,Z1726⟩,⟨Z2618,Z6704,Z2618,Z2618⟩,⟨Z3200,(R Z7252 u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3326,(R Z7434 u98 98),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u8 Z1217 8),Z4540,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1997 101),Z5857,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2788,Z6977,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z557 91),Z3635,(R (R Z7573 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z4732,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z6218,Z2276,Z2276⟩,⟨Z2886,(R (R Z7069 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨Z764,Z3864,(R Z7692 u98 98),Z764⟩,⟨(R u91 Z1584 91),Z5462,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u40 Z2450 40),(R Z6454 u98 98),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3052,Z7165,Z3052,Z3052⟩⟩,⟨⟨Z1004,Z4324,Z1004,Z1004⟩,⟨(R u40 Z1819 40),Z5723,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2650,Z6899,Z2650,Z2650⟩,⟨Z3236,Z7290,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z346,Z3413,Z7460,Z346⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4584,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6050 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2805,Z7003,Z2805,Z2805⟩⟩,⟨⟨(R Z642 u14 14),Z3692,(R (R (R Z7593 u21 21) u85 85) u98 98),(R Z642 u14 14)⟩,⟨(R Z1495 u85 85),(R Z5336 u84 84),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2332,Z6296,Z2332,Z2332⟩,⟨(R u57 Z2916 57),Z7089,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4060 u84 84),(R Z7739 u98 98),(R u8 Z797 8)⟩,⟨Z1628,Z5508,Z1628,Z1628⟩,⟨(R u121 Z2525 121),Z6522,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3136 121),Z7198,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z1114,Z4380,Z1114,Z1114⟩,⟨(R u37 Z1879 37),Z5756,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2666,Z6917,Z2666,Z2666⟩,⟨Z3264,(R (R Z7330 u21 21) u85 85),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3284,Z7396,(R u65 Z25 65)⟩,⟨(R Z1170 u21 21),Z4452,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1905,Z5797,Z1905,Z1905⟩,⟨(R u37 Z2703 37),Z6943,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3539,(R (R Z7499 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R u27 Z1363 27),Z4648,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2207,Z6100,Z2207,Z2207⟩,⟨Z2850,Z7036,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z711 78),Z3775,(R (R Z7632 u21 21) u85 85),(R u78 Z711 78)⟩,⟨(R u78 Z1529 78),(R Z5394 u84 84),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2406,Z6366,Z2406,Z2406⟩,⟨(R u57 Z2948 57),Z7114,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z896,Z4220,Z7788,Z896⟩,⟨Z1653,Z5611,Z1653,Z1653⟩,⟨Z2580,Z6594,Z2580,Z2580⟩,⟨Z3184,Z7232,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z88,Z3305,(R (R Z7417 u21 21) u85 85),Z88⟩,⟨Z1203,Z4506,Z1203,Z1203⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5822,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2768,(R (R (R Z6961 u21 21) u85 85) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z509 u66 66),Z3593,Z7537,(R Z509 u66 66)⟩,⟨(R u91 Z1390 91),Z4696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2233 44),Z6160,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u40 Z2869 40),(R (R Z7055 u21 21) u85 85),(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨Z731,Z3829,Z7673,Z731⟩,⟨Z1548,Z5424,Z1548,Z1548⟩,⟨(R u40 Z2437 40),(R (R Z6426 u21 21) u85 85),(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨(R u121 Z2980 121),Z7139,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z936,(R Z4280 u84 84),Z936,Z936⟩,⟨Z1737,Z5661,Z1737,Z1737⟩,⟨Z2627,Z6885,Z2627,Z2627⟩,⟨Z3204,Z7259,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3372,Z7442,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u8 Z1221 8),Z4548,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2009 u104 104),Z5870,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2793,(R Z6982 u98 98),Z2793,Z2793⟩⟩,⟨⟨(R Z586 u4 4),Z3642,(R (R Z7577 u21 21) u85 85),(R Z586 u4 4)⟩,⟨(R u91 Z1423 91),Z5026,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z6228,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2892,Z7073,Z2892,Z2892⟩⟩,⟨⟨Z771,Z3874,Z7699,Z771⟩,⟨(R u91 Z1591 91),Z5475,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2464,Z6476,Z2464,Z2464⟩,⟨Z3096,Z7169,Z3096,Z3096⟩⟩,⟨⟨(R Z1013 u4 4),Z4340,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u40 Z1824 40),Z5736,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2654,Z6903,Z2654,Z2654⟩,⟨Z3241,(R (R Z7307 u21 21) u85 85),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3437,Z7477,(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4596,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,Z6058,Z2117,Z2117⟩,⟨Z2811,Z7007,Z2811,Z2811⟩⟩,⟨⟨(R u78 Z648 78),Z3726,(R (R Z7599 u21 21) u85 85),(R u78 Z648 78)⟩,⟨Z1500,(R Z5369 u84 84),Z1500,Z1500⟩,⟨(R Z2354 u14 14),(R Z6312 u98 98),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R u121 Z2932 121),Z7093,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z807 78),Z4080,(R Z7756 u98 98),(R u78 Z807 78)⟩,⟨Z1632,Z5545,Z1632,Z1632⟩,⟨Z2541,(R Z6536 u98 98),Z2541,Z2541⟩,⟨(R u121 Z3143 121),Z7203,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z1134,Z4396,Z1134,Z1134⟩,⟨(R u37 Z1888 37),Z5765,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2674,(R Z6922 u98 98),Z2674,Z2674⟩,⟨Z3268,Z7334,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3293,(R Z7401 u98 98),(R u65 Z29 65)⟩,⟨Z1182,Z4464,Z1182,Z1182⟩,⟨(R u40 (R u37 Z1909 37) 40),Z5801,(R u40 (R u37 Z1909 37) 40),(R u40 (R u37 Z1909 37) 40)⟩,⟨(R u101 Z2732 101),Z6947,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z480 u14 14),Z3564,Z7503,(R Z480 u14 14)⟩,⟨(R u27 Z1377 27),Z4658,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2219 u108 108),Z6116,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2856,(R (R Z7040 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z715 78),Z3784,(R Z7643 u98 98),(R u78 Z715 78)⟩,⟨(R u78 Z1534 78),(R Z5401 u84 84),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2418,Z6390,Z2418,Z2418⟩,⟨(R u57 Z2952 57),Z7119,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z907,Z4244,Z7834,Z907⟩,⟨Z1657,Z5619,Z1657,Z1657⟩,⟨Z2589,Z6662,Z2589,Z2589⟩,⟨Z3192,Z7236,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3309,(R (R Z7421 u21 21) u85 85),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1208,Z4516,Z1208,Z1208⟩,⟨(R u37 Z1969 37),Z5847,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2775,(R (R Z6967 u21 21) u85 85),Z2775,Z2775⟩⟩,⟨⟨(R u27 Z531 27),Z3614,Z7556,(R u27 Z531 27)⟩,⟨Z1394,Z4710,Z1394,Z1394⟩,⟨(R u44 Z2237 44),Z6178,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u40 Z2873 40),Z7059,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z752,Z3835,Z7678,Z752⟩,⟨(R u27 Z1559 27),Z5433,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2441 44),(R (R Z6434 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7143,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z973 91),(R Z4292 u84 84),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z5691,Z1787,Z1787⟩,⟨Z2641,Z6889,Z2641,Z2641⟩,⟨Z3208,Z7279,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3378,(R Z7449 u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1236,Z4562,Z1236,Z1236⟩,⟨(R u40 (R u8 Z2029 8) 40),Z6032,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,⟨Z2797,Z6990,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z602 68),Z3649,(R (R Z7583 u21 21) u85 85),(R u68 Z602 68)⟩,⟨(R u91 Z1430 91),Z5052,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2311 101),Z6250,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2900,Z7079,Z2900,Z2900⟩⟩,⟨⟨Z775,Z3881,Z7703,Z775⟩,⟨(R u91 Z1598 91),Z5491,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6493 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3102 u108 108),Z7182,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z1106,Z4348,Z1106,Z1106⟩,⟨(R u44 Z1832 44),Z5747,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2658,(R Z6907 u98 98),Z2658,Z2658⟩,⟨Z3251,Z7316,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z3446,Z7482,(R u40 (R u8 Z362 8) 40)⟩,⟨Z1329,Z4605,Z1329,Z1329⟩,⟨Z2135,Z6068,Z2135,Z2135⟩,⟨Z2824,Z7024,Z2824,Z2824⟩⟩,⟨⟨(R u78 Z699 78),Z3743,(R (R Z7618 u21 21) u85 85),(R u78 Z699 78)⟩,⟨Z1505,(R Z5376 u84 84),Z1505,Z1505⟩,⟨(R u78 Z2368 78),Z6328,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u121 Z2936 121),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z815 78),Z4096,(R Z7761 u98 98),(R u78 Z815 78)⟩,⟨Z1641,Z5582,Z1641,Z1641⟩,⟨Z2557,(R Z6554 u98 98),Z2557,Z2557⟩,⟨Z3158,Z7212,Z3158,Z3158⟩⟩,⟨⟨Z1138,Z4412,Z1138,Z1138⟩,⟨(R u101 Z1892 101),Z5776,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2679,Z6929,Z2679,Z2679⟩,⟨Z3272,Z7340,Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3277,(R Z7360 u98 98),(R u1 Z4 1)⟩,⟨(R Z1143 u85 85),Z4428,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1897 101),Z5785,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2690,Z6934,Z2690,Z2690⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z3508,(R (R Z7490 u21 21) u85 85),(R u40 (R u8 Z373 8) 40)⟩,⟨Z1350,Z4621,Z1350,Z1350⟩,⟨(R (R Z2167 u98 98) u108 108),Z6086,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2834,Z7029,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z704 78),Z3750,(R (R Z7623 u21 21) u85 85),(R u78 Z704 78)⟩,⟨Z1515,(R Z5383 u84 84),Z1515,Z1515⟩,⟨Z2388,Z6353,Z2388,Z2388⟩,⟨(R u121 Z2941 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4116,(R Z7766 u98 98),(R u1 Z833 1)⟩,⟨Z1646,Z5596,Z1646,Z1646⟩,⟨Z2564,(R Z6566 u98 98),Z2564,Z2564⟩,⟨Z3173,(R (R Z7221 u21 21) u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3298,Z7408,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z1195 u85 85),Z4480,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1914 37),Z5812,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2754,Z6954,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z486 78),Z3572,(R Z7512 u98 98),(R u78 Z486 78)⟩,⟨(R u91 Z1382 91),Z4668,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2225 44),Z6128,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨Z2861,Z7047,Z2861,Z2861⟩⟩,⟨⟨(R u78 Z720 78),Z3811,(R Z7650 u98 98),(R u78 Z720 78)⟩,⟨Z1539,(R Z5408 u84 84),Z1539,Z1539⟩,⟨Z2430,Z6400,Z2430,Z2430⟩,⟨(R u121 Z2973 121),(R Z7128 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z918,(R Z4264 u84 84),Z7839,Z918⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5636,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,Z6684,Z2594,Z2594⟩,⟨Z3197,Z7246,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3314,Z7430,(R u65 Z129 65)⟩,⟨(R u8 Z1213 8),Z4532,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1974 37),Z5852,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2780,(R Z6972 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z550 91),Z3620,(R (R (R Z7568 u21 21) u85 85) u98 98),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z4722,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2245 44),(R Z6196 u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u40 Z2878 40),Z7066,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z759,Z3860,Z7685,Z759⟩,⟨(R u27 Z1571 27),Z5457,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2447 44),(R (R Z6444 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7161,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4312 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1815,Z5718,Z1815,Z1815⟩,⟨Z2647,Z6896,Z2647,Z2647⟩,⟨Z3232,Z7285,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z300,Z3395,Z7456,Z300⟩,⟨(R Z1251 u72 72),Z4576,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u57 Z2070 57),Z6044,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2802,(R Z6998 u98 98),Z2802,Z2802⟩⟩,⟨⟨Z618,Z3689,(R (R (R Z7588 u21 21) u85 85) u98 98),Z618⟩,⟨Z1477,(R Z5320 u84 84),Z1477,Z1477⟩,⟨(R u101 Z2322 101),Z6286,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z2910 u104 104),Z7084,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u8 Z786 8),Z3891,(R Z7736 u98 98),(R u8 Z786 8)⟩,⟨Z1625,Z5505,Z1625,Z1625⟩,⟨(R u57 Z2490 57),Z6510,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u57 Z3116 57),Z7191,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z1111,Z4368,Z1111,Z1111⟩,⟨(R u37 Z1875 37),Z5752,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2663,Z6914,Z2663,Z2663⟩,⟨Z3260,(R (R Z7326 u21 21) u85 85),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3281,Z7389,(R u1 Z15 1)⟩,⟨Z1147,Z4442,Z1147,Z1147⟩,⟨(R u101 Z1902 101),Z5793,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2698 u84 84),Z6940,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3514,(R (R Z7496 u21 21) u85 85),(R u65 Z437 65)⟩,⟨Z1356,Z4636,Z1356,Z1356⟩,⟨(R u44 Z2172 44),Z6094,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2840,Z7033,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z708 78),Z3756,(R (R Z7628 u21 21) u85 85),(R u78 Z708 78)⟩,⟨(R Z1526 u14 14),(R Z5388 u84 84),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2401,(R Z6362 u98 98),Z2401,Z2401⟩,⟨(R u121 Z2945 121),Z7109,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4204,Z7784,(R Z878 u85 85)⟩,⟨Z1650,Z5604,Z1650,Z1650⟩,⟨Z2571,Z6586,Z2571,Z2571⟩,⟨Z3181,(R (R Z7225 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3302,(R (R Z7412 u21 21) u85 85),(R u1 Z43 1)⟩,⟨(R Z1200 u85 85),Z4496,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1941 101),Z5817,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2762,Z6958,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z498 78),Z3579,(R Z7529 u98 98),(R u78 Z498 78)⟩,⟨(R u91 Z1387 91),Z4684,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2230 44),Z6146,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u40 Z2865 40),Z7051,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z724,Z3820,Z7656,Z724⟩,⟨(R u78 Z1543 78),(R Z5415 u84 84),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2434,(R (R (R Z6410 u21 21) u85 85) u98 98),Z2434,Z2434⟩,⟨(R u121 Z2977 121),(R Z7134 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R Z4276 u84 84),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨Z1733,Z5649,Z1733,Z1733⟩,⟨Z2620,Z6706,Z2620,Z2620⟩,⟨Z3201,(R Z7253 u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z3337,Z7435,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨(R u8 Z1218 8),Z4542,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1998 101),Z5858,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2790,Z6978,Z2790,Z2790⟩⟩,⟨⟨Z560,Z3637,(R (R Z7574 u21 21) u85 85),Z560⟩,⟨(R u27 Z1403 27),Z5005,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z6222,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2887,Z7070,Z2887,Z2887⟩⟩,⟨⟨Z765,Z3866,(R Z7693 u98 98),Z765⟩,⟨(R u91 Z1585 91),Z5463,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 (R u40 Z2452 40) 44),(R Z6456 u98 98),(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,⟨(R u44 Z3069 44),Z7166,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z1010 u4 4),Z4328,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u44 Z1820 44),Z5724,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,⟨Z3237,Z7293,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3415,Z7474,(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4588,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6052 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2806,Z7004,Z2806,Z2806⟩⟩,⟨⟨(R Z643 u14 14),Z3694,(R (R (R Z7594 u21 21) u85 85) u98 98),(R Z643 u14 14)⟩,⟨Z1496,(R Z5356 u84 84),Z1496,Z1496⟩,⟨Z2350,(R (R Z6298 u21 21) u85 85),Z2350,Z2350⟩,⟨(R u57 Z2929 57),Z7090,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z800 u14 14),Z4064,(R Z7740 u98 98),(R Z800 u14 14)⟩,⟨Z1629,Z5529,Z1629,Z1629⟩,⟨(R u121 Z2529 121),Z6526,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3137 121),Z7199,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z1115,Z4384,Z1115,Z1115⟩,⟨(R u37 Z1880 37),Z5757,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2667,Z6918,Z2667,Z2667⟩,⟨Z3265,(R (R Z7331 u21 21) u85 85),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3290,(R (R Z7398 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1173,Z4454,Z1173,Z1173⟩,⟨(R u40 (R u37 Z1906 37) 40),Z5798,(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,⟨(R u37 Z2706 37),Z6944,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z455,Z3543,(R (R Z7500 u21 21) u85 85),Z455⟩,⟨(R u27 Z1364 27),Z4652,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2211,Z6102,Z2211,Z2211⟩,⟨Z2853,Z7037,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z712 78),Z3776,(R Z7633 u98 98),(R u78 Z712 78)⟩,⟨Z1530,(R Z5397 u84 84),Z1530,Z1530⟩,⟨Z2407,Z6378,Z2407,Z2407⟩,⟨(R u57 Z2949 57),Z7115,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z898,Z4228,Z7789,Z898⟩,⟨Z1654,Z5613,Z1654,Z1654⟩,⟨Z2582,Z6596,Z2582,Z2582⟩,⟨Z3186,Z7233,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3306,(R (R Z7418 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R u8 Z1204 8),Z4508,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5829,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2770,(R (R Z6962 u21 21) u85 85),Z2770,Z2770⟩⟩,⟨⟨Z512,Z3603,Z7552,Z512⟩,⟨(R u91 Z1391 91),Z4700,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2234 44),Z6162,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨Z2870,Z7056,Z2870,Z2870⟩⟩,⟨⟨Z733,Z3830,Z7674,Z733⟩,⟨Z1553,Z5427,Z1553,Z1553⟩,⟨Z2438,(R (R Z6428 u21 21) u85 85),Z2438,Z2438⟩,⟨(R u121 Z2981 121),Z7140,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4284 u84 84),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z5673,Z1765,Z1765⟩,⟨Z2630,Z6886,Z2630,Z2630⟩,⟨Z3205,Z7262,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3373,(R Z7444 u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1223,Z4552,Z1223,Z1223⟩,⟨(R u40 (R u8 Z2020 8) 40),Z5871,(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,⟨Z2794,Z6983,Z2794,Z2794⟩⟩,⟨⟨Z592,Z3644,(R (R (R Z7578 u21 21) u85 85) u98 98),Z592⟩,⟨(R u91 Z1424 91),Z5029,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),Z6232,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2894,Z7076,Z2894,Z2894⟩⟩,⟨⟨Z772,Z3875,Z7700,Z772⟩,⟨(R u91 Z1592 91),Z5488,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2465,Z6482,Z2465,Z2465⟩,⟨(R Z3099 u108 108),Z7176,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z1014 u4 4),Z4342,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u44 Z1826 44),Z5737,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2655,(R (R Z6904 u21 21) u85 85),Z2655,Z2655⟩,⟨Z3245,Z7308,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z352,Z3441,Z7478,Z352⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4597,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2128 44),(R Z6062 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2813,Z7008,Z2813,Z2813⟩⟩,⟨⟨(R u78 Z651 78),Z3727,(R (R Z7600 u21 21) u85 85),(R u78 Z651 78)⟩,⟨Z1501,(R Z5370 u84 84),Z1501,Z1501⟩,⟨(R Z2355 u14 14),Z6314,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R u121 Z2933 121),Z7094,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z809,Z4084,(R Z7758 u98 98),Z809⟩,⟨Z1634,Z5555,Z1634,Z1634⟩,⟨Z2542,(R Z6546 u98 98),Z2542,Z2542⟩,⟨(R u121 Z3144 121),(R Z7205 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1135,Z4400,Z1135,Z1135⟩,⟨(R u101 Z1889 101),Z5768,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2675,Z6926,Z2675,Z2675⟩,⟨Z3269,Z7337,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3294,Z7402,(R u65 Z30 65)⟩,⟨Z1183,Z4468,Z1183,Z1183⟩,⟨(R u37 Z1910 37),Z5803,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2734 101),Z6948,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z481 u14 14),Z3566,Z7506,(R Z481 u14 14)⟩,⟨(R u91 Z1378 91),Z4660,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2220 u108 108),(R (R Z6118 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2857,Z7041,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z716 78),Z3786,(R Z7646 u98 98),(R u78 Z716 78)⟩,⟨Z1535,(R Z5402 u84 84),Z1535,Z1535⟩,⟨Z2420,Z6392,Z2420,Z2420⟩,⟨(R u57 Z2953 57),Z7122,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z908,Z4248,Z7835,Z908⟩,⟨Z1658,Z5623,Z1658,Z1658⟩,⟨(R Z2590 u98 98),Z6664,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3193,Z7237,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3310,(R (R Z7422 u21 21) u85 85),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u8 Z1209 8),Z4520,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1970 37),Z5848,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2776,(R (R Z6968 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨(R u91 Z541 91),Z3615,Z7558,(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z4712,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2238 44),(R (R Z6182 u21 21) u85 85),(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨Z2874,Z7062,Z2874,Z2874⟩⟩,⟨⟨Z754,Z3841,Z7679,Z754⟩,⟨(R u27 Z1560 27),Z5436,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2442 44),(R (R Z6438 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7144,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z977 91),(R Z4296 u84 84),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z5694,Z1788,Z1788⟩,⟨Z2642,Z6890,Z2642,Z2642⟩,⟨Z3209,Z7280,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3380,(R Z7450 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1242,Z4564,Z1242,Z1242⟩,⟨(R u40 (R u8 Z2030 8) 40),Z6034,(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,⟨Z2798,(R Z6992 u98 98),Z2798,Z2798⟩⟩,⟨⟨Z603,Z3661,(R (R Z7584 u21 21) u85 85),Z603⟩,⟨(R Z1446 u84 84),Z5278,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u101 Z2313 101),(R Z6254 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2903,Z7080,Z2903,Z2903⟩⟩,⟨⟨Z776,Z3882,Z7704,Z776⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6494 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3103 u108 108),Z7185,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z1107,Z4352,Z1107,Z1107⟩,⟨(R u44 (R u40 Z1835 40) 44),Z5748,(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,⟨Z2659,Z6908,Z2659,Z2659⟩,⟨Z3253,Z7317,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z3449,Z7483,(R u40 (R u8 Z363 8) 40)⟩,⟨Z1330,Z4608,Z1330,Z1330⟩,⟨Z2150,Z6078,Z2150,Z2150⟩,⟨Z2827,Z7025,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z700 78),Z3745,(R (R Z7619 u21 21) u85 85),(R u78 Z700 78)⟩,⟨Z1507,(R Z5377 u84 84),Z1507,Z1507⟩,⟨(R u78 Z2371 78),Z6340,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R u121 Z2937 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z816 78),Z4100,(R Z7762 u98 98),(R u78 Z816 78)⟩,⟨Z1642,Z5587,Z1642,Z1642⟩,⟨Z2558,(R Z6556 u98 98),Z2558,Z2558⟩,⟨Z3160,Z7213,Z3160,Z3160⟩⟩,⟨⟨Z1139,Z4416,Z1139,Z1139⟩,⟨(R u101 Z1893 101),Z5779,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2681,Z6930,Z2681,Z2681⟩,⟨Z3273,Z7341,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3278,(R Z7361 u98 98),(R u1 Z5 1)⟩,⟨(R Z1144 u85 85),Z4432,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1898 101),Z5789,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2695 u84 84),Z6935,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3509,(R (R (R Z7491 u21 21) u85 85) u98 98),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1351,Z4624,Z1351,Z1351⟩,⟨(R Z2168 u98 98),Z6088,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2836,Z7030,Z2836,Z2836⟩⟩,⟨⟨(R u78 Z705 78),Z3752,(R (R Z7624 u21 21) u85 85),(R u78 Z705 78)⟩,⟨Z1518,(R Z5384 u84 84),Z1518,Z1518⟩,⟨Z2389,Z6354,Z2389,Z2389⟩,⟨(R u121 Z2942 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4120,(R Z7767 u98 98),(R u65 Z859 65)⟩,⟨Z1647,Z5599,Z1647,Z1647⟩,⟨Z2565,(R Z6568 u98 98),Z2565,Z2565⟩,⟨Z3174,(R (R Z7222 u21 21) u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3299,Z7409,(R u1 Z40 1)⟩,⟨(R Z1196 u85 85),Z4484,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1915 37),Z5813,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2755,Z6955,Z2755,Z2755⟩⟩,⟨⟨Z488,Z3574,Z7519,Z488⟩,⟨(R u91 Z1383 91),Z4672,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2226 44),(R Z6130 u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u40 Z2862 40),Z7048,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u78 Z721 78),Z3813,(R Z7651 u98 98),(R u78 Z721 78)⟩,⟨(R u78 Z1540 78),(R Z5409 u84 84),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2431,(R (R Z6402 u21 21) u85 85),Z2431,Z2431⟩,⟨(R u121 Z2974 121),(R Z7131 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z927,(R Z4268 u84 84),Z7840,Z927⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5639,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2600,Z6696,Z2600,Z2600⟩,⟨Z3198,(R Z7248 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3315,Z7431,(R u65 Z130 65)⟩,⟨(R u8 Z1215 8),Z4536,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1995 101),Z5853,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2781,Z6973,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z554 91),Z3632,(R (R Z7569 u21 21) u85 85),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z4724,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2248 44),Z6198,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u40 Z2879 40),Z7067,(R u40 Z2879 40),(R u40 Z2879 40)⟩⟩,⟨⟨Z760,Z3861,(R Z7688 u98 98),Z760⟩,⟨(R u27 Z1572 27),Z5460,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2448 44),(R (R Z6446 u21 21) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7162,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z993,Z4316,Z993,Z993⟩,⟨Z1817,Z5719,Z1817,Z1817⟩,⟨Z2648,Z6897,Z2648,Z2648⟩,⟨Z3233,Z7287,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3397,Z7458,(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4578,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u121 Z2093 121),Z6046,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2803,(R Z6999 u98 98),Z2803,Z2803⟩⟩,⟨⟨Z634,Z3690,(R (R (R Z7591 u21 21) u85 85) u98 98),Z634⟩,⟨Z1489,(R Z5329 u84 84),Z1489,Z1489⟩,⟨Z2325,Z6288,Z2325,Z2325⟩,⟨(R Z2911 u104 104),(R Z7085 u98 98),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u8 Z794 8),(R Z3910 u84 84),(R Z7737 u98 98),(R u8 Z794 8)⟩,⟨Z1626,Z5506,Z1626,Z1626⟩,⟨(R u121 Z2516 121),Z6512,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 Z3118 57),(R Z7192 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1112,Z4372,Z1112,Z1112⟩,⟨(R u37 Z1876 37),Z5754,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2664,Z6915,Z2664,Z2664⟩,⟨Z3262,(R (R Z7327 u21 21) u85 85),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3282,Z7390,(R u1 Z16 1)⟩,⟨Z1148,Z4444,Z1148,Z1148⟩,⟨(R u101 Z1903 101),Z5794,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2699 u84 84),Z6941,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3515,(R (R Z7497 u21 21) u85 85),(R u65 Z441 65)⟩,⟨Z1357,Z4640,Z1357,Z1357⟩,⟨(R u44 Z2175 44),Z6096,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2841,Z7034,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z709 78),Z3757,(R (R Z7629 u21 21) u85 85),(R u78 Z709 78)⟩,⟨Z1527,(R Z5389 u84 84),Z1527,Z1527⟩,⟨Z2403,(R Z6363 u98 98),Z2403,Z2403⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩,⟨⟨Z883,Z4212,Z7785,Z883⟩,⟨Z1651,Z5606,Z1651,Z1651⟩,⟨Z2574,Z6590,Z2574,Z2574⟩,⟨Z3182,(R Z7228 u98 98),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3303,(R (R (R Z7413 u21 21) u85 85) u98 98),(R u1 Z44 1)⟩,⟨Z1201,Z4500,Z1201,Z1201⟩,⟨(R (R Z1957 u98 98) u104 104),Z5819,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2764,(R (R Z6959 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z501,Z3589,Z7533,Z501⟩,⟨(R u91 Z1388 91),Z4688,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2231 44),Z6154,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u40 Z2867 40),Z7052,(R u40 Z2867 40),(R u40 Z2867 40)⟩⟩,⟨⟨Z725,Z3823,Z7657,Z725⟩,⟨(R u78 Z1545 78),(R Z5417 u84 84),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2435,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2435,Z2435⟩,⟨(R u121 Z2978 121),(R Z7135 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z934 u66 66),(R Z4277 u84 84),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1734,Z5656,Z1734,Z1734⟩,⟨Z2621,Z6708,Z2621,Z2621⟩,⟨Z3202,(R Z7255 u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z3339,Z7438,(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨Z1219,Z4544,Z1219,Z1219⟩,⟨(R u101 Z1999 101),Z5863,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2791,Z6979,Z2791,Z2791⟩⟩,⟨⟨Z565,Z3639,(R (R Z7575 u21 21) u85 85),Z565⟩,⟨(R u27 Z1404 27),Z5021,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2284 37),Z6224,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2889,Z7071,Z2889,Z2889⟩⟩,⟨⟨Z768,Z3868,(R Z7695 u98 98),Z768⟩,⟨(R u91 Z1586 91),Z5466,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 (R u40 Z2453 40) 44),Z6470,(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,⟨Z3074,Z7167,Z3074,Z3074⟩⟩,⟨⟨Z1011,Z4330,Z1011,Z1011⟩,⟨Z1821,Z5734,Z1821,Z1821⟩,⟨Z2652,Z6901,Z2652,Z2652⟩,⟨Z3239,(R (R Z7294 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3417,Z7475,(R Z348 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4592,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2109 121),Z6054,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2807,Z7005,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z645 78),Z3696,(R (R (R Z7595 u21 21) u85 85) u98 98),(R u78 Z645 78)⟩,⟨(R Z1498 u85 85),(R Z5364 u84 84),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2351 u14 14),(R (R Z6300 u21 21) u85 85),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u121 Z2930 121),Z7091,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z804 78),Z4068,(R Z7754 u98 98),(R u78 Z804 78)⟩,⟨Z1630,Z5535,Z1630,Z1630⟩,⟨(R u121 Z2532 121),Z6528,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u121 Z3138 121),Z7200,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z1132,Z4388,Z1132,Z1132⟩,⟨(R u37 Z1881 37),Z5758,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2670,(R (R Z6919 u21 21) u85 85),Z2670,Z2670⟩,⟨Z3266,Z7332,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,Z7399,(R u65 Z27 65)⟩,⟨Z1180,Z4456,Z1180,Z1180⟩,⟨(R u40 (R u37 Z1907 37) 40),Z5799,(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,⟨(R u37 Z2708 37),Z6945,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z459,Z3550,Z7501,Z459⟩,⟨(R u27 Z1371 27),Z4656,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2214,Z6106,Z2214,Z2214⟩,⟨Z2854,Z7038,Z2854,Z2854⟩⟩,⟨⟨(R u78 Z713 78),Z3780,Z7634,(R u78 Z713 78)⟩,⟨(R u78 Z1532 78),(R Z5399 u84 84),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2414,Z6380,Z2414,Z2414⟩,⟨(R u57 Z2950 57),Z7116,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z901,Z4236,Z7794,Z901⟩,⟨Z1655,Z5616,Z1655,Z1655⟩,⟨Z2585,Z6654,Z2585,Z2585⟩,⟨Z3187,Z7234,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3307,(R (R Z7419 u21 21) u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1206,Z4512,Z1206,Z1206⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5834,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2771,(R (R Z6965 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u27 Z518 27),Z3604,Z7554,(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z4704,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2235 44),Z6168,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u40 Z2871 40),Z7057,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z739,Z3832,Z7675,Z739⟩,⟨(R u27 Z1554 27),Z5431,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2439,(R (R Z6430 u21 21) u85 85),Z2439,Z2439⟩,⟨(R u121 Z2982 121),Z7141,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4286 u84 84),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,Z5676,Z1773,Z1773⟩,⟨Z2632,Z6887,Z2632,Z2632⟩,⟨Z3206,Z7263,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3375,(R Z7447 u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1229,Z4556,Z1229,Z1229⟩,⟨(R u40 (R u8 Z2021 8) 40),Z5872,(R u40 (R u8 Z2021 8) 40),(R u40 (R u8 Z2021 8) 40)⟩,⟨Z2795,Z6986,Z2795,Z2795⟩⟩,⟨⟨(R u68 Z593 68),Z3645,(R (R Z7579 u21 21) u85 85),(R u68 Z593 68)⟩,⟨(R u91 Z1426 91),Z5033,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z6238,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2896,Z7077,Z2896,Z2896⟩⟩,⟨⟨Z773,Z3879,Z7701,Z773⟩,⟨(R u91 Z1596 91),Z5489,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,Z6488,Z2471,Z2471⟩,⟨Z3100,Z7177,Z3100,Z3100⟩⟩,⟨⟨(R Z1015 u4 4),Z4343,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u44 (R u40 Z1829 40) 44),Z5739,(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,⟨Z2656,Z6905,Z2656,Z2656⟩,⟨Z3246,(R Z7310 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3443,Z7480,(R u8 Z355 8)⟩,⟨Z1307,Z4600,Z1307,Z1307⟩,⟨(R u44 Z2130 44),(R Z6064 u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2815,Z7022,Z2815,Z2815⟩⟩,⟨⟨Z670,Z3729,(R (R Z7602 u21 21) u85 85),Z670⟩,⟨Z1502,(R Z5372 u84 84),Z1502,Z1502⟩,⟨(R u78 Z2362 78),Z6316,(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R u121 Z2934 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z810,Z4088,(R Z7759 u98 98),Z810⟩,⟨Z1635,Z5557,Z1635,Z1635⟩,⟨Z2553,(R Z6550 u98 98),Z2553,Z2553⟩,⟨(R u121 Z3150 121),Z7209,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z1136,Z4404,Z1136,Z1136⟩,⟨(R u101 Z1890 101),Z5770,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2676,Z6927,Z2676,Z2676⟩,⟨Z3270,Z7338,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3295,Z7405,(R u65 Z31 65)⟩,⟨Z1184,Z4470,Z1184,Z1184⟩,⟨(R u37 Z1911 37),Z5805,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2738 101),(R Z6949 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z483,Z3568,Z7507,Z483⟩,⟨(R u91 Z1379 91),Z4662,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2221 u108 108),Z6122,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2858,Z7042,Z2858,Z2858⟩⟩,⟨⟨(R u78 Z717 78),Z3792,(R Z7647 u98 98),(R u78 Z717 78)⟩,⟨(R u78 Z1536 78),(R Z5403 u84 84),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2421,Z6394,Z2421,Z2421⟩,⟨(R u57 Z2954 57),Z7124,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z909,Z4252,Z7836,Z909⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨(R Z2591 u98 98),Z6666,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3194,(R Z7238 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3311,(R Z7424 u98 98),(R u65 Z125 65)⟩,⟨Z1210,Z4524,Z1210,Z1210⟩,⟨(R u37 Z1971 37),Z5849,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2777,(R (R Z6969 u21 21) u85 85),Z2777,Z2777⟩⟩,⟨⟨(R u91 Z544 91),Z3616,Z7559,(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z4714,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2239 44),(R (R Z6184 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u40 Z2875 40),Z7063,(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z755,Z3854,Z7680,Z755⟩,⟨(R u27 Z1564 27),Z5441,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u40 Z2443 40),(R (R Z6440 u21 21) u85 85),(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7158,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z979 91),(R Z4300 u84 84),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,Z5703,Z1799,Z1799⟩,⟨Z2644,(R Z6891 u98 98),Z2644,Z2644⟩,⟨Z3210,Z7281,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z247,Z3390,(R Z7451 u98 98),Z247⟩,⟨(R (R Z1248 u72 72) u84 84),Z4568,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u40 (R u8 Z2031 8) 40),Z6036,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,⟨Z2799,(R Z6995 u98 98),Z2799,Z2799⟩⟩,⟨⟨(R u68 Z605 68),Z3663,(R (R Z7585 u21 21) u85 85),(R u68 Z605 68)⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨(R u101 Z2316 101),(R Z6256 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z2906 u104 104),Z7081,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z777,Z3883,Z7719,Z777⟩,⟨Z1620,Z5493,Z1620,Z1620⟩,⟨(R Z2485 u104 104),(R Z6495 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3105,Z7188,Z3105,Z3105⟩⟩,⟨⟨Z1108,Z4356,Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z5749,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,Z6911,Z2660,Z2660⟩,⟨Z3257,(R (R Z7320 u21 21) u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3463,Z7486,(R u8 Z367 8)⟩,⟨Z1331,Z4612,Z1331,Z1331⟩,⟨Z2162,Z6080,Z2162,Z2162⟩,⟨Z2829,Z7026,Z2829,Z2829⟩⟩,⟨⟨(R u78 Z701 78),Z3746,(R (R Z7620 u21 21) u85 85),(R u78 Z701 78)⟩,⟨Z1509,(R Z5378 u84 84),Z1509,Z1509⟩,⟨(R u78 Z2374 78),Z6342,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨(R u121 Z2938 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z819 78),Z4104,(R Z7763 u98 98),(R u78 Z819 78)⟩,⟨Z1643,Z5589,Z1643,Z1643⟩,⟨Z2560,(R Z6558 u98 98),Z2560,Z2560⟩,⟨Z3166,(R (R Z7215 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z1140,Z4420,Z1140,Z1140⟩,⟨(R u101 Z1894 101),Z5780,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2684,Z6931,Z2684,Z2684⟩,⟨Z3274,Z7342,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3279,Z7369,(R u1 Z8 1)⟩,⟨(R Z1145 u85 85),Z4436,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1899 101),Z5790,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2696 u84 84),(R Z6936 u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z411 1),Z3510,(R (R Z7492 u21 21) u85 85),(R u1 Z411 1)⟩,⟨Z1354,Z4628,Z1354,Z1354⟩,⟨(R (R Z2169 u98 98) u108 108),Z6090,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2837,Z7031,Z2837,Z2837⟩⟩,⟨⟨(R u78 Z706 78),Z3753,(R (R Z7625 u21 21) u85 85),(R u78 Z706 78)⟩,⟨(R Z1521 u14 14),(R Z5386 u84 84),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2392,Z6356,Z2392,Z2392⟩,⟨(R u121 Z2943 121),(R (R Z7106 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4192 u84 84),Z7782,(R u65 Z866 65)⟩,⟨Z1648,Z5601,Z1648,Z1648⟩,⟨Z2567,Z6578,Z2567,Z2567⟩,⟨Z3178,(R (R Z7223 u21 21) u85 85),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3300,Z7410,(R u1 Z41 1)⟩,⟨(R Z1197 u85 85),Z4488,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1939 101),Z5814,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2758,Z6956,Z2758,Z2758⟩⟩,⟨⟨(R u78 Z491 78),Z3575,(R Z7525 u98 98),(R u78 Z491 78)⟩,⟨(R u91 Z1384 91),Z4676,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2227 44),Z6134,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2863,Z7049,Z2863,Z2863⟩⟩,⟨⟨(R u78 Z722 78),Z3814,Z7654,(R u78 Z722 78)⟩,⟨Z1541,(R Z5412 u84 84),Z1541,Z1541⟩,⟨Z2432,(R (R Z6404 u21 21) u85 85),Z2432,Z2432⟩,⟨(R u121 Z2975 121),(R Z7132 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R Z4272 u84 84),Z7846,(R (R Z930 u66 66) u84 84)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5641,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2616,Z6702,Z2616,Z2616⟩,⟨Z3199,(R Z7251 u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z3316,Z7432,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨Z1216,Z4538,Z1216,Z1216⟩,⟨(R u101 Z1996 101),Z5854,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2784,Z6976,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z555 91),Z3633,(R (R Z7572 u21 21) u85 85),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),Z4728,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2249 44),Z6210,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z2881,Z7068,Z2881,Z2881⟩⟩,⟨⟨Z761,Z3862,(R Z7691 u98 98),Z761⟩,⟨(R u91 Z1580 91),Z5461,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u40 Z2449 40),(R (R Z6448 u21 21) u85 85),(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7163,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z1002,Z4320,Z1002,Z1002⟩,⟨Z1818,Z5721,Z1818,Z1818⟩,⟨Z2649,Z6898,Z2649,Z2649⟩,⟨Z3234,Z7289,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z326,Z3412,Z7459,Z326⟩,⟨(R (R Z1253 u72 72) u84 84),Z4580,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u121 Z2096 121),Z6048,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2804,(R Z7000 u98 98),Z2804,Z2804⟩⟩,⟨⟨(R Z640 u14 14),Z3691,(R (R (R Z7592 u21 21) u85 85) u98 98),(R Z640 u14 14)⟩,⟨(R Z1494 u85 85),(R Z5333 u84 84),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2329,Z6294,Z2329,Z2329⟩,⟨(R u57 Z2915 57),Z7086,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u8 Z795 8),Z3930,(R Z7738 u98 98),(R u8 Z795 8)⟩,⟨Z1627,Z5507,Z1627,Z1627⟩,⟨(R u121 Z2523 121),Z6514,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u121 Z3132 121),Z7196,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z1113,Z4376,Z1113,Z1113⟩,⟨(R u37 Z1878 37),Z5755,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2665,Z6916,Z2665,Z2665⟩,⟨Z3263,(R (R Z7329 u21 21) u85 85),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3283,Z7395,(R u65 Z24 65)⟩,⟨Z1158,Z4448,Z1158,Z1158⟩,⟨(R u101 Z1904 101),Z5796,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2700,Z6942,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z447 65),Z3536,(R (R Z7498 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1358,Z4644,Z1358,Z1358⟩,⟨(R u44 Z2179 44),Z6098,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2845,Z7035,Z2845,Z2845⟩⟩,⟨⟨(R u78 Z710 78),Z3763,(R (R Z7630 u21 21) u85 85),(R u78 Z710 78)⟩,⟨Z1528,(R Z5390 u84 84),Z1528,Z1528⟩,⟨Z2404,(R Z6364 u98 98),Z2404,Z2404⟩,⟨(R u57 Z2947 57),Z7113,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z894,Z4216,Z7786,Z894⟩,⟨Z1652,Z5610,Z1652,Z1652⟩,⟨Z2578,Z6592,Z2578,Z2578⟩,⟨Z3183,Z7229,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3304,(R (R Z7414 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1202,Z4504,Z1202,Z1202⟩,⟨Z1958,Z5820,Z1958,Z1958⟩,⟨Z2766,(R (R Z6960 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u78 Z504 78),Z3591,Z7536,(R u78 Z504 78)⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2232 44),Z6158,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨Z2868,Z7054,Z2868,Z2868⟩⟩,⟨⟨Z728,Z3824,Z7658,Z728⟩,⟨(R u78 Z1546 78),Z5420,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u44 Z2436 44),(R (R Z6414 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z2979 121),(R Z7136 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z935 u66 66) u84 84),(R Z4279 u84 84),(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨Z1735,Z5659,Z1735,Z1735⟩,⟨Z2626,Z6884,Z2626,Z2626⟩,⟨Z3203,(R Z7256 u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z3341,Z7440,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨(R u8 Z1220 8),Z4546,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z2000 101),Z5869,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2792,Z6980,Z2792,Z2792⟩⟩,⟨⟨(R u44 Z578 44),Z3641,(R (R Z7576 u21 21) u85 85),(R u44 Z578 44)⟩,⟨(R u91 Z1421 91),Z5022,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),Z6226,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2890,(R Z7072 u98 98),Z2890,Z2890⟩⟩,⟨⟨Z770,Z3873,(R Z7696 u98 98),Z770⟩,⟨(R u91 Z1590 91),Z5467,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u40 Z2455 40),Z6472,(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨Z3089,Z7168,Z3089,Z3089⟩⟩,⟨⟨(R Z1012 u4 4),Z4336,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u44 (R u40 Z1823 40) 44),Z5735,(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,⟨Z2653,Z6902,Z2653,Z2653⟩,⟨Z3240,Z7305,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3420,Z7476,(R Z349 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4593,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,Z6056,Z2112,Z2112⟩,⟨Z2808,Z7006,Z2808,Z2808⟩⟩,⟨⟨(R u78 Z647 78),Z3725,(R (R (R Z7596 u21 21) u85 85) u98 98),(R u78 Z647 78)⟩,⟨(R Z1499 u85 85),(R Z5366 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2353 u14 14),Z6304,(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R u121 Z2931 121),Z7092,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z806 78),Z4072,(R Z7755 u98 98),(R u78 Z806 78)⟩,⟨Z1631,Z5538,Z1631,Z1631⟩,⟨Z2537,(R Z6534 u98 98),Z2537,Z2537⟩,⟨(R u121 Z3142 121),(R (R Z7202 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z1133,Z4392,Z1133,Z1133⟩,⟨(R u37 Z1885 37),Z5759,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2673,Z6920,Z2673,Z2673⟩,⟨Z3267,(R Z7333 u98 98),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3292,Z7400,(R u65 Z28 65)⟩,⟨Z1181,Z4460,Z1181,Z1181⟩,⟨(R u40 (R u37 Z1908 37) 40),Z5800,(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,⟨(R u101 Z2729 101),(R (R Z6946 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z475,Z3563,(R Z7502 u98 98),Z475⟩,⟨(R u27 Z1374 27),Z4657,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2217 u108 108),Z6114,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2855,Z7039,Z2855,Z2855⟩⟩,⟨⟨(R u78 Z714 78),Z3783,Z7640,(R u78 Z714 78)⟩,⟨Z1533,(R Z5400 u84 84),Z1533,Z1533⟩,⟨Z2415,Z6382,Z2415,Z2415⟩,⟨(R u57 Z2951 57),(R Z7118 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z906,Z4240,Z7795,Z906⟩,⟨Z1656,Z5618,Z1656,Z1656⟩,⟨(R Z2588 u98 98),Z6658,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3188,Z7235,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3308,(R (R Z7420 u21 21) u85 85),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u8 Z1207 8),Z4514,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z5843,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2774,(R (R Z6966 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨(R u27 Z522 27),Z3613,Z7555,(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z4708,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2236 44),Z6176,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2872,(R Z7058 u98 98),Z2872,Z2872⟩⟩,⟨⟨Z749,Z3833,Z7676,Z749⟩,⟨(R u27 Z1558 27),Z5432,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 (R u40 Z2440 40) 44),(R (R Z6432 u21 21) u85 85),(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,⟨Z2998,Z7142,Z2998,Z2998⟩⟩,⟨⟨(R u27 Z954 27),(R Z4288 u84 84),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1786,Z5689,Z1786,Z1786⟩,⟨Z2639,(R (R Z6888 u21 21) u85 85),Z2639,Z2639⟩,⟨Z3207,Z7264,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3376,(R Z7448 u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1231,Z4560,Z1231,Z1231⟩,⟨(R u40 (R u8 Z2027 8) 40),Z6030,(R u40 (R u8 Z2027 8) 40),(R u40 (R u8 Z2027 8) 40)⟩,⟨Z2796,Z6988,Z2796,Z2796⟩⟩,⟨⟨(R u68 Z596 68),Z3647,(R (R Z7582 u21 21) u85 85),(R u68 Z596 68)⟩,⟨(R u91 Z1427 91),Z5039,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),(R (R Z6244 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2898,Z7078,Z2898,Z2898⟩⟩,⟨⟨Z774,Z3880,Z7702,Z774⟩,⟨(R u91 Z1597 91),Z5490,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2477,Z6490,Z2477,Z2477⟩,⟨(R Z3101 u108 108),(R Z7178 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z1095,Z4344,Z1095,Z1095⟩,⟨(R u40 Z1830 40),Z5741,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2657,Z6906,Z2657,Z2657⟩,⟨Z3247,Z7315,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z3445,Z7481,(R u40 (R u8 Z357 8) 40)⟩,⟨Z1324,Z4604,Z1324,Z1324⟩,⟨(R u44 Z2132 44),Z6066,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2817,Z7023,Z2817,Z2817⟩⟩,⟨⟨(R u78 Z698 78),Z3742,(R (R Z7603 u21 21) u85 85),(R u78 Z698 78)⟩,⟨Z1504,(R Z5373 u84 84),Z1504,Z1504⟩,⟨Z2367,Z6326,Z2367,Z2367⟩,⟨(R u121 Z2935 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z813,Z4092,(R Z7760 u98 98),Z813⟩,⟨Z1640,Z5568,Z1640,Z1640⟩,⟨Z2554,(R Z6552 u98 98),Z2554,Z2554⟩,⟨Z3155,Z7210,Z3155,Z3155⟩⟩,⟨⟨Z1137,Z4408,Z1137,Z1137⟩,⟨(R u101 Z1891 101),Z5775,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2678,Z6928,Z2678,Z2678⟩,⟨Z3271,Z7339,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3296,Z7406,(R u65 Z32 65)⟩,⟨Z1193,Z4472,Z1193,Z1193⟩,⟨(R u37 Z1912 37),Z5809,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 Z2740 101),Z6950,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z484 u14 14),Z3569,Z7509,(R Z484 u14 14)⟩,⟨(R u91 Z1380 91),Z4664,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2222,Z6124,Z2222,Z2222⟩,⟨Z2859,(R Z7043 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z718 78),Z3799,(R Z7648 u98 98),(R u78 Z718 78)⟩,⟨Z1537,(R Z5404 u84 84),Z1537,Z1537⟩,⟨Z2427,Z6396,Z2427,Z2427⟩,⟨(R u57 Z2955 57),Z7125,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z914,(R Z4256 u84 84),Z7837,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5632,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2592 u98 98),Z6668,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3195,Z7242,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3312,Z7428,(R u65 Z126 65)⟩,⟨(R u8 Z1211 8),Z4526,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1972 37),Z5850,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2778,(R (R Z6970 u21 21) u85 85),Z2778,Z2778⟩⟩,⟨⟨(R u91 Z546 91),Z3617,Z7564,(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),Z4716,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2242 44),Z6190,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u40 Z2876 40),Z7064,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z757,Z3858,Z7682,Z757⟩,⟨(R u27 Z1565 27),Z5443,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u40 Z2444 40),(R (R Z6441 u21 21) u85 85),(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7159,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z980 91),(R Z4304 u84 84),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z5708,Z1813,Z1813⟩,⟨Z2645,Z6892,Z2645,Z2645⟩,⟨Z3211,Z7282,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3392,(R Z7452 u98 98),(R Z272 u14 14)⟩,⟨(R Z1249 u84 84),Z4572,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u40 Z2032 40),Z6038,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2800,(R Z6996 u98 98),Z2800,Z2800⟩⟩,⟨⟨(R u68 Z608 68),Z3665,(R (R Z7586 u21 21) u85 85),(R u68 Z608 68)⟩,⟨(R Z1469 u21 21),Z5283,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2317 101),Z6270,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z2908 u104 104),(R (R Z7082 u21 21) u85 85),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z783,Z3886,Z7721,Z783⟩,⟨Z1621,Z5497,Z1621,Z1621⟩,⟨(R (R Z2486 u104 104) u108 108),Z6498,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u57 Z3106 57),(R (R Z7189 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1109,Z4360,Z1109,Z1109⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5750,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2661,Z6912,Z2661,Z2661⟩,⟨Z3258,(R (R Z7321 u21 21) u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z3475,Z7488,(R u40 (R u8 Z368 8) 40)⟩,⟨Z1344,Z4616,Z1344,Z1344⟩,⟨(R (R Z2164 u98 98) u108 108),Z6082,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2830,Z7027,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z702 78),Z3747,(R (R Z7621 u21 21) u85 85),(R u78 Z702 78)⟩,⟨Z1511,(R Z5379 u84 84),Z1511,Z1511⟩,⟨Z2376,Z6344,Z2376,Z2376⟩,⟨(R u121 Z2939 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z822,Z4108,(R Z7764 u98 98),Z822⟩,⟨Z1644,Z5591,Z1644,Z1644⟩,⟨Z2562,(R Z6562 u98 98),Z2562,Z2562⟩,⟨Z3167,(R (R Z7216 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z1141,Z4422,Z1141,Z1141⟩,⟨(R u101 Z1895 101),Z5783,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2685,Z6932,Z2685,Z2685⟩,⟨Z3275,(R Z7343 u98 98),Z3275,Z3275⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43555 ok43555)
