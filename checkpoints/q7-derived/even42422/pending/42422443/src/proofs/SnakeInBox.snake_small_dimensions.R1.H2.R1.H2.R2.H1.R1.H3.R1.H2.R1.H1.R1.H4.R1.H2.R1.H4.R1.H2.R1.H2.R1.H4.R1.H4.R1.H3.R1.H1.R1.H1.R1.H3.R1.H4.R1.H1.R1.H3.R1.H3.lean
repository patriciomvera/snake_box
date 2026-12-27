import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s42058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056437) (lf 84672327663636) (lf 57349)) (node (lf 7010483411371519295630) (lf 3162463) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120639513) (lf 9150548914451132366872) (lf 8120639513) (lf 8120639513)) (node (lf 121510330736797) (lf 9298276022413756923988) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 106507) (lf 17114816747) (lf 96767761055776) (lf 106507)) (node (lf 125906229436549) (lf 1026927927625547800) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 9150539909450900865052) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652128) (lf 806234503185203220) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 99516339658901) (lf 70926889394241) (lf 14764703824) (lf 99516339658901)) (node (lf 128655344124066) (lf 1135014320024813612) (lf 128655344124066) (lf 128655344124066)) (node (lf 647179) (lf 9150395800859894513704) (lf 647179) (lf 647179)) (node (lf 7584161833) (lf 108857020432435) (lf 7584161833) (lf 7584161833))) (node (node (lf 981886983818403986) (lf 3277083) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132503030849709) (lf 1135033563021803622) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 9372080991117006307372) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826572574823) (lf 81373255860236) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 1597573) (lf 8389599349) (lf 792714903646765076) (lf 1597573)) (node (lf 10625756950164884652056) (lf 3195245) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564859) (lf 9150296715071022415900) (lf 1564859) (lf 1564859)) (node (lf 105785658228184424664121374) (lf 9150621013826612281444) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 81605370723245044522893318) (lf 17249050875) (lf 1153009474127659040) (lf 81605370723245044522893318)) (node (lf 15503515811) (lf 963877533110681628) (lf 15503515811) (lf 15503515811)) (node (lf 11806492703664705568800) (lf 8855473069064303984668) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 130307766132963) (lf 10737836064) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10268893331) (lf 141304224751857) (lf 130857453863016) (lf 10268893331)) (node (lf 11879686309) (lf 878307492936286266) (lf 11879686309) (lf 11879686309)) (node (lf 15906480269) (lf 8855392010868080934952) (lf 15906480269) (lf 15906480269)) (node (lf 1117024664621465768) (lf 1112516666208354398) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 88521223397517) (lf 3375401) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466419) (lf 7895909108658213191704) (lf 1466419) (lf 1466419)) (node (lf 991319) (lf 7822257255745224917044) (lf 991319) (lf 991319)) (node (lf 9372026984762366017742) (lf 8117288045344570212364) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 10000343173) (lf 16443547861) (lf 8560280123490093989908) (lf 10000343173)) (node (lf 123708011454617) (lf 3408249) (lf 123708011454617) (lf 123708011454617)) (node (lf 16980074669) (lf 6862963500321660567580) (lf 16980074669) (lf 16980074669)) (node (lf 9371954918371161129118) (lf 9127780360) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 87970460827784) (lf 70927023726687) (lf 127554355527716) (lf 87970460827784)) (node (lf 89464347826477860678582308) (lf 1135014319085289502) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933327044768) (lf 7896017198347805163550) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118798886) (lf 12013928496) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1677893641) (lf 3195139) (lf 1153042459476590672) (lf 1677893641)) (node (lf 11879702695) (lf 963886881576763476) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 9372062974519473537064) (lf 16040845519) (lf 16040845519)) (node (lf 2056427) (lf 8117288043145546956808) (lf 2056427) (lf 2056427))) (node (node (lf 121506572181645) (lf 3473719) (lf 121506572181645) (lf 121506572181645)) (node (lf 12148056213) (lf 9297870665461944008728) (lf 12148056213) (lf 12148056213)) (node (lf 8255152219) (lf 8486511182484352008250) (lf 8255152219) (lf 8255152219)) (node (lf 62129856716849) (lf 1071933684510752780) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10134610055) (lf 141303956185273) (lf 122056126218266) (lf 10134610055)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135009372759752860) (lf 8264952078723155656732) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 6510321697) (lf 98415686582284) (lf 6510321697) (lf 6510321697))) (node (node (lf 7748434236364146507923) (lf 2105473) (lf 140749300564016) (lf 7748434236364146507923)) (node (lf 128105521225897) (lf 1080956277062393896) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035941177349128326) (lf 9298167906335885885470) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274597) (lf 14764925020) (lf 7047274597) (lf 7047274597))) (node (node (lf 828750302635262088) (lf 3211535) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 26941189365801) (lf 1035951072684589152) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820755) (lf 9298113870836938735660) (lf 6241820755) (lf 6241820755)) (node (lf 139104396091621) (lf 891787498379329544) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88521357615255) (lf 3260747) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564823) (lf 9297969744653746339864) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 9372062987713613070400) (lf 1810525) (lf 1810525)) (node (lf 141303419363561) (lf 96766553096206) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 548869) (lf 2056439) (lf 8781343814799604269076) (lf 548869)) (node (lf 8191210140627843072142) (lf 3342687) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622837) (lf 9150593950447406153752) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 9150593984532266614870) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1206980094170578948) (lf 9372081034554964132026) (lf 8707655924293503942688) (lf 1206980094170578948)) (node (lf 8412526037914533249156) (lf 1116999920173121560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 8855401011470265925660) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 990890334245060628) (lf 15772459235) (lf 15772459235))) (node (node (lf 117110136316053) (lf 70926084087873) (lf 15972810832) (lf 117110136316053)) (node (lf 59926672416781) (lf 954870335063883822) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 7822257249148155150376) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 1044943977214443590) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 18143888236557) (lf 3440925) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953460911) (lf 1144046259834699888) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951430) (lf 8264979110216524578862) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110621361578709332567834702) (lf 8781316788803793485836) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 1335443) (lf 8389566565) (lf 122055723565076) (lf 1335443)) (node (lf 10805829785) (lf 3211631) (lf 10805829785) (lf 10805829785)) (node (lf 2056379) (lf 6420223628153316507676) (lf 2056379) (lf 2056379)) (node (lf 123710025162911) (lf 9298276032309361573990) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 13892837519) (lf 141304224719085) (lf 9445723845626832846880) (lf 13892837519)) (node (lf 8486285992611741450374) (lf 1116999920441557020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559295) (lf 9372026939125384740892) (lf 17248559295) (lf 17248559295)) (node (lf 130307766132901) (lf 1112497970349654048) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10671546515) (lf 141304224686273) (lf 140753461313646) (lf 10671546515)) (node (lf 15906250925) (lf 1116999922454822970) (lf 15906250925) (lf 15906250925)) (node (lf 6376005711) (lf 9150593959243499175976) (lf 6376005711) (lf 6376005711)) (node (lf 7315742819) (lf 76974940848136) (lf 7315742819) (lf 7315742819))) (node (node (lf 10537361557) (lf 3260721) (lf 10537361557) (lf 10537361557)) (node (lf 1482931) (lf 8855139800492854706200) (lf 1482931) (lf 1482931)) (node (lf 8120967253) (lf 9297996781644673400884) (lf 8120967253) (lf 8120967253)) (node (lf 9372026984762097385646) (lf 96766418878476) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 11074183301) (lf 991351) (lf 6051252716781923729434) (lf 11074183301)) (node (lf 6644080675) (lf 3539321) (lf 6644080675) (lf 6644080675)) (node (lf 16980123829) (lf 8412490002516081475612) (lf 16980123829) (lf 16980123829)) (node (lf 6510338141) (lf 135798813491208) (lf 6510338141) (lf 6510338141))) (node (node (lf 96767761809544) (lf 141304358985967) (lf 891802891542118436) (lf 96767761809544)) (node (lf 89464347826477860678565896) (lf 878296496611885096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 811075) (lf 8264979101420431556638) (lf 811075) (lf 811075)) (node (lf 131407277777095) (lf 1112510066051481648) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 88520954929301) (lf 3547567) (lf 1062977062656868432) (lf 88520954929301)) (node (lf 131403519221927) (lf 1080980471888609364) (lf 131403519221927) (lf 131403519221927)) (node (lf 7584096337) (lf 7822257251347178405932) (lf 7584096337) (lf 7584096337)) (node (lf 68726792478765) (lf 96766150443016) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1302559) (lf 3440955) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 7822194189957278826520) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 9298239979323086733370) (lf 6376087579) (lf 6376087579)) (node (lf 70926084186193) (lf 8781641047976964751372) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 13356032135) (lf 1121531563521933496) (lf 140747824168986) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 107215269134347) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 7822257242551085383708) (lf 4362592303) (lf 4362592303)) (node (lf 8657838161) (lf 1071955127001006092) (lf 8657838161) (lf 8657838161))) (node (node (lf 46732801155093) (lf 70927023841345) (lf 8191345257408394657840) (lf 46732801155093)) (node (lf 8560118009301034123428) (lf 1116999921246863400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094343) (lf 9372080983420424912926) (lf 7047094343) (lf 7047094343)) (node (lf 62129454243881) (lf 16577708126) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 50031738740763) (lf 3326223) (lf 50031738740763) (lf 50031738740763)) (node (lf 62125695688745) (lf 1117015865977405536) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433429) (lf 8855446056262632734764) (lf 7852433429) (lf 7852433429)) (node (lf 132507057627309) (lf 1044909887320621064) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 88521357582479) (lf 3244369) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023575) (lf 8486340027006813945880) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 9150548947436481200212) (lf 68725987057693) (lf 68725987057693)) (node (lf 132507057856689) (lf 120955809267726) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 548871) (lf 2056419) (lf 87970862596116) (lf 548871)) (node (lf 35736342749213) (lf 3457381) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416524441) (lf 9298194924635115274264) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 8855473106447699329120) (lf 1826911) (lf 1826911))) (node (node (lf 11610988677) (lf 70926889558125) (lf 122056528871456) (lf 11610988677)) (node (lf 3154452519) (lf 878294296783290396) (lf 3154452519) (lf 3154452519)) (node (lf 35738356162593) (lf 8486511165991677591580) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 12013748250) (lf 1876069) (lf 1876069))) (node (node (lf 7822230220957885309074) (lf 141304359002337) (lf 129757136912476) (lf 7822230220957885309074)) (node (lf 11879686285) (lf 963877534721294388) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 9297996775047603634216) (lf 1794255) (lf 1794255)) (node (lf 136905372803301) (lf 127555362160720) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 51129237069837) (lf 3490079) (lf 51129237069837) (lf 51129237069837)) (node (lf 132503030833321) (lf 5829873772398985314328) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798001593970114710) (lf 8265006131814288850990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 110621361578709332299202606) (lf 693631313797922828) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 1089541) (lf 7852433461) (lf 140747421515796) (lf 1089541)) (node (lf 123708011454623) (lf 3457393) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953542837) (lf 8264898035527627112476) (lf 12953542837) (lf 12953542837)) (node (lf 122610245099679) (lf 9372081032898448162936) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 11879440525) (lf 17249050861) (lf 96768029491236) (lf 11879440525)) (node (lf 26940786663433) (lf 878307491057238046) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953526433) (lf 8264898036627138740254) (lf 12953526433) (lf 12953526433)) (node (lf 9003074085041039229092) (lf 16577232932) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14429642887) (lf 141303419248833) (lf 1071965570347958342) (lf 14429642887)) (node (lf 130303739076749) (lf 1008913531800387648) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 9150611973642008690728) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 8781289765007005958152) (lf 16040960235) (lf 16040960235))) (node (node (lf 14832345243) (lf 3391797) (lf 14832345243) (lf 14832345243)) (node (lf 1482805) (lf 6198817661073102192664) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 9298276004821570879540) (lf 8120868889) (lf 8120868889)) (node (lf 70926084202605) (lf 122055186694156) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 4764803079) (lf 2040055) (lf 90170288537626) (lf 4764803079)) (node (lf 1368227) (lf 3391869) (lf 1368227) (lf 1368227)) (node (lf 12148121757) (lf 9371720694350722990108) (lf 12148121757) (lf 12148121757)) (node (lf 6510338129) (lf 1112516660436992008) (lf 6510338129) (lf 6510338129))) (node (node (lf 5570207763) (lf 141304358756543) (lf 8707854084876131860516) (lf 5570207763)) (node (lf 128104984289447) (lf 864783491928686632) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 8265096195010743402526) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 13288529990) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 101715631349909) (lf 3227913) (lf 9445777922907221852254) (lf 101715631349909)) (node (lf 16040452263) (lf 1008923977362178134) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 8855301941074556616748) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429613) (lf 108860778528776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 18144022421519) (lf 3375425) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564857) (lf 8855211858086892765208) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 8855446067257749012544) (lf 14832853203) (lf 14832853203)) (node (lf 70926084153393) (lf 84671925010446) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 9740061028098481635332) (lf 8389615675) (lf 999883785980477466) (lf 9740061028098481635332)) (node (lf 99517145063587) (lf 878296495538143256) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341791) (lf 9297996768450533867548) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490653) (lf 9530433550) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 83418980840616371656237074) (lf 70927023743073) (lf 8707908134668730171440) (lf 83418980840616371656237074)) (node (lf 11745468579) (lf 878300894926897196) (lf 11745468579) (lf 11745468579)) (node (lf 7047012361) (lf 8412490009113151242280) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642341) (lf 16577790056) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 85232590957988797898440714) (lf 3277077) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 62126769446957) (lf 1144037463741677664) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960574963860) (lf 8486529189186280128556) (lf 120960574963860) (lf 120960574963860)) (node (lf 9298240007368016167084) (lf 8560280116893024223240) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 122608365609119) (lf 3162451) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825639465) (lf 8265006119719660945432) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 9298167936022699835476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1085498367919587504) (lf 130851414065166) (lf 1085498367919587504) (lf 1085498367919587504))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1859763) (lf 8707583860102396117012) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 3424615) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 6862900449926877265948) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 9298276029010826690656) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1171471) (lf 14020102025499227619420) (lf 140748226822176) (lf 1171471)) (node (lf 11745435815) (lf 878304192388087836) (lf 11745435815) (lf 11745435815)) (node (lf 70922862534705) (lf 9371954881531346681884) (lf 70922862534705) (lf 70922862534705)) (node (lf 64328745918501) (lf 1062947928685772826) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1237015) (lf 141304358969537) (lf 129757271130206) (lf 1237015)) (node (lf 15906218149) (lf 1080971125033140276) (lf 15906218149) (lf 15906218149)) (node (lf 1925339) (lf 9298023796645367906344) (lf 1925339) (lf 1925339)) (node (lf 1117024664621465828) (lf 1112516666074136668) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 51129237020685) (lf 3326241) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953460905) (lf 6641530511643681980440) (lf 12953460905) (lf 12953460905)) (node (lf 5839167513) (lf 9298194936729743179822) (lf 5839167513) (lf 5839167513)) (node (lf 140203907735759) (lf 9445426597056309575692) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 1409392645) (lf 16712114357) (lf 1044916484390387732) (lf 1409392645)) (node (lf 15100813469) (lf 3424627) (lf 15100813469) (lf 15100813469)) (node (lf 12550840493) (lf 9150341751067296202780) (lf 12550840493) (lf 12550840493)) (node (lf 140202699514015) (lf 806229004821676040) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10805682313) (lf 16980549853) (lf 108862657576996) (lf 10805682313)) (node (lf 57728185999397) (lf 1026927928028200990) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559265) (lf 7895990176750040891422) (lf 17248559265) (lf 17248559265)) (node (lf 1099008067021611172) (lf 90167940087844) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1677910037) (lf 9482770506746634698944) (lf 999920069864292432) (lf 1677910037)) (node (lf 34637904994319) (lf 1080971125838446656) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731087) (lf 9150666016837537234984) (lf 7449731087) (lf 7449731087)) (node (lf 16040943843) (lf 84671522357256) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805813389) (lf 3522869) (lf 10805813389) (lf 10805813389)) (node (lf 12416622757) (lf 7822131139562495524888) (lf 12416622757) (lf 12416622757)) (node (lf 991257) (lf 9150539925943575281722) (lf 991257) (lf 991257)) (node (lf 62129856913489) (lf 140746884644876) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 9597689991) (lf 2039929) (lf 792718202181648410) (lf 9597689991)) (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (node (lf 864793395117523100) (lf 8264925057125391384604) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332689952801) (lf 9395658764) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14161191059) (lf 9445881521099734106302) (lf 122057602613296) (lf 14161191059)) (node (lf 128104984289445) (lf 963877533915988008) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217821735768159698950) (lf 9298122870339612098590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 974928) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 720660063086346376) (lf 3260685) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 131403384938639) (lf 1117010368419266646) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 8265096202707324796972) (lf 14430134419) (lf 14430134419)) (node (lf 13429788193594314358828) (lf 127552476479496) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 52228882915343) (lf 3162439) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564851) (lf 9297942723055982067736) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 9150666030031676768320) (lf 16846151899) (lf 16846151899)) (node (lf 111225898279995991730552880) (lf 720654011073822734) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 11342520453) (lf 17114833147) (lf 8707854079378573721626) (lf 11342520453)) (node (lf 125905692598437) (lf 954870333587488792) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 7896161312436369653788) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 98415820800014) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 99516071190675) (lf 70926889590881) (lf 127556637229126) (lf 99516071190675)) (node (lf 102266259734690) (lf 1080958476085461003) (lf 102266259734690) (lf 102266259734690)) (node (lf 860169) (lf 9297942731852075089960) (lf 860169) (lf 860169)) (node (lf 66527500738601) (lf 16577822828) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 120409073901723) (lf 3490073) (lf 120409073901723) (lf 120409073901723)) (node (lf 11216124835161333678124) (lf 1135032463510175844) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134155184283796) (lf 9298239971626505338924) (lf 134155184283796) (lf 134155184283796)) (node (lf 9298240007367613317292) (lf 78074720927756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122606218076303) (lf 3178845) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362543129) (lf 9150539907251877609496) (lf 4362543129) (lf 4362543129)) (node (lf 121510733455517) (lf 9298194957620464107604) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007715) (lf 990869989521752078) (lf 1007715) (lf 1007715)))))) (node (node (node (node (node (lf 90117) (lf 2007267) (lf 693635711844433940) (lf 90117)) (node (lf 8191075032088930599054) (lf 3211615) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526453) (lf 9298122867041077215256) (lf 12953526453) (lf 12953526453)) (node (lf 139103053717661) (lf 9372062998708729348180) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 122891) (lf 17114816731) (lf 792721500716531744) (lf 122891)) (node (lf 6641602578041397330052) (lf 1035935126880305176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 9298113862040845713436) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 1112485874916261908) (lf 6913040483) (lf 6913040483))) (node (node (lf 117108525703317) (lf 70926621089889) (lf 14898937936) (lf 117108525703317)) (node (lf 1417261) (lf 1144021519279570988) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 9297969753449839362088) (lf 876635) (lf 876635)) (node (lf 8121032745) (lf 108863664291910) (lf 8121032745) (lf 8121032745))) (node (node (lf 981886983952621714) (lf 3293467) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106114751783081) (lf 1144040762276560998) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631447) (lf 6862999539014284247086) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826572574767) (lf 666609716033650700) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1204359) (lf 8121131109) (lf 108861583835156) (lf 1204359)) (node (lf 10625756967207516225564) (lf 3309933) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325083) (lf 9297870667660967264284) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424395685918) (lf 9150666049822886068324) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 10671480967) (lf 139105067180253) (lf 8191345248612301635616) (lf 10671480967)) (node (lf 11745419399) (lf 1008913529384468508) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268019740704) (lf 9150620974244193681436) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108474425509) (lf 12013797408) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10671562903) (lf 141304224751841) (lf 140753058660456) (lf 10671562903)) (node (lf 97318390243469) (lf 963877535123947578) (lf 97318390243469) (lf 97318390243469)) (node (lf 129757137707148) (lf 9298113868637915480104) (lf 129757137707148) (lf 129757137707148)) (node (lf 1117024664621449384) (lf 1062971569863491678) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10805813403) (lf 3457321) (lf 10805813403) (lf 10805813403)) (node (lf 434227) (lf 8264843990133075312664) (lf 434227) (lf 434227)) (node (lf 712729) (lf 8264979113515059462196) (lf 712729) (lf 712729)) (node (lf 9372026984762366017710) (lf 8560009903114404757516) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 11074084997) (lf 16443547829) (lf 8707854076080038838292) (lf 11074084997)) (node (lf 15101075617) (lf 3424633) (lf 15101075617) (lf 15101075617)) (node (lf 16980074653) (lf 7084324429206577840156) (lf 16980074653) (lf 16980074653)) (node (lf 9371954918370892693662) (lf 16577003528) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 96766553849992) (lf 69827243663455) (lf 129753378816036) (lf 96766553849992)) (node (lf 89464347790445215167578120) (lf 1144021518340046878) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1597507) (lf 8264952079822667284510) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 16577331248) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214797321) (lf 3326211) (lf 1062971565098647632) (lf 2214797321)) (node (lf 12819243183) (lf 1008922877850550356) (lf 12819243183) (lf 12819243183)) (node (lf 14966972559) (lf 9372080988917983051816) (lf 14966972559) (lf 14966972559)) (node (lf 1941613) (lf 8560009900915381501960) (lf 1941613) (lf 1941613))) (node (node (lf 14832345237) (lf 3522871) (lf 14832345237) (lf 14832345237)) (node (lf 16443154597) (lf 6346436649659320827928) (lf 16443154597) (lf 16443154597)) (node (lf 6241869851) (lf 8855446063959214129210) (lf 6241869851) (lf 6241869851)) (node (lf 70926084186217) (lf 1152998479011381260) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 11208351879) (lf 1153058410315284712) (lf 127553684439066) (lf 11208351879)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135012671294636188) (lf 8412526031313100505116) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 70925010313297) (lf 990890333708189708) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1220629) (lf 70927023841401) (lf 990888681219424304) (lf 1220629)) (node (lf 128104984289417) (lf 1080971124227833896) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575395639430) (lf 9371954882630858309662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498665) (lf 16577691740) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 35737416622125) (lf 1080987063388209163) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933397) (lf 9371900847131911159852) (lf 5704933397) (lf 5704933397)) (node (lf 132507057823949) (lf 8560181037701221892104) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88521357615247) (lf 3342667) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023615) (lf 7822257240352062128152) (lf 2023615) (lf 2023615)) (node (lf 68725718605853) (lf 9372081002112122585152) (lf 68725718605853) (lf 68725718605853)) (node (lf 132507192074417) (lf 7305703364793423233038) (lf 132507192074417) (lf 132507192074417))))) (node (node (node (node (lf 90119) (lf 2023651) (lf 9445426601454356086804) (lf 90119)) (node (lf 8191210140077751713934) (lf 3514795) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526441) (lf 9298167903037351002136) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811278492) (lf 9372081014206750490710) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 1206988890263601156) (lf 2072701) (lf 108862389141536) (lf 1206988890263601156)) (node (lf 8412526040113556504708) (lf 1135014318682636312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 9150548916650155622428) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 1071955127537877012) (lf 15369789603) (lf 15369789603))) (node (node (lf 117110136283269) (lf 116061638510497148122693696) (lf 17180917840) (lf 117110136283269)) (node (lf 59926403915789) (lf 1116999921649516590) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 8264979106917989695528) (lf 1794253) (lf 1794253)) (node (lf 136905372803303) (lf 1112519963132674118) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 51129505521691) (lf 3490077) (lf 51129505521691) (lf 51129505521691)) (node (lf 132504104607919) (lf 1135043458626453624) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 8412553062806469427246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 110621361578709332567834670) (lf 9445399575458545303564) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 1597587) (lf 8389566549) (lf 127553281785876) (lf 1597587)) (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845856923) (lf 6641584557038233780252) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862863) (lf 9298276037806919712880) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 927837191354310790) (lf 141304224719069) (lf 8560289137286418513952) (lf 927837191354310790)) (node (lf 1384489) (lf 1135014318951071772) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 9298275991627431346204) (lf 141300197744817) (lf 141300197744817)) (node (lf 134705812644005) (lf 98417028759584) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14429642899) (lf 141303956250849) (lf 990900775847329862) (lf 14429642899)) (node (lf 130304007577741) (lf 1135014320964337722) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 9298167911833444024360) (lf 7449747535) (lf 7449747535)) (node (lf 8255283307) (lf 630578719991365640) (lf 8255283307) (lf 8255283307))) (node (node (lf 121506572230805) (lf 3309873) (lf 121506572230805) (lf 121506572230805)) (node (lf 1532083) (lf 9150287705672744402968) (lf 1532083) (lf 1532083)) (node (lf 6510256153) (lf 8486511179185817124916) (lf 6510256153) (lf 6510256153)) (node (lf 9372022478413690945710) (lf 108861046964236) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 738671712145571973) (lf 1040503) (lf 87971265249306) (lf 738671712145571973)) (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (node (lf 12953428125) (lf 8855211860285916020764) (lf 12953428125) (lf 12953428125)) (node (lf 53332690051153) (lf 990890333439754248) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1204243) (lf 141304358985951) (lf 990882084149657636) (lf 1204243)) (node (lf 97318121824421) (lf 878300894658461736) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630403) (lf 8486340030305348829214) (lf 1630403) (lf 1630403)) (node (lf 131407277777063) (lf 1112518862144634928) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 84122774184073) (lf 3383707) (lf 1071984262045827152) (lf 84122774184073)) (node (lf 131404458762415) (lf 1117009268907638868) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513271053890756686) (lf 7896071249239915102252) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727060930661) (lf 792708306576998408) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18144022454287) (lf 3506491) (lf 18144022454287) (lf 18144022454287)) (node (lf 466983) (lf 8264916047727113371672) (lf 466983) (lf 466983)) (node (lf 6107586587) (lf 9298276008120105762874) (lf 6107586587) (lf 6107586587)) (node (lf 70926084186161) (lf 9445723834631716569100) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 7305658333200028598407) (lf 1153058410315186360) (lf 891797393983979546) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 878287699444989976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 8264979100320919928860) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 1112477078420455438) (lf 6510223393) (lf 6510223393))) (node (node (lf 46732801187861) (lf 70927023808625) (lf 8560280138883256778800) (lf 46732801187861)) (node (lf 8560081976655523119240) (lf 1135014319756378152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436399625) (lf 7822194198753371848744) (lf 5436399625) (lf 5436399625)) (node (lf 8121032807) (lf 15570108467) (lf 8121032807) (lf 8121032807))) (node (node (lf 85231410240267290920763402) (lf 3178773) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62126769446959) (lf 1135030259721961483) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 9150593961442522431532) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127590605) (lf 1071931485487497224) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122606352326807) (lf 3260753) (lf 122606352326807) (lf 122606352326807)) (node (lf 9076653869361316282518) (lf 9150422813661565763608) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 8412724220483030745172) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303419347121) (lf 122055320911886) (lf 141303419347121) (lf 141303419347121))))) (node (node (node (node (lf 286739) (lf 2056403) (lf 720657309608706068) (lf 286739)) (node (lf 53328528793629) (lf 3539301) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622825) (lf 9298239960631389061144) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 9150666047623862812768) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11611119757) (lf 70926889492573) (lf 127554087092256) (lf 11611119757)) (node (lf 6912548903) (lf 774704902311346204) (lf 6912548903) (lf 6912548903)) (node (lf 70922862583857) (lf 8855446047466539712540) (lf 70922862583857) (lf 70922862583857)) (node (lf 59930430972003) (lf 98416626106394) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 7822230218758660702340) (lf 141304359002305) (lf 130856648556636) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 1008913530995081268) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 9371783751342576058408) (lf 1925327) (lf 1925327)) (node (lf 132506789388457) (lf 129754385449040) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 18143888187405) (lf 3178785) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953460909) (lf 6198808653873847435288) (lf 12953460909) (lf 12953460909)) (node (lf 6510272597) (lf 8855392014166615818286) (lf 6510272597) (lf 6510272597)) (node (lf 140203907735787) (lf 8117261023746805940236) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 872488965) (lf 16980582645) (lf 891794095449096212) (lf 872488965)) (node (lf 10805813401) (lf 3482023) (lf 10805813401) (lf 10805813401)) (node (lf 12953542829) (lf 8412471988117571960860) (lf 12953542829) (lf 12953542829)) (node (lf 140202699612319) (lf 806221308240166920) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10805698697) (lf 17249050845) (lf 792723699739787300) (lf 10805698697)) (node (lf 31339370061861) (lf 954870333990141982) (lf 31339370061861) (lf 31339370061861)) (node (lf 17248559289) (lf 8264916051025648255006) (lf 17248559289) (lf 17248559289)) (node (lf 1062977070778040484) (lf 891811143516471332) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7895918115861830975622) (lf 9482770506747171700960) (lf 8191345269503022563398) (lf 7895918115861830975622)) (node (lf 15906218125) (lf 1026927930309902400) (lf 15906218125) (lf 15906218125)) (node (lf 5302181903) (lf 8855473075661373751336) (lf 5302181903) (lf 5302181903)) (node (lf 15906726115) (lf 81372987424776) (lf 15906726115) (lf 15906726115))) (node (node (lf 88521223348365) (lf 3424565) (lf 88521223348365) (lf 88521223348365)) (node (lf 11363716797751741530148) (lf 6420178589958019465240) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 991329) (lf 8412670162993851039802) (lf 991329) (lf 991329)) (node (lf 62129856946257) (lf 127552744914956) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1543626759) (lf 2089207) (lf 7305649328194964455450) (lf 1543626759)) (node (lf 15235080355) (lf 3416479) (lf 15235080355) (lf 15235080355)) (node (lf 16980025517) (lf 6641611578635998052380) (lf 16980025517) (lf 16980025517)) (node (lf 8657838175) (lf 1062947927477813256) (lf 8657838175) (lf 8657838175))) (node (node (lf 5570256915) (lf 140204578824415) (lf 108863462883376) (lf 5570256915)) (node (lf 128104447402121) (lf 878307491728326696) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912860231) (lf 8855392005370522796062) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266394310) (lf 16577511494) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226767) (lf 1026938375871692886) (lf 12819226767) (lf 12819226767)) (node (lf 14698586323) (lf 9150449846254446313516) (lf 14698586323) (lf 14698586323)) (node (lf 13429734148749317144620) (lf 9127460872) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 52229017165847) (lf 3408193) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515687) (lf 9297933715856727310360) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 9150593972437638709312) (lf 16846135515) (lf 16846135515)) (node (lf 62129454063665) (lf 7305604285601620901902) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 10268778631) (lf 8523833435) (lf 1062934181703188506) (lf 10268778631)) (node (lf 125905424130211) (lf 878300893584719896) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341883) (lf 8265006121918684200988) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 16577052686) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 83418980840614172431630340) (lf 70927023743041) (lf 13288210502) (lf 83418980840614172431630340)) (node (lf 12550791341) (lf 878307491996762156) (lf 12550791341) (lf 12550791341)) (node (lf 860241) (lf 6862972514117985091624) (lf 860241) (lf 860241)) (node (lf 7584161893) (lf 15838576691) (lf 7584161893) (lf 7584161893))) (node (node (lf 85232590957989897410068490) (lf 3326229) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 62126769446953) (lf 1035953271707844708) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364884) (lf 8855464070661142249516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8855504637150434525356) (lf 9445723832432693313544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421577519247) (lf 3277139) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825639449) (lf 7896161310237346398232) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 9298185950421209350228) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153054011731837104) (lf 140747018862606) (lf 1153054011731837104) (lf 1153054011731837104))))) (node (node (node (node (lf 1106053) (lf 1728691) (lf 90169885884436) (lf 1106053)) (node (lf 35736342732825) (lf 3457383) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414197357364863026) (lf 7084261378811794538524) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 69825364418591) (lf 9372063005305799114848) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9961593097067773902854) (lf 14020088513050675347548) (lf 891800692518862880) (lf 9961593097067773902854)) (node (lf 11342766215) (lf 864776894858919964) (lf 11342766215) (lf 11342766215)) (node (lf 70922862534689) (lf 8855464061865049227292) (lf 70922862534689) (lf 70922862534689)) (node (lf 13134604257418583777378) (lf 1071955127940530202) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 2080579607) (lf 141304358904033) (lf 130856782774366) (lf 2080579607)) (node (lf 1417357) (lf 1116999922052169780) (lf 1417357) (lf 1417357)) (node (lf 1053962173398220994) (lf 9371810772940340330536) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9150666052579048063144) (lf 1112518865097424988) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10478164982626875818004) (lf 3195173) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16174686377) (lf 6862891440528599253016) (lf 16174686377) (lf 16174686377)) (node (lf 794711) (lf 9298239972726016966702) (lf 794711) (lf 794711)) (node (lf 140203907735727) (lf 6493974566855176880140) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 2483134469) (lf 16980549861) (lf 1062930883168305172) (lf 2483134469)) (node (lf 123708011454621) (lf 3539315) (lf 123708011454621) (lf 123708011454621)) (node (lf 12550840477) (lf 9297915703657241051164) (lf 12550840477) (lf 12550840477)) (node (lf 9371954918371161194702) (lf 806241099449761800) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 11879424137) (lf 16980484317) (lf 11006509092) (lf 11879424137)) (node (lf 57727112224777) (lf 1080950779504255006) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 8264925058224903012382) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 990890335318802468) (lf 1892455) (lf 1892455))) (node (node (lf 2214797335) (lf 9482770504547611443392) (lf 1044956066809086032) (lf 2214797335)) (node (lf 61027123601455) (lf 1116999922857476160) (lf 61027123601455) (lf 61027123601455)) (node (lf 14966972615) (lf 9298239969427482083368) (lf 14966972615) (lf 14966972615)) (node (lf 16846282987) (lf 8117261021547782684680) (lf 16846282987) (lf 16846282987))) (node (node (lf 121506840682637) (lf 3359031) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622741) (lf 8264852997332330070040) (lf 12416622741) (lf 12416622741)) (node (lf 12691900407449786155032) (lf 9298113878533520130106) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 62129856913457) (lf 990868890010124300) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 10134560903) (lf 8658034793) (lf 108861986488346) (lf 10134560903)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135012671697354924) (lf 9150368772665060474908) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 70925010329633) (lf 12013633548) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 10403111059) (lf 9445881521099733975230) (lf 127555160834096) (lf 10403111059)) (node (lf 101716168319113) (lf 1008913530189774888) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 8486511167091189219358) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 2023504) (lf 1908841) (lf 1908841))) (node (node (lf 828750302635278484) (lf 3293453) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 131404458745999) (lf 1135024766928781398) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 8486457131592242069548) (lf 14698569875) (lf 14698569875)) (node (lf 139104396091627) (lf 129751499767816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86440483642843358226989070) (lf 3408201) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1466535) (lf 6862999526919656341528) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 9298239982621621616704) (lf 14967070875) (lf 14967070875)) (node (lf 132507192107241) (lf 90169483231246) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 92919001325701) (lf 16980599019) (lf 8560289133987883630618) (lf 92919001325701)) (node (lf 125906229469349) (lf 963877532842246168) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575611) (lf 8265096193911231774748) (lf 12953575611) (lf 12953575611)) (node (lf 123709958095008) (lf 78073312182286) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 117108257235091) (lf 70926889590849) (lf 129755660517446) (lf 117108257235091)) (node (lf 128654538801314) (lf 1080958476085649452) (lf 128654538801314) (lf 128654538801314)) (node (lf 1477237857751449608) (lf 6862999535715749363752) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7047258153) (lf 15973376110) (lf 7047258153) (lf 7047258153))) (node (node (lf 837756402579759250) (lf 3162395) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11216124835161333678120) (lf 1144039662764933220) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1761367) (lf 9372026947921477763116) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 8781289767206029213708) (lf 1957999) (lf 1957999))) (node (node (lf 122608365592731) (lf 3195229) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120705081) (lf 9298113859841822457880) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 9150666041026793046100) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007667) (lf 1062927584633421838) (lf 1007667) (lf 1007667)))))) (node (node (node (node (node (lf 155653) (lf 2007251) (lf 8117261028144852451348) (lf 155653)) (node (lf 8191210140627843104918) (lf 3277151) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416622761) (lf 8412724187497681911832) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344076) (lf 9372081013107238862932) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 221195) (lf 17114816699) (lf 8117360113933724549152) (lf 221195)) (node (lf 8412526040113757855906) (lf 1080947480969371672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325087) (lf 8265105201110486532124) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 12013699092) (lf 6778806307) (lf 6778806307))) (node (node (lf 99516071190661) (lf 70926621089857) (lf 15570108496) (lf 99516071190661)) (node (lf 26941055082509) (lf 878300895061114926) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328519692063621130) (lf 9371756729744811786280) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132506789404901) (lf 108859637760070) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1286173) (lf 3326235) (lf 1286173) (lf 1286173)) (node (lf 11879702697) (lf 1117024662070427760) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 8264952088618760306734) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438324271) (lf 8117234002149041668108) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1335431) (lf 8121131093) (lf 9932767252) (lf 1335431)) (node (lf 10625756967207516209176) (lf 3342701) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845889723) (lf 9371657643955939688476) (lf 16845889723) (lf 16845889723)) (node (lf 140202833862875) (lf 9150666050922397696102) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 11745222791) (lf 16980599021) (lf 8560280130087163756576) (lf 11745222791)) (node (lf 15503581351) (lf 1026927927893983260) (lf 15503581351) (lf 15503581351)) (node (lf 12953575601) (lf 9150666010240467468316) (lf 12953575601) (lf 12953575601)) (node (lf 130307497681061) (lf 10738393120) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10268893319) (lf 141304224751809) (lf 130857722298476) (lf 10268893319)) (node (lf 130304007577765) (lf 1008913531397734458) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 9371900844932887904296) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1071978769118249054) (lf 1925227) (lf 1925227))) (node (node (lf 121506840682651) (lf 3178801) (lf 121506840682651) (lf 121506840682651)) (node (lf 483379) (lf 8412417942723020161048) (lf 483379) (lf 483379)) (node (lf 8120885273) (lf 8486340042399976734772) (lf 8120885273) (lf 8120885273)) (node (lf 8855513644349823500462) (lf 90169349013516) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 10000375941) (lf 16443416757) (lf 8781641052375011262484) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 3449251) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953493677) (lf 7822194192156302082076) (lf 12953493677) (lf 12953493677)) (node (lf 9371950412022486253726) (lf 891811141637423112) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 96767761825932) (lf 115457138711704186634747966) (lf 130852890460196) (lf 96767761825932)) (node (lf 89464347826474012186542088) (lf 774711497837576203) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 581699) (lf 9150395795362336374814) (lf 581699) (lf 581699)) (node (lf 131407277777123) (lf 891811144321777712) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3825475609) (lf 3416479) (lf 1071978764487606352) (lf 3825475609)) (node (lf 11879702671) (lf 1026937276360065108) (lf 11879702671) (lf 11879702671)) (node (lf 16040714383) (lf 8264925065921484406828) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930667) (lf 90169080578056) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14832345229) (lf 3359035) (lf 14832345229) (lf 14832345229)) (node (lf 16443154581) (lf 6862945483724127797272) (lf 16443154581) (lf 16443154581)) (node (lf 6376087635) (lf 9150593969139103825978) (lf 6376087635) (lf 6376087635)) (node (lf 62129722695761) (lf 8560280119092047478796) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13355835527) (lf 9445854497302812360888) (lf 129752707727386) (lf 13355835527)) (node (lf 55528894275589) (lf 3539327) (lf 55528894275589) (lf 55528894275589)) (node (lf 1564735) (lf 8486313007608072929308) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 1112510063635562508) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 29139004497941) (lf 70927023841393) (lf 999895880608383024) (lf 29139004497941)) (node (lf 128105521160329) (lf 1116985074618007563) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466157489704943750) (lf 9298194927933650157598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 14898937907) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 32437673631771) (lf 3260687) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695688749) (lf 1080987063388209219) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852499029) (lf 8855401020266358947884) (lf 7852499029) (lf 7852499029)) (node (lf 132507057823917) (lf 990866690986868744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 105014166282395) (lf 3178833) (lf 105014166282395) (lf 105014166282395)) (node (lf 1368215) (lf 7896044216647034552344) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 8265105231896812109908) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303419363505) (lf 108861181181966) (lf 141303419363505) (lf 141303419363505))))) (node (node (node (node (lf 155655) (lf 2023635) (lf 6051252713483388846100) (lf 155655)) (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (node (lf 12953526425) (lf 9371954879332323426328) (lf 12953526425) (lf 12953526425)) (node (lf 9298154428528259072156) (lf 8855464099248444571744) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 1206988891270258698) (lf 70926889607277) (lf 10738073632) (lf 1206988891270258698)) (node (lf 8412526040113757855876) (lf 1144021517937393688) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325151) (lf 9371909845535072895004) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 806234503587856410) (lf 15504007331) (lf 15504007331))) (node (node (lf 6641530511650192507012) (lf 141304359002361) (lf 122060555403356) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 1135014320159031342) (lf 11879686309) (lf 11879686309)) (node (lf 1925325) (lf 8486340035802906968104) (lf 1925325) (lf 1925325)) (node (lf 132506789404841) (lf 1153030368271532102) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 15944730714125) (lf 3359007) (lf 15944730714125) (lf 15944730714125)) (node (lf 16174686383) (lf 1144050657881211000) (lf 16174686383) (lf 16174686383)) (node (lf 1108003719927611542) (lf 8486340039101441851438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 110620845065368920025317422) (lf 5903651734897633214476) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1597603) (lf 8389566517) (lf 129752305074196) (lf 1597603)) (node (lf 12953329823) (lf 3309935) (lf 12953329823) (lf 12953329823)) (node (lf 12819325083) (lf 6862945485923151052828) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862815) (lf 9372063014101892137072) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 9597722761) (lf 17249050869) (lf 9445732852826087604256) (lf 9597722761)) (node (lf 26940786663461) (lf 1144021518205829148) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744801) (lf 9372062967922403770396) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079461) (lf 12013830180) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10671546503) (lf 141303956250817) (lf 999907975236288582) (lf 10671546503)) (node (lf 11611185293) (lf 954870336271843392) (lf 11611185293) (lf 11611185293)) (node (lf 5436465167) (lf 8486529186987256873000) (lf 5436465167) (lf 5436465167)) (node (lf 7449960547) (lf 78074452492296) (lf 7449960547) (lf 7449960547))) (node (node (lf 10537361549) (lf 3326257) (lf 10537361549) (lf 10537361549)) (node (lf 1466531) (lf 9297861658262689251352) (lf 1466531) (lf 1466531)) (node (lf 991317) (lf 9150593965840568942644) (lf 991317) (lf 991317)) (node (lf 1974385) (lf 9395896332) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1105927) (lf 974951) (lf 8117288053041151606810) (lf 1105927)) (node (lf 1351843) (lf 3219847) (lf 1351843) (lf 1351843)) (node (lf 16980123821) (lf 9150359765465805717532) (lf 16980123821) (lf 16980123821)) (node (lf 70925010329693) (lf 999897532694511624) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1543675923) (lf 141304358887647) (lf 1062939679261327396) (lf 1543675923)) (node (lf 92919941079177) (lf 878304193193394216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 9150422816960100646942) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 13288128563) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 88520954929289) (lf 3178761) (lf 1071986461069115472) (lf 88520954929289)) (node (lf 131403519221903) (lf 1135023667417153620) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 8265006130714777223212) (lf 5839167571) (lf 5839167571)) (node (lf 62129722662957) (lf 8191147077034557440008) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 34636831121435) (lf 3522875) (lf 34636831121435) (lf 34636831121435)) (node (lf 93696104730989123072213014) (lf 8412490000317058220056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 8265105220901695832128) (lf 8255135771) (lf 8255135771)) (node (lf 62129722499121) (lf 81373390077966) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1122313) (lf 2056315) (lf 8191246166121964421146) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 878288798956634136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 8486340029205837201436) (lf 8523358271) (lf 8523358271)) (node (lf 8657838113) (lf 806241099852414990) (lf 8657838113) (lf 8657838113))) (node (node (lf 83417800140907063963435012) (lf 70927023808609) (lf 8707854091473201627184) (lf 83417800140907063963435012)) (node (lf 8560118009301034123400) (lf 1144021519011135528) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 860231) (lf 7895981175048344272936) (lf 860231) (lf 860231)) (node (lf 66527500754985) (lf 15570722920) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 85232590831888008332066826) (lf 3195157) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737416605737) (lf 1135030259721961539) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206549) (lf 9298167914032467279916) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104127590573) (lf 1152996279988125704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 105014166282383) (lf 3293521) (lf 105014166282383) (lf 105014166282383)) (node (lf 1515577) (lf 9297996766251510611992) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 8855446078252865290324) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303419314353) (lf 127552879132686) (lf 141303419314353) (lf 141303419314353))))) (node (node (node (node (lf 548883) (lf 2056371) (lf 8117288049742616723476) (lf 548883)) (node (lf 35736342749209) (lf 3359079) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 6346391615862070296604) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 9298240000213807661152) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 13758734477) (lf 68727329366109) (lf 129753110380576) (lf 13758734477)) (node (lf 6912598055) (lf 878296495806578716) (lf 6912598055) (lf 6912598055)) (node (lf 70922862583841) (lf 9150593952646429409308) (lf 70922862583841) (lf 70922862583841)) (node (lf 59930162520101) (lf 135800021450778) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7822230220957683957892) (lf 141304358969585) (lf 140752253354076) (lf 7822230220957683957892)) (node (lf 1417381) (lf 1026927929504596020) (lf 1417381) (lf 1417381)) (node (lf 1794243) (lf 8265006128515753967656) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 130853897093200) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 51129505521685) (lf 3211553) (lf 51129505521685) (lf 51129505521685)) (node (lf 132504104607917) (lf 6346382606463792283672) (lf 132504104607917) (lf 132504104607917)) (node (lf 712789) (lf 9150539919346505515054) (lf 712789) (lf 712789)) (node (lf 140203907735783) (lf 8707556834106585333772) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1409359877) (lf 16712114405) (lf 990873288056635412) (lf 1409359877)) (node (lf 123705863938201) (lf 3359091) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953542813) (lf 8486258964412544385052) (lf 12953542813) (lf 12953542813)) (node (lf 140202699579599) (lf 806222407751811080) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11879440521) (lf 139104664527069) (lf 8117360116132747804708) (lf 11879440521)) (node (lf 26940786647049) (lf 1008893184392585246) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953460897) (lf 8486276979910565527582) (lf 12953460897) (lf 12953460897)) (node (lf 1099005867797004452) (lf 90165322604580) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1253401) (lf 9482770506747171700928) (lf 8707863110767084290118) (lf 1253401)) (node (lf 1433647) (lf 1035935129564659776) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9150620980841263448104) (lf 7449862223) (lf 7449862223)) (node (lf 16846266603) (lf 666607517010395144) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805813397) (lf 3473717) (lf 10805813397) (lf 10805813397)) (node (lf 11363716797751741530132) (lf 6641539518842936737816) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 794649) (lf 8486457139288823463994) (lf 794649) (lf 794649)) (node (lf 62129856946225) (lf 129751768203276) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2617368583) (lf 2023655) (lf 738675006653104154) (lf 2617368583)) (node (lf 1859747) (lf 3441021) (lf 1859747) (lf 1859747)) (node (lf 16980025501) (lf 6862972507520915324956) (lf 16980025501) (lf 16980025501)) (node (lf 6510338081) (lf 1071955126732570632) (lf 6510338081) (lf 6510338081))) (node (node (lf 10134659219) (lf 140203773386943) (lf 11811815472) (lf 10134659219)) (node (lf 101716705222821) (lf 954855485616971816) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912925767) (lf 9298113863140357341214) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266394278) (lf 655411) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 101715631349897) (lf 3195149) (lf 101715631349897) (lf 101715631349897)) (node (lf 16040583343) (lf 1035945575126450262) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 9298023798844391161900) (lf 14295916691) (lf 14295916691)) (node (lf 13429788193594314407980) (lf 120955406614536) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 52229017165839) (lf 3440961) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515671) (lf 6862972505321892069400) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 9298167925027583557696) (lf 14832853147) (lf 14832853147)) (node (lf 70926083956785) (lf 693632413309550606) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 92919001325703) (lf 8523833403) (lf 1071941381092147226) (lf 92919001325703)) (node (lf 125906229436579) (lf 878304192119652376) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228243487) (lf 8855301932278463594524) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490593) (lf 891811142040076302) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 83418980840616371454885892) (lf 70927023611969) (lf 120959567364166) (lf 83418980840616371454885892)) (node (lf 12550774947) (lf 1008913530458210348) (lf 12550774947) (lf 12550774947)) (node (lf 663561) (lf 7822203205952626606120) (lf 663561) (lf 663561)) (node (lf 62129454227497) (lf 15839158380) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 120409073885339) (lf 3375385) (lf 120409073885339) (lf 120409073885339)) (node (lf 91882494649641645491191848) (lf 1080989267981631588) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 134154714497172) (lf 9150611975841031946284) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298240007368015970476) (lf 8560289124092278980616) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 122606218076311) (lf 3342675) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120639541) (lf 8265096191712208519192) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 8855473099850629562452) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153054011731804336) (lf 891790796914212878) (lf 1153054011731804336) (lf 1153054011731804336))))) (node (node (node (node (lf 1204357) (lf 9224480056518695862450) (lf 738671708118220820) (lf 1204357)) (node (lf 53330676293657) (lf 3539303) (lf 53330676293657) (lf 53330676293657)) (node (lf 11585104751532957909018) (lf 7895918118056491204636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664186958) (lf 9372081019704308629600) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 9961593105863866925062) (lf 141304224768237) (lf 990879885126402080) (lf 9961593105863866925062)) (node (lf 15503532199) (lf 878307490923020316) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 9150611967044938924060) (lf 70922862469153) (lf 70922862469153)) (node (lf 107598678076773038304280612) (lf 1112519960179884058) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5838675991) (lf 141304358904001) (lf 140752387571806) (lf 5838675991)) (node (lf 1941677) (lf 1135014320561684532) (lf 1941677) (lf 1941677)) (node (lf 15906611405) (lf 8265096200508301541416) (lf 15906611405) (lf 15906611405)) (node (lf 1080992019110461608) (lf 1071977669606621276) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10478164982626875817996) (lf 3227941) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16174817457) (lf 7084252369413516525592) (lf 16174817457) (lf 16174817457)) (node (lf 8120967255) (lf 9372026949020989390894) (lf 8120967255) (lf 8120967255)) (node (lf 132507191861423) (lf 87970325725196) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 2483200005) (lf 16980549845) (lf 1071938082557263892) (lf 2483200005)) (node (lf 12953329817) (lf 3252619) (lf 12953329817) (lf 12953329817)) (node (lf 16980074677) (lf 9371702679952213475356) (lf 16980074677) (lf 16980074677)) (node (lf 8265145767599913156766) (lf 9127223304) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 11879587981) (lf 9445872513900345131228) (lf 120957285662756) (lf 11879587981)) (node (lf 57728186064937) (lf 1080971123556745246) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197695649) (lf 9297942726354516951070) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 1112510065246175268) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 18143619751945) (lf 9482761497348356702400) (lf 1062970465587003472) (lf 18143619751945)) (node (lf 61026184060943) (lf 1135014321366990912) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714439) (lf 9372026945722454507560) (lf 16040714439) (lf 16040714439)) (node (lf 1958123) (lf 8191047997842755108872) (lf 1958123) (lf 1958123))) (node (node (lf 14832378013) (lf 3408183) (lf 14832378013) (lf 14832378013)) (node (lf 101716973625493) (lf 8486213926217247342616) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8265105217603160948794) (lf 1794139) (lf 1794139)) (node (lf 70926084202577) (lf 999876089399083020) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 11208302727) (lf 113643749955258445950943288) (lf 10335420442) (lf 11208302727)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671697354908) (lf 6862999529118679597084) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 6510321745) (lf 16577036300) (lf 6510321745) (lf 6510321745))) (node (node (lf 14161207443) (lf 9445881518900173848766) (lf 129754184122416) (lf 14161207443)) (node (lf 128105521160357) (lf 1026927928699289640) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575865442498) (lf 8855446048566051340318) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454243941) (lf 14764703795) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 828746454143238280) (lf 3326221) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8781505959783715618958) (lf 1144031966183538774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043744303020015894674) (lf 8855392013067104190508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057873069) (lf 130851011411976) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86441664369572614550798358) (lf 3162443) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1466519) (lf 7896017195049270280216) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 9372026958916594040896) (lf 14698569883) (lf 14698569883)) (node (lf 141303419363565) (lf 7305649321597894688782) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11342651529) (lf 16980599003) (lf 90170691190816) (lf 11342651529)) (node (lf 125905424130181) (lf 1008889885857701912) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 8412670146501176623132) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 1044933529370951694) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 117108525670547) (lf 70926889525345) (lf 130855172161606) (lf 117108525670547)) (node (lf 128655344124076) (lf 1080971124496269356) (lf 128655344124076) (lf 128655344124076)) (node (lf 745551) (lf 7084360464600666636328) (lf 745551) (lf 745551)) (node (lf 8121098345) (lf 16577839214) (lf 8121098345) (lf 8121098345))) (node (node (lf 981871590655615122) (lf 3195163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11216124835161333661736) (lf 1080990367493259366) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376054855) (lf 9298276000423524368428) (lf 6376054855) (lf 6376054855)) (node (lf 69826572574827) (lf 5682263784414951669772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 122606218043535) (lf 3277149) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825541145) (lf 9371900836136794882072) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 9298239993616737894484) (lf 123709890928797) (lf 123709890928797)) (node (lf 111830139851395718072385586) (lf 1071934784022380558) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))))) (node (node (node (node (node (lf 286725) (lf 2007219) (lf 8707556838504631844884) (lf 286725)) (node (lf 8191210140627843104910) (lf 3318163) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416622745) (lf 8855446045267516456984) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 8855446079352376918102) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1155085) (lf 16846119099) (lf 8191147090228696973344) (lf 1155085)) (node (lf 8412490009117514285188) (lf 1080971123154092056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 8486466129995403804700) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 16577101844) (lf 15504023779) (lf 15504023779))) (node (node (lf 117108257235077) (lf 70926620958785) (lf 15838576720) (lf 117108257235077)) (node (lf 59926672416805) (lf 878307492130979886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695949) (lf 7084387486198430908456) (lf 1695949) (lf 1695949)) (node (lf 136904835916005) (lf 999907980940656710) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 18143888236565) (lf 3375389) (lf 18143888236565) (lf 18143888236565)) (node (lf 132503030849705) (lf 1135039060579942512) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 7822257252446690033710) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438291503) (lf 8559955859918876213260) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1597575) (lf 8121131061) (lf 120956211920916) (lf 1597575)) (node (lf 10805829789) (lf 3162479) (lf 10805829789) (lf 10805829789)) (node (lf 1532059) (lf 6346436651858344083484) (lf 1532059) (lf 1532059)) (node (lf 140202833862871) (lf 9298240003512342544486) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 11745353871) (lf 16980599005) (lf 8707854082677108604960) (lf 11745353871)) (node (lf 15503515783) (lf 1080971123422527516) (lf 15503515783) (lf 15503515783)) (node (lf 12953575585) (lf 9298239962830412316700) (lf 12953575585) (lf 12953575585)) (node (lf 134706081112293) (lf 16577200160) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14429659287) (lf 141304224686305) (lf 140753327095916) (lf 14429659287)) (node (lf 11879686285) (lf 1080971125435793466) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 8855446054063609479208) (lf 5436465223) (lf 5436465223)) (node (lf 7449976939) (lf 1112518865902731368) (lf 7449976939) (lf 7449976939))) (node (node (lf 86322065875085) (lf 3211569) (lf 86322065875085) (lf 86322065875085)) (node (lf 417811) (lf 8486204919017992585240) (lf 417811) (lf 417811)) (node (lf 794709) (lf 9150422829054728552500) (lf 794709) (lf 794709)) (node (lf 9372026984762365821102) (lf 8117306059743079727116) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 11074117765) (lf 9298276040562678857908) (lf 9445723839029763080212) (lf 11074117765)) (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (node (lf 12953493661) (lf 8264916049926136627228) (lf 12953493661) (lf 12953493661)) (node (lf 1843297) (lf 98415418146824) (lf 1843297) (lf 1843297))) (node (node (lf 96767761825928) (lf 115457138711704186634616894) (lf 140748495257636) (lf 96767761825928)) (node (lf 89464347826477860678582280) (lf 774711499381112872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 680003) (lf 7822257243650597011486) (lf 680003) (lf 680003)) (node (lf 128108608643271) (lf 98418102501424) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 84626873552489231146975240) (lf 3514795) (lf 1153043558988234832) (lf 84626873552489231146975240)) (node (lf 16040468655) (lf 1035944475614822484) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998018190) (lf 8855220876281263800364) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792478821) (lf 738665111048454152) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 8117288054694580748428) (lf 3391803) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9002839869819446395028) (lf 8264898033328603856920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8255168603) (lf 9150620990736868098106) (lf 8255168603) (lf 8255168603)) (node (lf 62129722695729) (lf 8707854071681992327180) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13355901063) (lf 1153058410315284664) (lf 130852219371546) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 3309953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 9150395794262824747036) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 1044933529236733964) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 46731190542357) (lf 70927023841377) (lf 1044931877553176624) (lf 46731190542357)) (node (lf 6789194545579406164104) (lf 1116985074618228776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 663623) (lf 9298239963929923944478) (lf 663623) (lf 663623)) (node (lf 7584161895) (lf 14899634270) (lf 7584161895) (lf 7584161895))) (node (node (lf 32437673615379) (lf 3293455) (lf 32437673615379) (lf 32437673615379)) (node (lf 35737416622121) (lf 1080987068958376032) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820693) (lf 8486511174787770613804) (lf 6241820693) (lf 6241820693)) (node (lf 139104396091565) (lf 999873890375827464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 122606352326811) (lf 3211601) (lf 122606352326811) (lf 122606352326811)) (node (lf 2023591) (lf 8264979098121896673304) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 8855401042256591503444) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303419347177) (lf 9530114062) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 286727) (lf 2023603) (lf 6493974571253223391252) (lf 286727)) (node (lf 18144022470681) (lf 3391845) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711688377) (lf 8855464059666025971736) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976408625308) (lf 9298185957018279116896) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 9887652997285959254020) (lf 68727732019293) (lf 120957017227296) (lf 9887652997285959254020)) (node (lf 1368103) (lf 756690503801831452) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8412724189696705167388) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1112485875318915098) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7822122132367603810436) (lf 141304359002353) (lf 127558113624156) (lf 7822122132367603810436)) (node (lf 1450157) (lf 878307492533633076) (lf 1450157) (lf 1450157)) (node (lf 1695939) (lf 9150422822457658785832) (lf 1695939) (lf 1695939)) (node (lf 136904835915945) (lf 120958292295760) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 51129237069845) (lf 3440927) (lf 51129237069845) (lf 51129237069845)) (node (lf 11879686313) (lf 1144052856904466556) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553853078) (lf 9150422825756193669166) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 110621361578709332567638062) (lf 84671790792716) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 873787397950718084) (lf 7852564533) (lf 130851816718356) (lf 873787397950718084)) (node (lf 15100813471) (lf 3342703) (lf 15100813471) (lf 15100813471)) (node (lf 16845856923) (lf 7822176177757792567324) (lf 16845856923) (lf 16845856923)) (node (lf 140202699612375) (lf 9372081028500401651824) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10805698701) (lf 141304224653533) (lf 9445777888822361391136) (lf 10805698701)) (node (lf 57727112241189) (lf 878294296917508126) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953526449) (lf 6862945487022662680606) (lf 12953526449) (lf 12953526449)) (node (lf 1099008067021611234) (lf 11006828580) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 14429708439) (lf 141303956119745) (lf 1062958370958999622) (lf 14429708439)) (node (lf 15906218149) (lf 963877535526600768) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 8855464068462118993960) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 639585919246123016) (lf 8255299691) (lf 8255299691))) (node (node (lf 121506572230797) (lf 3375413) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466515) (lf 9371648634557661675544) (lf 1466515) (lf 1466515)) (node (lf 696345) (lf 9298167918430513791028) (lf 696345) (lf 696345)) (node (lf 62129856946281) (lf 120955675049996) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1006706695) (lf 974935) (lf 8707583863400931000346) (lf 1006706695)) (node (lf 15235063971) (lf 3375485) (lf 15235063971) (lf 15235063971)) (node (lf 16980123805) (lf 9297933718055750565916) (lf 16980123805) (lf 16980123805)) (node (lf 53332690051105) (lf 1044933528968298504) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1812111379) (lf 141304358887615) (lf 1071946878650286116) (lf 1812111379)) (node (lf 128104447402149) (lf 864783491727163403) (lf 128104447402149) (lf 128104447402149)) (node (lf 1859779) (lf 8265006123018195828766) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 13289021510) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 88520954912905) (lf 3211529) (lf 9445732885811436437596) (lf 88520954912905)) (node (lf 11745419407) (lf 1144030866671910996) (lf 11745419407) (lf 11745419407)) (node (lf 102157552558725185994768402) (lf 8486367059599694495788) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727060930605) (lf 8560081958509419560968) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 52229017165851) (lf 3350935) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515699) (lf 8486276976612030644248) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 9150548936441364922432) (lf 14967087323) (lf 14967087323)) (node (lf 70926084153425) (lf 666610815545278478) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 2751668233) (lf 8523849851) (lf 990876586591518746) (lf 2751668233)) (node (lf 88255274414894044227608580) (lf 878294296514854936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 9150422815860589019164) (lf 4228341807) (lf 4228341807)) (node (lf 70925010214945) (lf 12013649934) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 83418980732527781374738436) (lf 70927023808577) (lf 8560289146082511536176) (lf 83418980732527781374738436)) (node (lf 8560118009301034107016) (lf 878297596391964716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 581641) (lf 8264916056523206393896) (lf 581641) (lf 581641)) (node (lf 7047274537) (lf 15570231400) (lf 7047274537) (lf 7047274537))) (node (node (lf 85232590957989897477251082) (lf 3227925) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 62125695672361) (lf 1135030264486920288) (lf 62125695672361) (lf 62125695672361)) (node (lf 134155184283858) (lf 9371954890327439704108) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298240007368016167116) (lf 8191345235418162102280) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 122606352326799) (lf 3342673) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543157) (lf 7822284261949826400280) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 9150593983432754987092) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445818464107210014896) (lf 129751902421006) (lf 9445818464107210014896) (lf 9445818464107210014896))))) (node (node (node (node (lf 548899) (lf 1859795) (lf 8560009907512451268628) (lf 548899)) (node (lf 53328528793625) (lf 3408231) (lf 53328528793625) (lf 53328528793625)) (node (lf 9150449853405299277976) (lf 6641539521041959993372) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 9372026976508780085344) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 918828892453707908) (lf 14020102025499227619436) (lf 130852622024736) (lf 918828892453707908)) (node (lf 11342766243) (lf 878300893853155356) (lf 11342766243) (lf 11342766243)) (node (lf 35737953509409) (lf 9298167905236374257692) (lf 35737953509409) (lf 35737953509409)) (node (lf 59930430971941) (lf 990890334647713818) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7822230220957885309060) (lf 141304358969569) (lf 127558247841886) (lf 7822230220957885309060)) (node (lf 11611185293) (lf 1035935128759353396) (lf 11611185293) (lf 11611185293)) (node (lf 1925315) (lf 9150449844055423057960) (lf 1925315) (lf 1925315)) (node (lf 136905372803241) (lf 999920075568562268) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 51129505521677) (lf 3277089) (lf 51129505521677) (lf 51129505521677)) (node (lf 16174686381) (lf 6420169582758764707864) (lf 16174686381) (lf 16174686381)) (node (lf 8120885333) (lf 8855446057362144362542) (lf 8120885333) (lf 8120885333)) (node (lf 132507192058031) (lf 8781343810401557757964) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 2483101701) (lf 16712114389) (lf 999880487445594132) (lf 2483101701)) (node (lf 12953329821) (lf 3391859) (lf 12953329821) (lf 12953329821)) (node (lf 16980123835) (lf 8855193845887406506012) (lf 16980123835) (lf 16980123835)) (node (lf 140202699579551) (lf 806225706286743560) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 11879587983) (lf 16980549869) (lf 8191147092427720228900) (lf 11879587983)) (node (lf 57727649128485) (lf 1008913529518686238) (lf 57727649128485) (lf 57727649128485)) (node (lf 17248559281) (lf 8855211861385427648542) (lf 17248559281) (lf 17248559281)) (node (lf 1099008066820260004) (lf 98417297195044) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 18143619768341) (lf 9482770506747171569856) (lf 8781650087062056714310) (lf 18143619768341)) (node (lf 26941189316623) (lf 1080969471201927232) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 9298194933431208296488) (lf 6375989263) (lf 6375989263)) (node (lf 1941739) (lf 5903651732698609958920) (lf 1941739) (lf 1941739))) (node (node (lf 121506840682645) (lf 3506485) (lf 121506840682645) (lf 121506840682645)) (node (lf 11363716796102272647188) (lf 6862900447727854010392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120967193) (lf 8855392020763685584954) (lf 8120967193) (lf 8120967193)) (node (lf 70926084202601) (lf 130851279847436) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4764852231) (lf 2023639) (lf 96767358402586) (lf 4764852231)) (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (node (lf 16979959965) (lf 7895990175650529263644) (lf 16979959965) (lf 16979959965)) (node (lf 70925010329681) (lf 806234502648332300) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 10403094675) (lf 9445881521099734106334) (lf 120958090969136) (lf 10403094675)) (node (lf 97318121808009) (lf 954870334661230632) (lf 97318121808009) (lf 97318121808009)) (node (lf 6912794631) (lf 8265105202209998159902) (lf 6912794631) (lf 6912794631)) (node (lf 9076843046387410583718) (lf 1466448) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6789122479188201341064) (lf 3244301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16040452239) (lf 1080981571400237142) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 9371810775139363586092) (lf 14698602707) (lf 14698602707)) (node (lf 13429788191944845590572) (lf 122054918258696) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 17044242358287) (lf 3547567) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023609) (lf 8855220865286147522584) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 9371954901322555981888) (lf 14967070931) (lf 14967070931)) (node (lf 111225898279995991999184944) (lf 87970459942926) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 10268778629) (lf 8255266875) (lf 8560280126788628873242) (lf 10268778629)) (node (lf 99517413531813) (lf 878307490654584856) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 9150449837458353291292) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474209) (lf 78070694699022) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 83418980840616371656237060) (lf 70926889590897) (lf 122059079008326) (lf 83418980840616371656237060)) (node (lf 12550791331) (lf 1026927928967725100) (lf 12550791331) (lf 12550791331)) (node (lf 7047094281) (lf 8264925063722461151272) (lf 7047094281) (lf 7047094281)) (node (lf 8121032805) (lf 15838666860) (lf 8121032805) (lf 8121032805))) (node (node (lf 102815008776339) (lf 3408153) (lf 102815008776339) (lf 102815008776339)) (node (lf 11216124826914795126824) (lf 1117018065000661092) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1098999269653364884) (lf 9150666019036560490540) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298226494919463764140) (lf 9445732839631948070920) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 105014032031887) (lf 3227993) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543145) (lf 8855392002071987912728) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 9150621005030519259220) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153054011597586608) (lf 8191246159524894654478) (lf 1153054011597586608) (lf 1153054011597586608))))) (node (node (node (node (lf 1335429) (lf 2007157) (lf 96766955749396) (lf 1335429)) (node (lf 10625612834976808796184) (lf 3178861) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1414197357163462682) (lf 8264852999531353325596) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 105784551419033653416149022) (lf 8855473108646722584676) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9961593105864873598986) (lf 141304224768221) (lf 999887084515360800) (lf 9961593105864873598986)) (node (lf 11745419427) (lf 954870333855924252) (lf 11745419427) (lf 11745419427)) (node (lf 11806492703664705568816) (lf 9298185919634883772444) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13134604255219359170596) (lf 1112485875721568288) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 5838725143) (lf 141304358772929) (lf 129757942218856) (lf 5838725143)) (node (lf 15906218125) (lf 1144021519816441908) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 8486457129393218813992) (lf 14832738445) (lf 14832738445)) (node (lf 1117020816129425576) (lf 1044957171353976926) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 88521223397525) (lf 3309861) (lf 88521223397525) (lf 88521223397525)) (node (lf 8855301943827497320616) (lf 7822122132363240767512) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272537) (lf 9298276001523035996206) (lf 6510272537) (lf 6510272537)) (node (lf 140203773452463) (lf 720652911562194956) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 9463472261) (lf 16980549813) (lf 1153002877057892372) (lf 9463472261)) (node (lf 15100813465) (lf 3375481) (lf 15100813465) (lf 15100813465)) (node (lf 12550774941) (lf 6420241642551826022428) (lf 12550774941) (lf 12550774941)) (node (lf 9371954918371161194654) (lf 12013600776) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 11879587977) (lf 2089087) (lf 122056797306916) (lf 11879587977)) (node (lf 57727649128457) (lf 1116999920575774750) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197630113) (lf 6862999530218191224862) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798918) (lf 1071955128611618852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214797333) (lf 3162371) (lf 1071977664975962192) (lf 2214797333)) (node (lf 61027123585039) (lf 1144021520621748288) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893165199) (lf 9298275998224501112872) (lf 13893165199) (lf 13893165199)) (node (lf 1925347) (lf 87970057289736) (lf 1925347) (lf 1925347))) (node (node (lf 10537312397) (lf 3424567) (lf 10537312397) (lf 10537312397)) (node (lf 134702591025317) (lf 9150296712871999160344) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376104027) (lf 9150548933142830039098) (lf 6376104027) (lf 6376104027)) (node (lf 70926084202545) (lf 1062926485121794060) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 13355786375) (lf 141303956283625) (lf 120956614574106) (lf 13355786375)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (node (lf 1135012671697289372) (lf 7896017197248293535772) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 8657838173) (lf 891811141905858572) (lf 8657838173) (lf 8657838173))) (node (node (lf 14161240211) (lf 9408965512754617893054) (lf 130853695766576) (lf 14161240211)) (node (lf 128104447385737) (lf 1035935127954047016) (lf 128104447385737) (lf 128104447385737)) (node (lf 963883583311200390) (lf 9150593953745941037086) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500755045) (lf 14765416540) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 828750302635278472) (lf 3162383) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1450033) (lf 1026943873429831776) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9150539918246993887276) (lf 1744981) (lf 1744981)) (node (lf 139104127639781) (lf 140746616209416) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 86441664369572614550765582) (lf 3195211) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564839) (lf 8264952076524132401176) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 9298276011418640646208) (lf 16846119067) (lf 16846119067)) (node (lf 132507192107185) (lf 738668409583337486) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 756688309476966532) (lf 16980598971) (lf 8117306070738196004896) (lf 756688309476966532)) (node (lf 125906229502117) (lf 1008913529116033048) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 8855392004271011168284) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668512) (lf 1112477078823108628) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 117110136283283) (lf 70926889525313) (lf 140750776959046) (lf 117110136283283)) (node (lf 128655344107682) (lf 1116999921515298860) (lf 128655344107682) (lf 128655344107682)) (node (lf 876623) (lf 8264952085320225423400) (lf 876623) (lf 876623)) (node (lf 66528037642281) (lf 17180917811) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 981886983952629915) (lf 3244315) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11879702701) (lf 1117019164512288870) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 9372062976718496792620) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856929839) (lf 5903624713299868942348) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 122608365592719) (lf 3342685) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120639529) (lf 8265105198911463276568) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 9372026969911710318676) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023669) (lf 5903651739295679725588) (lf 2023669) (lf 2023669)))))))
set_option maxRecDepth 524288 in
private def p42058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x292c4c952d386ae4a72917c5cf245d26664e78998a423215c90847398e761ce440e52d18602009405552cf895a0fac430893ca59b010403f52cb877a0faa964c37904460cd40e480aaa25b44dc8988535225944de2958529226d4b1e06780eca58b00ac28d52c3826a043a960c5db02fd4afe12a8300a4c319d493052bd91aa190295dc8cd0f4d4a9602392a4a573133c40e52b78e7a4aca95ac5cf25314ace18b91c2a563093417c52af849a0a0a956c35f018948660a983ea8a03140427e9218a55700740c052a98a320c0294bc047049a4a5a953c5db030525764e7895ca54b0c5c04b52a38fc223243d349979456265a950ca4d13f54a7e3f0929d8e7a1e9a94dc73d060200b428d52998e7a146a94bc31705054a562e78640a5270164064528f8b9e233494752918b9e4a3e3388640a51b0d5c945c73d23854a2606b91baa50f0d7c06452858e7a0c02941c0d70bb605f2940c033011549fe4d589eca4fb13fc92b527b90ae214c32252798a16141c93bc85710a618ea93ac50d069e094417d527383fe122c0555271849a00ba937c3db10321b52936c2db00fd492e0f7924aa4d7109c0bf5269831248ec0679216930328ac4c052678cd63e72932c65d24c719ac8475261919a1902450c8a1115a207292fc05f09c1497615b91a0a4b7143428387e10d921e8292cc315049a0a1a92bd251011512b625684bd07d549562849253875e0eb40175251a2d61d52927c65d0cd6428a8cfc033057e467a926c6c909c1492e1ab80aaa49324f43cd89369357281c4d55247919a24ca922c1ef0c79490e92192450ca219748a75245a48645043249146a487194c334865f2271490600e923f8a42025a91ec2e502a601fa8cbc51d232d48ee0408039032602220f6c1e903da0faa91cc039011e45ac3a94a23940e288a321c41102bd18fe32185110c7d48de28985190c7948d63cc87930a3548ce095858aa3a7214c24391d291b7214c46d495f90de212c4728783118925364af8a4b129948c61ea83d1041548be339860a93c7278c28251eb92ba273c4f74951947a2542435c85110d5296e8f58a5aa45b2934510518790a2461a8ead1d5076948ae20a9186a43f1c5c90f522989022474260441d874a059420e5227874a1072912c3d507a20802911c9d12443297452d521f90a2104c432521d8b9207640b6521b87c2130290cc0cf02d9485e0b69215a2de254a909c12f242315442c6520f9402292c4f249b3948a26ca906c0e90769271652e89c4a417064480052098e1a481a79bc1911e6d481e14e86d6a3b347641da5205a0223e040c49000a4071a8440e520181d240aa8ffc207076947f6429862711b60f842c851fb90a21c5443251d190a247424dcc3a508e205944248401023626e28fcc83b0ec222f28fbc47f098147d6428841310661c5c43251f389161e928f8c713051546be41f83c6937307741e691af131d25264a489b8876b0e8c1da51ef90a621e446b51ed831e412a8f5ca5d147d25164a289c7083547a68f182c6934728cc4d151e781d6179c0b29004a3cb2754521ca451485478e4d18a33148d47863b28288840f26c4520420384060f8410351df872e1fda7c6c18f1f194776110895523b729344ca5077a0ee3f140c490a4943728cc50d51d790a220d48eb83d310c928d64288839081221924a5c94b146a1ff28ecc9b112ed475e34386d6a3ab274c4d8ca531361474e44288da9377252c4dd83cc942b297450a51d190662192518ca3314613ffe0cb8ffea02b210c1e349798322062480a4947928e25e28e7c3ab10a6221440e43c787520f1a8e6d0dd1126435a8e5c46f239321c420d51c790f223628e2c7372387093417d51c1824205728dfc24b055125c65158970a37b15442ba51bb8baa05f28d3c3fb07ea33f28bec857024e15442c54e2d90a220d48d644a390a238b2234c46909460f348be89d08d7321448d346b390aa0a8434686d482c31acc40186b882b305841ea81589c5b104c41b88689bb3376471588e91c5946e60f391b781ae05f28dac8410d5d46ce206822b02bd12ee25d84ab07d546c6207886aa35f29144df44e1899613822bcc851082621aa2b8c571100a15e2177c801102615ba175c2eb07a60bba8d6c41310d146968d28bf91802164c60451ab821215d28d4c41510d5469e20a8868a34b2fcc5ff859717e92fce2ce85a917e5468e41a8862a34300ec182919f811646761bb8955149a269a8cdc3470f4946664ac89fd945627f28cbc7370a354656398851aa3270c7c3b95191829e04324cfca07133d463e2eb881ca31b108c0f2817aa3170cf404e51898bb6146a4cec03b133a022e040808aa30f20cc433409d810602728c2c40d0981460e5298a3693b3292c4ec51818f6a1d4a8bfc3cd135e45f652e89baa2f700b401286c909c145e609e8220a2ef015c04e5167891a21e48b3517592a645ce525895ea2e305341f5516f949625ea8b6c97d149a25828b5ca23140e256a4cec26b12ae28f44ce516988ce106e1d2841aa2cf214c316891111b5459642a829d07d5458e2a280aa84fb09cc13e802ea2c310348afc23d02bd4576429879f22b70a9436c5159a2b2389437a8d34a2b31b743718d38a2af0a7436a469d8dba1a0c34e515587de0e8c13183b285c3049c2c542d185c20b441f5449f87de127a8a9c6830d81) (ReplayFast.packedGroup 6 0x3ca9e3d145103a1cd428d53c58dee30e29e1c35706014f064e08a02a77f1dcc3bb88af0fe94ef62ef842f03014eee29b92a2a61b1cc429e87db261925369b2894d00e14eae29b93aaa773102443353b780520a1a08bc7312661044608b801d02214ed618c8286a7671cdc18982faa763078c05553af8bba2072989c51d0ede228e45a88a3228a4c4c40e53ad831a4de29d5c1d901354ea68ba9176a74f22a440e53a58a3a4e8e457876ea743121c44288dea4071a9c901539f8f76467a9cec6870da90f3650d83cca73715442c553658a724d929ccc9810a094e5e39887db0ee54e560658170a7270d148e253918b8605c29c7c5bf0bdd45c60aa9170a71b161c099536f8b7e4dba9c5c95d01114e2619a91c4a4b7233492d53878aaa03829c2c8cd0c754e0e067818f02d94e061f5937f825204b4017537da2e6026a9bdc98112ca026a9bcc0cf02d94dde4208576a6eb224c3e58758a6e70c4499053718d9213728c4c54123114dbe32485eea6db017c017536b91261f2c3aa53698d2209aa4a1c94313c54d9e07785b50bdd4d96027918aa6c7067c8db53618942271c4e9535f8f5618fc9aec6bb0af613629adc53f00ca0cd40555359849600ba9abc5c302dd29964e68a64a6ab066401c808ea6a7140c2f8526f833e49ba9a8c5db14794d3e4668938a66b012499a5347a2de170c9a3816ca69b26f4530534b8ace17ba9a4d16f0b8605c49a3c015137d4d162e19343819e05c29a0c8bf0f114cfe0198088a67b1cf4997c53d261b1b243d253078b922942969c04f01354b461849280a57b05240a883eaa547013c04e528f8a7e0194055526f81ae043a934c53d09bd498636582a8a49b022c000809ca47b0cf48bb523983b228e490ec00d0135485e014810ca3571c9c19e878ea2a701944f0513780be132c997512d88322fce2a292d094cf0d140554a5d810a49a2529c0812471294601c92169373083c4dc4a4d8a8a4c1a525c73b25452916020923c947b15049304a3b8a824af251cc085243925e60c68978946f21148d54a338b6e2fca515c84d22a51b0e42686c28d7f213435f46c1909a1b0242ec84910b9231e42588c6918b212c46244d9898a136220fc3a5083d05ce042817282d702140b54171810a05c20b7c08502dd05b6042816c813f020c04f43b787460eda1d9c3a30765028604180a08137020c04d449f88ce127a044c08101110236040808c811f02040474a27833e4c32293c5272259282e2a292d28a4f149c89b49e18a7a49324ebc541251d27364eb89cc939f29144f049bd948a26f24a1c9cf128526164e7898492e7273c4b94969939e25a24e0ca4d138100665268018933729344cd498b9416262a508ca331421283e5298a36940f294c5284a0194a6283a4e3ca53138d263652e898c93ef281c53349df9456277a4faca3d13ed277652589dc937f292c4df493f949624fa4f9ca4b144d27c65258a008ffb28ec3fe49e194721ff22a7c9f50a9d277e4f9854e93bb27c42a7450593c214124e0c9df0a0926fe4ee8504879b27041e649bd937e0f324a0c9bd079900664a080189287250c00c493f927e00628bbc533010645da915c8512455257e23b895ea40f2154903520990aa4822919c5592465471e42991c6a3f7104c8fd51d78e0e475a8d3c3ff234d46a642891a8a34721448d151b190a246c28d6c8512359139626584e489bb132c26e48d790a6235a46fc85311bd236642988d88abb13342ae486990a221a2432c85110c9218e428886291bb214c46e40e1875e0382433c85110cd1b5e42a86d6a2b721548ad46d990aa1b62369c8550da545564179154a2af21548ab46d590aa1b52271c4cb09c5137e26584de8d1f133c347517b8a7a45ea170c85705c1162642b85888b23215c2c8458b90ae162a2c7c8570b1d203e407926ea3eb24848fa51c586324712716c7151c5928165158a04a42f02040c680cf242e023a99dc6d105514ce601482f503014cde18691c2a66b0fac0a883bd02194cce1868286a66314f428d51458ba64512997c04324e125be51e896f01dd4cb628385110c0d28b65038a2ca65723043c752458a86173c339924484b30964076532980b601741f553278e4e1e3a992c5410b9e19cc31e5323834a46ea990c73d068e0bea98fc1430cc208928c1c3cd0ffa460c4de428d85ba0faa142c28d003e0a1298ec1f307d545162e8881ca25b44b4297853122894c6e17283ea93870f344eb89c292fb29344be5319862e4a3295fc73f257d476e1f58063069e02aa4fdd1db13f54c5e42f893ca62b010c16f828c92ab29344aa5313899a146a988cb31167e23b459d529b8f364a6a987c5ab0be54c360f19288a617220c46d530986a60faa983c8cf06b61e9a982c35722c54c0e15b826aa603199c2f852ff86ae1cf417d458d90ae163297ec81d0e72133c28d497b92f603bc525896aa5f71d0440e52f9862e4bde12682fe9433291450c52f58e7a0bf24d6c9cf13594bce2a8881c946f28dc3fe529f919a4a7a978c02303054b461ab873d25a126465058990a5df1a443a952ed839e4bae32a92e982860882973c5ef25cb4a844f3528383f24a0a510ca21149a279a4b6ca4d12d946ce09191b2a427215c90952e3827e03ba970ca3d12dd4b7e1268288a5bb1d0496c52db84aa00ba96cc73f10394b5e10f92d592f6)) (q (ReplayFast.packedGroup 6 0x8b445984630c1221148a291cf10a224da096c845078d042ea9a85d50b9e145408592db025a121417a937f041504b696d810b2a6a04b445585f70c1104b62ea85cf0a2a54fc10583e9025a04a46f282f1005d17dea9a85f7045a17542e78837126e233c105812f18014b6e08595350baa173c28a84b91166118c22f860907522114242820b07d204b409492db2289042e2e785d52a6a48c400f9543264212e445984630c12042c422953b2a820f1aaa1c30f2a6a173c2ea801f2a86082c09788b30c121744a9c8575106e3002aa2c8ab10821822aa1c489090a4a12704c899140e297a600d5431c122ffc2d98c009c1316e42da8e08aa87166c2d085a31811550602180c2aa7f0f8c2448de488d30d9c1488468aa7b14b404f553b8a164a9404883c708c554e602080450185028602b8533014154de27890f2aa6b12e41224bd3a20607647f34bcd97a62f443a58bcca89f209ca27553392922962650c6ed194154c64e28a4eaa5f1b9c37e87011a6954b627684f31e0554ae28c85112a53215442987a0aa4f146428580972a4b007c17f552380ce1382a90c0490219547e06a810caa3b14541ee806b24a53d8627684f309f23d828d2c4e71d9d37a60678a39a7b245b451c4de5a50a4afc1d69144946746945198de50b3e16646f74de59bd216ac7044a338b6228cc2d28de4aa37546ca8e87010de634c2a8ed51b1a721bec711551b8dfa1c0c37b8d2eaa334ca403f55178ace5412a8ac7270a5626faa89c7cd0a9554463a289bea6fb013c9be8952aa1f068ca72550d839215ec311550b86121ed43aa5509819e54142da80eeaa0f48740b655058332537ca81d1990bdd540602f84dea9ff16fc29489c08c1f191c304c6090a16183aa1ec33d287953f60c48309011905e628c8179060153ee4aa917329ce0222a7cc8c10c414946928808ea9ef176c0f3863ca707170c9c154f5863e53ce39b82fea9e3159c9b754efa3d6152aa76c15329d70eec08654e992b6259c04594e78002026aa72c50d0a16109ca71c18129c300a417f54df807206640444501827a061c06780ef12d645cc8b78500a9bb035ca6dc4270301536614182870e2228d23bcc8dd11ae0f4440088668ee31dc42868778853f00bc929829f07d5535e20a815ea9ab08a40538208a9a7017c4f054d1927624e441991aca8ef00ec34b9476a99f1cf499b54cd90f2244445e54cb90ea489aa64c86f1189531e847889321295316487848b0f36471aa61c8e9298311b425054bf90022014313858b07c2236aa5ec79511b952ee23584a0a97348d446c498d931a25d2a5bc7310ee952d643c88daa967173c2a0851aa96300ec185808aa95f000404454ad8fbe15143d254ab8d2e267246fc48d11bd52a639294a791161dd2a52c55d27a1528e4df8a1f0ea9528628992370c76123446c549f934626d2a24d449236d51e62e79478a93b14643b9549b834a52662ea8606a92f0cd48bb54958a32181aa49c6712709524602281c1012d523e2ed81a7236d5236019948b832e0222a44c5d503014e162a09384a90f14144fe85eca373067c8dc5485915e19dc30585190edd520e0a080eea903072c9be89e4a8ff25a44f7547d8396026aa3dd1eb011151e62a1863ca8ef1d4c8b5808aa8eb00e4045547386ee027ca38d173134951be265868b0d0e00bc27184e10a7648ca936c15324d951b6338860aa8d71b341f554698a761382a33d17328b15196011807ea8c7176c10454618e621e9aa2fc73d2785517606a83eaa8b704d4089543f8bb250fa524c9c31491516602b85330135515e30f857b09bd515619e809ea8a70b7c14454518a2e4be28c5c5392315513e1fa885c90f7182c303883d10f62072a26c0cf2835512e442848711b151262428180a88f281c44b544583920882a21c5510ae5501e0ea864f280d51069c793fb12d227faa1fc7410a3550f60e58539013e1e3451689668a03013c280543b83964b4aa1cc311012d50de28e8772a86b0ec41335433825e163a8c0c72723014c6e169931aa863173c8cb542f8a6a26fa4b9c97313fd50b61ac835b07d550ae2b593d0a76b09349da5309869e4c22a14c599044107f60fe81ff07d54e3e327938e99df0d9c6775427801a03baa12c1ab01ae0602a11c0d9284316042ae541f84ea00baa0ec9cd0ff9506e0e794198b9205b212cc259127d0186030806307d54c760fb931ca82f170c0e5816d282b4b5411054138b86072c9bd816ca82309441f5540f804a0a22a06c69718914b8e2b392e2a81716142ae54098b5e088208bc4cb022d501e9fd94058442265c4b25403808601fc16b80c4a803052c1f553ff80d20faa9fdc53727f514060e5850101354ff606780eea7f7075404d53f980ae14cc0e5818927ef026c8ba8088a667093499948b58a3a22d42b6860ca7eb101c0af51898e7a46229f9c2fb05fe0a649f8c48306b94fbe32685eca7d314849f453ed85f6007c04b53eb8a420cc40238096a7d30c7c04b497192e225629f3c6cd09c525fe970897ea7cb0c1404553e38e421d8438f53e1832205c29efc2550d1d4ee641c93b8a7bb076452853db86820bea9ecc53703b2027a9ebc271005d4f560868845021d4f4e33b860aa7a31cd4399881ca77f14749df53cf819e063451c53cd84aa1ad29e5c7eb279322bc3ba40f3a26e00a406582830762) (q (ReplayFast.packedGroup 6 0x227c40e55e987ca0b9aaecc065015a02cc7da90952bd25764b048357220e19ac3d691250a56152c8f595f4abb3441c05990950cd602b47da80650a7e1eb4b0591250a56152c26f89e70256255489b95d8ac170d5caf45609abd23bd477c9308abd3441c05990950cd602b47da80650a7e1eb477a8ef9015657a4b03960907d607dc0ff9065223206242949605ac0a152ab04c0650a7e0e6c27086cd0da21fc2aecd5d92185581e032853f025e137ab02c9e72bf325544be8089000a506aaf4c0650a7e02ac0e49107016657a405690950cd63ed4afa8959132e57e4b02807f008240b2b02d0951f6a064cafec13f044157e609a8153205a19ac0c98220abeb576491d90c3205a49b6021926cabd3441c032853f09c21c34aee439b873602d4ab855b780ca27b4adb8a2d0a061e221cdc39b2ae155ceaf4809c8737441c7f7852d07363bd477c80bb1f6a57f44f389e512aa45ccafa911129be40b402080bf212a57640cb90c3011a02241818001000a026c04e93fb2826072419a911920ca57e42ed80d7004a46dc0c1828302020ef4ab955f5a20e3fbc29680bb2bfa27948b989e712aa0e5c05f95f4abfb441c3d6854b220e13cc33495fd223d580e27390faac0310b417c55ff8af61392afec7ed224d57ee97285f0abf348ec81680490136072c83280d7266e0934afbc517005d57d684a91071f6a48ec81695d9218601247f7852d1dea3be4afa804d0002500c9368089029606140c490650782035c2ea8181236e571424283eaabeb4fec04d91190392072c2e79065035646da0e8c05303a2026aaf9c651223157c6240854311b957be06b93630bba46ecaf6d3d50ade043aaf5c185038206cc0d39111212a505c83255e992ce28b43c755e7804a1acc27055e580864ccaaf1ca0912d2026aaf0c2f92bbf00a40c055dd89e6447aaedc5c3039605baaecc03b011248ec0c28197031240b48889065084e035ca4455d7830600a417c55d5a33a0232ae9c96112aa537aae8c0db03c205f2ae7c04106060c14861824d05be57361e08282ab970c548e155c983524a0aae3c1b50972118aae2c2cd04960a0aae1c0d50296044aae0c19102d956fe8cc808cab7b0cbc39b9590ab771ab4352881cab7353bca6f55b78a7e27b44f28a2d13e2188430e81c90af602ac27283350d761e42adac22f015556ce35d88bf0f2156c632595af8a52152aad6c4b9096a1fd2ad5c52b0a52446aa4ec50b293956a61d284711385569e203810902b9569614986c38d061b0aad1c52b0f66152aad0c42705f94b162ef842b2589567e35686a52289567618c92f6ab37298446355998d5214841989396ab2f0a1c142824f07862072acac5c3031605b2ac9ca210ea5515e2df89f122e6193c9fd81d5009a515aac8c24d2b1f109c17f475b8a3a14643ad860cab1b0c240455575893a55d2ac5c4ff06161d4aac4c5512b0f04bc2c555858d521dc29c5c5f1271627faa81d503011d560e90a8088ab0322c43b8557faa0602329f3c06927cd4ffe03393fea93306bca4c557d80fa10440ab557ba472254aabcc029003e044aabbc24d051555d63368224aae710b4a8c55719eb655be27a9106a663132c998556d80ca14fc26f53718a7a4dc2ab5c1270b194b169628180a81f006ca07556980520a22ab3c051127d55960ec92d2aac722ec45c86aeaac3070c088555f8bf620f445e55578c5a123446e55539fb63fbc34b8fecaa3b0e74062868128d3147c0e28096a62f1634a34858aa5b72124200811b13794926067803925b605c22fcc3ab0752555a0f4c8ab262d04b60de845e824b13d4085c4ef21e5012e459850b0216556c2fc804b254a554c03584b92abd01ae084812c8097554caad951d00d6042c28c84b9127a24dc92487dd0fc2214c467879503d2012c8a285f727be0bec18a8160809717e42e885d50a2a21142b68463062a0bd4025814d22e24ca407082a900f600ba025c04b024a05720f4c5f908ba21140f4555f8636118aaa9c5cf021601ac206893d0fc2055428885d105c224dc3ca84dd1ec13d8e7b184ef21f1049628a8121824a04840175551a65200baa8ed51d2a9f13d476b551d900e042c2e89551029e38fa6f2c52d0139293677684f71c7d041e3cb84e080d7042c2e885cf0a2a144442884152a9e17dcaa981b7029e052443482e10fc25474304810701f600bcaaf8a4d26e201aa526c51906ae29346f283ab07d5557e28c85110d960d443d2551d8fc2214428c8511121a282c3d387a106a20d1caae86c92a725472aaec35106aa0faaaadc1bd2ab322cc3045557837a12e4459845caaab0adc6975553aa9e1744aa8c1bd116615d4304554f821622ac41b82330c1155364f2854aaa971a5c7d9554989e63fb291cd16f22e614dc91c554789e6436aaa1d0d903b23f82aa0c7dd296d042e0de810aa3070ab48c14f698d424512600c12b005d17de1d68255228907a66008de48217042c2fb85d10baa145425c88b3062a0c6c12286090166028c0f48f69108a15b422e80e100960bd40174f6986ae30046f283ab228a5504aa14f639ed2139c7b155438a2217442e7858b2a7e3d82aa0c5190a221f8436287a4aa7f1b3c272553b8f8e1f4c8834f619ec254d687c84e722094b6e4c08959011d300628c851110aa214c3d545f786ae174428c82fb05fa00941d6825522c6) (ReplayFast.packedGroup 6 0x222b79c021005a0a0ab78c54301555bbe1dc8284addb035c0c156eb8a0e144c3bb56e990ae04bc1f554ad8d9252b2b73c73705fe56749e656e58a3a22ec0de922eadc727cc4f256e1831a05aa995c53526555b7e41d86b4adbb048c0ad56bb87820a123c2c4ff0f0959ae09596baabdf067caf7446987ee11a2a37c80b28dd504e0c59412a82f062ca0b5349810a4d229a3c085268d59868f7966aa49b14b492655c1832257029eec5c927b949260c69248a90b1474a425477861651da8d5c7b52355081e1fa8206abb7062caed55d98cea5762a9bc8f72cc1140601a8500a9db13dca9b54d5808253b2025c677009552b61a694aca71b1224a6a406780ce4e324eec4c713b9153e263854e93bf131c4ef569b86325a6ab50c31d2d41570e02095c2acb30fd4b2c55c580865712b27c46d2c9d58f6239963cab4b1b8cad25591862a5642a9fc53d2a7d556e33b955aa9af049ca6b54cb88e6532a9a8c1e726a14d160c79344a4e7150c93954918a3e5242b17c51f2c5d567639b959ca7bf1cfc9ef406b880e01aa908c127242148ce42b9232a3f720d48fd56db8a261dd2b6cd16d02e558ce28e9632adaf175499856d582460822b69c53b099650c2b68c5d5034a182ab67c49d06f15b3623e835cad971ed43c656c98a3a22ec39b8774ad8f16fc30f56c5884e53840bd56c392a627c431056c18f0618823c2c5bf0c961dfc3c295b1241e1882b5fc0d7231a12d40cf94dd084e0c3c28c966f05fe116417e81e1004a007c1dd829ead5b0124b5656bd8abe49bab5dc1270b0a57b2b5cd3d50add5ade42186aead6b0d1cad0526f8082053c93743a7874e0e949c851f3a3e61e82b59c6870e12455aa75d2bd29d55ac609f80ecab9b0124ae656af8cc6152ab56c3c126b24af4a9056ab8cca17ba944c1ab251148ae491922aad531f1c3a956a78baa06c4306518d83464632b51c1e72d455a96187842106860be2b51c5db034605f2b50c73708420bf2b4fc6550afa14bc30f569d8e6e4714241959cad37010c16f824d2d331aa41435697867a4682b4ac41510cd5a4e1849691ac1647ac9c3568f8cd657f2b46c33d14715a2e29d851aad1303e4017568782561392a1bc737286d4b2e9ac92caad0b013c9fd56838b7e17c2b40c94b149e226295cc4cd257151360c3944ca7fb061c9fe567f906e218ab3ec071001e09aa8cdc73d0fc6466ab3dc4c50b7e14bc4df51b98bb646e2b3cc73705f559de29b9456aceb04f45c954998a3e5262ae7c1d50a6e193c2df95ceace714dc04d542f8b7e50bab38c305011d1ea623988750836299446247a38f52144c3d14207acb2081ca27566f81ae05ea9acc4cb00d24d62b36c12702b559ae46e91d30902117aa67c347299d59a64388898accf20bc1da566587fe2172105c12f0415598e4e291c8a3b303948ec8146acc3208437f885cacbf0a44160565d905a0ed2b2dc7170af1596641383b2924b24942079186acaf06f4b1f5655a4425322b29c871244d594624588dcac9f23a4b26c86f118d592e2bc8288a6fb14b49be933eac9322645038a40aae714e4ab95647a8fe4f62b22c6730489590e2a589e713ca25548b9924cab83170cae09215011959062e1957eac7f22cc305563d90ea231ab1cc8392c7158deb1b816cac77014c02a89bcac731024434563789fa026ab1ac95100e158ce45d8774ac53132c266956aabd720dc35c55e3854a0d72aecc8d103e21902ae7d5e30c3d56ce4b48a08aadf19442a55387832e0232079c0f3220e55bc7ad84e721f6534caee4ef78ace40b2779c1cb0312027c4b0895512fa0224002816a94c3010c1dc82db05050e6e323864081e7441cab78f5b073643743d68ef51df23bdc77991250fe21fcc29588e12c56017caec8fef067a03cc888938713ce27b44f28955135628b48b9918b013e0034029805503921974ae791190a76137c27085870d761b3438687910f1a11e439788c714c226f41f683eb2be656cc7da803f00fe04d405c909502b6072caf59065085a4b02af9c37707ee0de2ae7c39b21ba462c000852b067a027c4aa956f1eb6075484a95f30116573aaf9d56f1eb656ccae7c0b91f6956ceab78f5b07364374a6f95cf20594e1e3d6962881e70e6c86e956f1eb657647f7833d00be14ac3d69633212a02e47da93870a9656cc4a9896b27ca430c02182df00fe04d40a7902d0b4e00e4a3a830301e556ce1cd90dd2ade3d6caec8fef067a017c29587ad22e627cc04f81c92b6657ca9c3d56f1eb602e47da867707364374aec8fef00be279c4f2895522e64f9404f924d2186072402182df00fe556c89b95cf24d605349c3563387364374ab78f5b2bb23fbc19e805f0a561eb4335854b13da27945169173013e07240ea91192b6714ec94895b309c158c618d9468ac5f0714952562d835e025ab15d603220d58a632e854aa7cb00ec9f2562786064a32b12c5d529b5588e45c881ca4d717540d8926aac430fac984842105f1587e15a830506f9587633195b8ac37175c31d54dd83525372b0cc065005d585e30586070a3622e4453856b257158561dc82dd0505584e19a92b6ac234d9419e9470aacb14dcab252b589964ad2a38d47106ed1ce640e8739099e52cab07c1c50a3e0114b06c31b012d582e332854aa63f266498f539588324e528bcc19522f1582620882e6abeb)))) (q (q (ReplayFast.packedGroup 6 0x5892c19c30f3051577e21395a105f21464aef5831a30e219c41b860caf730ea4bdc582f868e4a12c16c8cd253b0d1c94e5321a64200948b1582b8fda609ac14d4dd0a3256828dfc345251d018e03191beb04f12dc1cf4e9d87560eb41804e9b9d363a741f551af88be46bc22c58258a6e26fac11c8932f0160861879320b03f1adc38f581d836a5ab4a2ec2d505965172c0dc05f09c560663519814b02f10f417f58158d8e4f7ac09c2d92eb5579616b95e481430cd40504e519ca2393c1f55811a7fe161c272580f8222557c122580d90a61e8ac05c30f1ae55afea6e85152d7d60261dd83eab00f00a400f8114b00b140c2f65803861a0bfabc0c7b12f014d662ea95d126b14d8e19096baa6b306dc02485d526c6035c9ac580190a2214c49d52c183ce068c21392c0afab0cd4bea57ff911622fc49c57f5a57e2072bf9c7ed0a7a1b24bfa95232fe60b42bfec7270f661d52bfdc7270f661d4abfac7ed2fe95fe6b818182afef161c1f557f58a7a1b244f087212a4601a443083eb2fe70d2c46787a2afe31c8c39086870d6d466e29e86c923355fbe03284deae9306240e79748a603224c980545baf8a073ca2d484b909621343c457ed8baa06c4305573987825ce297dc301257e4beabf5c18d01115fa638987f0afcf0624a3d57e583865dc2a14c59328515f8e16f8043226e03e403f57e183120882b41c64f2d055f7e2869590afbb0cd48d057db8ce64a52978c5db25e14a0e0d59282aed7070cbb5555983865562becc8bf126d5f5e25c81a304895f561268315037a0bec286860aafa706dc30457d18332224c92857cf8b8a26faac1c1892b065f12be6c49d04495f2e267824f005d5f261d48112ad9f1f2cb6745c78e5e171c4df57c78baa060abe2c18928355f0e3be861caa2354442f857c190761ada8ced19d2b195e8629597a0af7f17342e59680af7b06f4304479f8f3e18eabddc1e32f495ee620183eaaf6f1c343f857b587560eb494257b3aa5649eabd8c3bb02215ebe29a9718af5b05040c780eeaf5703642b757a98ce6173c51d57a78a8607bc05557a5ab22109c0d1851902fd5e8e3cd879f0e355e86393878ca25b4e0c8969344af3f15ec0e496c68c7f215c429863ea497150c92551c79226471abcec1e326454b7e14692deaf37118c179845caf330a641744945928a2502961c0cb25854b5e0e792d728995e5e420856eae8b06fc1e097452f2b00a4a9057938e4e14c44df512d839244b24d4c997135122ae24088dc83ef01240fb4739913e22ac39c5791839e1724310578f8da21392bc6c0d52c415c2e2a2835714165c2c055578b88a60442bc4c50d25655e1e0c5941aaeef0214bbb546d8b9e51b2485c49d1182242abc2c6590c415e0e36484e4af031c9c3aa574f91165d3abbfc8d311115df6023832d037e0f0408a80290515286e50d8a46aef70214b8d545b8442032ca2d569f8b7e5a7a9e0c08527815d860a99760a78317249e0973eaef3114414457778b865452bbac0db005d5dce1d483ad051143a633290e8aee301040a580d5021d5dbe02c9304aedb1f54b67576b916619c4304556182a60eecab0576985b60b341f552ef86064bbabb3c56d10395d960d4818099ef0db41b18cf6aec7048c1f55761877a5482badc24d2eb55d7e01780d526115d760a580d5026505de0948176aeb70c54ae6528d862a4a32bacd31d251151ae522946b09c15d0602182db2e814d6e0e4935aaaef0c54abb575783f249aabaac3c12ac14b2e0ff835b86b64a3a0fbc1ab2512035c08a81f303ee4b2ab93c53f2e4d4de60c39378ae9b170cba65753a4ea0b9aba8c8cd0fc2282aa51c7270f6a528a9f6c51f038a0c6c9f6574f865a0f040df8460ae9b062c2f7562d8a3e58b2ba5c35b03fe458a930c25124c15d2624e865b04455d1e00f9284ae870934ba15745865a5732146c2cf05191e3eb05934713c90e6e39389e71452568c3c788bf07355d0e213831505f146fe36591beae830ef4141497b827a51340c380cf12f55cfe0e785c90c3d539604285c927325132955c31b084e06b4a7295272556025ab9ec9c712815cee06b81a7021d5ce606b81a92a415c660429718addb176cb765737884e117ab9ac6ab10395cce26f9233226d05de242817704095cc60d3966eadaf12741be5593ab2656baa56c51f2dad509639894aca09b1754a124fff80b2010c929497992f23ffc0c9819920993ffe4bc8fff2009507e140941ea76f00749db572f87520eb4145572d8b8606442f852f183f24bc48b1572b896a118ab94c50b0a321dd2b93c85510ae0194272572583c605fa3adc51d0ee21d6c3bb50ad8aa215ba7bbc64b0cc63dda852c64b0cc642b280bd0a50332405ab91c85509c95c861949632a78f14749e3571f832e4e3ab6dc5072db55c763f58543069a1cc495d571b8a525c662e489beae2f1fa4ac257158b8616fc838416f8b92073c0b757138e6e0d1417e57118e6e0d14ad0570f87520eac230507f875e0eac0c05049a0fe0644824514f8cb219bc8a7570d8e4a26fab85c1c9117e1882b84c54303f20dfc05557078baa5372b82c0d7035201241e08114ae07177c9d755af8cb256bab80c9552df15b1639b96c4adff00a40bd56fd8a165bee28c8776adf3279cad8557780920f04abb535983ca4d6499a56f78a3a22ec30656f5a9de) (q (ReplayFast.packedGroup 6 0x4b4c8b989e512c24a8402780830cca062c2e194132c1617c400a8745138163b672d83ad07560ea40e2832708b20e2417c58eb93ca568ac17c3ad075660bac6ed8e71d81634e0e198dca8cf45cc8b7921ca8c70f641ee83ab075e05eca31907e9e2f519c4a94ee787560ebc0e481cb03aa3a449538ee69c9b4fec04d98d31c993a5e1d583af1d2e4a9c78b58e985b260e2c73c3ad07560c4ca7958e5866a4a12c41c2d731056386c708ec0b1c713ac76758e1816a636ac6fc88b0be1637645d970eb1b713d471f58d98a3a045a9b6c3ad075e132c9b658d7835e62f2c6ac4cb075a0ebc020936ca3ab0fbc24fd1d5093d634e0e492a6b1a306c4c5e5669905a59a2c67c15f0219632e0679412b17b175483f5835821e101c08a57ef86520b64354971708aa0a128d9c6a7278d190ec57864323655dde18594b129af45acbfd51b3816a299e0928f508c87299c32180b51e6f13d4b11478f83161e3a533ca670c863cdc8d980b51e5146ce27a86428017002c00895149e6f02d4a6b84f5236662444f389e512aa572479b80092eed46ce27a80b53122279c4aa94b11c7e46cc7a257098fda161c2c086c70d9a60d2a6bc081016a13d4c4889e713ca2554a6b97ef1e6f02d41a28f36a9af62444f389552962279404080b52e120024a8a8f571e8a1724a6b8f38ae1362444f38955296202240c49708afdf0024a8a8f570b7e3d5279bc08b01120c0cc148f36ae13604cb8490508c8762bc8798643016a3d4abb2c99304414d8e00a941a8857035c21597648c87190c7d651b383865c9c05a804905b24d8c19083c1317a1a8cae6856b0052229c086846323660e2494754d7ae725c148be956ca5df2284941464394ce190c8808143291a065cc6546438c8661ca941c93d1272218446883ea8c8700cc05a98d1250641740c4808912b2265c032853f2e4e1c9cbf784e10b0e160436686c731a6050c32187ed221619b411081c9319d190e76b808912b6288c0e188a71752190c0af9161080e535c23192ef0e45634e3d687b11dae442cc1ac4bb0ce207a440e88cb30696346019970920ba062404489530e4e440c82e916f2f5e0054a0d905cb19f0e3494758cda7361832c65c661319325644cb8221318f07248df5147a282193c8a3562389e63d62533ca670f6614ac05a98c71e52588c79958c789ea299ac62c1951f5d299e05a8f5314ce61ce27c910494cf62bc87980b51ea6299c7d65709868a4bae18795e094cf02d4c62806514ce61cc81290bb220204f418581590ae2159cc508bc9173e440cb8481c694cf00cc05a9025217604f40c9923b0616255c4ac92e1132e0564975905d019e03bc032853f0b4e08840e48a66a5d701940d88b952e120dfc881928f03924baac62c0b51ea63eb4092832105b2409409e819324760d144ac982b251e265c88581c90cda08821dfc3bf0d560a127b4c6a71ed160ce1a29832b187062482f58c1ae0e4142c5ec04906420b641e098bcb17f144430658bd822a00a4ae65217a42e57329ccc5c9273205babbbcf552eee3ce2c5dc1f9015562e633295b8b0ef1474c3b58b7868a0c3c21382f89aeb073ca2685c91ae962d62a19430b13b1964c4e58b39e8a13ac85d58b18cde1ef42a558af816a62b627798ab89ce3d4ab88c3292e2162a606b9764b14f170c0c59300a88b191ca2255e18baa06c4af058a589de3d4ac51d3d1308d26164c2944cb14306649aa94f1a33253c2c4fc4e722115c4e1899712b13b17240e78189010214d4ac18089002a254c4aa89f12e36279c310877d2b5d5f9ebf395ae94131a6434a9680930b5cfc4c28a08b13719bc2a553cb8a26141c9e5589989d2422a6b8c6971ae1625e578826115ed6256093858eb127139c7d558918cd6568ab11c66b2c45623e273908ab11b622c7c0803d1f49622e01d80392035622651097fab10f202c35a5885868a4ecab6fc4cf0a12145c3ba96df0ee5620e02198389aeb25f450186209ae335c467886ed1ae9613e0cb984ea093065c824588184a24beac3fc813100215d2c3ec73511b161ee09784e4adc3033cb7058798d6a210c4209578b0ef22ecbf65623a9de48ea453c8a72c45607e42888550ffe202cc0f514f8cca453ac3ac667227161ce0c99871832e40d2c37c30f05f561b6a77808a9e7715ac06c810e9e6f3cdc0cb81891e754d660db9358b0d7518c0c0586988a2044ac33c0cb2d450b2e16a82cb07d558061a19600a43b072c90e9594b0a3543cc288772927f091c49f4def9bde23dc6f6586581be0602c31c29f05460faaaf0c4272bc161862138182b0bf072493552d98baa06f4213812d0302229c45c802901be4b6417f58518e6e6142050c1c901413dde0c892389ee70ec4abc4f6f9eee3dbc32b8f72b0bb0c4c3ba585b839e3f52c2cc3292b01615e28c860cb0ab094418058538e5e26fac28c4270eea22dcb73584f831241e20cfc0d7033e0432827d0a70322413ac26c3432d41612ea4e85dd2405612644e881cb06f45ccc1b5847917614743bb5845901a15ba7a0c5830c793cde79b8f40b0871cdc088843d05fe00a4c2154f98a7217240ec94f8b087007c08758419272473c22f475b91761d6ac1fc4810f4d60d644f893886930d24c1a57c9875e5f22c1ec345305560ee42a88510e4160e61d483ad050560de19a809eb06b0d2c1f556258362) (ReplayFast.packedGroup 6 0x14cca38d47101395e661c39798b2230104af755fd8caa57f2c87c1d9270645b4a2c54f1a9be0664a785441ae3e065ca2089ff00022574a45442b8bbe10aac86c039275a4854bf5590b839e393496a944ca7a7064c8ee923a93d722bc9e9436b83aa192c2df85ef13f227fc4fe9173133227ac04f822306d656c2c84d7290c15641e2a087ab0f4a23343fb568b8bb6132cb455905866651a2c81c04527d1640602281b327d1079e2ed81e7034205f400e93e8b1ff2794b0558fd92fa45cc90e58fb8e6e1cfc35858f98cd2152ac7bc1f90c8160b62a0982cb1eb19d49a758f3866663c64589540b1db064499f58e98f8214ac2a558e18d220c743b858dd8066023ab78c0592de11a36150868d0dad4d4e0e594588eaf02344ad8959144627f49a98756aebf0934baf5443906e510ac6bc3b50336262c4db58d5925a1c4443258cf854200bac5ec8fb040d59b6120840d2cd90b161d9949f0589620e38891a2a4e315c406b9761308a4e141778043265249c4084814b07d65da41258289005e210495c52718ae2035cc22938505de4f5495c9270b08b1ffcc2253859036201c2b7521380920f0414550418e661a3a80bc35726193f162e793852426275a7c3cf87202e3e8a7c3cf871f8a064c8204f87832a065c7c3462b90ea106a312c62b0c4a146ac1bc043050e1014bb493292ee95f3628e88af2a815f1e0d980c6af6b0644044576d8cce5f32b3ac55902560382b39c04f2ce5586641b8866aa2313bc7ad54fb81223b5a953c0911cde544471f94fb12c2255499f8185254d53eea888e3f0a5a53ec9515511817e0242a7dc335075a0eac18682f89d3b019429f84e093033bd4c6e83ab2b3a260474e8ead1cb6636c9f2895322e60cd474c8eed06be0f6c1ec94fb1cde0d748bb94d31d9d53ee0598090a9eb06e49f554f3900e206c1d483af0ade0452a2fc52d254546460209190a8a7150495d5451875a0ebc2659618a62b0694c5e52ad8e621474a5952a9875a0ea43549452a54f0eac1d484b506421162759c3ab07520c9c7595293a8ea02347408185232141fe1d5959c9d6712d422c4e9d8e6e3a7274bc3352f693a3615a97dc8a0b13dc73340919cbe3bd474b85051d1a0eb41d48309252602447568fff0086132c767907f12b6288c75982df05121a44bfd92a6a0ff3a3404892930a0a3ab47ff85151d463a5c184808d29fa061483f8e90812302449438504a54f49fc77d52939d1a49fc74b85051d464f944aa89e731223bea93fc3ad0756517a792c9e713ca25548b9924c9e470cbc22d407b80f601d40174f1fa526458a773d27f2ed93ace2748eec9d331f4c92e4e978122396a746c091255a1412744c3031ca1397e18e8e51875a0eaca794e37865e1aa498a4091812214141af8bc3815a0c6c10b4b9d856a3ab2048c5051c6e2f0c0498091079e0f741d483af319e2e725e1c50506be031c4c08bc2973b0f741e7815707b60d7c1738ea31d5a38fc74282b5173a04f476f8b9331ae061c7484bc3879e0f6c282835f1c6e0b9c1d683dd075e3a8c77a8ead1c7e0c1c15a8ac909d63b3c032802f008a055c742813d178538de0238e5124a60c5c71b4e53862e085a728c3ab28a138de282835f075a0eac71b4e4d830e5a3a5cec1952ce9085e1ed83d9075a0eac17c82ff0e7a0d72109c213042e083c639421397e2084c5ce4e4b9caa0ad475f4e3785f202940634981875a0eaca7a45059d82638475198dd0a0a39ba191c323008e63a2282c52d0a0a26040e581891c6e636c18198831d5a0c0c1d683ab007602244a9983705f138e64f394fb13c938de282898103120234c6d852d0396254c8b9809b009a02344ac89970cd613cc11081351d123bb402082e300fd26062738e39130238e4282852d01060eaca3181851d1a254c4ac895522e6265c4fe89e71ca6397c7228e4d009a004474b81c91ca2392c826968f1c6d394629683db07b20f3c1ee86652c16568c3e28e5513c2394274bc3ab075e3c8c0c18e4b0b7a1994a88960a9c9b0eac1d78e4c9cbf14b41d583af009e4df495193fb03920cd427b8f2303063a5c28c85db0cca582c7838f1f2b461eb49978f249ca7394c027937d27f6072472f4e8d830a48ec99f81a91c6d38e62828e3912a63a34a31818501120234018803b06064db4c418eb29d1b3a64a588e8d0642620a71cc52d22e638e477392a701353b9e77392a783924a9a773c5051dce4a9e7488f2387560ebcbe34ee780020f641ee83ab0402518c8268185011225644cb8e89ad1e3a1272fc3ab075e3a649538f229c73469477a85050a5a3b7cc6a8e8531721f143d98eed29a63bea282ce5b017638e429685051cbe013c71f4e5fa2e60eb41d583af013602740e483352552060a282c505130138e671c8e5b0a0a264c72f8e8928c62602744cedf1302069c74286651dce45e471f4e5f8176396a71cce5b0a0a635c05d898189ea38e23a2c4e71cbd141629681cb31da1414731818b0b86519c332899313f208842d785ee8a0b072c29680831dea3a240c380cf1dbe19942e194132b2a00444c0916f13d614144fc87452c1563be01f936c9d133bd405d8e88af934a8429680830cca062c2e1960b13821d163a285f09d135f2474498ef1c6d5f260e5852d008a13d472586650316170ca33899313f208842f781350abe5f22c77c52d0396))) (q (ReplayFast.packedGroup 6 0x24c42604c7d993e31f42f28c8eb36f1424af4441d88e21072cdacc830b5a32aacd9c07d02bd31066278c4518a231046268c271056238c9e78a3f2cc966c6412882b1955326e2d68c6e986730cc3808c9a8de71bcc37d8c36a78b66c437d93c4b36332743818c32b35f00a418050838c9e192c84159ad8db61b5c69659aba11e196488058bf94b658f2927c507317d37ce328924e9bd737ac2f385e91be537ae6f585eb1c1d093e127881c9a6308f469859a99a3a17ac69559a78a0e142c320422b845611fc10259a5845661aacd1c34104a257dc180578f80d214f4bc759a191f2329a699c8f71a65667e30b8e2494332864360599d8482056accdc24b050d66664968a34b0af1434c2b5997994a16b463f5995b32a313c625874b223d665612f8c370e9a447acc9cf3722096646c0d84df0a7a1acacb9c867124a24bc304552f90a2214c4994d398d521c8a699ccab1206325a650cd392a5e1bac3818d32986b65cc6508c350dca30da650c6ff194165ce61c8ca50dd2328aa52c7752e525292c35c47f1c3d456628385110c1a1a022aec55d11122072712c85309025ee2710c47d10aa0a94bdc4d39aa5e38943778d389c3f61ac1004d358482057a37cc6910df24562698c40702b534b669686e10df61bdc69a4d2d9a5a1bac3778d309a5b34b43818e208dcf65cc3738e1f0dfa3882373c6eb0dce388acb9c6e10de61bdc712586bb0d605ea30bc2a10c2d65be28b802d06011be637c86f115c545665748b850dea2dda646d96f22b2388ccb98e20984b17ac2f48b428c2f0a9cb44461587124cda309c6130c2a321430d8c988c2b185c30a8c8c8c27307c60e86131849663ecc690df0f664352cc6c7cd0f6a4422cbfcc47189e17946225689820a5a22af4c29b32fd1046208957d00fa57a2bd6c0350ace5eb2c86c5c9321964460a79910aecb061c0e592392ec95b060ea85bf0a5a19944b089e71406027cb60960ab31727fc4cc822083f7017c26f858703f651aacc4d31b2a314c3e2e1930f2e59661e32f88932e59539e0e594e6a8af14dca2b57c990c6468c419876ea6e7007c9b954138a5a072ca09809b002a25848b989e52f9166160ea9454b3072714ca7493f927e0c02cc0c34725e965fe14b802eb2fb0394b33597b9102235acbcc29906b96126422828aa32b15148ca54d7a9ae0232a4ac50d292904a68e9848d0406082498581290301511e413944f27a3511c52048a98e6e0bf2137c26f27a222a4353877084df1dcc3ba86a70d426122134c03700e1001e137800704d165de34b910eb2db65b48494ce99002204435b4cbd99ce32f43c18ce8b2eb205c401856eb2e71ba4698597183aa072c83d596fb2de65c469786df1a6565c637c86ed1c3d65be37f86e50de234b2cb6d0950d2e41f2cb5c70f240d65a63bd915a893f0fec413849e89b748cc01784db0262163a531c7830fb323143ec8a3114c5659e37d996584c24302cb1c1bf3205658618f9490a56b14ec95a56ada31a5ab2c75d51531d54f3e4e2862aa2db4f3c8b69564b2bf0724b47586183926182caec69131136224ad1595b83aa57f2cacc73f114d655e0148182b2ab15542a98180aaf75ed40c8957ab2a721c444b9531244d65461d4840507d5653e23891c8b23710bc97d51ff904e47fca2751e5a3ca513a6eccddb1bb2646c6ee594da7d606ec063594b86225242ca4d3fb28fe56ba2f6c55f0bd9651e03297a70191651602f807eb1e70ad415f90c0a82b073ca0a4ddb917e376a4f5c51d13d55fae01c97ea80c70b3c031532186ae4c82930c35124c125ee01a897aad8b0c74b6250a58cca42928d5c53923551b3e35286ceb1ab103cc6a4eb383723acaa24c0d7289118ae239862aa553010c95458598a4263ca1dfc2dd077d508e2eb9422b0071facc2c57b3849a600abd4c1f12f515dce2a097b2aebb016cbae56b58e7a5ad2b8bc3252e2d54de1ff9536a71b048c9c64eab81223aaa789c9811e25585e0e1961684b300f412c535f8a824d7ab56c1b52d5956de29a95b6ab2f5dccacb551d8486547243dc51910f5650e440851ab2831e5431d593f92c225549f25635856a00cc9f2899d12ae003cb1a542792ae2544970942700e126964d28376b27b1984abf54af81ae5124938534b8cba4d2aa2bd4572b9e254ca57593b866a4cf2c9cc537010645cc4df801127f55056a268659030e04f4a0a57a18f665e82a35c05f28d55b2e39385352d955e4e2629792addb064429c81cb268e254ca458001000a504a0fdc1fb085a5bb20fcc35703f25bc2971c19525c563f64f398fd13c946ce35091b2a0830c7c3bb46cf849e1b3c82059378a3e06ec9525935860e09aaa85c7272a1564ce19e925cadaf1f44b6b54558a725152b5ac30f2d694bde18a92f6b26364c488f91270fa24372c98d93121b61f0c87059318f961f1c891592fa36a210440b856eb25b112cc95c43505fd57560cc95d4b253407c2b390d6aa87550c82b5779aef20a1ac93c79b09162362c92d54b1f49648e9d493e4a1a30c1418490d0b243645c079591f9f5e159c7c0591db23637646efd91b3239376e6ef8dd93236376a6efc8eb11e623946ef591d91fe38c2c8dc90511de646a6edc8eb11c6376ac8dc8fb1c5d64666a88d7911d235ea8d7c3d1094e120c8d7591786160c24858591581e63ea41838fa4b227) (q (ReplayFast.packedGroup 6 0x35c60ca818b1ef901de203823d00ee056a695cd2b204e064c8474d2b832e066480840779bd601d414b8445088e10c420380f9053601dc695823d1cca410c6b84e65a78a447a6b8d84f209d34ae0798722853708f4cd94077878201dc11e8deb010e01d414b8445088e112420383a9053612941ce83892dd6546c86098291f466654624429b820a0f0407c8077047a37ac03a8297088a111c2188449080e0ea40ab829b1a563994c0f83c5010e111c21883a901923104b378d71275d39961e283c101f2041404384470862101c09a83a91e3243048758fa332ee58d4b3793af1ee235c623f82529a570ea420384490862111c22282971bd601dc1e08105047a055c14d80f9010e01d436d951b1ae20f140438431075203243fb84a91882094c9d7429b847a30ec14d8c458db6546c49893d6853706440cb823d2126412c647847f2cdd055e62685ad188901de6f58297088a111c218840700ee34c408280f907820a6c9e28d2b0616055cc8b429b80fa0e6414d4d2b888e4f146958e6532421c8a732d0f1060a4302695c44508620ea4252839d2dd63c9c1514971807225c20abc3a9094a0e74b759259218101de11e808700ea0a5c2228431080e0ea47d38ec906120c2c03b810501f20f0478d8ebd1cc901de11e80872afa055c03b8d2b094a0e74b75951b1f0d3e9e11e8297088a101c0cb81991f4e55f40ab8fc71cfe406403b84a52f720c2cccd900c9f4f08f403a8297088a111c21880f907823e9c821d66f3152669428c80a705f93f1e0cb8199201e0c2480c4fa7832e4124185904e991f323cb754ec980ea0a5c2238431214e3b240c4819308fe41e4b3790429e373e9c85a4ec980ea0a5c22284311e36429cbdc8193208635b60828d6c9bd737ac8b04e65894a0a8a6f5c23d1072101cb1c886702b612a4496891900fa01cc83b871c85470a8cbdc4d6d81f20a8a695d0ed0616496485a4c7d9bd631f2151d66d04a20a8c17c429b85ce0a6cb364c3bb2fe30ec7328d6c987717ac2f48d58985f30ec76485e90bca30ba61dcd231a56179c61d4fa7a1a23f1c1838fa6a75f62a421593aeacdb0944afb82fe9d9366a46184e658bce35826b8c8551d92399478d8ebd060a35c283bc3c501f20414218844907522154bdc82a10eb657dc44492b90c2d1d6e28a802e80eb111c20383a920ee0904823875b2cda0f14cb98075126212a4b75c72322ca1c6203ac40720ee090482396eb2cda111c1e2997301f201d428a875b088a1124c2b8431191a0b8c03d84c107c617dab36c407333a41da646d6fb0e3d01d683b82410862101c03a98a902b501d622490770482411c223860d0a125bac9279857088a10c4203966d0ce2056c08280f9191a49ecc4a8075053d323623f8c8d0401625683b82412cda19c49dc8449208e111c3ad9857312a1c7a14fc2fd08fa0a7ac4ac44508625bee71082fcacdb112483b8241208e111c3ad96eb249e615c203815b0cfe247c49884a9125e157442a87188abb0f1407c81050862112420383a904a651acc4a855c8eb7111483b8241208e11242239857086253843ad4c8d816a13023adc4070892111c83b8241208e1d6c42b96292cda041421884452dd6615c64699a3312a19fc02f84a92df5668e1208671337d323620390770eb6215cb36810508625bac1d484a52f724ca4cd1475badd6112422390770482411c92784310eb6214cce0850b191a02d4cd699a50c8932362039077048221441f383e310aa3232ce0c407089241dc1209047088e1d6c42883e707c6215430685cf335a3236647815b07820ba46468ef0b35b090425b867e8eb710c483b82410eb61204b758407123e13041d49329335a3892cddc4e721f11d6e83b8241080e66ec3ad59bfb1861302cdec03f28d166ee1e2815ab35b01dccd15999a126064c81553d789821fdc1ef82e92a351d6e224844720ee090482396eb30ae1114218840707524f5c3ad83c7020a094cc61c47d05f9094e26783a92f724ca4129802e8eb72044267881700861d6cacb56eba0ee4fd612093f4a7af45142ae5077888e1124304806b088e11242188fcb0c16143497b4fcb8a324bda166c2cd33351d6e021807527ad0a5e2228447047a0a5c823875a852f111c2228fcb2dd20a5c83b56e9807e48fa14bc407089210c42238445052e5bf4c54817f08fe5ee43ff959d078d41dec618449088a0a5c71290770752101cb7596fd088e3f2c11e96e9193e1dc41ce807d00e661c423e8e212f7213042708857101621443f38613335a3c82c61c3a9080e112422296eb2dfa0a5c7128fcb047a41dcb748771318666647d1839d00fa34b47109870add311fcb74863b0409630eb758771080e1fa43f384c108fe11f4c38c0c500e602aa83bc449088a08f43b889310d01411e203810902b53f2e11e93f4852f112422282970ee210c41c588a89883630c8474297852e1114203823d1f9601dcccd806b080e08f4620815aa02761c48094c41880e08f422484450ee20f7c2608fcb00ee111c3ad923f052e666c3f3892d24525bf4cdc84310c2e62a469690c11f46436c7d9830518813e8e83b9063031606447d14fcb8192658c0ab4f8b9f9606440c78f8a9f973f2c0c69046b373142428b8776adf70a7c17e4c9fadd6669cb7d864092e30664a6f897101ed0a5e2228299052e10c417c4c8f8482) (ReplayFast.packedGroup 6 0xbe2223c88925710d962038075202a03e4082806b00fa30bc4218445086211241d4855d094a0d94390983b2f72185c99498ce86cb10c4223840700ea405407c8449088a210c617815700fa01ac2ae80b5334a129480a884306ca017411586b50d0e1a2c154436590861114223843108923894bdc885710aa18fc1b2861319423c822aec4c108fe11f42ae98fb31851576390868718461adcb6d987082af3234120840702b6101c12081570fae057c8238445088e1124082855c8faf101c12087d702b50d9642a880b3076328461183650d611f5e223824102ae11242228075108630bc82383c10d02615cb1997f102c11e1e28487750d6d1e0eb5086b68abb09041ce84c108fe34d40399159015654721b2d72931523e8c129d8572c6508ae23e83890981057e23e838b0981055e1209047185e111421888e1096e24c448f825302ae08ac0af85eb191a157442a836519d6358c6af8d491ab654dc23987812caa28fa1b2c5eb088a10c4224874f06ca3a7c7658787032a5ca474798a91d051576646825302ae057c2f5822b123e12a425b88e10482411c617844508625ee414793f500da1e0c3a783650f0e15746848db92a6e0ffc37f91e88abb1f5c4108e030aba532c6fb89c71c42297c4af8d948faf21c444b995314aa11cc5218e032a6e34923c3c18b0322063c7cd908932c6403a1b2c36f06ca34946848cf51c421ea43c08d1e8f0733ac6b18d5f1a9254dc1ff86ff10de20842398a3f148e290491089a3140e231416387b5112d1576239878129962994a64415f8456247c25488e10482411c2188449080e0ea43c18dbb1c0a057c69191651bf21e043d4415f8892090482388e102ae1e0c2188dbb123e38142ae89a1185e38042228d61045612a4203836f07fe1bfc0af806d058e0a3c14997b910aa37e23c1c44908621e0c61785ad1b951e0e48f84a9048230bc22487831c621e1cbdc88570b2e382a3c3c40702b611142188d6c8f0708ac0ab891f126212a425b88e10f0e28fc3d48c2f08921e0c3c087d71882367c7108e288faf01d422484070fae366469b827b053201f417347d7875238848b28cf88f0f27149108c448457055c129891f126223841209047185e10c422487d70f0e28fc4e29221045617ac7178c451b9108ae6ff8db710ea532cb1e841d02c618441158cd28faf38ac2f58dfa8f0f055c129891f126212a44708241208e10c4224840707521f5c3c38a310bd6348414c97b910ae16846f34a31926216b46fe4787946217ac69d8d9b1c5e37248b287871c4d28c66908d931bfe36dc8b28df50f0f1e1c3d447d78892090482389310fae238461d47d7904a20846fe4157888e24c46178241208e665c2238445185e090482381570fae11242188447185e090482388e118fe66d4438874f112e66c44108c808faf11242188447088a30bc120904711c224c448f8c7f14aa293c52b8a43138a28c461e82ab189a313c438953718fa316c7108c350fad313e4708241208e30bc22384491956310464147d786de54dc3a78ca3195a1e043eb4c4d989a54dc6274c3d949e27142188447185e0904823891f18fe30f4646c407048266ca63fcc9b18d130f63158c3c98fb11bc20d4c45889211cc43a841d299658f446281630c2208ac65e8ce71c421e046724c41904a30ea2aec875138a488420e94cb2c7a157466a4c3b8e0659922aec1630c2208aa129c241080e056c61d83c1123e24c42548241208e01d44218445088e112420398570ce2057cb19825310161ada129c449088e493cc2b83c101f2041403a8843080e0ea412991450aba1ac261dc3c101f2041448f89310952090461780751086101c0af807d00e641dc3908ca11e32094c35a4617ac52185a617cd3101f204144288445086239949dc4c23b2c61ada48ccc411f5d203624088da8c2f133c28494a50d6d15ce240891909810b3663f8c930bca329a151cd2b1f3a63147c0410992f235c47c98f85030e3e8203bcf8f1f5e063c7c0407580ee569c222807700d604244228075080e0ea414f815b094e45c44068572853f010c1664297852e47b48084297831606548004077888a111c21884071a62041407c83c100ee025c286829f052e323c6f58c8c852f0a7c22284471a62041403b80970a120f0414b8399303e185a14fcc7d086234c42228447020a01dc04b850b315208f414f83c101f20a5c22482a3096e0e641ce80b1146a546ccd29553188a448c449996d1d7a418c0e58c22854731f422284471a62041403b8097053e0f0407c8449080e0a8c6478c2f18761bec8604c8f80fa66dc17342a3847a101c0af823d00ea11142238d31020a01dc04b85070a16323c21880f905453af6cb6818b20c531f603b8445088e34c408280970a16141c11e829f01f201d42188449080e31f4647915f054702b433d99a524f60a8a647c4a90d0131161ce951b223d01de14f8d31078201dc03a8297088e112420383a905363b2463e8ebd18fa08f425b84a9125e31146478fb29d93101c69883c105360a7c03b8075052e1114223844907523e947da954b18763af425b84a9125e323a75ec23d0d01399625482a2987730ec12f8c2e853f34c408280f900ee01d422284470862101c7d78097047a1424286829f02bd185e69884a507320e74bdc86170e390a7e7718073053d35c66b88f8d1efd))))) (q (q (q (ReplayFast.packedGroup 6 0xea425a830f08b521ce72d92a71d59212e4078e9c903738fc40d84ef1e11206e2788ece8f3b238c59f4783935628b41bc88e923551d6e2828efa8d0f0a4c16245e5867a14e4a38437586ea3b5a1d0c76711c62cf21bac375055614143d689810e861fc4bdb83a10bca3a743c145e58bca3b0477d8e6f0a560cf402794708bcb0f6c1ec835d1caa38ec71a833d0bca26921d0c2ab05be3bec048875b01663b047378ead2d2e396a1bac5050f5a3b041ba8ed713021d0c3f988e1112e3bec04880b313020e843438e6f001714ac3938a1f13e6212c51289ad22e60cf48d5918b013e0de4af9846d00161864b1d88732b351a1e4c083a12ffa1d6c72d947512b6254c4d58a2d1cde18ae2958727109645cc19e91ab2316027c1bc95f310de11b400586192c76566a2f2c33d13020eb41d5917313e6462c91e97a1009a391435d83010a261382239d5a5083f1a0c50b8a010d3d0f265ce8e3e86eb3b5c76083750a0a02444c087430fe60f2420f81b71d09107e0488e850942636a1e4ce85012206d420f8091079212842398e4a89430ea41d7919088e7260404884a111165ff4512895d08e6398c9f28eba89430eac1d484b908b911ce4c08a2313da1974ad1441f812206cc02294f287930124a7943759d821a1c28287ad1dae26043a187f106ea02441d683ab0792107c19a81b9097211cc25082f9062a395a250c18513020eac1d4808d12b6288c3aa888b08b60c547564473812206d40d181b90bf20f240c283db07b20f3c1ee84731cd23c7474d8e8b27ca170c4ac89fd269511ce2958257012206d40d181b91302201c40d8edf1cb662347488e850aee170c04093e52b72495c4a985e515aa545220fc41f130202441d583a90bf206e40d181b5097211cc18a8edf1df63a445638ac508b6170c295888b294511ce75d8e572baa3a0220fd1a1012206e472d43c9930202441d683ab0e4a1c9c0dc92f7060239a4bee8ebe86eb260428287ad075a0eac1ba87250e4e4bdc18082ff1d7e0cd418d91a11cd10dd636d88e107560ea425083751a0e33ec616891d125a24a44988d131a1e3444685886f104e513c2f4964886eb128436d898111c21eb443a89cd121e1e7431583c908de11c42398375134e48b44be8755083e345c48e8d40883f21c4a2791ff1482281c20f93832cd1243e47087ad111624a448789210eaa2b445678d1b1a2e287ca65944f2e3662fa315c4a110ea273431591c91a3118ae48e862b2392350a3cec8e1125a24544958d1b1a2a1e745188a4e939b1b6c47089c9139a290c52c944f0f3a345c49489d28f3b2384496892b0f3a345432e966893a7238468b8c391a7e24c4b3485e91a5121d647083a919fa30ac48e892d125224c46828d011a0633fc43a8473104217a420d953111311286048820d11c20eac1d4848f13aa33ec2338a471a0621c420d89c714be274c25091a71a0224544958d0519fe1944b274a4788ce2384493890f124233fc6828d0107f612844e88a31a4421944b1e49d5891e1b6c048820d130223843d683ef1462119c25089d513a2290c4e29221289e291c445890f12421d545728ae71a82287ca65971b2c79291e1d583a908b928c624786db012208341d583a908ba0fbc470890f1242344c68791e52981231604980c88faf015c299833d28e11e7649689211a311a1e2828e5f0fe514162828687149a3b5a282ca470a0a63bc34387ad0f3a1f5c3a189811e223c0c74b8a3100ae644a3ebc819100e1abc04c835f07b60f3c3eb8e5305d11f5e40c83db31de1b5c40383cf10d234b4776479da4fe39ba282c6871dda14141d683ab250a1e5c3ce925f2a59141634387d71cc2141471947d7948e1a1c3d687d7130223147888e97233d1f5e52386870f5a1f5c7888e97233e391a3ebc68724fe291c1d683ab09e6393c73e92d1009e1f5c4a94a47b05e3b02518c74313020eb41d482ab056e3adc02191e10505288693f821693431bac5bb495f9d6653ea462c9811c8d1a1e3438897b1b63b5a405c5290cae152c907861e8faf45ccc728de48f0738fcc718ed68d0f1a1c02182df075a0ea418a82828d0f1f8c5e186868eb702e404847459442544a343c7e30fb61f8434394d31e260eb41d5928524fe0cd43ce879b0f061d14405895322e61d6c73691771d891d6e4aa89e712a645cc1d683af0fae3c3473a852d1bca027ca89804d0392191c32b875b0c823c1a405c09107520ebca5892928faf254c8b991771cdd1e0e7638e611e063adcc918e788d0f534c78983ad075600c4942927f066a46947638e611e0639e49d4958c895318dc246812f11b6204c2c8436588ea046c4dd405d80ba458214dc62f2615055e6e2816519bd041663d8c850b2e325202ec23d080e1a1c02e40f9a10e420c8424075a05a3ed40c9909480bb0d9425484b702ae30bc03a8843088a10c422484070752041407c802500ba01649948e25101624cc35a87e106ba0be2082c4cf0a2e1ad435b87e70f0d03e603a8407202a03e4082802f0d160d94421829b0d6a1e0c3f386b68f07055c61784491266667c3904365880e0d94343c3c102b5185e26685090c1615da2aec55d192a34cc649455d8aba32ac47e8ca48c270a0413a88430752507cafb875b088d157648199a086cb101c1b2815f00ea210c2ae868b073a1e0c260455d880e10c41b2844502be) (q (ReplayFast.packedGroup 6 0x56a2710c795297a1b64265853b1c17146c3b487f2976f333466485b7176d317e62f859f18c13816b3189ae9c07189c4064e0190aa0a941f5477f8f420a943d3468d8d1a1b5c267802e8efb16fc29680830cca5b04a7f877f0efa027cad986209bff14b4c7e854a9bfb1cc43ed87a09bf710fc1804df98ad615b497e4df7a22265dc85e4d3384f2470a698cd331a611d16331874526e937d6b2395b09bd70d1cc374de79a5246526f1c8b107820cbcae342539176094a6e4c32f3145094eb198c3d04a536ee0f782449b7319746dbc52d30d9366e1e083152b8d35564bc95ba99eb06346aa8cf51e7135c6187812c9adb384c70a88fb1ba1358e33b963e9ac327ac3f38d709aa708fc03f4cf59aa633d40c9818d017e412a67acd611ac635040c9818d209600e40718d6d19ea366a6cfd4ef27c9366e832958d12aa279c834866909ce63a482d94d320cd33d6832958d12b628b43e6867719ea139c283905b29a6017caad88b30972419c92f84df0a561c9c35d89d32fb21e2267ac6772b1a25544f384e720b6534c8338cf531d219448304d6d831a35b26ccc6511b0136563ca89369b2714a432b8d81ab1a47aca894d7d897263d26b8cf692909358e0c68193209635046b0831d11765b948308d631adb13cc8314d638a3a358c833865131d2279c4aa93e52d3641426b1c7db296d35860c690569abf45cc39389bf0022462a6adc3152515355e39b831d2c65137642b885509b9355627a8d53831a41726a4c88b2a15350e18e8737232e34a4c234d41831a066482f4d3f8f9a260269bc8b10fce1dc269ac3d507a208223afc75f0ed6146a699cd331aaa238c6a94d3391de23a46be4d319b02355c47d8d7e9a5b61a40874d298ba214448d94d2591620c74aa04d23837e4a92690d92b012d347e23e83009a37343c3ba4d1988760bfa68bc32f2425344e1fa91fe9a2320f42b74d0f914a22dc95c4d0b8b7e224c9f74d0984a20d3cb3c4d0787be0f441764d058b964d0a681c51f012d18c631895869a0311c491381dd132326444e54cff88fe0822160c29106ce0b0267ec1a32d8933e6460932b0f22140c35d861d0af6606a67ac5cf2cad33ae95089c1295217c2512c32b247d1ebe39387ae943f0c248c08a1f144a45cc4ae918b00025632673c64b2b7133963108335117e1e9a66ac307056a308a669c357328d32f60d39902995b1cdc290851a995721c420e4c9b83b255942e496d8991f59d426f407b861201ec84a4c8d82625d72641d75b01aa5da24bcc74108524bda03dc305060601ec4bc4c4f81b2313a63fc58109c931f673597271d5101ee7288737211a41f475386a92b3a1ab435295910852424c20c904b2b764ae43e9807b18fe032c06c9011031a5fac4a9916f02e24d142e4908f18fa424263fc4f709d23cfc89b908a98fb465c29d9898989f01240e183c10ad6045203dcea70bae45142ad85532122423cad891eb049a537cbda9011006200ccbad83c1022601ec79f497992f20c1483e4c4d884e0bfc12a93ae92f30c0c12689790516010c6204c45810e0322620c087250d25e60438303188255dcade904b2b3a1cdc8e1848312f239441af83b9087a66e4064959d08320934021908f2022311490a97ea988b4d149c88e7f01965542620c737308d30f628c88b5285530ee01f84da987314dc19e88c10f211b4603486d109c130d618f9678985f1f9c9e44c238f6a5842600c33d0f9a287c5128a23001627cc4d689ed23560de447a95a2978704840ad4b9d896e24d2573c7310fbe5c82572c30b25011ebe3d7947695ab53540fe4ad18e6219ec3408acf8a821f7495d4ac781066092562c0492ebd299648694b4949f103c4324a4d881e24bcb0c4a4789024c2a520c51d255a61f43124a3189124e02510c4892ec5281e41683b293c720dcb4a4839907210241e34131826230024eaca111369274e41b91bc939b154498b49a7b2f647bc3ba495f8a561ef4b57492d8666071445d990892530f0408948978a5a14ac7bd4875900e225a439c5fd0add212e2fd856e9033033ca0b480f8e4e14e44f148079d8202fca7d475b8b7e192c9c546b180665ed44ab8505a5c20e1e06797ac86eb376cc8e8de286470c8c7608375060639441c383751e260c1c756438786ea0c0c7288375070e0c2407943878a0a0e1c1ba8303075a0ea43ad87130d620a2a3adc37506060eb41d482830d63011c72d438786460dd418183db079e0bb41c3450586ea0c0c021983905be14141ba8323060628843f845059d120dd21c3c819100e0ea435782848647639c4af8323100e206442586b11e260dd418183ad07560ea43ad80910a0a12d43f2845b101e24844398387218121ce1ba83231e261d6c04883ab06060ea425a850508b6248442587e5101e201c40c86b1075a0c2c733838785f20e1c696484b9e260c8c1ba83030fda257c28280910eb73adc1858e608a0b12d449443238a0a0c8c76b8e5b012202dc9534505b1ce0dd41818819100e0eb41d583a90d5e21d4142437586ea21cc05a875b1302391c78987e91e2253b43ad8f1306ea21cc28287e9109524a640a880707560ea422d8459037a22f2487c5430ce607bc94a475b86ea1d6c43980b1016e190c7554875870e0be2439ced706ea21cc05e809090e71d6c1ba87ad10e6396c4c0803b0e4e495c44580910756) (ReplayFast.packedGroup 6 0xede3b49234876b055c1ce8481123a1114219844b089a0a4405182a501ce290445588d91026200444083b50fe61da4b72851b0c6a2e842b78593173d0ed6240891d11b2220440088ab02ae0e7422284330896113414880a3054a039c25887f30ed2146c31a81db8b6e167c4338c8a82af0e74240891d088a112c226829101460a9425882431482055c5d18c1f192e31840ed80e918f658642dc8c9483b7251ccc189ae82af0a94258824301460a441ce8481123a2904226844b0866111431280e30222076c5dd8cc319c21fec4a38871197626bc23789c5244e58642dc815683b70e74240891d1482111422586250222157c07182a504860834148844d08e205941db8c0b1b5e2db45b5811b076a26244c789c90336076c0ee841d0a6e16fc43b9486876b0fcc4d983b532fa209c70798831c310ede1488165073a120448e8a41088a112c312811101c60a941218cab139226cc4c38bdf105a59741db83f5142a30224c3c9b3052221c42388481123a111407182a50962090c10683a502363404308880d297a22ac400879b128e36ac6c2829525b6219c6d6494787e65972312c947052218940b2839d0902247422284330896113405182a501ce05fc121820d1482302c4388cab1396262c51f8769130e33d4805819b1126401a4c3c095033a261c50d4a3f923a120491a94b911562204308851b1a0218d408f8bfe943702543b48f94942b20dcc6a921f180a09845e34947852218940b28481123a1114219844b089a028c15280e702fe090c106811b128e285491a88ab11b218444368d00942b02543b48522930f224c7cc494782ca08342f0900119ea03940ce8daf130e27146554625873a120448e8445089a0a4405182a5048629045dd8cc319c20fcc072965d135e27143fd91cb1975039e0bf8243073a120448e8a4100560084284810d0c16189445588d9100221b430b894714fe2adc5518b6f1686039c0b28c252009251e30885090c160084015810d02fe08343198947136e16ac53649b78bce479c0b28a7301ce40124a3cab314f20594713463394d616ac54f46258a12143c94d42a586360a921b2ca91152e098455242a5873a247405180c50c4a1e6c78f40a3889610cc48e8481073a08b426083d5054a028c70f8cff005618cc91a80950189028e152879b045a12041ce891d0982102c1ea8a41089a112c219844501460d9446d86330c5a18dc9788947012a0324ba3807e88eb481467a84751f39251e91a860b005600840868947154229ac2cf8aa2928f0a5c813908f030e417a23ac1871f1d0d963cd888311a626da152c22d09020e7448e84c1081e2904226844b088a22ac46c9557054a18cc31b880100560084086861714650a4648e8481073a0a4411684c107a60d943cd80a706b90d961b28291045a12041ce891d09820f54520844b086611d44418947115626de102818100524a124a3c39d090224741488365148210cc31688d3054a2c942db8a7488eb236c316863708ea2f9c2ce8be488eb16942db8dbc86cb12041ce891d052208b4260840f148210cc5f5836511b618b431b8dc50b3e36fa1b2c481073a2474148822d0982103c2198a4108962ca420583d511060a9446992350412081404a80a30302032400e807e854b2204441839d123a22ac31c8e0a852311342258433073a120448e844505220a941b28da7199a31bc6e583a307e6083c08d80e52cba26bc4db8947028e01b423a8811110622043fd8d8f07da371c3ca94bd1c420f4c15387f324525e9c19980c28ff724741ce879b0c4b0c743f94475b24e23646c787951b8e0fb64268a5486cb0a941ce8481123a10cc222840f2452090c1b283ed103e200441b8835324e23643bd84750c4a368c2d58da08c4b0e7420792290486112c21986250ff6286c4d78a1514560a546c485ab1b0d286e1f983b5241a039463447fb923a1b6c8d8462587e60e8c4268db31b16483414a8e3088eb20dc66485ab198d0fb648e840f10cd0d96207891d0902219c400883711b21e546e085ab1b690a9648e8433073a1204520829117d6103c914824317ce169c433883717c50a461ce8481123a29042198291048616e42d98be68523120448e839d14820a9446c8795324e236c226844b0866111426083ed0816286c1488e030c4a1694591429190920d9467d8cbf18ba36a46c18da51b46046c410829108ea1bb452188f90ff62166524885c86cb21241d1885918e231b460c8c6b185a315461486ed11f20d9451f944e90b3209c1d1884901ca0ed44d788591a1a32bc6798a55852a0d9242cc82701ca0ed44d783a3109221646658d8d05220d9242cc82701ca0ed44d783a3109221645db829306ca16dc6c44a1b8f2a1dec5ed8a7517362fb45ea8be9178a0a44376862517ce290c47c87f9289e286c36046258f26189404a8f1f0189290611e9184854b10cc1ce8481123a0a941218a5514ea1a0433f8a4111a61fca52ac5a50d0219fc31388d3164629043f94a438b6e38bc5f442a58866112c226839d090224742228e2b054a38a443685b717b62fb441388f90bd2226452a8a430dd6513a718c365135d0a964408883102220044098853064616dc5f48e21054a0a8497d4e2f8b6e2f145ed8bed0dda209c47c85e92c922172715c5b917cd38a62db8b9a9c4f046c6804c2985260a546144e258236))) (q (ReplayFast.packedGroup 6 0x24145c64ba7974e23cc47f8b8e974f2e244748b8697432cfc4758b3a973701bc5454b9997322cf447b8b3a9733241447f8b8a972f24145b44b93adbe21e4add4b6d89962c3658690fe96d7102c1524b258b66166c5ac4b238a12133c26688a72d4d262628a8988961b139c8854ab78b865e4a559c29d0db12a9622182fe94eb346414146ff96ea2b7437f8b7694e707249824a6d8a1200840158097154e083c10d8abd167210cc50a986a94c319946ff4a558a2e14241948d1a949321142ba4a4789ce43fa521c4f3224528fe5a18b4b1437133426585b70b3a29e4ab58b4094330084266802b029e57b240fc013001e45bc8b9881e828f046c10a8146942b0f5490d49d58a824a7a4e3c5d531b127162e1818f269526f60e48cfc931b1cdc213831d32ae0bfa4c3c1a3130d2626015817d087e060a4c3c1e32d8925d6213831d29c5247608897ab0219220602483c1065e06d490b48778af655b242ccceb13cd207e0e59636901b0ebc06f95ba900b350490590268ff71aa43fd91050d52010c79b47fb80861aa43cc47f98bb256ea3cccf3709f23d4a3c9c7930f3235bc4758d6a8f3323c44818d7e8f2735dc6bd88ed1ad11da626f8557022d1d76cd781808d3b1ed418485e5067a00048ce463586aa1cf421083008c5f48b49508663112660149b5400b8f6a002cbfe45e9849a0c545304553906a1aba237cb0d11f62c2a02dc05b2ee90ff62ed854331ed0fd62a9856e87db049c0918644876f103423e8a2107d6049c32242a588fa0e0c260411d905a09741d9949f02390a461d989d50d3907761f78261140d076e29e950082af47ec3b8411d86c2597a08cc83531a9039e2e7860a814714a4ab740618232120415284b101ce247444180a3324e018428c839d1482112c21984452a7266bc086411989020a9425880e7123a291c317888311b21e5405199270c22112c226850b245e176c121820d05220e7452084450ed201b405c8119023a076c0ee8bbb178217a40ab8f8b11f22efc1db866920690ede0759619177107760b2815703ba2ffc2f48c0283bb05940ab811f080221c460581dd19ea0fd20edcbdd176a047c406411d823a076c1f68cf5076e05940ab83f59f32198c7c843ed83ba05941dbc59f198107760ab900b0cc6400a0edccc31b5e059408d8876823b0e9407283f303b6077423783b719ae338466d884f023a251c14a917e876f11bc072859f19b238144a341dd9976167c65c41db87e603942388165023607744c681468233120448e80e71106649c523862f054a090c1ce8a410896046462c8b970b3e315a08cc481123a039c44188d90f2a291c31782a504860e74520844b023232445d3859f190d0466148846f089624740738a470c5e120444188d90f2a18d415284b10486083405183a5073a29042268445052a04640ed8bad1742047c1db839d09022474520844b088a2e641fa875d07f9076e62f811b07e60fb44ba814701d2076c6428c7b0b4a586464a41db8b3e16dc0ed8c79106e322a3b4c2a50962039c48e88830146649c030839d0636030a3aec3f507e22eac38b8b928c6b21344278c868c4b4ffc27243fda3622eaa1dbc941138e653a08ccc1f183a167c5c840e78ff60e7448e82a5088a10cc225844d0522028c07383b7096204640618061923a1204429832300c21e64af843b7866622043f94119873a247422284330896113414880a3054a039c08c95ad076e1fda0abd00519ea3e4a08cc2a509020ed40ab839d123a1114219844b089a0a4405180e70486290408c419d82ca17a465598d7139633d44c5819c8233120448e84450866113410684b102320ff20cdc19b19ea06721fec44b086612c42268481123a219c1fe875d0ed21f6c30588ab11b20bbc51986350a350ff642983230fe61e4c3cc94d3257e18941fe881311a6490c2c497bd2eba61fa1fec85311b63d0440e41198db601b44298805103e200446d88d90c221dec3ca879929a618f4ba3858d02320ff43fc88590b6e20365da880d17c121666d8880d19891fe6191965b2a310ff61fe83f323b10ff642c898708de0ff414a83f507e226240b2840103ba1fe450c898e93132efcb2d8bb0930f2ecc4068bd890ef21c4680485998222ef4406c8710803059468043fd88de0e944268295138626f450e89c90d821fe420d43b582ae0e74240891d088a10cc225844d0522028c15280e70962090c1d28a4110a60c8c1da87950f361e4c3cc8881101a201440f880111b618f41fe806110ee2eb45cb8ba7246a11bc426829501861da4c8386db0802534c5d5858d07ea23e408c885890ef21dc3c9879b0f2a0edcc83487787e61e6c3ca877b0db610042db8ca318b6308442682951c4a28742d58a2b1902210464e406180c202aa200c7db110220dc304852324690ff63c9879b0f2a1dec60b8b9918a6319414a9235109a1da4c8386db07fa38942db8a1d18ce28ac3888c6287fb10041fe8c672cb630aa406c4450866112c226829101460a9407383b5110221dc1db891d073a1fdc40688130f261e6c15284b101461204520843310a60c8c1808bf330aa00a401280c307d604cca69858890ef10cc05182a5076a1e643cd824310a60c8c469863d10ee1544bfa4881812a48d243bc0a3054a090c1da84450866112c226829101ce18241db9235012a148a312d85507d5) (q (ReplayFast.packedGroup 6 0x165e2cb8b508ecf46e482b43c987923b021d0ce5f1a1d08ee1d0823b0ae721442b9918684770e845b08bff099e132c3b6823b298a457438c423b96da1d0c1528bff10961db411d8ba111d60e843b384cf16c2132c3ed915b10462dfc1918d0f0996215c76984d516b1208e26688ef16f62c0c5c188230d061a6c509894922aa16e458f8a8d0b5a28dc5a748eb8a2e14243b98c1717091db642583a104762db43b08bad07421db45ff86a70a2e133c01684cd239e0bfa425c23b17fe2b4c42588eb1676133426585b914ee55ac610484b84762b4c1d08b6d0ece2ce44258a6f1741212e11d83a115a61d9c59c8b6116da122ca5a884b167629be2099186909713344818b310c4e2cbc2cb8b2d107a212a1d0cb6104762ffc5b68a6f159a295c5df87db18322cec1d08b3d2ca223e45988627184316845974c1996da08ec5ff8a6f14ae2e645668c19182e30765c688e9171530665378bff16da08ec52b8bbf0e260c8c4298bda94df2d8411d8bff16da2b4c5758be1150623fc4808ae315b61f6cc9396511002189cb4a8ad90b4629ba1d0cb3b17422cfc1d08b38982f23ec4778b8f0ece2e22608cb6d180a23ec474955717192bb65b68b3d1676238c47c8b3f2aae2cc252bc5170a121c5c38a876e84772ffc11d8a57063a2b3628b85090eea1c4ccdc4a578a2e00b421b844d05fd23ae28b85090e2e1c543b9423b805a008411d88eb06461d9c3b08ac915ba0a1c2248acb04c624967588d0e91d7295c576823b16da2b8c475892515d12abe4c08ed694af08ec4298d0f089a39422f5c3d70ae70f3c687423b97fe206c5b68aeb0ae61f6c2f58ae911c623e45768adb0902236446e955710da22143088627155e2b3456c811f047610342d28a6e847748a4106823b08022a422f5cbff16da206c2b98aeb054a1d0c28b85090e161c4456f877715ba1a0c414869b1422295c207844b08662a445668871113617acb0c8ad68ae72bac57188f711ca23f45748aed15b6103c121857287b730441ed8aea98232b8c2058b38981708e42314c0991f22cc2602c8fb12022da2601ca8911f629da5ffc2a51727441426599ba96c3145c0168b0b863a0bea378c47b06010f6e47b8ae8854b206c36d82a507b61bc45b087670ec22c2c37b8b929617133c016802109962dfc5bb8aff0da6481c3cb8ae9050e2c2c12f836121612fce3ca86d297db133c2658b35240e2b4a5c9c76106462dcc42a8d0e96c31bc45b08b9317d71bec3818b769727145c01684cb0db6133c15283db0de22d845c986d30f2e1d9417d4b938e062dfa5b0c6f107b60a9436d881b16da2e4c5bf8a5517022b7c47188f908162e0c5b0824324512e4e26784cb17261b4a5d5c4cf09962dcc9038adc9727133c26592070f2a2ba457588e315d91bc636d84cf09961bc436b83d310d52a0e57588e915d91bc642883db0646343c36d82a516da2e043788b8311d246c459a46f1854a2e041ed86db0a2e14243788b35023201843bb46f196da1334265890116c246a4b3f8a83168e16645aa86e98c4e162235ecb7f0de22dca1edc81b16da1ba45b686db0d7a0a9440d84cf09962df490386d707b60f4c1ef8bab0df22e4c59c84c11a1e090c5da42a596da206c15286e98fa21f3c86a42a596da0a945f586e910b62e1235ec5170a1e54a435e46e98db62eac5f6840f16721ba45694beb854a1b6c28b85092f920a945c986df0dba2e125c9c48f10362db45f58b9297db104c5d54b938db613345c28bbf16ee1f445d0876d1d823b0c5c94beb90b62db25f4c85310f24ae25f2cb3b0dbe2cca503c3ef140d1b863708b7897b7145c2848d0f063a1dda152c2a517b6268637089a097b7596c5ed82a58eca0a9436d8bdf0dde2f925f3c0e920352f965b6885b15d113a6218959c854b13a45f291fb0ec21aec28b850f17ce1eac36d8b6d09963d8437582db17162e3447488e716762da412182a497cf1e6c8e244e997ca47ec3b286db10362db428b802d09960bac27490d317ce132c85c82ab0f5a1aec36d85170a1e1eac19a97992342102c7d580b9211612743758b3a97cf1e6c17d44e990362f948fd8b6d0db61d843b28517005a0bec3cd979908162f9c27490d497cf34c436d82eb17ce02e437584e9167612748464be797ce13a47d64be7860a13a485d4be58db6206c3fa4be388de2c1a5f0cbc715d52f7e267802d004253645eec8350d692f6e37086ef15b91af626584cf0da63b4c7788efd0d7a1edc5be4bd9805a008451a8bd5a3f60a0a376cb8516fa1bb45714bab8a2e14248e88865106a1dba40dcbab16da145c287881b1de22f5477e87df2a512f562658ed310a621441f488550a2a143c01586bd16fe2e0c47188ef11822e0459a8ee9096a10dc227927b315e61aa40dcbab1035295652a8b809037145c40d802d071a61ba5e3cad311f62ba252acb7f11f62cd240dc35f09962954403881a97572db43f48bab1cbe29525d5c5170a120ca43ba885110a62eac5d08b89170a23bc59c4bab886e2eaa5e2cae304c22c625e0c1c927ed2efe5cc8b87170a23ec59c4bb7976e3d525dacbb516d22dbc47b8b66977b2aac55388f715512ee611c8b6e976f132c275d10109d643d25dacbb5170e240c5c54bb591fa23e45c24bb3824a2ec6c558f50975b2e845c488ef17092eae28b802d06260bfa5d0cba111e6) (ReplayFast.packedGroup 6 0x10cc28b802d06021fcc1ab80c28bd704040c6836f096a1bfc11e824314e216d457a411982020c8c0c685eb06de046425a86ff04861be237fc517005a00841e992f7086247c414146f9894e0dbc0808b6d099e0084266802b15fe2bd454a88ed11f22c0c5808853296a21e422488a72d4622f403b883d02290dbe284802106dd17ae1ca810116da1fcc1218433089a145c01685eb0ddb1e6c18046158c5a474a1e9d92132290e2e1ca8517005a0e2c17d43b5899e132c5f943a187421f0c3e491048743447c3e79106831b145c016992d03190e765758b7932ce2c72152cb750ea22e1a0c6c3a1031a040428a8509004200ac1528097076a0f4c1ce84af0732185436b8a35149e474441b81150c1a0a8a36bc6f90dfd1856267802d0042058435783c305050f4e15283a1031a040428b802d3262185438083d304560bea1e9c4cf09960f4c20586d70dd91c0608087f68c2b28d420791d108c211ec26043b5831a0ed41ce8399154e1c0454843b5820264c43fb8aa6854b04041c99931054a04041c99931005614542198181089a11141d0818d0a1200848ef8b8716320ed40868a8708ea0394952901b205a058434b8b74876b2db48d48a41170a12044718b88874304045b685150a12008401584cb096a08dc116823d048664c40be83a1088a1134086860b076a01dc05c8f60876b14545538aa315560ed44738aac87430404c988b6d0c2a0e845538aa30fde145c01682fb05fe1e6c21b8aad11ce2aaa1d0c5090042025c015851502fa0e8403bc80500ed18560108517005a00ac200810c8743142428a8517005a182c11dc43705fd06360808b6d0a2e145428480210a1e00ac88f8ef11dda08ec25a8237045a08f412190db02fa418c1d080971f660c2454a818d032240acb0b910e87431454284802100561114226810d0c1640ac887818f11262aaa11dc101223e046411d839332620e8418d8fb28743040408f82a5a3be2a9a11dc5170a12008404b8fb3023e2a54184830b21b61854860411fa1263bb477899990312065c831910f08562c8c2b692b88233145c016992c82032db440d82a504760aac080811916c211f45209105023e0e8421a86328743008401393e900fe032208fceed1de2343c28a8509004200ac11b822d04864fa4305817d1f66443c831866303222a8a08cc3a10232047c191810110362db426784cd0c6610cc23d99b90d4e473c2f5824309820f5c21492028c67145c016831d05fd17ae2f5863316e2238c5b7463391da23e45c745eb97162e344738b68880310c417f4119823e0c8c4288d0f023e040408c8400879718cc551411f8a2e142408f831d0ee90f2608684751779047e11d82ab0f2e0f2c1e485eb023d0dbe11b8096823f0404224811f04760dbc57e8b1904ba3ab4492436f96da0dbc1b48aff15de240c115877384862bd21e4c5170a121e5c3b9823b05560f2c080881b0042009c28784cb23ae21343ce91f3148201fc1e4484d82022144224823b15fa2c6412e8ead1a1d1e76428811f16da1efc77d8d0e8f2f1134080c31d023e040411d82ab054a206c5b68af306c20dbc5838b3906461e5c7788d0f33722cf45ef8b3b11c62ffc59f479795e60dbc59c83230556145c01683cb05fe1e5c5998bdb04be3ac23cbc4cf099a1c443b086a716762cf48e7879c879700b401096988593133c265879722b50b0e16483cb0585212ec4b825d04be2c523b6d0d309ce43523b2cb3d16da13342658bbf1672475c47e88e5166a2cc459f84d50dd22cba08fc81b023d040640d8101023f4354265811b89ce434a080c8eb091e08ec155881b16da133c01084cd004e12741b6837314de046c3b6811f10961aa4353907d239e0ad479f8101177e5a5403f41018d4e1aa401080270eca01fc22d845f080e04041e3484b9d462f6a08fc49d1d462e9c4258c1d0e222f6a08dca6f04760dcc1b688eb054a1d0c5b6811f174e212c60e870b0e22046c4268b8f11ea2dba426c90111d22dc208dc22f0556008401384cb023608fc545807f00de2ec208dc49307ee0aac010802711d22e0c5bd8ac3047e213414988290d062a3403f869b00de046c5008e3d1281047e537823b06e623ac1558b6d0a2e145428484cf00421334013802b023e1dbc5c386a71202473c5b38b27047208bc11f8aa702fa2af4543807f02ca01bc79c411f91d629bc11d87db023e1c44200c31d3371047e5b6849d06ce123c26784cb17c64574c93965114aa21b4442861105262b344dc8c0511f630443138b29157e2d6411c811f08022aa24dccb8b16562dbc11c822f047e2aac56089b915152b364808907171529be5b6823b06ce23ac247881b159a29bc5f18bff177d2eb66028b8b120e2dba537cacd16da1274152909304760db41b388eb146a305c53789011759305e28b8509099e1dd43b7832f17b92eb651a881b23522eb45ff8b04975b28d4b3f82a510360084015811320562eb45a180e914fd2eb65d68b0917ff1e6c3fa4bad81d203ac11c8a6a959b0a945b6823b06e60db4475802100562e9c4258c1d146a29bc4748b1f2cfe46a40898b4f24022a32537cb01163a1d94197996516f123ae15283a11de23bb4687484b91de305c58148238a2e00b42b9c453302d0e862b983a104751db6761849d1d4d0f261e48d0f1d86390c15a8eb087430e84155885527c5)))) (q (q (ReplayFast.packedGroup 6 0xd965b681010de2185c48088ff1116133c265838906ca2e9c5b38b75163210045ab826115c61ba490386e08de3430c44990bc8dd31c3c370c4d516f9185e26590fb112643d2200c4cd09961ba21b2c10107122db447489011116133426580f3112643d485e8365080237dc385861704c22a0c56d8adf09aa1ba456c4617899a132c5898b1f162e13543748b108803132c87a84cd16be2dec200870b16e613543748b52880304048ef43658a2e0e44209871705d25e64c2a419d96da23fc0808517005a185c20086e10826067438b979905f506761c48afd16ea0d943a8819d16311b8608083890dc22b8c57e8b750ea2097c86146e182020e245b680f3112642f437083650ea2212c56e46e1a17a04041c48ac92772212a30bc517005a008453a8517005a008420091fb1a320a2a200cb6d11f6222c0308517005a2efc2008c1c8483145c120818d088b115c0168aa484830904222818c8bd71a0c34f8a1312920eca23ecb6d171623bc5c78061177e145c0168400888b2db45c588ef171e01845df8517005a0b24200c3cb05f50f6e42186b68797145c0169927110a0bfa1e4c517005a0f22164cb6d00c22efc0808517005a0b241e4c093072e03143f9843f27850b265668bb88483063412082c908a20a441e584130792219a074c0e909aa408a1e4c837169a0f2441b8b4d099a132c1ed43cb963a04041c48b79099a132c57582610796278c5a683dbaad60f5e2ca8b5a879713341e588370add0f2e545802100562d346968be68713133c1c442918202133c0108027052247ec41a8aeb0d5e1c445c383732d2a2e6c03f83211e910a46016802116f24ee458e8289082658645a68291079316bc5454291905e0fbc12b8b6d099a132c8d4871705b21c3cab58b8717022d6c14884d50f96434a164c241020200b40108b0105920f245bc828b050e28d438b82d9170e0dc43a690dc879300b401091fb27720a0a164c18d0202133c1b282c9071320d435b43658a2e00b468c42c984822de458081010a2e00b458e882f22aa098c4da90c314221d345c382fb05922e0434186e10d3d09060c681010a2e00b441988bd10fe08ee22b82fe833b03cc861826315f90636030810116da2a740c6819d155208ec48088f515562ab44198879117908ee11d8a97033a4ee4554423b95460674554818d00c22a740808021099a00ac1d883ef047629ac0868241155620cc2bb88bd299a2a7c43f8aad1062483454c93cf135d09061d8819d155206340308a9d02022db426784cd111623fc4748aa7155a117407991cf112620dc81380e9153d08ee0ce8aa9031a018454e810116da00b401091a924565a54555883511fe2a9c079871711260a241b290bc833b06340308a9d02022db447d890711de2aac5518aad299a20f454f85b114d61a0411f8aa2831b018454e8b6d099e13340c6819d155223bc4828aad154e214c116419d80c22a740c68b6d099e1334428819d15462424553822d8646229a0cec061153a06349158a6b0bf62a7c28a8509099a132cc1883d50b1a1664550418d96da14542848021099a00ac555860d11f62aa44f193b9106e04342ba40e5907a15d2030c0e500c204045b685150a1200ac25a819d031a11142258433089a0604120822d047a090c5da860b04760f2c1c48b2b16de2b044db8b4c8713473461287cb222108ee28a88370c2d063628b802d32560e2407280210056063411e810c831b145c016823b03190dbe74288a6831b0e24072836f033a12d40c6810116da0f2458088fd0ee50f26b87846108520e4c3e5874f1f52407c555842719e90e4e01680211df243747da92b9060a430c355828a8713145c0168400833b03940308517005a067411b8401047a0084015810d0a2e00b411d836f0a2a00ac1c4822d02f90676072820d00c214540158445089610cc2268b19154e06045938b87105a08b411e8243157a2a1c5b383f303390e2655385150a1201dc121860a84832db4010802b021a045412089e31769039628b802d07260bec1c480e487270e4c072438b88fa60fa0afc15f0f921ec4884415fa20e1ef489241198e962bda072c061091e04045b68515004200ac08c844b088a10cc226818102be1304207840b081a2ef41ed810d08ea0cb41c580e50f964254832818720590396010802b021a2a1c58c80e52036404415a8a6d072b02b4799438ba102415c0c3901e82bf145c0168d1e8233145c0168119098211f417d41198232145c016823a823300840168403081a103c0308b6d0a2e14246908517005a008401582ff086a109c1e440618a2e1424016802100c2348418d8061872a04645b68515004200ac2f5815f081a100c1c5844b086611340c0810d08ea2aac55488e300c22ab21c5c1190bd6057c201840d08160f5c1648101031a0e541c5832316da00b401086ff2c2a2bfc3788b0111c62c0cc938ce90e3d1bc62678021099a00ac38045eb823204040c6839507160c8c2678021099a009c287802b0bd602ac23f84c114820f5c20186f10dfe2bfc37c8b010e03113c4538a95021a0a8a37ccb6d11f2238c57a8b030c5a19fa378c517005a10cc18045eb82320e2c06243958232145c016840f02be17ac1ca82fa8bd70464207815f0a2e00b437884c08233063408c87170e021be418d85ea8e030084013823d00fd1be62f58101072a) (q (ReplayFast.packedGroup 6 0xa4608e825b01d2095c0b4806102022db428b84cf05221abc400883b177e0b2458d8b8b183a0fbc50383b5324e26d452a846f13460b046998be085831bbc16042c982022db412d80610522133c357883b177e05a447d91df08f90a4608e825b01d20634030810116da00b401082890516115c5df83910fed097e26796b684b705a45b6836504b6097cb2d8ba684b705a45b6818d06ca03a408e825b052223fc12b8101099e00b401084cb2ef220d48eb86af2d2a1b6c3748a8716322b8c5be806f07f220b4343425f81d20634269816916da06341b280e9023a096c148890111fe097c0b3425b805a00845ea828a81d303a408ec18d0a2e00b437040e982d20634030810116da03a408e839d177e2eb407982c917161d4412d42c9823a03a4348839d031a059c5b68169175a17f44238061099e133447d88ef171e473c164845a873b04740b48167031a2db42ff839d07462e5c5b343a39212241c5c2439d96da05a408e818d02ce17fc1c48853099e1334116438987122dc44778b688713241c47a8b8c823b04741b2c85102ce0b0e26784cd114e0f3c8c34241899e1334453411d81d21a440b4810116da047458e83ef105e0904575839d04c21bec86182c30e1617ac5c042c395d609845c387c9217509060b48167031a2db412085fd169a596c5d3840107ad09065b685150a122dbc3028909106e487c5c3411d81d205a40b3818d02022db428a8509120204741b280f30ea209043028b1305861b6cb3f424196da040407980e90ea205a40b3818d0df60b0c1208af0858720a426184cb04c242e450381bd038606c40e289b520fa406c828988d1f4a28444d1849d010a033c047869f0586254c342956686cb20a448088ff09962e9c58c8b6708020e8c13085fd16ae430c75790b9140e2d242a6888d037a26bc4da894b20fa268c349849d09de0b0a08ec16916da240447f8167031a04745d3825f96ce10042fe823b96ae16545a4411d82d22db44808167031a596c56d8a830bfa100456b859515b103a60b48167031a01840808b6d099e008401584cb0476047412f838916f22c5456e88ff120223a45ba8b5f16f6482438b85fd08022dcc8d48b4516a62a0408980e884bf2efc5f0825f16f223ec5bb425f8e26058211dc4cf0bfe08ecbe08b5f120e2dda11dc4cf099a21441c48b5f121208b45ba411d82d2059c0c68b6d023a2de448088e916be2dec2fe8401168a16545a9411d82d20fdc0b3818d00c204045b685150a12133c35b8ce902c20e2442086db177e181411d8b8b183a2c6cc93846f023a096e57f824184720f2211dcb6d020205a426786b71082067647d85ad169905a60308101099e06740b486b7071221041b2416982ce06340308b3302d208ec59e85ff0c062cc4596824115a647d412f424180c22ccc11d8b3d020205a40798323033a059c0c684cf099a115c22888a710963ac211dc10102d203cc030875115e6059c0c68101037a0f220b4c19d02ce0634030810116da132c59c823b167a2efc3a590fb2186096c0308b6d02d215e211dc517099e00b426685ff166223c44818b3f167620cc8e7823a833b06340168021033a135c120845508ae0a2a26bc18d005a0674010977900c22ccc08080f308a22c3c41783cb1676134e374857888a311542288b3d0ea22bca222c5ad16590f2e5998257099e00b401084cb161e0a24b2c9209136a2cd450886df04cb1a0c34f424180c206745998b3d02022db42658b39177e23f4472874b16622cfc87d8401165e09949dc824084cb00b40108a352c95097e2d48b3a833b095c0b385e1031a01840808b6d099e067422b8451087e0c8413c8b3d161e2c84569882d10e20fc41d9894914b2226c12f82650d5e46d441a8365965a16b459d4265967a1ba459d88f90b5a2cc42fe8b2c84bf01845b684cb16721f2c3b290d2833b06340308517033a097c21d92f684bf2cf45b68517005a008414191fb16762efc4718b3f079634ca0cec51708864bda0b3c18d033a145c0308167088a2cf20b3c06102022db41b2816702c22ccc6fb889301e6447c59c86dd0dea2fb20b3cb6d02020d94378861700c2059c1c48b3302d2096e569826104be1be20b4c7170e1e2ce459a88fd11ca13545988b3f08022cba0b3cb6d02020d9437886171116018453484cf0986132c59d8bbf11c603cc59f88930aa648243898b351666135426984d70ea21d1c5978af30952114421f898915622c3c590905f04ca096c0b381691285154e0308b6d167623e459888e3167e04044458bbf01e62f1c37f8b330e0a154c59a46ff8ea2098437ccaf308a22c3a2a9c0610202133426586bb09aa1c7c5978ce923f90d965b681010c2e222c030802d004213341b28b3b177e238c47c80f3167e2cc444985530df25de43828b3509aa2cbc31382e10b7229da37cc2df176d154e5b68101111601845df80f311262cec4718b3f221e0ed43758b3486cb040426783650dd2154c1b2802d0042596cbbc46e9805a008438887172ef10d965b681010c2e222c0308517005a2ce447e88e516622cfc2008b2f06ca1b862288d1886cb018459c8101005a0084120993106422f641454241805a00843b284d505121c3c59a419d831a09040ce8451087e1b8418a83648dc306745b68101111601845df86e1072e4732370cb6d0202301424e8239298d) (ReplayFast.packedGroup 6 0xb26c009282858b02149cc42c3a62a4b62160c0392fa10a461ea981084cb143443d425f8f5a377a12dc6711f89090629598b0846b0834321422d8d1661e2107d31526b1067629a85c68337017cbf1418d830e4b5a0b4c4cf099665aa0b3c5a5150d05962d08b5c823f168459d411d83b2412a080c4310c2503ae28b851507c611ec22340e9899a28da072c5a116b501be26688450aed0186072810100de061408e80eb01d2018422e842704b5040608080e510a20b0a080c0e510660474074806f030a018408085170a12143c45e92c510fe116418d8076823b03a4072806f030a0084015811513c60432075c5150a12133430688370ae903a69dc80e580de01840808b6d041e059c07280e9177e2e2c07980eb04be2ddc3a891df15fd03ae0c2845c81cb0a4408e8b6d11f603941078061177e0ed452a86eb023a01bc0b38b2b041e2db40308bbf175a03ac01581850a2a06048318fb302ca047c1178ac0823b0394015806f030a14540b38181041e01840808b6d099e132c59d8b2110920e9408e8bbf167a03cc1da8821111a224c47c8a551662066c5588aed091a12a4316877b0f362cbc46d8be310020a543578b3317ca1a0c51590f9222e285c2bf8a0e823b018459d80e502022db411a8be9107e0902072c02b00de061428a81670302083c0308b6d1742039459d8b39167e238c59e80eb023a05a4132807682d30184072811d161e2cec5b68b3f11c62cf4164806f030a008401585fb022a08b208ecb6d00c2039459d8b3f11c6208c59e40eb80de061408085090042477c04b40e596da01845d0820f058a03ac4778b890646039426784cd114e558c42a8ef116f61b7c5c140e59046099407240eb96da0b1403082c9174201bc0b38b85064603ac0c684cd1a220472075c06f030a133c01084cd0056208c2fd88a7163604545a580eb1d0d059e037818500c204045b6802100560b045d082c902ce0b1443f843d2abe04540728b4b16362e14075819d02d1059e5b6806105820b245d0806f030a0404010802b16762ce459f88e3167a21fc21e955f161e04545968827045a03ac8fc844107962ccc0b38af285930e2498842c180c22db426784cd239e474c16082c9175a2cec6048b3c859301bc0c285150a120084015843d107a04543038441012e01dcb5182a28583133426791cf110a01bc0c281010a12008401582c9058210f4aaf88b90882045404b80768583145c0168885090e23646f5820f00c204045b687f7177d083e037818500c22db428b8509005a009c0748bbf05822cec59e88e311f22cfc59882c9041e121c44291d30c2a2364c9382fb30de4c1418d80c3018a48bc50c8076841f01bc0c2806105822db40748b3d167623e459888e3167e0b240808bbf01e6224c4468517005a066c55886ed15d9066e59081850a2a14242668165083a417c4e5845d0c1a262c0cd820f146e29da160c06f030a1424010960d00de06145b680e9175a0b141648853159a01845df83231732133c266802705820d942438885239e185446c992708c60c3c18a94bf260a11bc18180c306de2f841b390d51fc23ea4858803b1b6d0dbe013802b26360b4c099975d22e211d21b2c2c101d201bc0c2806108b90b06037818516da03a45d682c5059201845df810105820d9422f836f07220e043f94391858a0b041b2996e86df145c01686ec86cb133c26683c5239d0b2628a802b030218540be42c5983a23ec4778b8e8583061428a8509099a01dc524860c81d303a4148c823048301bc0c2806116da008401584cb04820454086883d242209942fd8291120e24141c48b6710a621e419192b885232cbc2ce8b3084cb01bc0c2802100560454131c83d099a15ba120c06101ca2c3c1168571088908b65b6810100c201bc11a822d167e23b459885fb165a03ac0ce423586463bd459c87cb10e908b6429824081cb2db426688ef120a0394116806f030a1424010823500de061428a802b29b5096e0c28509004208d6b068076845b01bc28a8509030a181c26784cd005622e40ce822d10a6459c8e788a702fa0c8c7488abd02ca2c9a116cb4f01d62c7a0cec4cf099a08b2074c06f030a01845b684cf004213340158b3b01d206742fd8b4b10462c6c08a80eb045b3a1c1b7418d8a2e00b40c6419d899a34440808b6d00de018459d80e9030a14542848021005606745c28ba1299a459c41f817d022a047403b8441012d06765b6806f00c22cec0748517005a05a443f811d031b114c17f411d96960614010802b16360454075811c82d32d2c0808b6d00de018459d80e9030a00b4010802b117a47e441f8b7716360454075811d08820a2c57f816784c6406a08ed027030a145401581811652400414b8165045e2afa074c1850a2a1424010802b07122da4429887907460c8c95c883d107e181c08a8b4b1636179c075902680df01845b684cf099a06340b3816901d2096c08e829100de17fc1c48853033a2da411683a2833b2db4030818d02ce05a4074825b023a0a4403785ff0c06241c2d68b4280df1b6c12b802d00422efc5d685fd04ca2f8414496f307ee1c1452a8293033a2efc58d8b4b171620ac162806d00de300c11a8397118909965df86db099e132c389920914aa09945098949033a2c6c5038b8a84cb099447d8b4d16f21a0c412869e84cb2ddc5c5882904c9))) (q (ReplayFast.packedGroup 6 0xffc03785e100c223840108027257221b444f82ef04fe03ac5c38b5702ce01fc5718a37163220b41b4416784f201f40b38b8484ff01bc16784cd0aea145c28a85090a1e585a075c06f059e4ae4030889f005a13342ba83ff0a2e133c010802b0b2e03ac13c807d021a09ec35a87870e1210e413f40eb805a01bc16792b905de018444f886d099a15d407183ff00da178428b8021004e143c03f8153146e052c1bf839301d6247c1f5828f0efe171c03088e108de0b1c1768ae906d30fc410342ed80c223842ce8d12858f133c2658b1b15960bb42ce82c722b60da4582439380c2133c2668935239e0e4c0818b1b0b422c421c9c06111c22e2c3068b1d167a127c595437f80c2145c28784cb149a245caf587070f420bb40818b5b171e0a245c04103905a040a176c4cb162e2c4458f828989aa1e0487e410380c223840818207913254ccb2e410387de0fc4569402d859e0ffc0378061020600b42738ed71db64ae41778b570b3615f45b38671220500b60168021099a132c7698ecf25720bbc5ab85a3150e01f451b82890c2a42e2081c06f00c2145c9d28263059e143c265820702063b4c87992b909e61f343d9889f1726434c87e83930231040e037820700c2145c9d28263099a0b3c2ba83ff0a2a0084013850f09da139c5c98edb148a4ae444f811905da040ccc788c9149622243d0877f090605a4a00951882070ffc167806100de227c01384cd0aea046417682ef0a2a1424267802d0042143c265838f017e0dfc05a807f0e3a292c51b810302961b64144860b28da0f7c85d891722060824233860287270dfc52542ef80c2133428784cb0b12163409788cb25210bb603085170a2a17ac4648889086624d2167c3ff00de018428b84cd099620f44208837274a10745c985eb0e46096c03e858904c612a413bc57f1515098e265962a840f3b5c69f887480df145c28484cd0996098c2d4856f0ae215343b7883700de081ca8890fa840f0bbc26784cd099604641c98207059e0bb41ea840b05ba16349038276859f046426684cb07ca0b3c14e858d089609de2a982770b8d0bb61778119071e0bb41cc85ea840f0bbc08c839304ae0084266802b09964f54ab582070b8d0e6608c844b02320bbc1c78061099a132c49a88cd0b1218c42e34393871e145c03084cf005a008401584cb05d61c6414e82e70b6e102c9ea85e712690bbe265951b0e463d8a037c4cd0ade20dc284851704c616a43b7854d005a008401384cb00de01fc144951b0e4655ac860911f08ce2ddc2d08b5280df13342b788370a12145c13185a90ede15c40308021005601f49ea82ef127a0e64225811900de17fc8618fb52222441c86e83050cba2bd2177c5a90ae213342b78837004200ac03e93d5047219ec17787190dce2e4a177c571099a15bc010802b00fa4f543238185106e142428b82630b521dbc2a682ef270a157c0308515099e132c90384d305c6233449a844b086a17fcc54811920ca0e4c7da964122210fee1fd885d14b6593a22bc22908ad18ce02b95ce8c630b9c12b82068bff0084a3485fe8b27232c901457f950e1d2c5404553899e132c2bf92070dad0f2626684cb0aa628fc1e48b690b2655ac5ac461b885a060230bcb0f15960d9c5824615978a2dd2309c9811d6d18365c38b3d06e62baa302c1ad27d10406013802b02025bca037c02d0042484c037828a883b133c26586db17d6268420e8bab240e1bdc574460396f62d4c30d8ab88bff06fc2b845fb8a2a143c23e863a8bd71c8c26987188bcf45746fd45c781ca2e2a2cec4cf09961b6c38186eb0dfa167457145b780fa58222d5c5af151116a626697968b3b481c5be459990420fec9e8885c84ff1664319827e8b33210c28b8509099e1dd43c386af04f61c82091c12300fd165e266884110e5154e1e48a3f2c5216a42cb4451899e132c22886d28a9b1334422856e87b72d343a58b4884ff09fc1ed446788ce098458c874b1639119e575874b15c5114628b8021004e143c01584cb0efe1a343d0420780c2238426784cb08a21d2c5bb8b15040e1b6c903854c88a3133c2658b19170a081c36d92070aa51006233936108010f6e26783da823f047c59743d790a2214c49a427784ae046413b84510e960f5a2bfc54d170a154e2a68b7d0dbe2dd2228cb7d16722e145ba84511631153635e86dd0dca2dda26bd98f21b909e638a827889a7133c2658ab2895316e42d18b58890f0f541f282ec879328fc1e485b10b562da21e4ca7f07922a22223c48714f6111c53c4487890e111c2cf8b42890f2d442d58b4088af121c22b8b510b6e2d62243ca7f1512167453d447d8a2a133428784cb0b121634097864088df20b44108b1a88af16942cf8b6888a31b7cc5e44478b32164c53f44458906567220ec9a117561bdc5bf429985325b32200c87122d10f5e5bc8b3316ee62f458a42a589da43ca13cc5170a12133c1eb883504f21dd43574119854a2c0408c8afc854b0a943a7874d16f10ffe2658bb287bb048c67f42c787fe0b1c8f1953687af133c5ee43cf88ee298a1e5c51929410a461ee829081d7120407543c98b52286a1dac189103d0ea639b8974874706f46b1439d80be664212fc8f304bd0d66022973a80c70d64031439b8aae18c21c8c53d0da10e2624091c687030624a2d436f875260da1b2c7b30735) (q (ReplayFast.packedGroup 6 0x1cdc8c945ffaee20fac0a997b08bfb07244c645fb86ae0bea2f5c6650faa1274b0589ef133229cc11145e78a8254a48c784568b8f4aac79c45b991621f9c3ba45b38f9219a46db45ab8a8211ba2d4c3132f9916860e4833526bd016e3d380a7334d0086010805a8b3b00846a1459780421d7a2bfc02126fd154e0108a308a9b0084c314131804204c2293c0211785146e0108cac8a2f008461d4515804257a2090c0210241143e01096888a1300848ca44db8042136a27ec02131690dbe010836e89ab008456244d38042507a267c0211ffd133601093c689970084a1844c380424a62254c0212311127e010925288fb0084a59446f804250fa233c021232d09f6010827c88af008428d402f804200ba228c1912095112e466867a888f10841a982fc88674294854441dad3641f21ffc32f2b090fee0108059049a0c648e2974115890bb601087db0e6214748ca82ed1a52200c36285f70d1d0fde01092ac87e31f94c1643ed83b232da1edc41925e90f562eb9202879f00848e2824d2e820d44aae8a3119190f269bd935687331f9c9d243938ab656ea1bfc85530190c9e193946886d3173ca4942ef8cae4262176c0210e62151428e8de726250b9644e93a680bb052c02e42cf8346109cb92421589de3caa109c1d90a6e06449fb42118426086410a821117450b1e42092f2857f170c52e42a7ab7213f4a8242a58042035c022817d2892082499c937e81ef03dc6e9859b1b9d03de2d985a11b9903c607b800501e10a86a3f9984851f51ec12042898e161eaa13fc02105420a9c017427980424c2cca188da84df365449e423b92a652c20b3c42703465bfc180411fb1e643bc15f82bb216d040e180843905f503a617d91c3279901be3dc911e80c312e449e402d816a434a013c3190eed008613783ff0996009c010802ba1ee139c8814021805a01bc01384cb00c22e4c3f085270fce03cc3f685170986008487990d321fa1964a89872713ce2794bbd895522e6416ccc28fe5015a3eac9f2959121710086016806f004e132c0308b930fc2149c3f380f30fda1eb401084e721aa4424393802b015a3f9ccc2833d12ce28b43c684d50c6658c4880402b805a0184037802717261f9c07987e109ce442439387ed21aa132c293820d0a2a130c266802b1f5a15f411d86550b122d749e08b5111864174493892b126219ec5ad8167095217842fe8a7b154205f403e938d01d2064c081861681cb1c9c6008752804f00b40308b930fce03cc3f087ed00de1eb44708021004e132c11d85fb0c8e09fc072807f05560b9416982df023e3b3487990d3217214ac2a5830713ce27b44f28955245a26ac51693e52ffa18ac7d58165815a3f9208fc7ad09ce435485d8307023e1f5c7f3411f9db60c8c3d680270a1e02b40fe8fad2fba02aa072c0610bf619c4498892b0c22083428a84cd0a1e132cab5807d07da047c26584cd2ad60184495892701ca2e345c58ae92c9e0fdc52f89b102ce411c2b788410ae22c6c5bb80e32ccd039603088e101ca05a40b24263adc65e8211dc02d00c2246c48a84cd099608ec5b485b5164a55ac544423b899a132c2d985a10b722d44ab58a7e82d320841fd406f80de139c131406f80de0ffc05980b9017e098c030823b0cea00b43d68021099a009c26590f921a63f947d587e70fc214b407990fd0d3a0c2419e82ab1e4a01fc2a585fb2ad605a2131c23b00de441428a850f00c219d493b802d064617ec48a88cb07924ae4420826308ae18f2131c02d00c224543f091090fce03cc3f690d5099e1334265858d07ca1b641ff871f017202cc1558fad0d3a3f9a11dc06f0476098c88184cd0996162401680610a2a142426590f30afa2d443248b250b6a44044908a7b0466182a131c4cb04c643cc2be9102847708ec037827909960a242be90f8851300b43d6806109961fb43f387e101e60ffc13f80b90166046c265857d1fca3eac051833d06123c9211dc06f04c608ec13cc4cb04ef139c87b4263805a018426684cb125608fc2c484a914f508ee26684cb0ca216245a84169922a2c92037c4cb2116139c846402d805a1334265806f02ce55ac0b48b4b0b7229e20b4c5ad0b55059e0b385ad0b2a2d620b3cb4b0b422d02037c06f005a018428b8509099624bc48b892302ce08ec1318b4d165a2d3c5a0846d10de09dc0b484510e0e2b5c36d876f168a0dcc1ed90fb09ce018447084cf09960f3c3ec9969161109de5a785170a1e132c3d08289168d098e2ca8b5b0a2e14241378b9304ee1c1c3b78b530e96098a13bcb5d0a2e143c3d08b550f0209fa0b3c06100de248c48b802d0a2e008426680270a1e132cab583ff04de01fc5c9816904f2295c17187a104c6663c13b85af169101be016806100de0f240b3890d08f901be01683c904de2e4c030885f00dd09be265810189e60a92037c851005a01bc03084cd09964ae408088cb0b12059e0b385a70b362d020b3cb510b2a2d0a08cc57d0c65040603788512572018428b85151272222420788690202018428484cd086609ba080c0611272103c434816707fe01f428b851500de214495c888904c60404383843302310406267871d02021ada13fc4cb313e43f2080c4330201059e23e802d088d03ae0ea877c805b132c037802d1da6139c76d406f8996469476b402d805a1334167857501c6) (ReplayFast.packedGroup 6 0xd7c43a87df09ce1cc42998057122a42ec01d890d12a645cc4ec945922ee23d40e483350a825dcc56887a50d7613642bd863d0a16175c2d548f5a8b2047427388f5213d2456273909d2196245483743c98a66015c1e443cf92a60f3a481c01909ce02fcc5243cf811e00ec85d42158d5a207200cc2150032658c1e7893e8b5716ac90193968bdb222c2f698428d8b240c63b4215879e252410a86c50fb623ca4a4c3cf127e248601f9904913f0cccb1946c5863e5b2208ec1d502390f3ec5683cf1292248444f88f309ce440c7f3852f0afa015c3a18aaf22063b6c39887db12ea26248128041029e06dc79d8d612216194c4c5905d0baa413445a842f103a480c362498b9fce440c5e985c9275656cc30f498992fe1b8482e497fa2062f4c9834975860658ca4a4c087018a248627398ad079e23c43a18aaf05d9227ec5683f7079d1b2e0c8930e8c2704c42c743cf89ce435447986cb0c2600642738edb079d184e3a192a90c2521369c3908c8d97248400c804111e61f6c39893e512a645cc44f917728b20cd474b81c91286053caf7884d2ee61b2c0128b0a909b139c48046cba2e651640e49177066a015c29989d90fb61cc42a087a528c21aec36588d509b229142bd884c9287021c062492fa11a4fec881492583e228ea490c01911e6248427387db0e621514a94804100b2127c1e7c3cf21752486059891709ce4f944a9895913e2265c846819706ae5dbc0e4969f0cce440c3a7910a922f139c880401989ce440427390d509ce248400c891729be254c8b99177066a00e402b80810e6213148e290bb060a1cec423905c924362b400c891729be254c8b784e71fce2484896905c924707e4881492189ce23cc059908d00b2537c4a989f10fb607e4881852f0b7e193cb85401989ce440400c8925042a248427392ab1246440cc87905c9247148447987db0e62139c2a085ab2a52115c2eb8922924b006449f89170172139c48f80570a664174c65908c923f00fc302491789ce4092333c49d0cce088a2fdc1a3075100f63268fc28033139c48b8925123e250c490892f09ce1314c59803d1ea6417486a8051010a033c15a8019129e01c409e80af2119006601e87310032091c18f85fa9287247c10a4941815a3f9a49fc4e71f59249648f821509ce2494497c4ef1e5d249629088f30fb61cc427385450a1254a42ee85df12473b5c9018602842b139c10a492189ce13bc79a491f89ce3f9c27380ad1f5920162a281c9014e2014310491791e6139cacc8fac922b00ec9fc490daf6a522c825490197a6417247ac05709ce4fec9a990708793072c1e448f389ce23c6276910491db42ec88587d124b923ae0cb938712b625644d5899711d3127496448e7832e64f246dc0d7005d231648894b4913f139c7f3489d92fe4e0a070c55b01c1226e33c82449133064479c4889866a577a442c3c1036a548243fc5190b4121eec0395cc90e7444c0cc902e90e306d468b83c1029e5e522c6c14f0b1921b60a7973890cf010c06b824d005d217e217880c90bb15b4a154851989e5c1421597668aa70cbcc23449787820124126873d062a4bdc2f495cb2b8a1084aae85532652320c090813102650af615e849706f920be197882e909b5d741f546d78a3a1f7436b43cf80860c641e74735803a55a2383c7350e0d1a362b28561141d09fe13f868c90970d5c3a748498e6e211a13cd1f304f21e82423c31d2b4121060598f789063406c82891b9217d05c62e18171000a5ed2417c7dd2b0120ae86e86e120ad209e7398fe92f6a537c7e896bf1f99209633187c91b6d208e0da82449043176c4c6481f9e665afc79c481b8afe0822374c6e9286d16361b489d7036e3cec0f5858c900b22fca3047ef836a17fa3ecd4ff2df11f5e0598fee8f3b227449a479b8cca065cb7a479792aa522a3c3c7c931351a6e34d826c8c47282c31193048f03254c3bec9f12e151dce3ea96ae8ecb150402b917313b20274a2c833503921e949ae93248ebf07249358f8e8ea313d4794474f8e622b3a3a6d2e52e591d2e182803b0faa198c6db473b8b8649240678419127d168602b917313b202742d094588e434dcca1c46c58d8a4f7a38cc8cd1ebd1c5e2df864b2bf656c2349c6932d0111560dc93e8849f1cc42d585410eee115c22a88b70bae093c14546dd8ce61b720e0c1c1008a28947a44715915e54bc6b04711837e0f0403e81108e0f176422b4703af124a92380c54331751bfe1b08d908dfb0cbcb5d46fb891a518237cc52309511bde39e95908deb010c12685e92e86008498446f18fce4ee2377c52122210fa688987c121ad0f8e1f483e3040249ea311c1c9117e188a376c5cf0dd7151426142ed8a8a1cc43ed952905d91ba67b484668dc3175437046e78baa119a372c737063a611a370c1b107511b7e2ea84c28d071a0c7ad46dd8a82173c93b851f08fa1cec0e08df929291b5e39893a2872b0e547e646d38a3e173c26146d19e66513479c46bd8e7a11f235bc56b0ada4b72357c2b306f91a7e18d99bc8d1f147c2e7854308ad1a2e18784272bad1a1e21395a105fe029ccab46859fb602d485846839fde02d486e45e78e7a150423785e68c8719ec6b446338a8254ac93b4631803a519230bc1c92edd18562e094468c1b010402c80d7005e094439b831d088e06a42ff46038a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c1d889232e3e157c0d498068b53248c05a90d5060a62821edc1f91f590f3e09181f901664232176c36b03f307e417694d313150bb60fc8019217107e609180ad07b616a409182ed03f2534c02c85450e9e4f94182895313e213cc8318583222e0fdc88783cf1096448a3a7d4d30bd702d4aa345a985da048c27994d30166424a1edc9e305d90f3e33287d511d50bb609183cf00320bb41fb90f5003202d4c478fab21a64f944ac8997032e0d5c00c8f1f0e9e072433390fe85db006409181f9079e623c7d58743130200b49f2895313e25dbc0e489b50fb60bb4505905b21ee43d445f85c30a525e121e7c0b302450dfe2f595b083f3048c0fc837f02461e9402c80b5079e534c2d48fb3222e443c86d93e5060a14a432c85bf12a60f6cb4845eb8f5a5c2a2d4c7a50e6216a42f58e99066a211a2f5c7a50b520adc3e98faf1f62199429485bf2b6227b44f289ab13e25c2c3ee8fb90bd61274b6b818506f60c0c44445a9a1b2435c7d485290cb216fc0cb803b01125bd44a983db8f5a1df21e7c7a500b202d400c84f321f21f6c7d590d321ee43d49f285290cb216fc3c0437f82461e940fc80b3311e534c05a908f212642047ce90910fa65c049f2412387b62484091422d8a7a16a4503412387b6048c1fb83ce824708b409183db138e0dfc82e81891f590f3e1bf90bb06fe3f9c09183db138e0dfc573905d1f5a440c86a9239060a0f3a410c6370f550f6e116837f02461cc41ed852101764cc486a8fe7220216f448f905d0396062ccb19859204a442c9bc92d50ccd0f6e1bf812329a64414116837f07b63eb47f3905d217644040e581970076522c4ac899713fa1984a04974c87b70dfc85d873106fe3eb4880822d0076522c4ad89ab133e5ad486a8305056e5b5c88587dd116263841ed826a845b0dfc116908c895f26544c9897d22e6541a1bfc123143612bc01f9905095e02ec09194d3045a0dfc279910f21b6199448f90631bfe1f54c2c91228b0714a432c973f0af649a2257c4af0246534c7f681230a7a20842658583095e048c41089c7045a2b9c7f08fd71fb63f447f587d300765f9a257c82107ee160c257852d024620844e394d309e64304cb8803b222e418cac18189001a4fda512c3051b6d20864108a1b0245280602088da9043048ca698a13024612bc512852d29a614f402f86650b06065c93484f3218200eca4596f512a61eb48b9916f140248744109062944b534c50994d30a7a28944e54a31a91659dc4a94a25832e13cc88b94410b2a515a500c1c90c6e54f419a94609363534c50945e789e6445a2c1c9e3024512be116812306ff534c1b8c4f32125048e091836b803243ca091c01902463f921a3ccdd19660dc46674123845a048c2908743130226dc3ed86030d4e1a842f3803f311e02ec00c90d327d2061429690f72c62658c87a836b2045048e11689b7018a1d0c4c087db0e620d1c189998105c60dfc9d9839f004a007c128847b2e42609c2148437095e2b443b897292db60fac9018a070b06048c31e49af9dce1dca1b5c56706d51ad60ca836a845b02e411643db848e0c74ac7422d8d6a26c4a69805f135e271c57383db2dca42ec7f38fad220a417488590d522062f4c3e882b7060a14dc9839473204a0cd40a7831d0dca08b4b3c49af8d6a3f9c35a89b129a61cc485d8fad220a3b6c8808ed7007626bc885865f017e435415b8305011623b44ad8335133e211cb50831d20ba0bec0c885c3048e0944abf951704ce45c42af8f73204926be35a8fad217600ec76b91011362145488180bf21aa0c1404594f112a6409450c8f7720b91ad635a8a1b13611ad64d88a0129a6017c57383db13965b9427990c121b6445c891803b135d0f6e45d81bd2dca271c36b87dd0cee12e4aa28939127a1ad435c88cf2a7e082c122417387b605ca033c1eb00cd28064d88a011437534caa44a19834601040a795ef033e49bc06b93d503ca07841dd9845215a2846bc783ea940328044d894d3017e284c50884f32182436c83193e50e9606444a991232472145488b4a11942613cc86090db0e9628448914a1389e6443a508c31d2a1e3492503c7df062666048e9929c940326c44f1d4d3139713cc7d949b1803243cc4db89b1003202fc7d58fe52172434c9f2895312aa279c1fb90f71da61d0c4c080a30faa43fc6b08185034a48e482d49b98a5a195c91c954c936f00648798019136b13cc87c49b1803243cc00c80bf13623eac3a189810fb63f9485c8ed321ea434c3a5830527ca43fc4a9895913fa26d40c281990322408c82d8041029e035caf794d5231a0784cc449b58cba26d482d85c3138a5cb491c957f2046222c87b85af029e63d433a8237174526d69a890f729e24dbcb5e9022936300648798019017e3eac3988fe521f242e487a90d30e9600ec1828e990fa643fc19a8db70fba514c32590f6935f194418287d51b6d268e3288db69343192c2df92e72b61262e27990c0829301241e081b50292547a4c4c049078206d495e951e92eb46e47ea47ff8ffe621a4a4c57f07d524fe99480dd005d245625c86788a2b1f744588d7c85d314541744903865e5bba47ac5c30322540a3d2c51d0baa14222efc5df309500663d28019017662b23d2c019299e24fc00c96b500321cc43ef97210652139c48187a5315e3f9a3d2c8f30032) (q (ReplayFast.packedGroup 6 0x1d8c49a838b0086017c92a876b0fba220408284c11266271c464824b2b760fac2c2839c820b220452a87310a7a1d8c49a838b020e248c021805f24aa1ab43ee832f016a0b5c08283c105965734ae283eb0b56052c099973904050416083892314aa24d425b9243016a220435688690086017c92a85210a1614f43ee86cf0ae229341ee852702b600a409388f702fa04240824a4d820e248c16b80433289220608386ad14aa248c43487310a7a1d8c49a838b0086017c92a876b0fba02fc25c9243047a16c413e976901ba35522d8c881097229242b88a4d3252295c2d88e1294af1f443ea910494ab24d4083892300be010c16d840d00fd16c62d88c06949b37bc6f84935820e248c021805f24aa1dac3b1850b0d5a14f43ee8a3f10d2293433c867b126a378c4e388c9119e15c4014824b2b76502c1f54a4d820e1ab451f88690ec61dac49e92431497211c524ca43221529066e88d6906da349a51fc1070bd2248a51dc73126621fe62eb87f8946b102c4814949946a15e41424281877209d414089488c7749e4285853d0c7616046aa4a37886e5672508cf57267e3ec208fc11f228e4282484c65b0c9a4272482c66f214a195c85146c5920a1b14652890718e91b1648486c4940f44043269102920b3254649890518e50dd61ba910a938f232446795bb27fe00bc06e8559142103e607c865921d12656ac881c692473cdc1fb48fd8262137a47bc1c7086a5fe21c9c53d00be1f74021936d005e0e4c08b40e189a6038408b48eb80864aba472c53d00be1f74021807f24d209cc0989768889724f422589348e3314f402f87dd26da1c6244fc31905091bce3798c32909759d401748479ada211c70c89051ba9211e47f88fd11ee374a3cac8e511fa375a1bac3752245191629e85810bae13943ca86448bb31764bbf47dd90ae5c8a3cec79d274e24d237dc93d11924e9a170c2e124d1122612683190515100e24684890f4d00f67dd803d1f790d2e3ef853d0696100c37d928e8f4b5c0c0be4133a15a04ca033d2bd00cd1df6466867512750b2e0248023005203541658283077a0fac1a4933a8807041c192840305ae03021bac4f71ebd097e6ed83751bb2097c47b8de085ab0b549ff827c88071f7c1a584028b5755e4ae192188867035c02494af0229100ea308481073d0a6ea678106823f453c21941078032041c08f90f28247118422f84032029047e08f8521022e14f439881230fb61b246fe91f330b20a6c9b841238246041c7a9812309f2664a083c123020e00647a88125020f047c2d587310a7a0ccca34889f0036007c0838c348e9f22dc40e45ab8e8626043be811f06661d3c29087310a82115c2eb87db2a5216aa3bec123003213d47a8812309ea3d54091811f0efa13d4c2c8f6f32c63d247af87d51eae14a4ad889e513e21e9479f8455015e006c934857b2d8e3cb40ec85c68f4b1f54ad889e712fa3ccca2685c68f2f4aac82d477d8a7a6164503474f82463cda36bc66921c10f6e02297c7247d0dae02281a7247d047e08f836b02461b5c1ed80c28e335c0c08b43dba3360f6a36bd01707b515260da94ea8a1301949d880c887ef61cc7a943db823e048c7a9811f30e508b61ed956c823f048c00c84f51ea2048c11680c3023e14741fb422d845a047a1fbd56d0a1201941edc39b260908b61fb822c86ff581c102411f824613d47a28123023e0bb627a8f54823f13cc27a811f07b60bb429e81230a923cb436b864b0b7e3d643648f491bfa22fc1bf46d78a7a3d643648f571e9237f43a587188a9313d4176812323363d621bfc52927ca254c4f886d6823f0f6c176811f09ea13cc8a98123007615242df864b0a5201947a793e512a625544f889e706fd15262df864b0a52509405b87a51e861e5c501411f85da048c3be811f0a92334c8a98f748a9314f43ef834d284a5184947874f1ee9047e3be82ed07b6048c423884b19a60d5c3318123251e4c34064822703c60bac08f915120f61f740c88549186d212e17683db0efa211c0918cd31095222631b84e490970bb41ed877d108e0d5c091928f261a0324117822703c60bac08f907b032230c2423d425016e211c332866321565c7485748478a7a0d343ef9461251e072405b94250e9e00ec855948b032e25644cb92e88efb0f6c17681230db613dc3be82eb0cba334c7a682b71d320cd494780c9045e089c0f18c3103223cf23bec77d1ead2016281861c8f4b1f7c1a68805251d1e062bd861c8efb14f439887df069a4a3c3d3874f8c6e55b236bc61d0b5315ec9b843db89ea048c79443cf8a5a45cc4f88ce52a790bb6091801903f313d47a84123824602b41ed85a905da048c1fb87a5079e534c0fc80b520ba440c86a90bb220a06240e7803b060a0adc047895b12a626ac4cf916f2dae5064885801326d21b5a2d4c1f921760f6c1e7874f0b52083417694d303f2048c182877d220244144268781056e256c88189ab2dae212c88547818c220104182803b041a065c48697150c9e256c4a989592afe267c8b789970abe4174882941b07020adc00994348efb0f6c3a7830500760f3c2d4820d03f20424047895725c2417481280cf25c644023a7c1f9024602d486a45a987b60f3c17694d303f2048c02c80b52202435485d9105032e00ec18282b7011e256c4ac899f13fa16a48128a01048e) (ReplayFast.packedGroup 6 0x56e4b5f8f328ae7238400c8329030a56ac027945f01360cd40e4839f055609a409a889a8ab73ac485e8fa51e8a56e4c76901b2d7e414228bc0192b5623841af8875004e1ef488d91131fe23d747db8efd218a00dc027821320ce068cb5f96c510e62f0228ad1011f5a3b6c0cc8191204a5afc82e43259e8a3ca47aa8f3900765ed2013d4f5004e006419285150086567418c91c5090665e421e92ae8a2b0c9406144e9834661920bfc1a302fd0e160198f52864b009c8e28737049a0c942b98385255e1fec14244dd9dc63974adc8e86896744143db910886eb41140c890088533198c32b910c804f0ffc013427d8a3a14642e985d12b761dba11bc73706321dd2084c44532f1041e46e88d707a2200443240278032041c01382992389009e083832f004e04247b0413382665672083d69d004e006446e810704be2922083c32f1ec21dc435685e910c9009ea7a832f2db6137419797292db6119c19787710d5a1a94b6d8019004e041c52784b1094e4ffc9218679018608f42d8915704fa5a1cbb44107865e1dc43568863248619e45254027865e1dc43568019096a02fcc2688dd10c6097c1ba4019846e041c00c80272d36299a1e4c18b0791116ec68885087f7133c1fd444991f61662129d8d304a50d2e409834a82630eac0984425a346252220bc8ff0f290fe628e8c2e858f215c163416991de05a20a3c3f9028d0a4629d82908707147c377429987060a621eec7b50c550ede29a8cf886cb14ac1b243afaa5e4b3a1c9c0831abd0dbe024892884a7070c129435b875e320a1a5c809323507deb9381f6869308dc9df42dd9cbe167216dc7bf18710b2e041880e85370b7c021951922e20312146ccf70dfe3452127c24f2b7509cec47909a84e31fe422b424f80860b6c139893f2ed108de01389b6826710c49574131910e156c40e4117936a43ca013c107004e045c83f853d0d9237f443c87db0e6247cca9486a90d9e04c414888cd051a1c6c9dc8833281e31fc40e41318fb614f439886c923e637f4a9486a9261a1b3ca5a88c514ca244cbd186fb05ba0a342c28624822f009c3ed83ff020d009e083892300864db4013405b8ca24362013c53d1246017c3ee810700b61474367873111464cc42e985d12b76009a070d5ff0c39016e08386cf0a7a1cc419789230086017c3ee805b105e5cbc07082710d02045c51a813105ae1304240847f071608dc64f86450e9d04c61978731050a1bf49db8449086215c4b7e85d92842565a08bc107105e1a04021832f2e5e14f402f87dd0d9e045c46a8237026220742c0961a82630cbc1e188b708b6121464f4117820e20bc340811705b6010c197972f053e14f402f87dd0d9e0fac2c38291026622dc4528131103904ceb7e99410ee1045e0838043065e5cbc14f853d00be1f744818133049e14f402f87dd018a4b2c08b424f865e5cbc290824f27d504ce08380432e5e1f7c05d949d026509c608389230a7a017cb9942378e62229421285d8822f0fac082c58709bd0386083892300b6010c197972f0a7a017c3ee80e1022e129cbb4810500be010c13888fc822f041c36789230a7a017c3ee805b01c208dc4388116846f010c197972f034608dc1e182712e060dbc21181e502fd08de0d18043065e5cbc145846308b200a445b84230f4a0784bb4411781c2041c49180430a7a017c0828271191e00ba082c1071246010c02d848881c3041c491804324b2016e491805b046e0414083892300b60cbcc78853d0e62045c07082d705b609cc5b584c1090211fc3d5835b018a017c28b84de823f047c482890930ea427a08ec11d30b63f62140c27b1fd642440e5906084f704747eb81cf1fa109d66718ce111c6337a08bc05b1246045c070417d914a109422d4117820e09cc08b8107065e0a02070c107065e248c02d810531e2468c070413181ba44da070c1070d9e1ab402187190bd20cbcc78867d00be05f41e0827501c204c42b8852714650416491805b020a08de0838e5f0a7a017c3ee8a3a822f22941c9410580b6248c082829b020e0cbc139827b05961d8408b823708c10b2e1978731146e1dd214dc107065e042627488ea820b041c197805b31e219e40828e5f02110416083832f00b6248c3b08105050309ec139845b022f045c4438392820b041c197805b31e2248c356810510ca010c02f86cf0d5a1c640be83c10ae2134c0709233029a28ca0bec32f255d055629e805f0fba0e448b8807e8213041c197805b124614f402f87dd0e621dd445295bb00b6248c29e805f0ed104168d1810880b7041c356853d1246017c3ee80430e62142c3b1876b24aa041402d815515a21a04466877f02fa21a4225838b076e23920bec92300b6041c3b1876b0086017c92a81550d020f44259844b082a23920aac32f0486055413d8c0a82ab017c0218d5282130b6c1dc84b102aa105a02dc923020a1dac3b181070d5a14f43988109147e21a402d838b0536491c260405b820e010c02f92550ec61484285853d0fba0cbc09987630a42142c29e81070e62031402d88d32b761604bc781fd0c7904ce29e805f0fba041c16b839f06960d242c3879f05210426021805f24aa142c29e87dd0a2a249431d91a311a656ec2c0978f0c7a45c414081eb2ed20fac2588416820b24d408289150cf5041608386ad14aa248c43487310a7a))) (q (ReplayFast.packedGroup 6 0x23043224157807a238433e81070cb601ec00c832904f6055c460910882af23843228e17091e47bcb28884702ae0e7a13dc329007a238433e81070cb601ec00c91092202230429a827b0a42658c4d39025032a35d464c81ad20b909ee00c91090a6a2304259910111c219f432d8fad032e613446e8c992fde42ec01d827b2e2610d422184171c3909ee7d685bf1fce0754b61948a820f01ec01e908c80f700f44708019020e1f541e3807b007a23841a5827a87bf5c9c785427b820e09ec03d85210faa195c01e88e1003219f45b18b6532c60ccc2948657222640bc2df8773032a21621d2d97b11ae220c22b427b84f6230401e807b020e1f5432b88e1003219fc1d243b793da0edc4f243a58a4223841ef427b807a07de00c909680f700f4083835f0faa0e9400c807b018a139c28e809103ee09ec27387d50a52195c6cf95af13da074c4fb90b91216222c11b41f789ce14743ea85290cae3edc87e8efd1b3e14fcad790c513ce27bc4aa899924765d2481790670baa06ac0fb8c3d08ad01ee03d988f0faa195c232909680f7195c7ce8fd7212e01ec19e8f2531d10e9608387d506be14a432b803d11c2006433e80c507c256bc1d289e7118203244aa8fb722263bf46cf94df218a0fec817446583a663a21f0d88f0faa14a4847909703a61dca1a5c67f06950f1e460867f074b195c470864c84f714a432b827b1f55041e6ab8106869714744964107820e00f447080190cfa0f1c1a5865711c20e947d490df0a4223041efce170666269a1d2c65711c20e940588fb6874b2304326434b8cae024447083a51182385c42988dd2742235cb28848d1002204466e82812ff200a41a543c7807a041c00c83c70f7a3edc05890de878f1ef41d2c5290cae3fc47db9113212e437c0ea80bb1eba4b4c4b2899722f20a56cb1902e84f7152c0e9c53f00ca2304294865713ca1bfcadb89f1066a1aec947950d09c905f63739066820f355c32b803d11c2006433e855b11821ef470b864511ba4e8445588d723de59441f083df08ca12346e188471026204470a8d9719ba0e94083817d251e623c2c886d90936074c0e78e071c22594c42782952e7905f632b87bd1182385c2468cdd10a6021c04880c52e2e09ec408880107a25fe406b8329078e05f22adc55b0032437c05a859c8ab700f400c855b0a52425c7f891132b6207540cb8e388ab700f43e78019212e3fc486f91132242139c0ea8329032e43f49be8f5d05c60a640008031280e04d4ca24299832e1d6c518888b2db500f66ab803d22060a6401e8ee90a2f1d0c4c085de853300f4881803d053202bc7d88299015e00f400c911b221a41844af819113ce25540598a10864b0644b7a403d9aae1cc438d855b064a0a6405788e1007a1efc46085168e63156c8808a070ab63b6c3a18aaf0e62177c0c8905c8e630c9438d87bf11820a6447080190e6e0c7422388dd195208e470b451780321cdc18e844711ba145a38dc55b053202dc86a46ff8a7e01943de86570a6a23044f689e52b6e28b44f886bb2656139428187808ab7355c47080190ab62374b2896a08ab7156c192464d8c8a385c24791ef0ef2211a192c019064a4422052c049238a09344bc9577014a115601780d92b750c9619287d50a52195c14c8019015e11546cf8fb688ab006414c83250cae14a43ea90c5065e1154b64911288ab02bc7db854b13ce255422a80b31eb91156c7695bd20cd0c9614c8019016e437a14cc29922060a64192875f0e361cc46ab87bf1182193419a8c35003e1152326c8e1003253d4199996303721bfc05c96610c9a36747b290cb235e0ad4cbc8d3c8ebf1c6c398829911c21d0c5578fad1fce009c19e90bb27ca3b6c3a18aaf12a645cc9ec85df20b91cc614c832521a91c6e14c86ef8032442214ccd570dde3fac38d801905321bbc88d852b221a1dcc4f2917326ca02e47ab471b864a4364377cd570ddd1c6627a8f2c8dfb08bc99146ef8dde23043de8657053223843a18981004e0c9400c86fd0dff148419986ff134e385c6bd824306c6377237fc5210666658c0dc89a71c2e35ec6ce8243235e3774cbc836d1a791bf61928fe1064a0a6437787bd0cae435cad889e513e253e437dd2ab20ad1bbe14c80190172167214ccd5705311ba63ea86cf8cd218aa322ce171156374231dc33d0cae14a43de8d9f0a9627948b9945527b21d7a1dbca2d13e20eda315c03b144917663318d9e853323843a18981004e0c9400c82992b5616c43de854b13ce25542ec90d91f624f9485f45d98532006419288e10e86260401385b10f7a56ac460831d0bb206d4b3085168bb31d0c4c0988d09ba177c03b85d92dea26e47bc45df863a1cdc2b998508bb301dcb7a8f8e8b63437c7db8ff122261d2c8624325817a0c922ccc3130dd10c9600c85990649167627a8f5c8b33238445d9721037a0ca425a972b32f64ee412f45859eba13dc8904325817e0c922b9c1a307511456ad994f88753177c1d44325864a44047d68f53140e440c7f385bf070a013c10983290a2a1cdc82e950f294e4e2a192c4b50649156e3de88e10cae230428bc6791c2d0c9600c95ab0532145c2a589e522e60c947948f791f625594b3989bd1f1d0c9600c88e106be21d401382992b56145c2a589e712aa27948b9855b13d2254401d96f5104e15cc7aa83251c86) (q (ReplayFast.packedGroup 6 0x1e40bcc10b1ea501e60bc80790f9a002c294855b1f5e192c2df95b113ce2794916899b0c6a3e94183876f1ef20e4c7db94d30a7a1cf40b08fb32a960f3c15b80071c1a1d640ec80c50762090c11c888b1f1e1e06213845c8edf1f347d795b113ca27c42df864b00be14a429f970b1f6e54043db8e9c8c6b1f347d795b113ca16fc32585290c6a3de41c98fb70a7a1cf41e781d92b223e3a31ac7cd1f5e192c059928d1f6e1c9c33d8b6516c61f622bfcafb15f263aa2adc17900f21f3400585290ab615fc38d90bc8aff0c2404087cd0a52192c2df95b12d2256e46cf8d8113ce41f480d8ead00122554c75808d218a064450c90508ab7017c3e685290ab615fc0598fe9226e19440518d8113ca000401c9173204e4eac06b905e8aff1f34294908f335656bc6c089e7000a00e44be97c5204e219c82f455b861202043e685290c9616fcad896912b7236044f3800900062554c758725011a06442ad80c50afe40bc43690668aff14f4a94857f1e4a0cd46ad457f9f9a39bc24b455b81664a3484b417982f201e400580c30f9a14a42ad8fa51f5e3ca418382b50c9656c44f689e5135627c41bb83350dfd156e29483818ca21f346cf8d8100663d120bcc0c300f21d4400580790a5205e47aa80331b3105e604085290c9616fc6c08009006663ac9468f5c80f31dbc00583810a463eb488090bb0b7e4f944a9917300f23f9c29b83931eee442482e94d30e7a4cc488287c702ae49740078247066a24bc0bc816680f33eb485d93e512a616fc29f807929a6540474e91090af61aec2ad80b30c9e423203cd0bb1f5a058488287810f8e055c3d7947724ba091c8848725066a5dbc31a9331016601e40bc857f0409186630c83928f6f1aec2bd855a87031dbc00580431f5a440418487b7211a2134327857712a625642af916f132e0e043e7902487035c141e0838120b91f3ea788fac8f6f3eb4184804300be02cc7f3824d0f6e254ca6f808d204a064446d905c8f6f3eb4126805f1eee41745008779a9e240923b7c00b0ede03243cf8fad22023d4c3bc90bb01020e14ac6853f00ca0ad44a9864922a64424cc68727234250bc19a95b516c91e7e175879582c21e0688290bb0f8e178a3b7c0c907ee002c3b787799f5a44047a98fe7070a56342df853712a645cc1c992a3327644223b7c00b1f5a4404a78902500920f040da84b32ad905fe21381a302fe05ec288876ba46654023b4c82d040d000e00180090fb118668d5861928a91d862d1861c8ebf19ec5b18b652a291d6e15b8697326909ae15b8697001e000413547318066360238dc6511b3d1bfeab6979f251d1b9ea85888b075d1b666cf898a873b017c2aa8551073a00ba0c6c13d0319196e96e93f28c9b22741c344b3a46612cc08a464588324d22030c67711660182243c4870409178e34b9554823b58b408e8203196d1646a7890388aef16fc473455b8a6a27c44f9861f26b65b2a259d17d0219126e19a81c902cd11e669a96dc86e733b411e83731a9509de51693408017440c00585e682ef05dc958415786120adca55400ba1b24464881800b08f2440c24d815704ee534c7d88feb07c2446a24dd103001602cc0ab44798172055a21bd377309215da1f0c69d05560cf41848a1f0d221c7435d97a1145228bc4aa896924990f7632e833d2c850f364f683e113c900ae32e862a8017436488c9091220600ac0058437079a031ca6983dd2c5e42fa1eed11b0cd60f72232c3033379002e88c8437018e440c1e6843700161192206c33d2f410f7618395a313ce27b44f2922d135628b47f58ee507ba5ff2005d4d3007e1f3433d8df32236002c85f82df328a11e41818a41081a5d6c126852688f31f3418b8d6880171f345b28b6331d60c1c6b4809319263fac8868ee50bc6002a232d88f09ce44cc89a8ff70f9a113e53092ab20d910de1e69103015a055a21ad2ab20c10f3686c911922060f34062441792a60f8600589ab145a0f721e6d0910192139c87b853f0f9a534ca8095ab09ce43dc919866b226e06b21e3c03b0cd628921bac66b1b3d0a4e18487b50e4e0cf429c8a1f0d3a462c8d5923d28aa57cc3c682932b4a014c23c83cc86d7093426d434b8a7a012c2614297a8aa09ee4b482ca84a70644625411f823e0dd47c4411f99ea3f240c78f9680f701ec88188e1007a02941a58253014a047c03d803d11c2006433e911b0f7a19bc290833321b212746e887370eea113c21b952527d1029603d80a5220506b67d890d91b3e42fa052cd57007a047c129866f003201ec88d87bd018a14ac0488fb11dd2443486c98b91b3e40a405290be82af13d47ab411f9aae01ec01e88e10032047c33e815704a6440c195827b06d6446c88690290f7a06540d68c9284f7658c19585212b56446c88690610f7a0a5c04285c316ca33ac4f3824082af01ec881801900f600f4470811f0cfa055c129911b0f7a14ac7d8910d3172065c81481a91925094e01e807b2121055e00c803d00f64244881911b0f7a3ec48869061032e29841478feb006602d47ab4107835e1754b749241018e46ec054851a80f7055c083807b007a0064470867f04f5055e0ab81070cb601ec01e88e1003244244608019221214d476d832904a640946ba905d0cfe61da0abc03d11c219f4083807b0032055c13dc65b11c2435488487bf093a) (ReplayFast.packedGroup 6 0x2c885807906d60fdc05c8fad061219dc1b994d3331a04621b9c2df01723eb4126804306123b5c76d90f30c2615f42ce998f062a17a46ad837306aa54622cec67702330c5408c43f7a2160fdc882459b8b3e32221fbc67709da43cc02f955b116612e40308d9b062a274c49c812d24d24e821b5c00b00f202e47d68ed51db242ec9f2895b12a626ac5169173052644241b194d321e6015ca2c93ab039249ac82e4363a176442c33b910502c21f1c34b85e31c1a01f42da8c0e8217196408542798a7a1b2439e827885db0c6cb1642a1aeaa15b4bad824d062a125c32d420990721e020d5d7df074505fe2ea80490356512440d417785be651208ed1b728925dc410440938126047208ccd690b6a166c2d38bd11aca45f46ae4079801601e4ab89111220e192c29484e721f604647f7853f02ee42540bf911f015a534ca808fb5224a3a740cb87c12dea367c018836b218505fe279910682ef441c3eb811989ce43ec888864b0a5216fc08c909503aa042c89294d30a7a447c3e9854b13ca1874c9c411989ce43ec888864b09e6447ca6991250f820cf4c748df513ca41948b99455039205fa085c2a131d10386000918a80f3002c03c810b01c2046484787cd2b5e27948b989e712fa139c87a852902ee011c12682ed1fd2019498c802f2226032c39392ab20be073cbbd941b15760614053870285db66140ea91132c26027a0bbd08f0f9a56bc4f289f122e6139c87a99ab0a5242f418381771eaa5a147f4806525560c6c82f8afb15f21724a8a970b222505de8478177015a3fa20bbd0bd2b5e27948b989e71336139c87a99853292444c007800129a6443c6fb9302823302e417640e1821601e400580e1023205dc3e695b113ce25f44f28047049a031c98c836300ca00bc06586252556425cbc3906686c7139c3e68529311e43f439392ab20b6073c3c74177815a139c3e68177311e0b167f28a610f2d05de3e695b113ce25f489b80cb02ee3f5c95582812b2a3f420bbc7cd2b6227942df864b0a521cc439e853d079e07540bb426b89ce045a08cc0e10016042c03c80b9015e1f34ad889e5062e45cc325811900222d9457d8243166e0d8c6f2871882331c6412683170f9a56c44f291730b7e2b1c39282fb066a37d46f2804f0b8d0386005810b0f9a01e41fb826b2b62279416280e1023218940bc859c8c4b16fc32587cd0ebd046627381f881c304643e695b113ca27c48b989ed135616fc32585290c86038439842c58f9a09ac32582eb058a63cc33d8d2684d709ac05687cd2b6227942df864b0a520464a6987310b0a3f6c18386248e631f341c9909714c2188695590668c3b1c941e7426b815a05843e6826b1fb6554c183873084d71f34ad889e7133627940b085bf0c9614a41c9811904d61cf429e83cf03aa19eccb68e0c84d71f3484b90c522426524183826a858b0bac0b082c487ef002c2df810b0c961f3403c95b113da26ac1fb80b90c3a188405786438f9a3cb47ed8307056a0ddc19a933d1fe2189618d857e8c43139c0578fe48c3b0bac0b082c531e634bc057955282cb05942c2c0ad29a63fc21fbc10b09ce01e405c8a6700161f34ad889e50b7e14a41c989f122e60fdc2ce80e18b7e192c294873d265e1b2429e83350f42379445f804d01c10fde3e695b113ca16fc294839322e6192c175858502c21cf47b0853d058a63cc0278d2f1a4e2b8404e8ac7066a1d1c3d38347122234ea1a3c4f722450b167a285e31eb1068629e978282ef4aac959904b066a37d208cd88f09ce1f3418d92ab040604647ee8fd3060e073c65b411989ce1f3453081d520a60c1c65b410b80f2002c880810b023202bc846804726320c5c1269109331a068426290f300ca00bc955905d039e2aec053817683431c9c29a92ab20ba062cbd794e5058a27e481284192e9e5a0a08cc10b02323d4c03c800b21761e7c0579101211a193c18384ef21e605e4cc6831b0c8505e639e8357265d042e08c80c7001601e408c81791fce3d4c880804f0a6e020c2df83f7021619240d09109331a1c9c9b2896113822d9411792ab12022aea0d0d819062e3f9c29b8ed71db64adc39e86c90a7a0cd41aa87a1013a22fc4b28a050c4218740e48bd30af6417427286250342008c1df87a482f31e7c7f38f532202013c85d8307056a308c884873d0a6e16fc0bc86c90a7a4cbc3d08335117e02744b28a0526e215ec324861c823301e4005811901722504880908d0c9e16fc04c853703aa0cb4955905d0406062c2578223091e19ec1a34119a20216fc85d8307017242343db811921e6534c0569109331a3f9c29a8727330a020c4b089c106362bea08cd1011282046484647b7a1760c1c88281610f8e1a5c398c31b1ae5156e691975b092e14349f94079801601e42ad87b7312614a427390f51ea2192c39847b78ab601e400598930edf1f34294830909ce43d432595b12d2256e46cf8d8113ce623c81190b9006225540a783c1033e18d6046819120b509ee13d923c8ab7156c03c800b22023eb418490f30c6a3f9c02b876f125e45d4426476f9f5a43cc31a8fe706121dbc85d93e50936254a3b7d0f30936254ca6f808d204a06440a7876e893702048b98f772cf645dca2c905d0e4a126a3b7d73920b918d629785bf0612020402c80b3211a2134327895313e25e4cb8591088ab7)))) (q (q (ReplayFast.packedGroup 6 0x9e400b90e11f5221d40258677097222cc49c83d704120184aad811b0166017c41b81bd033a0d1e4e984de833b01040a78245091a0674a35812f2a010676b1c8869033e48c202dc1992695012e02d80b30095016e86b94f1203d012e294811b21ae3f8402d85bf0096415caa181911c7213cc86d819d2b61012e0da814f008221d4436926f009628640cf991732aa437ccc784390afd09e600b90d48413141c28883a282f3534c86d411989ea3d2203cc85509c5012e06b8041029e5ae49374017801601e400b9127220e0464025909525564194b188045007e40b4a0a8f5a8233441c2948fb509ce43ec08c90950cb205e483284f503123d6c0f6960482f3425432c8529212a3ed427390fb24d65c1c0e4902d00ea00e49e996f5027a1f043e980931eb5046688384e721f604643e087d3224a447ca6981790185046688381192ae2556c0308837116619dc25c8939037a3ed427390fb04120c0c182812d08c6430c9d083b90b890826059906511663ed42738fef27ba40b46cd859d0415046603084b9037a19dc45985d52da21434ac8811883db1f043e98093a24a534c88f401780f2002c049801703da082413c90991ebe58c4955804520d2505481842798f9a4aac13c95af13ce25f41a387cd2b5e2794459962f2c620c6c02281590286304c5e88a850e920c1cbbd9050868f3ce4a26960f1e6509e627a8f3e841301e4049801703da031c84692ab20ba58bc85d8307038a58c418d801f008a4bfc812998d030e312a0f6c017015e07b403c80170376147c04984e72c5e012c7af8ff321fe431c1838208809719dc45984b91272147c1d181bb0636012c9d0952684134a948638347056a09e4611912883db01e400b80930016442c0578fe71ea607b482e956512ca28144b189510b92013c29b86772c5e22cc25c90bb127200dc15a88bf00e216d43b041ed8a3e17541d140178126005c06440a78d763a7200bc0170016024c03c8209014e13d47af40a78ea222cc33b84b9127254bc030955b106e17e40de8381274204b422e831500d620e420482450ad607b40539880870314a49468380870b2d94c7542098126030a0d5c9ab145a45cc14940178126002c03c910b0192030c7a98fad06124a044a98081002e06ac82e85c9251a0c541f641ab8cee06ac06140178cee030c7a98fad06124a044ad899f12a60e1404090bb0f3e0ad4104905d0b9206f445984b9127213bc879817922124e8429a872708ba26fc1d8801704cd0fb6884998d0a6a1c9c57d89be841319dc0d5ca2703c65e7403097d7082a4702049c20900f258bc1048093001614a427381ab01221944a8989e712fa03141b983ed0a5e3e3c7ce944d082e3e02297c4e706e614a4a8989e712aa0244184808d08ea105e1e080590086093418a85e9005e5714bc643ed89ce0dcc04886f486e75c9c76941ab8166082400580930a5201e40d586512a2627948b983731ef23e3c9ec8335067a356c7db43738f9a0c2418a8d690cee08bc83483ed1fe506ae1048093001614a403c886d0ca2544c4f3895503560dac7dc8e5d09720c54161436b861251d20d5c5d5035640c20aad76902a9082610480ad0412024c03c800b0f9a14a427380b306e60dac32c95af13ce27944aa89f1082e3eac7c788772e7d105e3e68d9f29fa41421b5c7cd0a5219441b543738166175427387cd0a525374b12988d06e619646c08fab0a7e1daa1b9c5d5084e49ac0d8909906d622cc32397ed0a1a029c3ae436b9f3a367c83e4209841200fcb1880788413024c03c800b018a139c3e6852906d6082410590c71f7241a47f9912927ca17241c98952841706f429486772ab622cc25c8939274211740358245091a082c46f85d30746141ca80852f1f5508261b5845b0a52617c1048eff218e3ee47f9912927ca105ca74436b89ce1f341b9836b0b3b06f433b955b116612e403085f9106e54bc49c88cf08ca48c42ce8fab0b8b534c434459d8a5221a4a69852f8e3642e2232c2450d7201cc8b8807d24c1116e18383091f490dce104836b89ce43fca698a42841317540de88b30972018408cd4dd0411024e0498fe7015a0464021800b00f2024c7f380b3211a01647d6928d2212663429a872706d641740c494fd12a645bc9b1971886d70c2476d81b102fe40940c98315189505fe06b97cb08b504660498fe7015a42ec183800b00f2024c7f380b3211a3b5476c85e11f5a02049f2895b12a6288c516817f0232534c884998d1d3a14d439391812a161aec34c86950f12230cb4084c72f9d046685d8fad27ca256c511910502321f1c34b958a833b534ccc7417fa1763eb4005807901263f9c05993e512a627c44ad8a23211a016476a8ed90bc243cc297817f221219542be862282ff131404083072f2606748c0950b0b8a282208cd0bb1f5a4f944a989f112b626ac1838059220a05843e38697056e178c3d7947706fa01f48848503181e0874b85409380f2002c08c836b008605fc87983f708ca024c3e38373331d0fde04c80c482ff42340ea945912c22554b17817e8127147c04c8093254905fe84680991f5a48eca7e902520ba09340bf928886d742340ea853721760dac34f83071daa3b647d693e529d2254c4d58a2d22e624bc149800f2212055c1b9d4d322090dae85d908d03aa43cca2c896112aa52c434f8fac8233) (q (ReplayFast.packedGroup 6 0x12340d6823b046e09e402f853b04f6442434e82ab258233d416690352ab60d1c03042cd8082053cca2427b89720c2433a808d12b6288c516827b221109e629d80b304f23ff420a84b90f6a02cc73b8e7b061219d4308820d011a256c4a9895712b2288c8b792e12a1646044458895111e24e449e82cd1faa170c1698fcf0072159c0679383268a545c07a80ef08e20fcc2cf813903be277c4c789b3139e1a541d942d3829e06d41228ba9192618dc2cd42cd8bc246e40d194f728860b3213cc27903320644960900320ea01040a7869d0556651213cc4b9061219d4046895b144628b4960827904f7542cbff91aa84f30c24046895725c212e433a90750b8609e481e80390ace542213ccf1500be14ec3ee8309029e06d412281c903d607c4ae0946b0196004c8a5888502ae433a11bc0b3046e4b047f384b9061219d413c818519ea09ec4598939117e40940a796450392442429c91ab145a53a213dd13f04f644aa13cc4b9061219d404682d304f609e489f81c90b9e0824aad81bd2c8a484431e448d81663f9a1c2c95322e60d8a169c95322e6256c51689ab05a508de0598385046e10560cc819112ea3f3a1c2c4b90cea08dc0c892c120ea09ec83542378cea02cc9608309011a12e420a8385046e07240a7882286c7442417690f285a744c47808f05052508ee883823b035a0b4ca6981ad0cea18cc8808ed706c6275cbd481eb02ab010c0aa42d386124d4446686750c6602cc25c98f511663c3c8958ff90a660b4c39e8cf50b4240d44a984972962432a21cc0410b1908ee0d688cd0cea08eca6984b90efa63d4a6888ad10d2441c2f487948477441c9a886750c660c2425c98f5111610e411d906b0b860644046895913fa1b2c2f9855f0ace40cc0a781b52f162e5221cc30926a202cc7ea81910b8639e425c98f51116233433a86330a821cf4a29877f06aa10e42f989ff12ba4d540f08fcf092e3f7a21cce790abe159c3f78fce84770c249a888cd0cea14cc1698cf503223a4c801873d092e168411d905485a7233433a853304f202340e4895310fe28f213dc33d0e4e1ed402b923d2ae6258445f922d1a9224e211bc27b046e537c4a9917305a610564ad8a2d1446254c040950b111624e445f91ab1fea2adc7ea4237807202048a691311ffa41d4184808f098a14cc2e182372e1a254a13dd003207a40cc7e7903b0b86131413d4409a9be254c8b9916f270641d4a2a8fd4870b44c413c8ffc85a73fec91e912e846f4d544a99173007202048988ffd20ea131402b94970e7506b605c81ac83c300ecb3841ad835a3ea41c281ad001600643a18237130207847dc8e5d1f6e3ec46b08185036e06947c08f8f019e02ccb468f7883c306b40058019046e0e147db8fb11f5e1f0432881e10ae2647c6f68faf134208bc67e807683c33ec4059814f00821f0472e8f7909ce0cf47d58df5328a3e3c16981e0870b06b44e5823684fb22bcb684237835a3eb2105d69b217106b6059800b0e8608dc4c081ad0a3a082c8708677115e5b44aa38715036e4364aa19057321a407a105c1ad046e002c3a1898104fa082c77484092239082e11b800b00321d0c4c081ad04fa0e143e0820a870b44a477e840884fb08dc00581ad00320f5c2f3820b803256ac3a189810ca2367c13e81bd041509f601390c68417139c28e8743130219dc45789eb2a5e5b4413e820a835b08dc0d6838521b2435c7f08ec309ce53c4869901f0082053cca2817705a642c401d81e12af6415a0f0c14f008207821c2c1ad2a8e08da0d6c237001600641c285e7221a56ac88d865d0f825a6c0d64385846e002c00c8529070a10e43288415205e53c488944398a52194421c84158f8263a46cf89e52d36105221cc14f0082139c77e8ff121fa444c0bb9945218a0b4c9f289531eee078483343858a5200641eb8439070a194405184dd13ca45cc28b80772dea000401c918b1f9910e600c83d70a521d0c4c086510146367c4f284151bc6009a20ac74313023f6c85e8eb11eee177c82843d78f821f4c89041e1b222067c0f281e132a108de059800b2216435411b83d70cee22bca978743155e10260de8d6087af1bbc7f3969b2206440485d94f127ca40944a991731eee515482e81c9322108de00c83d722123f9c88186770a3a22bcb689105046e1eec19e85392176417418282b703b251ca1ebcfe722060064884910107ae0fb66f1877887af0cf41eb913b21961eec92e43d7867a0f5c2c887bb24ba42ea1ebd0bb029e01049f2895322e63ddca2a81c92bde41721c2d5ab2242446c817838522250ee618e96e70ee10e163e98ce685db435491e8fe684f33c5c0464179ae7e57e4501400b8016005c86e404ba5aa45e2005c017009643541c28279002e435c005804b02f2435484086510eda3f8408c808303aa0bb410190570b92551ca69998f21be2aecc7542ed823200fc17642798096005c13c90d5070b02b408c42798016005c0bc876d0bc219ec2df90d50c963f84041838521be551ca69811882f3005c86a81190172012e00b8fa904f2005c08c804b04f2002c00b8178870b1ecc1c241798ca214a443a84e7018a0dcc84090d302f2152c4f38955247652c480f841721610e0686d94d321bd05e63e2817909ad06760cb86590a525a44b7a87170e92000a025c04b04f2005c08c404b8016) (ReplayFast.packedGroup 6 0x67e7d68061061208dc4458893033e440476a8ed9204a51d44ad8953135628b48b98293221245cc0de809911c21cf4150905d19ea25fc14e867321e65ef42ae94d32cfd0a860de92c103d614dc881419f80c208dc449910100c201040a7819f20ba3b6c76c8ed5036a3cec25080990f96238415090bb2962256c4a989ab145a45cc14991090e7a0a7487994d3220a058434b82a790b6178c2bc8e22853b45cc04c8533053908de184809900c21f2c11b81bd054e409476d8ed7007251d492b927d12a6140c392872722e645bc88481eb20ba33d44bf93ad194e312c33997a9039222e422684650d8907ae2ea81eb24d50a9e0de8309013201843e58041029e128479d819f1db6417415090bb007652c4153925712b643cc3938a2322121d64a69869722090a9e2998099007652c492b89530e4a1c9c8b99109053b51643b28bd2846f0c243e58237220209ee812865f0582140ca8b423786121f2c4708041029e08dc880905d032256fccc34237836a46e406b842b248619e49ea88bd1c29067e47091b9209a067c8e993b9087a10c412f41eb8392109c04f83350eb906b62738fe280c302e411b81ad00c207ac12dcfb90032291c29d84cb01663fcc870825b0f8244a212dca43222a5a6c32e862b218d07ae0f5823700c21d0c4c081ad02360a74aa341eb835a018411b8743130207ac14e89cb03d6018400c8237035a096c13d429d80be14ec3ee867505a509ee02f853b0fba19d43a1898124be137c2c3858104f609e43e084f3205607a4265910e84f313cc890425b83d6053c020805f035a14ec3ee823700c21d0c4c0925f00fe137c14e85870b0212b412d946b0d8e1c3c13c425b835a017c29d84df0b0e1f7411b80610e86260492f8041029e01fc14e84ad0b02006433a80b32bce455ca68880311a218dc8d695e3048a24f422192fa83d708dc2738fab046e01840d681eb09ce006487e87c109ce408c0f496e521e907ae11b8061016601040a781eb09ce006487e8fe509ce093e10581f1867a1f049f291a112a60aac8b9807f009a462a0f5c26b046d01860308237035a438408d805f0a761f7433a8ec12a8e540492f85870b021b3436384ad077107a62b3865d054d018611b81ad03d6018478984e7222243ec893805f0a76173caec86731df213cc26f84e1223e161c2c081e880c308dc059824f035a19d411b87cd03d602cc27380611f5e3eac72d8e5d1ef2173c02f853b2bb213cc7d994d309c23edcaf186cd067a365c8b885b517ad018611b84e7035a19d40f5806101660ebc2e7825b00be14ecaec83b31f9a39bc1b5895b144613cc7f6950129a613842c381f11fe10ece2e7853b2bb2017c3ee867507665404a6983e109c2161c2c08efb03d31b3436381e887670fcc1d9836b12b6254c27989ab145a45cc8908eeb1dde0a4a1f9c52d06121f349a889d703920ecc01c836b19ea36dc9fb89570b6a169c006896e876713cc815425b86121f3405990231d9e3f9476980391b6e045c2da85a707c243f42a088cd2f52096c39e877f22e22fda1d7c4e7204e43d47708edd1fd20dac4ad895309e626ac5169173221e0a4ca69911283e31b3437341e9895a0ebc0f495f483d7018411b81ad03e2449c2f08ef70ae2139c33a90fb03da07aa0f8c061046e02cc0f88fb90f9a0c2481883b31fe507c60d6867500c208dc3e681f1035a19d42f08571046e1f3405983090cba35a46f685671f9a0c54315901a8773600497743b3807236e20f8c5e10ae23e042b381eb8cba37b2030c1ad00c2438411b814f0cea06d425c824503e207acc008ec1023614eca359546875712c425383ea80c308dc03091270166093e7dc84e721fe3fcc52183e129a644a2030c237035a093c1d5867509726004b01814f036a09140f884a103d614eca35805f0082018488843ab875619d425c9801029e06d4122989303e212840f5853b28d6017c02080611f5d0eae1d58675097260040a781b5048a07c425081eb0a7651ac02f804107660186aad8061094601fa1d9c6753002053c12281f1094207ac29d946b14250eae27380b31fca0c240a78675036a12e412281c909ce14b4a748a2d21ea10e44598939117e46ac87e424f835a08dc12785e1029e19d40da84b9048a07c4c0084a10766580a127c5e1035a053c33a81b5097209140f881eb30021284020823701660eacc49805f0a76093ca35893d12761df44568637123a1394229843d0d66578c17c43ab8bc206b40a78675036a12e412281f1300212841d583b380be14ec127893b0c6e137a1d5c2370f9a06b433a81b509ce46e482d81910cba324a1c2c4e720b508de05c8236868f137caf3884a846f08dc86a42d3aa020b4c92f4237846e3eb2127c53b0082053c12281eb28d658e40888837123908de11b81ad2dca442c1a381ad046e093c88080b3003219d4458952f097224f449c92c10a76232c3a19025155e4174a6f8409063a254c0e487712e5245bc41a863d268a160420c92030771093e05988b10cea12e449c88d1119624f4a9788b10032093c1ff82e4849f0064b1c82e51e46010c19783ab0ee2093c9574347835a08dc4588675097224e400c80b3029e06d46f182450c6e18e4a8082e5870a4f9485d42d38b0e160413dc6c70d9a12b417282c884f323443ce4237a1aa3eb48858237220d08eeaf1925e846f))) (q (ReplayFast.packedGroup 6 0x97c0f2800f007a1eb4020814f03561f9c127817701c244a40f890c681c314b433187730b620a74070424f89ce093c87e41ab801e00f43d681051bc606aa12fc00f0a5a079401e87ad01e61fc4184825f04f600e41ee902e84f70c246dc425f8f5a01040a7825f059a05dc155870d0d3a4314315864b24be14ec88d425f8612139c87e8ecd1da21dbc87b8061237218d20f2c00f09ce079450d8fe484a707a47e641e5807a00640798523001e139c29681e529a61f843b790f721fe12a433188930ee61d3482d41e5807a003c3d681e509e608ee0f4902a8463139c0f4902283cb00f400784e70646079408b805f0a7a1f7424b41e58f5a06ae279802b218105c60a7804100be0b34386925f303614ecb359233139a043a098d3d507ea043a007c0b901663eb404091011db23b5401e800f11c204143d68fe702e200648848539067a5a6c85d83052d2e4f9415582b312b6254c4d5917322de0de41b1918b092604c4166800d002258ec82e8077272227242e19853083505c67f38fad22023b6c01e800f11c2041419187ad0fe6441ca69830902e242ec24b827a82e343cc9f2895312b2126c4fe9103330e4b0482e41338a2a4f62098ccfd0bf621240f28511047504163fb80190fe9003e01e910b2202003c3f387e1220e44240598fad06123b6476a8fe7143e1a4403093e526aa42ecabb902480c3256c0d58952801f02cc8828fad22023b6c885803d0f5a3f9c0078019221213b4c9990f3217609348e2959d06321cdc89b804302120a1c35686a50ec604c422b853b07da440a007d1051f5a4404885803d06461eb43f891070612003c030902526aa53c44a9910322de150433a88cd26a241742e1934514a210640e48fcb0c81018676d8496801f441c7f38fad217651dca58925d02ae13fc281872512a60cd40078013048e0c048b9916f013610640e4816727c2417201ec171020a018401e853b099602e408280610166006409982311f52094c08280610462006412f87bd21bd097e118806111c2041401e82530dae006486f90d7216214ac0f4803b2dea407c0c8876684a74354118c171020a018401e853b099602e4030823102e2041401e80b30032094c099c04311c24714ace824d06325a6c084944b05061094099843d04bd094e12982e5108214ec7d7866312be279c4f292a122e651540e48cfd063a3e3c2e189c51f0201040a781b50bda1dc42798fb3328a1c2492f42e581660d6c3ea861101c20b0636790bc81c314ac3ea86630e96257cadc89e713ca20c44aa917301c25ed2129c0b30b623edc02187d5222607a4817814f02ee09e2118c171020a018401e853b099602e40828061007a08c408280b3008601840b8805f0a761f7447082531c6e0b7c9dc8d3884a70cbc00c88e1084a0cbc4708e5f238a5674126810928960a1c099825f0ff2165a118c0b31fce3eb4160833d0a7205c40308105003200f405982e50a76497c36686bb2a02161c3df805f0fba23841188f0f21960eac18293e5063a35444ad8d47145a578c3c883d1091623bcc8c91871aed08c61608171020a018401e853b0f7e017c3ee8743155e42ec32f830504620c742ef823904a64172172cfad1fce0cf447088ed22090b06377810482e305c408d90d502e30184082803d2dca05c405984e71fca041400c8061007a05c427380b91f56139c16090f50a5a139c3ea86632b72408a160c2c109ce46e487a84e712be279c4f2895522e6462c00097b520b50b0627390fc82e3041405c81711f5a02cc377910121e60bb4ae9902482e302e47d6810500c200f48dc82c101661bbc88090f305da41744b081912b3a25544be841902e10b060828019016602e41728fac84630c1418e8d68833f00ec18594b124fa53ba082c0b9020a4374082819f00c20db47d49547058219a476180430f923b0429684e721a605dc0a78233047e407c64995b919ea08c486b436d833e01840828fa92162645c01d85b3058302cc7f04105833e01843ea81050582010c7da866909ce43ecaee82df016605dca698fef047e08f48928d271ba20cf4c74836d1e490b06082819f00c23ed43ea90c3007619a451287d6854f55746ad4105833e01843ea81050cd20a9c02189cb05be624c0bb823f047a0c5452042a780c2067c08286691cb21f5422d82a705823eac05994d31ef2225c7db854b067a3004bfe878313d90b06273819e854f3e944708fb302c26494153429d867a0eda082c19f00c2139c082829d00860e2416094d3016605dc3348ff1029e14ac7e680391b010e2614e82df00860c2416994d302ee0f840a7902f007216ca169c4e7061216ccbad803920450a7614e82d329a602cc1adc7d51fb63fc4334852b1b3d0a763ea811f29a60f8436790c4823f139c3ea86cf217104160cf829d0612067c03087d511c214b41d7826b00be0ecc29d87dd226e0c549608105084a0e242a58d691e4a08e43398335067a312c08f92b108420d6a1c4cd770c8e241c47c87931aa20e246bc410580be14ec3ee80430bd2356c9b681052ab90ece1d7819f0a5a0c2403087d50bce19a46c9854b000227947929173066a0cf49d58d5b2e86419a1d7c19f00c21ba44c542d389ce0b060598fe4853b13cc0598fec846f195ca89419fa1aa02e4883819f091908c618a81bd0baa5e9421384e92b220b0c39f823104c9) (q (ReplayFast.packedGroup 6 0xec2738f5104923d74295824f1eb60ca405b8f3f0cca065c14796f51ebe1ee4c018e9d1eb21c24c1e424f846a02dc79f424989ce3d4400c80b71eb63cfc12491531eb10926a58895513ce256c51187c50d2e562cb054233866a212210bd6b5222e160c831407780ee21d42739813049a55dcbad96a5046613dc72182171ea108eeac8851929b908ce87c8ef1042f517416a40778ea201dc10680c100ee1994273824d299e4e4cc5b8233042e08d48164233a05e43f4c63823280ef1d44190823b00ee13d479f8f331e5a537c4a9895912aa45cc4fe89e712be3d7c2798f5905b260ac19a953d03925e944e28f3880ef08ec295824d06421784c5b834500ee4cdc9588725083209249a4895331da5fac7994249816e412a11dd4cf0642425c7ae902f0332537c05b89531fe245cc296945f066a4cdcba192b10e4a191483342178a56178410682a3007262e414787b90f66030404c84f50d063d7c10b8f588467537c4ac8997057e45e479c421791625c5a0abc3c1065e5c140d4815724e265d4b818423116e1182104c31d0e6e16e2103c521063a1cdc3018777116204120fdc42701ae06a4b3794d5263907c62ed868683570f040df871110f505c612682170ab5055e1e0843282ab0cb401f81bf0782484c142802900fa04320a6c571034e52ba096c8e10fc2002a095c53b03f5047e126959d008610bc010880d2ed24ed207fc65d0649039629d846e807b01841b5400f816602e4072800f21aa03fc27390d3007a3ea40d5812a81ff02e401e80e5023e534c3f984b9001e437486f872721aa3f8429687ad1f5204ac33b88b3041203fc92f90b10d761c2ca58893704ee256a095c7ad21ae07a40b8901e823f003c3b640ff807a534c0f887f281cb003caa390d4801f02cc00780b90256139c07f811f05be010c01e80e51f5605dc0a6823f0259039601e800f01fe047cb4d812b09ce0b7c02181570fe619dc0728fe502ee0534096c23302aa1c1492c40e5ad3603cc18484e705be010c3d6831524b204b43488ecd01ca43f20abc03d01fe047cb4d80f30256139c16f94d30fc23f9416990fe8257047c05c80ff007a3f9c09591091f5a0b7c021969b01e6287c348925882573b6c05c80ff023e00f4191873d1ab617a497b835109060a6a08fc00f007a03fc0ab803d001e03fc095826b001e00f407f8157023e00f4007812b01fd055602f925f30362734996412ba26e017c191926902560554bd4923282ab017c29e87dd02a907c618a812c82af0c8c08287f10a3a1cdc18c91c5069211141ae86ad0d4a0f9c8a283a2825b19dc0de82092ab612e4459950124be154409684630e161b1c42291cf126d03fe05980fe823f23c487940ff807a003c05c811f040e055c07f81ab007a003c05c811f040e055c07f805f06461fcc33b81bd0412556c25c88b30fba540492f85510e161c343668937059a15d4422845d08424e848b88637048903fe01e800f0172047c1038157020a1fc402f80fe82af139c3d68fab1fca43f485c8ecd1da23b4c0f8993302ae43e2118d4e12779081e08f800f017200f485d8ed51db23eb47f39109060a07c410381ab1db6055a103c51d1fce0cf429c87ad020a441433b88af056e5b442f2947320ba015c5e996d321e507c6079806127c906ae45d81bd0dca1c4c3538705059a606c92f91bd249d055eb72854705b903fe28e88af0cee06f4372831d0746556c25c87ff2a8a174423185750bee03fc020802e823f02e401e815709ce06aca6987e11f563f9408f90fe835700f40078157020a19dc135955b097222cc29e805f24d2497c13795eb09464b344e94157801e02e400c803d07a603cc39e85e10f5a083485d8ed51db23eb47f3803b2b1a256c4a98a231356267c8b9916f035643cca698105220a238415b869702ae51dc1be80070eb2092439583ef080220b415082072d02417467a8d0483573eb401d801901e656344a989d922e6256c4d58a231fce3b6476a873d0ef61eb48bb80570a66516419c8337039223c436d87e122160a8482e8bd303ae19cc992857b09b206ac5158a1d1386126435741ab8eb21d4c445888d1122140c39497bd0d82157c50b8a0f01a62772007c0b9001d038627390f4801f02cc007803d0f5a03847d78fe9035607c4279910f0fce5a6c160911483e3444c76e8ee1001e139c87a803d01e6018434e836b05560b3481341ab801e038427389b121e9038600784e7007a1eb40708f791f5614b40d58fb7067a07c411887e71f72198c3b989e713da27941db92a1145a45cc7d894550a76072492f86bb0e1a1e3416685031f024d2c0c296c500ed08c600780e1139507c67db833d0a5a139c7d587ad1f6a07947d8853b24be197435d82630a95079629695b10b7e0e4c4f241ab801e03840a7c4e713c63eaa070c00f007a1eb40f280e11fe206ac129852b09ce3f9401e87ad0082053caa487e702ee3fcc2ec8fda8357003c01e87ad0fe2094c2738fe502e306d40b840e183ca003c01e825f035607c4b4d803d0f5a003c0f2825f035607c43f3852d04620384863825b248618aa118c4e72046587487f41f18f5a08c40f8823b067a093c02f853b0fba0c8c39b91c5063244dc08493b70ec609c2127c1e91d0e40a48e283192b3a44dc6fa8109276e217c800423b83d240ba0f8c23b04f264cc0f4901a8357) (ReplayFast.packedGroup 6 0x93e15a824e864b0ffc01743198e7a0d5c4109304849f0ac4103423786be334a103c41f0d8507e63a1835f21ee04b46c990fe83a714ac3e681d3046d048e03092d08057139c0fc84f51eb6081c27a802b049e048c03b835f3299048e79696d31eae01dc18c835f00323d7419e8737063e65841a48f33038a22ec2e3812327b217240ec80cf08325b6218cc07700323d7419e8737063e0fe47af86570266171a127c02b040e13d44c096d31e5a3d5c1278f450dca1aa479b424f80ee00647ae8f2902163cfc3e0833d00760c1431d8e99049e3d7c7ac8f330fce0c92015c2070032260427a802b063201dc7968f5d1eaa3d5c19e87c11bea171a18ccf552c463cb4296807706be390c29d85210e6e0c7c129968b07b61f9c79c8f331ebe271497287728057081c27a802b063201dc00c8f2d1eba3d547ab833d0f8237d4ade8f38863314ec00c807706be0c62015c019040e13d401542d380ee152cc74852d1e6100ae03b8f2d1e523d747aa8f450f8200aa103c4f51eb613d44c082d3040e3d5c00c8f5d0a4202bc79f82411ebe082479b420780ee0d7c10342d389ea26041698f5a882b33bc6a642d38a7e5c9c03b835f1e5210541698f5507ab0f54acf846685a75c9c032807700323d743e081e91e66012412682d312f2115220ac07700323d743e0852b1e523d146cf865d1eaa5b4c204c6511ead100619a994687ff5244b16967487eb192c332909087bb03cc1af83f486330c64ace91c507ba120caf184e087eb44640e980168623150418843f38cd636021f6c51f09850f9e60097fc840f5c9c19985210a761c1c00c82070a3634242eb9203273a3a721f1c31f07b90f8618e86e505ba34249ce43dd8e6e009403482ff27e259e21e5c7372081070628e853b0b9e115c3998707037619cc4f583cb24ee07021eac73706320b741a443d38b7a637a103c737063a14fcb938521040e146c3bb98152ada21f42ab874e876f27c41db43d186426074ae6434d8b9e15041f1867106d2275c3f288cd0b0e1604100873906990efe0e48364876f16fcbe1942e87670a74c7f40278fd25c5c4578026869b11fc49c432b8dfa526a188c8cd0fc21e82169c049238a12241de84d484cb1474159425f8a76094e29087070c060f5428d41198a8a0d340328253251d01de03b8118838316041324175849a25e418a825f2c4102964bc9577189e5cd203bc0a5016213d403b8f55014a0b4c7ac81c100323d6c3e280bd1e7e139c7a8853d06563d5cad789e712fa147c188817529221b42195c4e71ea214f436941c189ea0b4c7ac8f2d014a01dc7aa8f5d07663d5c1db8f5b03823ccc2e38f591eba0edc7ad832b017a3cfc32c84e71ea214b40c380cf1aea28e446083351ebe30d49e595e6876f02f479f86590f720eda169c4f505a6139c8cd8f5085a713d403b8f55014a147c7ae83b3077e3d6c3f4807b05a63d7a1dfcf2d017a3cfc7ab86590f660ede39395a332922794008977b0b8d0ece27a8f2d00ee3d540528f5d09ce3d441d996d31eb50ece05e8f3f0cd6568c4f789991e7e0c44a488f330712171a052c4f5014a0db62738f50814b029479b42edb29200046db40a589ea21d403b8f552336029213ec7c931f1081605b96d30409093e28e8db727ba191c32b8f3904fa3d7a052cf37049e02947ad424f9eba093c0528f2905da3d6c06087b31e6600e42958e4305ca3ce467a80cf06d90bb679482ed014b1fa4b6983130e6e02941fc8f5e864b390c0db8d61064a3d7a176cf2d1eb60bb4c098f44875f083c79c42ed8e4e1ecc01d830b296236dc92b895b1116288cbfd8691302a0bb41d1c66b1e7d0bb63238e432fa615b42b5881d0ca216cc7ab82ed1ebd0e260e58e4c86db5facb7a89570b6a169c4b743638cd636da1adc1cb280a50ea102c53f00ca46fcc429711309a1accc3d820486731fa42cc42b3915e1fac1594337a6665adc957406f8f6601ba192d6d301490c8e3f486771ac212fcc0042e5896a0b92053c95b145a029cbd042ed897e1fb4465893885cb0c3c161407990ae01e216ac7b921810b4e45782b280ef01dc08c424184821ef40e942c18972228422f42a18f5a1f24005429da2e6075415082628463068c25a830f084e0a7422c883f117a1d0411842b38e6e6172150c7852a79095612a82fa853b068cb9b429b8a8a0d34055802530410a16325852912a627c437f427b8a52192cb63427192e64ff20bac31133021c840ba84c280ef01dc13884f5017a02c479f86650a563cb418885c70b86062c53087ad0f663d6c29087370eea222c2f8946713f109de39385c30a56568cc7589e713ca132426392a1269217c48e48895111e5072138c077016213d47ae80bd1e5a3cfc2e384e71ea200647ad8a6128261f1402689e11eb1098e2df993884bf0efc40e407780ee1d4212dc68b02cf14640b342538fc61b2444487a284930c4c454407780ee21d427a8f4504923cb412980c11eba00ec25a825b1eb60ca412f89e712be3cdc7af87e91162600cb9486a70d42098cbda85fb1e71098e32e88b109ce3d44721895312b227f42b98f390b8606447bb89c50bde3d5c799855f0cea06d4a11984084bf00ec721895529be5ed440f425b80761ecc1858db884a73d1401d84e71ea2390c00c8f5b061620947af87e52fe63d6c7a281611eb21f1434b980a8493))))) (q (q (q (ReplayFast.packedGroup 6 0x9c404892671f3a3ea4c7489ed13de28b44cc840d2f423de419a9757009a4a3c7c7946b039239347c04293a4ce3edc7d4992508b66222143c003050e00fc19342879f6e000c13880911396624c02f853b2a021f7492f85810b0e1b1c453800324be1aec02f87dd016a02449338f9d1ef2568c4f689ef145a2664bd08335061e57847c783891f02070ca3584a50842117a13dc2d700860c340cd92ae84e3000c121c0bf001d08fe05c89ca846f000c05c9892845f159c09f8271138907fe4ac899712a627c40cb81d5288250a413d41eb83965f820ecc5ff087616aa0d0c30f084266020cec1b103d505ce3e090d2828f657c34540e78c2a16ea053c5bb044a17d42e0844880ef1acc9ed939c80a751ac026c1ff06a64a3a018c7270cde1f3404694d712b6288c51697fd0f121e34414847710de3824b26402b8cba19ac7d0400389ea0db427a802b081213d401880030e7a11f401586691ebe496c79b402b806213d4015807700a63cb4296804d1e521cf418487cd0c56544c7a28f25066a572a026c4f50062000c28f80e7014e3d5c026865706963d7a026c4f5014e3d5c07380030a3e014c796852d00ee0d7c018853d00561f34a8989e50e7a0d2c2619173295a3d7c2de8f3927560764026880b079e15ec0d0810481cf014c03b835f018d029e001851f256a00c2029c4f5014e3d5c32884f5014e3d5c294807700a63ca401580310f9a1052053c07700a608dc0184053815e13d40158077014e3d1418384f51e7e00ac03b87cd00a63d5cad780a71e8a27944f886590a5200c41af874301ce3d6417581610d2e0adc18d8cf081cf3cfc7ab8065034215ec20d40a7a63200c2029c0030a3e1bb4018c4f5005601dc3e68f5d0a5600c47ab8053074e3cb2029c4f500623d5c0298f3f015e3ca432884f500623d5c7ae852b00561c9c0018e4300ee1f34ad18d811b3e279400480391e8a5dec1d78f3280a7019429f8031005601dc1af84f51eae3d7426f857b0a561c9c3e686592b5e279c4f689e5245a26ac51689f12e7e3ce40298f290a120c246cf950b066a051cac9405389ea00c47ab865900ca14fc01580771eba137c2bd852b0f9a56bc4f289f1083500c627a8f5d0a56000c03b802b0a76014c32380a71e5a0efc0b980e71e521a7450f94b12b1a0aac3488f4500624962073c4f500ee00ac28f81bb01ce222c0ce8303060e340c0238f44833b13d479680771c7a0f9c015417389ea0e8c02940a78006173c29d84f51eba14ac71f8e43005601dc3e6835f02e63ca4ca38309066a029c1a78353030a0324487924503de22fc2c3836523b64c9c4aa922d145e52c4a3a97fb135a3d14799869106ee0ef499a82ab0e6905ce02984f5015e0e8a029c53b09ea3d740018e3d1c8200ac03b87cd00a63cb4169833d13da27944d58a2d22e60a4c8d5840d2316515479488bf0d7601340e484e525224a541928f5f0ce63d1479f83072d9d014e27a8f5d0a5600ac03b87cd06be568c4f389ed245a26ac51680531e52651c1848d9f2a160cd4bfd814790520ffa029c4f500ee02640158003015e014c183962f1e89014e27a8f5d0056568c4f3922d00ee5fecbfe869111160d7c79f851f0e86071418d946d29221fcc0ac8395027e2f32001c4f51eaa197427a8f55005601dc3e680031e5a14b4a8989ed13ca26ac51683191eba014c7ab81471e5218ac7bb8f450dee3ce20a3c4f51eae00ac03b852d2a2627944f689ab145a0c647ae917313ce25f42df84f5005601dc3e685c706364eac6fa81d9001a0cd40b9405389ea3d5403b80031e5a00ac296951313ca27b44d58a2d06323d744f389550e86014c794852306120234254889880a713d401580770a5a544c4f289ed135628b418c8f5d0e7a45cc4f3897d033a38fc721874300a60c1c7a285c7256e4be40dc8979066a0d441aa8419254a54f49a2850b03923ccc51e898907824af41d5980f2f35014e27a802b00ee14b4a8989e513da26ac51683191eba45cc0ce820d00a6051c7a240538a5a13d471e8e41005601dc3e68047062e4adc1268335013a54f4af9837706f2014c02a82ab08d626ec14389d10d221d14a5d414789ea3d7439e802b00ee544c4f3922d033a134471e8e4109e63d6436483111ebe1d149b5862f0d2a1cac2b3868d0636285c4bb86bf1ace08bc121823f196a353c0a38bce863345cc29684f51c7a3904015807705260e4c79485c30b8d000e27a8f55033a00ac03b87cd06323d5c2948003015e3ca420acd9f251a3d12001c4f51eae14a40ce802b00ee1f347ae8727015e000c6c08f28863313d47aa819d00ee0d7c057994706320d5c7ae4319815e01dc1af9947066a13d479480a7258222620cec4f5005601dc3e68f3f033a3cb42968a610b8e5a4c794419d80ee13d479f802b0f9a0c647ab8529033a56c479489e713ca1054950897d13e2171c0c598a72f221ea40b7441bae7e171a18cc07706be032427a84151eba019493484f50a7e13cc7ac86c90631105627a8f3f1c8200acad189e713ca25f40e685c6877f01dc19e802b12a625548b9839328aa16f41df40a780ee00ac18480a701190ffe03b84e700560c243e683772f421b8c23941cd831607321d3c0a313da27945168277a2e618620e6c52b0e4e02141d38277039a4d1a1edc92708c50d2620a8d44864b011c18b824d0649) (q (ReplayFast.packedGroup 6 0x5794a3783368003000c000800f01d2051c84090b1322e00ecaa394d3331e0d8a006d2eb2c4a49ac1a086311a6a2882000c0e9028e0594000811b033606b401d94b112aa279c4a991730006534c33595a3223607549fd81ff2a7a003488983352b064bac83341ad89ce42fc18886590f660bb20cdc19b296225544f3800329a606b4ad180bf212d06b60018651017e42420cdc00305c6139c85f907d06220b343d9988b1345046e000816501d2051c0cd811b007652c44a989f10006017c33584f3042e074a08dd0bf218219643e282ec80030594001814709ce14b418590bf09e6430418880bf0f6641f40ea86592b5e652471c80010326046c80d4165800603a4403814702ca06b40f2800300be14ec27086c70d9a54042c3858129a61f7433582010006017c29d87dd09ce14b4000803b31160c4409595a329024142100c30f00060b8c2d98db70f5a1ecc89484b707722284c158627173a0d0c4308e0083cb06b40b281470cd6262c01d85b303a60fc452141d39b6e1ecc13c41ad82ca03a4001805f0a761f7440381470336534ca8084e10b02161c36686c7017e41f484b803b0b661ecc84c8db70fda12dc45086470591066e00180bf06e10596074800300be14ec3ee8807028e139c296830b050e41f433584f321820c443d995a313ce27944aa91732476406c095811b29ce414208dc52d0f365bd485e8189318103a608d81650336000c40384e721ee03a4143988f0cb2139c00194cf2bca657487e40e9828e139c769800305ae010c18185e92eb625e4a6795e5049a4abc81190fd2d4a210c01c9329005e032c07486a3050e2074c4780df313a416a074d2af10865d6c81183370e7e03a4ac8833520b633d451c419b80060594403819b028e139c769800305ae010c2968099299e0c34af2824d21fa1aac35187b3050e623c2f4975b12f25a949949023103a00bc01c819301be59d406e96f504020fac323923727b5066e00182d70086051c18683370e7e0a1cc47852d2f66106400195e5061a010c16b92af108603a419a8ef309ce564482d416589ce434c0b281470006139c85c90f7007652c44a99173033643f405f988f27f60034ac196b520b5066e27390b9296225544f390f70f66028a0b2c147050e623c273852d217252c44aa89e70f0e43fc1f8989121f9051e001832503a609dc0078165033607940b2800304ee003c0e983250336051c13b81d3000602b40d641e583a60b140b2414780060c940b282df04ee003c0a382a103a60c9c15481e503aa56bc4f291732a7a0cd418b9297256210ec38141e58552079400142a98006066cc4741e583ca066e01f817705be093494b819b0527101c29341e589ce113c89941cd8a3e0a4a0b2c14704ee0a840e98325039a0c9c001800f03ca139c0b282a90a52000c0078727015a3fa495582810f1e3f420f2c1e500050aa600180ad1fd507960568fd6839b0aa419281d304ee051c150832703ca073408581d509ce196404c8003001e0c6c955820306220c1c659867d025a444c53090668623000c85c94d3218907360f295af13ce25f44f2852d039a435a0f2c003001e623ca698311212e079484743118622000a193c0030d3e074a188c00f21010a4e2ea82928553051c13b82a103a60c942968003001e42fc77290d921220c1c27390f729a6446c19e82d3221a26bc1e6960a84ef0c440e941f38d9a0d0415441d3864a051c0018fb10a5209c47ce8659064e0a847d495af09ce27b44f28fab145a27c4a698fb70e4e09dc7bc956d1d3a074c2bd86bb1f725cfc3c68f8f066a1bfc9478faf03e617540d8842711666334286875c864f09c47ce8659000602d47bc989303aa534c7db87270f66568cca489e5002245cc14e97af2a7a3ebc7c7833525d50b16001835f001e1f34c47962f01c202b41624325828e0c9c4e58003015a000c1af800f05a637cc1a585e709e614a4a8989e522e6279c4be8fed221e4874192434b80060d7c1a5432793960c44aa341cda2e6487437d414f8cba19448864147864e051c0a78003001e02441aa865d039a0d4c05684e706e6150c00180591f56534ca808fb71d3a16042c395a30d761b3436389ed145a5e8419a804d02ea1c04a35988d1f1e08bc7c04353800602b47ce41cd8006003c32e83650f9a0e141a982c500be14eca6984e10d760e242c295a313ce25f44f28e71255607347e843898f9a14b4530951313da28b4206862086a7000cc478fd700be14eca69852d09c2425ca8986bb06a50e16001836d801e03121b2c003001e42047d48fe109ce434ca69998f14c21bea1aac003001e3ebc86b926309ce43d402f853b29a602b427091131fd21aecad18353adc610321a8c31703550b1627382c48697003c1b84327828e053c4e58a130006003c056954706e21f342798fed14c20c969559062863329841c24147828e0c4605d8002828f0a1c0a789cb0006139c7d594d31f6e02d47bc87270f6614ec92f86bb0a5a3ebc32e95a313da28b43c683351f3a29847c785db13de266472e835f100e04ac7c082a3028d0a1e05f8002829f173c143854107da0a1c0a78002850f0a1c169c69f00050a4e0d7860a850f0a1c138809100060a4cc49805f0a761f744e59501018a497c2c085870d9a1b1c0ba4293850e09c4c4982931f6e14ec001925f0d7654042c3805f0fba) (ReplayFast.packedGroup 6 0x426484886570a9627948b989f1033a53e48254093856644a2048c00100320b548624075839208cca9e406384ca0002016c00104e2006484b8063005a09c400180bb00df1f04840405b800200647db87b91f6500b602d802d04e2018c0378003007e000400c9097211e4244840833d1bea1814825406f80c600b4138805b2122000400c909721020cf4001803f063e4fa40839491030a412c6f4901080c709c47ce405b84e2000c05d8f9c805b000c016805f0a761f7402d950109c21604363827100021d0c4c08f9d0a42094c3838705103a22dc1e5405b86e208fc001404d8176272a018d6d3000100b611b988e801b0cb40aa992f035500060008003001a0d7c00790950cd600c4861804309ce43ec0f68ef9130200b47f7853f09e6447ca6981772a023a7489281270d8e1b34c7483dd0b0205d2016c003001a0d7c007802d07ed00c6000800d000600b47da84e721f60d7c007909527ca25544f3866b09e663a4049400d8006000486e800d09ce43ec2798165223d0036000804d212a19ac0168fb5000601b434184e721f614b477c8981218600ec0069111032e522c3cd84f312a6255c4ac81ff0062447c8b9916f25c227d44fe9119243a14ec8329501025615ec8168ef7027e016c2fa80e701e10036000802d1f6a00ec02690950cd6000c036868309ce43ec04c90dd1df226040318031224e12dc459806f223201d417194d3224a6274006906480eb0004aee406f8002000c27390fb0062449c02f90dd01e63be44c0867112722334892805300dd018e000802d1f6a00ec0269095000601b4341852d2dea01d40c4970720c9014e29d84e12e12137a026c001050e4372018c0030742534c0af402d8002000c01680ad1fdd00b6000802d00060d7c007909509ce43ec0f6804d14c200c2026c001000600b41af800f212a139c87d81ed00be0e0c88884f3223e534c892810b223214ec2e784e108ae1aec392943d00634aac832402d8006000405d90dc8003000c000835f001e02440a384e70f9a00b402c837300a6010c05180310236018c29f94d302ee540409380d3205e51ac070895513ce56bc026911a81c3000c021830929fa4e1c833817f2225034e001835f001e038c2f4815a80c7046c00182df0146010c273837300b20d7c00780910f9a43f403180d3204603844aa89e72b5e43dcba5807f24da5002070c0030086139c18480e081a7151427383090f9a00e491d81f912b625644d5899701a5046e051866b000606b4273837306be003c04881e88063051c000802d00a600c4001805909ce0dcc051826b02360d7c00780910f9a074c4aa89e72b5e13cc13c902b222e55b41c8926d2e965fda0e9c147000200b4273837300a600c41af81e50006003c04881d283cb028ca7e811b0006139c1b9835f001e02440cf411b814609ac29f81e481c353f49c3905b02fe0382018c147000200b402980a30006139c1b9835f001e0244018811b03d3568c4f3895529fa067c0e9c4170005067e00186f52001046e33580a280630c243e6852b2d22139c01c81931b02045c32c8e9d0d7600c2051c0030086139c1b9835f001e0244c47853f069605dca808e9d024e1b3436391370ab205d2029c1470002139c016837300060d7c00780910f9a028c08d853f033e534ca8081d306224f94335895b12ae25646cf8a2325c2265cad5958b0b0e07a4029902e83d3000c01d94d3032604fc0f4968f222607249478335234249ac13092c720cd074e0cf811b028e00040168e9d0d9a028c0d6866b03a508062c3805283a7051c00083090f9a14acb4884e706e6000c02c835f001e0244ad18d9f13ce406c85e8955148a53f4bac9050833f046c0a38001005a028c0e98201028e00042738373000601641af800f01220c243e6866b09e64304815912127ca367c0cf804112b614a444589ab222e5d2cab68e9d0722161c1f5815300fe0aac209840b23420df419a849d251e448c314826e8403074c0a38001005a046c29f80a303cb0c243e6923b12aa279cad7923b12b2265c4ad89ab0326000c02c866b03d25a3c27988e90392290c13c910f13ae445a0e9c147000200b4051852b00021f340a3866b0db106b6295803907e5046e0a38001005a028c001805909ce0c243e690b904d64f94335895b12b2367c4d589970a4a14ac29490fd21ee034c81195c920b60624474975121fd034e335800300b2139c0c9813f03d24f4c47480e10392275c87f40a3800601641af800f0f9a41f4c4783711d4a3a849f2853f29a6256c4aa895d09c2137c84b8a23145a279c35d857b0a561c9ca8597772f421e24c74827d014620a44378695067622fcb2686470b4e424452f83fd141e412c2e580d30a9d00b608d80028003000c01681ad100e051c00080b52e4e003c840866b03a6534c86f95a313ce255491d8417203d074e2f580028003000c01681ad00023f8427981651fd900b600084e7005906b600080030d0a051c0d684e7296225544f3802d03a602d433595a309e60e020e9c0032a9219aca6995a31fe100b6001802d1fc906b600082710337000c84080b51fad00060a380010006026408dc08706be0db2074c33d28aa08641bc40018002051c001800f0132250a000c003000203a408d8165808605dc05f82d7061a0934957827b0525046e001800105ae010c074805f061a))) (q (ReplayFast.packedGroup 6 0x408a072c0d300b619acc7440a79316034c02d80750f8214ac1ba409385fe4e54017409180021d0c4c083d480eb000c4e580ad0059016e02d954680c7093428792ae80b7000c05a802d80125522008c28d06910026001800900025a6c008402b8e3a1bc438f4011813200ac008820d1286002400084f31f660cc4016404d841a1994931402d800200249f5802b0006010c04c80192b3a4714126843b02120a0a015c00300120004b4d802b002213cc0164031841a00043a189810006065c48c8d2b1dc6055a016cef109ce43e4004852d00021d0c4c080032b3a47141a1913708320cd408f8ef320c500ae000800900065a6c026401180060024000969b01a50026004805b002200c43d680010032355c1f440098012000400c8fb70012000400c82d3222600b401887ad0022437c1eb802b22360a5429685670d6900ae000801909ce43f477e87431302097a008c0110056016e01681970cca0024273852d00021d0c4c08019000643f48628efd00be00eca45895312ae25640ff84f304f245cc8b789f5132e27f488d921d0a76419c26f812b0af640bc09f95170ace029a015c00900621eb4000801922261474015807b012500ae00080190012139cb6990fc8023000c00080bb001200647db400981320044016820d128600ac031802d041a19ec00880310f8203e404c800100320fa486c8fa903aa03ac14e8009002a2ad44b592e3040632f480f402b805600b40088099041a250a015c0310f8200443dc87ad09ce00043a189811d8605cc86d825f1f510046015801100c601d40488003005a00ec02d805f00f20b8c00080310f5a0c4c07380e501fe0d0c124847b073d0396016803b00b6083433d814f00621eb400085711a5602244ac899701ca0a64814813f0ace25c468e825d1ab10396886995b204d016e27390f700b643d2048c02b0022018c018802d217a42fc07581ff0012522a03ac02b0022018c01887b9005a024488791170076016e0ff948a80570044015803b005a018c29680310f7a016c88a948b12a645cc8b7921d00ea41a202dc02d00621ee403180110056016c00180e500be14ec3ee80f281cb00ec01684e70a5a43d4a45895322e645bc90e905b00eb176c03a405b8076139c2968001003243e4887853b29161cdc189895322e645bcaf3921d05fe109c831402b80621ef43dc84e7218242e48638eb101e5004600180bb005a0834031802b00621ef404c8faf1cba3ee402d989305c6039433d8fb103aa03ac14e80090022005455a896b13f2573c97182030af616547c0950127ce4e3c06b80ff0a22061430d40e5800602ec72e80f280c7000401887ad1aad00c6016803101ca018c00080190006444c7db8a61007e181483340e5820e018e018806301d20392083c0310002006400189211f6d03a6018802d000200641e390c481cb000400c90de806303940188063005a14b4083803b01d21e6c86b410781ca049c4c540e58062018c01680e50236041c085910d14c210d2083c031020e272a08dc52d21ae0ecc86c40e5805a00c408d800300be14ec3ee80010e8626040a385210a3603942eb815524060f2cc0a874e82ab000429d8003007e1cdc290968b00be0064cb18346828f00b4018852d1f5e2984b058f8f13ca176c8b980748237139c000800321ea3eac48f831881d318ac9f2830512b6254c4d5917301d100c60168031023619ac01d8063005a14b400087431b3e5bd40c4882a8063018c016814700620b4c7d4810b1f61051e2738001000624847d5411b80c600b42738001217242c408596d3217d03ce00182e300be039c00083130fd203840794075800201d44c64063800200b400c8063218a000400c800301763edc296803b0f36444c04c866b028d018e08d8003000202ec016820d0a5a1d0c4c080630fd2049c01d879b02aa498c77196f5062606141d4891882ab00b4335803b005a14b404c81479b6e5bd41818193000214741598146824f00b4273852d00021d0c4c080031d6242e4335854b13ce27944aa923b2036049c85e8a61053a414409590be80c7046c016852d131600ec3cd8a13023600b44c5803b0132000403184f3224619ac189828f0326051e0c481850002139c10680190e6e051c33f86e111765c84b3086e5040641a4140988304e9051e00087370e8626042e796d31da6408c82d88b51899049e016852d0002049c71c81890dc24142093c1c903964a24828411b8002000c05d804d0fd2624c08380631f725b4c03d4107805a083493386db1cba624c29680010e8626040018faf0a9629844f389e513d227bc7c792a1053a27d44cc8fb10a7604aca80991f05463e042bd80a38bea5aac09f85c1044a11242dd404d809a000a016c271014600b4037c001003201bc84b402d805a09c405187ad0006623c02f80010032425c75387b90f7a424c84c82e30e6e0c4c07383f901c2423c07990910b7e03fc1fa9517202103fe001805f00021d0c4c08041148a5004ca240f380060b8c02f80010e86260429d950109c2161c2c086c709760fac43087230b261e72073c25103e503862558343073d028e138988f005a000483e80d30146420431592650ca25b4c84840a38146423c00087e90a5a0c4c01d8ea70e86260432e80ff2dea412c0c283a881a709c41b840a3800214b400c90970e6e623c28e82b32da6) (q (ReplayFast.packedGroup 6 0x109c0d8926b25d65894230845f08fe0d0406d97b881d3013400440b9922e03ca026c05b009a00b414181ad01722ecc05e853901d2013c117833d26ca259c4b18965145a254450281bb27d61dec0cd819f01c235840e08037056a07940f480710f7e194c460932b0b462012074c1bb017a02e428f877b04f238fc0728d6103820cf407481ff0ca60c7c9f4873707c6490400f8c3505fe04cc2418f3906ba578c2ea95d1065627349f34283817255c40d680030376147c05e822f19aa4a94070428189de3eaa000c001202509f60008bd284f700048a642798002392213bc0011d2909d60008fc084e300047df426f80023ad2135c0011d71097e0008f9e84bb00047c8425380024522120c001219908fe000912e846f00048a14233800213ea117c00121a9089600090e28433000489e4217800244ea105c00122810806000913883ff00047b341f980023b520fbc0011db107ce000910683db000487941e98002440a0f2c0012215074e0009104835b00047f341ab800240920cfc0011dad066e0008eda82ff000481b417d800240f20bcc001206905de0008f3482eb00047c14173800240fa0afc0012041056e000910882af00047b54155800244fa0a7c00121c9051e000905c8257000483941278002415208fc00120e1046e000906a8217000482c41098002439a083c001226103fe000903281f3000486440f3800244aa075c0011ec903a60008f6c81cb00047a540e1800242ea069c0012165029e0008f468147000486540918002407203cc001219d01d60008ffc80df194c099404d809a016e000908c809b00b405c999301721e62018c0011ea500b60008fac801300048804003800202e47a94001800600b400080190062002402684e721fa016c74e8079205e0104ab6807509b602d4007806f0cf6446c02c8a452226437c1ef866b0e862604b4d8311060a4f942bb82850b5e4c24178814b179501d602d8001003200c427390fd00f201d48174079800200640188009009a01bc889866b0072545c09f822f0b7a4f4c2fe906680eb0f7c051406f80b6000c0168001003200c400484e721fa55b42bd8e9d0d9a0f7c02c804d0e862604335806f2b56446c03a902f148a5d64833818902f101d602d8001003200c427390fd00de446c026853f321605f2037c00109fa016a026c04d00060d7c007803103ee0002004c4e7006200b400480010032000c7db858521f9016e0188001003200247f8404d80620024000801900063fc405a90de8063016c001802d012255b42bd805900f201d4018852b00021d0c4c0806f009a029c3e098e91b3e279c4f28955254227c491d969b01a642f480d971f2e7e157c306905081a7000c016805900f20004b4d90bf0146406a053c03100de01d4001805b016a435c0cb804d005a0244ab6857b00b201e400780810a560024000874313025a6c342803b0f36522c4a9895913fa029c0518a4521b219ec9c783b7050a16bc984814b14f9029e03a800300b602d486b806f006200eca45895913fa255c4fa8197051e013401680912ada15ec36d80010e86407cc94934b027e17d42dd861512e101be03a800300b602d400780310a5600b40048001211e066c037865d1b3e1072048c00300b602d4007988f09ce01d40168001009a034c1054075814e024432c805b0062139c1b9802d00021d0c4c080030e6e5a6c03a803b313a034c29f824108ce17547b4839920d1034e001805b016a00c429590d302e6367a03ac4e700b642e429f80751d390246053805b0002034c27e800300b602d4018852b21b219ac04840d380b600b4000800309fa5a6c85f40a78006016c05a800f006214ac016800900021d0c4c0819b09ce623c63e806f0a7e1cdc27e969b08ce424483e8f691b3e0e6417740918f82367a02dc09100b60004001802d2d3600c429580091ce63fa47ed803b04e23f5c0cb84e70f360a3c7f287ad0f823fcc02f8fe105c60c4c07080e701fe53c47e6409180620244273805b0002000c016969b0a5600247398fe91fd63f6c7f281970cca00ec14796f51fe61f040798fe08123000c00482431fad016e02d809100620004001802d2d3600247ed803b313a1b847e8409180b61844000851d005a00240018fd7001e1fa4159807b1fe5016e273800900023facb698fe48063000c01880ad00b600c40168003016a003c1a9804d0a5600043a189811cba3ea47d787c12c16139c4f389e513d227bc7d592a113e227d44cc853f2a023a742bd86cd0122028c7d8973f03f63e3a051c02d000614fca8080010e86260410040919f5e00b436d80010e863e04c8f82a30145016e0018031015a00c42738fab0a7e00b472e82dd000100c6295800900063de401880bb0f82003c7eb866b05a63fa4b0589e712fa016c29580090006000405d800f1fae1f04b0589e7254200b42738fe50a4200fc7398743130214ec38395010b02480c9f4851b079606141e9402d80020064016827880eb139c1b9800100320f8202dc003000202ec007800932c6247c7e68fd105024e0a018c00900063f8405d8f78805b016c3e0852b00ea021c27380d3005a0dcc048804d0a96279c4aa897d2476029c0188089000a00043a18981000656741fd8419204e4e440cf409180b601d4273802d01a60d7c05380e513ce255491d83730002000c1fd80910a7e) (ReplayFast.packedGroup 6 0xd7c43a8539027e01540a3962501b6067406f995880ab064c29c895322e607444ac899712ae4b848b7803b0396033ca3e9379013e087cb7080ed00aa173419f83ef12890286a58895322e600ec9fc80a1028d05ee0d1802b02fe0c4c39b815d31ce040436d80bf004e14e404c877b033600c4070800900be00eca45895322e645bc90e8147034a010406b8a010d66613421381a929ba53540e0817b2daa04c20d2c0e100760024a458959132e19840cb81ab027e159ca8282210b7a17f20d1c17f02025b4c13280270cfe1b6c05f80990ef607a40f2865503aa216c46081d7071a09249d08e1b19c634d4435417f805603e60f987af01c101be2b381aa805700b40158539017e050c07c866100de048a07cc09901830a1c00440bf804e016a04dc4ef01f101be0c5835a80cf0264060404d8352096a013c20d013201bc043804d004e019c29c9389013600cc951896112aa537cbda809d835608ec0a3409b851e01bc1648033009e02741af8875041a0264043804d004e026c0f4819b0426051c06b84ef2d5a07b204ec067041a02640378087009a009c29c91c5066a0a8c951896112aa537c0d5406f80ce01bca7a802c80e305fc1c3811e80df01c4037802d00ce640404e822e80e30a3c037c0bd005900ae01680bb0061009e121820d013203a4043804d00ce026c00481e90336067c018938909de07b4013822f09f2074c01581ab036e083c6b0814700de0792015c20d0132021c0268067006613e40e986a9013607a49c493bb12c625444b38a2d009e067c0cd814122da01c40a382ab034a35840f282db0d7600ac44f4027841a0264043809b00ce01340cf80271245020e27c911680cf02641068067010e03a404d8539010602fc0d181e903e600c411785bf0e4e33549b280e112c2270400a81b925564a940a3850d1936106497b41a3817a019a091d2ab028d02fe03380bb001d019e033835f001e07cc01681f703f2048c018406790ea083404c804d013607a4117802d033602fc01884b506420934b5281e7028e068c161806683cf066c8b684ef03560f440f6409d83560a74070409b8566026cc8082a505920acc04c820d0136021c07481e726ca25844b6809c8593090c01841e783ce051a160c0bd045d0ace152835f0132083404d808701d2090c308877b006207cc9b28cd512c2259c070922d12da26ac51682b3060606e4952850d258209349f981472b9a0272159c33d0e4e1ed48d587552be60de4a6192232c9d0a9611780bd01350a360488387024d026e121809b01320d7c06140a5814a1a8cabb409b8486248c117820d013200b412180310066013404d8009051a255c97092c13026051c04ec3870355026e0188033009e0b6429c877b0ce60c84146895322e62ecc04d809d0a76072419a9295049a60aca2582f8851b0224960981319ea06aa0b8c0bb02e1096e18e83a884b3069c1524035806a520a031c04900c5081600c8204848b639c19c4231803204b2112c4cf0de903ae267841681cf19dc075406980d2039a00bc35f002d075e308807a82bb09449ed4121875a16aa075c7e70e29028e090815c80cf564421382310a321cfc27482c0809b016c070802d009a003c11793e512a645cc9b28030809b0384016803b009a14e41af8875051a091407580a303a61fa425a83290546013c0cd984d2d7e051cbda821312a607a48b992a3066a4ecc1cf802904a2019c16840a38a7202fc018804f03f207cc0fb819b06162b944ad895312ba12d40da96bf144645cc0a398232546028c04d40eb817e2eca051c5c30322075c1658a9315360e3c2348a8e809b016c026802d04b2003c051809102be05dcc9f93648147003cc4580a329be53c44a9895722e64b8407594f129be255c97085670332003c16285c32a1103ae9b28387029e4b0408540a38146089414e80ea84b306ac1af8875005a622c12c80e1051a02fc12d87e90062537c0cd89570bbe4b841c3814684b7066429c830f05920c2cc50935512b6254c4ab8959144645cc4a892e113fa608c15982c5009e050495192d300e20cd40e482ab04b660ac83442c99eb6537ca788957046e4b84960838702550b160ff92c11e710ace2b385c3019e4d9a146c04d00110966146800f0185091627c82a2809b016c1488259009a06dc122828f009e03841178cd5060a0ad40f98aaf033617946b087bf03c909161488259009a14e43bd835f10ea0a8c070819b056607cc1858ae512b6254c0928a2322e64b4c0e49289028e09f429d97db048a0794a259781111612d46b842458a7619cc2e781b7097e5764029824502a24ffa159c1b70fd20c8cb7282a980f60792151c0bf00610a860368922851f003c018428d817e248a08bc8f3022d096612c828f01c206ac0188141051a08ba14ec1410519096614782910356013402d80e13116096414cc7e91aad096629c80830062013c0a0819b03e60c2c572895312ae45cc4a892e125a601c40e48259052b032c0679323028d0a46147892284b306f4172830f19ea2a4c12c428f851e003c02d428f817e016a143c0e9005a1a7c143428d806e013c15a894c850f4aac10680c7329614e414281ab0062051c28081870b4e0d6a142c143027e05da141c1d5023d09e61f286d52a45070614883ea837758e471692ae826710b482640a1a4d6028497540db861e)))) (q (q (ReplayFast.packedGroup 6 0x5840e9818b01c20c1ca064021807e01341af8099018a06fc026835f0132027c04e801100a619ec10180c5007e0104010811704622c3424e8ccf142a163c66b831b012e32cc283850d005608ac2608cbb09020e2c1b087ab0e1a32c2015c153081e2eec2d28cde80430274a6981db008259ac2c584b30aa258e466885ad19bd004601f8041013e013404c80d700d215042ed8073034e523ca31944903ea017c01580210d0249dc98d84a9012a53541af91f70a9a0042015d48f03ea176c0d394490a82035c02088cd0fc212a428687a10f4e54a4700802b2636054c43093d52fe1017e0d39463022e523c0fa85db034e51242a080d70082017ca6987dd140209441f58153306a4f541ce856e80e701a404f86f880d3027c01f804d06be026433d8069034e028404e807f161a127408b80730a1646dc08e94491a6a50cc8fb96192daa37346e985a517e101ce04c807f0142069c33d80d70082025c12c85110a321774098858902a601cc50080b923ee04a49c680f705121e9a03fc1a728c6035c0208231014a025c28591b7023a512469a9845029a5b5499482e900fd029605081a701ae010412c85110a3204c40398a0104fe029405cc2f52e6102969c696d5119e1eaa050c1a701ae010402f8a01014209640c0809705ee1434ad040a180be035c02085dd05c204c204fc04d06be0264063803f00d20104b1840899776333c10d8c1e807f00fc0d54077832a00e4044836a807f01dc01f813f0012198440c814725561be204ec6550cc2080203bc03f013207a400481d500ed02264ab809f12b100fe01f804d06be02640634069813a013201fc04d013a147c35e804d013a00fc034804d06be07a40f681010caa14dc2be81d3130a08c40a3867f011101a609f853d03d219540349765028d02761af83f6811306bcb1681cd293220f422099550ae901a628f86de809b08bc03480bb009901de33d8661035615c409f856717ea11e4668404d809a00b2034c057007a248a030d4cf01c1015e000815a80ab4774046404d83e6000403080570002056c11781ab027e064c91d8959132e656c0f4804d028e072c0f582bf043e191c3368009091e07943f288b3269d013602b81ab03260384185813f045e622c0268055001201a40b081d30d2e06c45d28c4900fa0e5c37940698002056ca6980a103d901560c9923b12b2265ccad81e90bb6255c970805480cf1f0c084405783e600040308057009a01040718875000202640ad822f033603840e9803b061652c434b895b12a62564511899f22e6265c03380092e0e051c0c481cb26a60ed491c81ed133a09b40f4853d05720abc03481e50fca0d341b489d7119a14342c3922508061dfc1f5406983ee07e433683a10442088c3ac813b128e12548bf4067a96225644cb895b133e254c0e98697061608bc000815b01c6178433081970eae222c449889503ca019c3f284b7028e112c06b81a92c720434af5811480cf065c8b7803b0396576c1da822323aa09b202bc1f30002015c030c15b299e08ba02bc04d0002021c0ad80e129a600eca5881ed27f2254c02b814722e651649fd81c903d24a2437c404d924608bc000815b007b00c4013c4ef233607b2000c0270002016a015c0d7034e0534bb0843306b20fac994824b0a1d0006015803100c200fc000963100110006030800103e601340d5813f005600c43308819123e051a000c06700120004117804d035607e40fb803d005a00ac34f803080cf0004117804d035607e40fb803d005a04fc330881902450136026996300c3000401383f6809b0264030808703e603040cd802b0062013404c81bf00ce0cb40b8406781c20c1c955831b028e062c0e585c315260a5a030c04d01c607cc0fc81f7005a0184a7e94b1013a0382031c18b032e0972029c1cb05050136000822e805701b40008099004e031a000c0010056021c0138066804319b4330820a800301b4000804d00425a6c0f94021805602fc02987272dda0d7c4038043061a09340a380212c0217a4ba1834103360faa029c04d02ca02e40b281ed017e00ac0cd95e50d46010c16b830d255e210c126835f100e02944bc85e92d4a06ac40e932900724fe426980df028d013602182d7061a4abc126802b010e009c04c804d2a6a017ca01806305250136af2830d008606ec16b824d0ef601340f98737276601dc1c68ca0809b579418682d7008602fc01585390e860cdc34493372f660cd420c8ef32b22051a000c06900a600ac05f80270a7203840768001001200eca45895322e645bc90e835f10ea051c0cd81f30fd20132000c03b000202244a9917322de002490e8147034a036a076c0530056038405f87272962254c07681332dda098c0a381e90bb65372099c053001103b601580bf296225644cb895725c2254c393803b004e000400496ed04c6051c0d581e90bb6015206dc03b0432522c4ac899712ae4b843308197205a04fc97195170442032c2de98608003064c000409fa5c2265c02a406982f6074a02ac661027e4b8c11080cb30c1014e0bd81d301c2014c14c81f280a700c40e982e303360d7c43a80bf005652c44a98959132e02840f6805f00d201540d58041148a651409a814b07d6014c099814680a7066c1af88750312072c91c822103d219b402981e480ab00ac05f94b112a645cc0fb819b03f2) (q (ReplayFast.packedGroup 6 0x4f403c4091811a45aca8540898fe2002a042c7b1265501fe970803480ef06b4004803f807e02c401f80b700ee0244044807f010a13bc0838235047d024612f8271046a09d2044c03f00ee02243308197012202d47ad823502ad01deb8880768123050cc64948c811302dc02d4085816a021203bc02d016a01dc0928085b15e3d4203fd8af04e501de05b8077016a3ce402393932e2646fc0538419039200ec486921526ad01de05b8033008e5c4c8df8419039224344a9895922de265c9ab904b0cc24ba2022d713237e12141bf403f807a002200ad583002a5eba01ec22f007e0114056803f011200f402d807f03e606ac01680910b7a01da03fc089007a011402d866103e601bc0a3974d13fe2574a7e807e808b022401e81590ae207cccc6805b00de19841428bf717ea248c3f98931124e246c495867b0db62fbc5fd8bfd17f218440b4403d80b6022402281f3331a056c0cd819f00b202b4016803d012a051a01ec5c3010a07cc0cd80eb01c20c1c39381f703f21984036803d01f200ec47a925712b6254c4478a232f26460434a868d13b608ca04ac1fb04a22802022c08900b607cc0188143008a0322049c18b314e311c62581e512620f6a022c045037e00c418d92ab012e051c93a818b012655dcbad96b31d3a2eca049c0e1060e0ad45ca85b7184d0226117809300b6022403f806f0ae219840ac828517ea1a0449182090a4200b2049c05b011202442e18737063a024c0f88146812716fc0f440918cc2545c0d5408980b60224cb1802d02b6010402c849f063a34240cd81fb07f61cdc2238661012203840a381d300760c143dd925d11ea0cd42af967903b222a2048c6db063a342439b8447032e02040208059093e19843a181fb0122051c2e181f903ee03840f6803b060a4f94262853111ea256c4a989bf0abe15842b2899f22de1cb439780931296091c0908a0d07621a6a048c04100b2127c18e8737088e14fca3595011d3a052c2c399452d661c3469b82a88113658c064407980f200c203fc0ad005901e607081ed056a0144134403f801200fc03e4071808a00b201fc07f001e083404c803f1eb603940ab8177061262840ff81ef058a0c249aa895725c2254c8b7895b1356628439381990f6a294c01c92510ace02042e180cf24924e0cbc980ef01ea11c47a88139251e077c19a898f06ee0de44d981dc807f025401f80d321ba057c1858567033262849aa814f12ae4b841c3803530ce042a01fc033007e09ec03c817d25a20ad40a085670332509a01fc00f007e078c0388089066a059c167408986124b444ad8a232302255c9708a2d13561c9c01987b524ae224c447889509de467c1bc95f306ee0ac415a820704de09ac048878b2d96159c0cc803508da231c066934c80e340b4a7892c1046d00fe277803f010e01c4095812720021ed415a94f12342100408f40718066021cbda895312ae27c49708387051a40b415a87b523420cd4ca3808900e102660ad822f03e60a3c393998d061200cc92b888b112607946cd828f045e07cc968895313e2021c00780e1056a4684277833503da651c0f480898a6a192437f407f80fa01fc044828f012b5eec0198095028d02260da804929e60a3c1e08de3065e02240da8149065e5674bdd89792aee342421082772b76036499a4089806606d42e181912f6a25640f289fd0cbe5cb42f7888b0abe118c11e811080ff08bc007820d00fe622c04480a702ee0c142b3819926aa62844a9895712b245bc97089fd058a170c0679249270617cc0778471329e04e44c881de8113622c0448095af6a255c28281aa80ff0a3c03f8089930e051a03fc033036a003c0c897b512b203840cf819b13fa0ad41828737063a111c6138d09257a0b9c2058405172a118c44586ca80fb02bc016407381d60c541129259038e0b7c034c7f11895019e187998080a70c14120404fae0e051a026c01903e50036006800a808f065c228403da962023483e81972179003602f80668007466468540018002056c006803d008e06cc02280530006013ca79806d0336248c39e831b024a27848bd839105fe1084026404faa9e1b72023c0470006013c029803d001a0b0407081ab056a0504134894f12da1cf49608069028e0e1c0044047807a003403981b3008e58bc19683c1029253cc0cd9577054e12c40a8846310762472039c00d007a014c00182a1037258bc2b88009065a011c03692c1049a051cb0a80a3035605042b3818f173d01a628f847c80bf1eb43e5800a80a701a4029803d0006017c118809903d2051c13e81e50a6e1724ab2865312ca13bc50281ed0b52187a034d2ab0079017e05e800c80af074c34b80e080a7248c006800f017a00f2001c03d00060032026c01b004615249ff403f81fe1ac408d403d813200fc03680c3007e01b427c803d03a500fe006828f05460036006805a804308445c880211835003602b8019001900ae6218c3f00fa0d9c6134021826a0874044400d800200340ad40118316629c4fd8666801b01341af8099018e027c01f804d06be02640088021018a00340f994d3000206fc18d80090cc2051c0e5818b0b8600ac07081ed060e14cc1e48c15188e12bc31686670f523142015c18b06a20b7c2af97452e9a04d4cc5400d8022027c01f81f3009a0d7c04c80c5037e002418d8147001a) (ReplayFast.packedGroup 6 0x24007802d000a00c424e809503e64fac9f4833332c6038400f81ab056a59e409e83352eda26a41bd4095893a018403b8009000a00c4c53931f13fd01de007802d000a00c428f85cf014a58bc30381f301c219c415a8307028607943e5849d2aea26a41be4061801e00b40c3818b03560024013c0712c61003e0028087004e032400781e9004e08bc0028031006602f4030895b2b1a07cc4c384fd028e5ed40044061804e08bc03b830900c207ca03bc00f03d2009c1178077018202540ad87bf13564b0451188e1000a00c41bb82ab056a038418a975b035633d403081f30fe6608c62581bd001103060f2955b014e025603b800f03d2009c1178005006202f404a81e5119a282c02683090f5a1f848cf81d2812b009c117800500620134968895b13560c2403b80bd0f960ddc15a808da51a0382042c1bd1b7501de0138005010e003c0f480bd066a651c5d9405f8e86017a007c027045e021c0028031017a01840f992d112b628b427781ed0a7e019403b808d02b6137c00781c9251e0cd406480852ab60792007c027045e0014018806103e64b444ad8a23011a056ca85888b0e4e14d405e808712a613bc0f6807713e2184418480330af648cc00781470b920054983861f00b606ac32397d2801f009c11780bd2f3a003c02d408d800a02f4043802700c208bc01881f309de07b403b80650a7e0c2430883570e7a49a49828509025e03240e482270452051c2c593070356044479d801f020501de03280a70a4608b437540618176018402d802700ee556c0828d5680ef018402d819b037a22ec92782dc80c3009c007822e804f021c0cd80bd004e00ac02d98af046a07b40f9853f00c60024122820480bb02f403184fd001100ae05b80bc804f056c02680050062004c940895712a2256c4cf8033299e00ac013805581c2074c02b82bb2cf9011e05e8047001100ae05e8005006202dc0a1805a802701341858060801f021c1069287000b02f40158617017a00ac00c81f300b2151405a800f00b608bc060802d06120174046895b135625644cb80a103ca0254004866113fa01dc0a385c30be2223c47385610aca00e40d5804112a645bc4cf81f703f201540b68223026a051409d80cb00260014248811306de0ec4070826704da1a548c140a18cda1f2c4744095817a00ac00c80b5001e016c11780c1005a07cc02e8077028e00e40d58041061202344a9916f0336067c02c81c32fca5584aac942d0c8e19c48b181e90392506c9618054807300640f98309011a25644cb895725c2254c8b7895b144607dc0fc8039019e513409f92e303d24ff4aba80090ad2158c0f2867113ae23340e48a5d043e140c2e6848f116624e43d687e114a61d5434981d280ef030405e802b003200b405a822f03e60c24007805b00ba02344ac899700b201dc05e819b033e016404a407783560d5c01fd1630e02031a000c001007d01d6000807480bb030405e802d016a003c02d804f832e064c0c48009009e06aa015c02b018a030402e80a7007b070c0c280bd016a003c0cf819b035600e403b89532b1a07840f9803d01c101de0e181ab007206c40a3815b033602f405a800f00b6067c2f0818500b245bca2681e909fa01dc0f9895b12ae663c393830914a626ac9708691013e03840218315049a17a414f828b005e58841e1843b01ba4b7497b409f817a02d4cc7815b0e4e0c24529800f00b60244414916f289a07a4067803903ee07e434a809f04c20ddc1be8335093a5bc40e497bf2759027e05e80b5001e5ac402d405d818200b201ec31d1a121cdc02c8043049a26542f48979005e5884050855301ba0852015c0c1005a00ac06280bd016a003c02e805b0336051c0d58225032603840f08959132e00f404f926b2eae031e0e480c3abfa07a2052c5cf2ded017605e80b5001e00ac060816308ea031402c805b02b606ac01c805d03d2150c03b895b12b226ac4cb80a503e6663c18480911116029c30486470ce223a40f240a5800202f402e80c303d101deac680a509fa07ca02ec02b0356033c01c80bd016a003cac1805a8057031406080bd016a003c02c80412ee2127c063802b0052032c06c805b033600b40a3818901d603840f0895322de506c0f4807702220f1496e805c80ef0004060802d018a02f405a800f00b6066c07580e103c225644cb813500ee55d4bb581e4807b000405e80b50bc200f202ec3bb2612040a015c0010082043c03b811500ba04d4c1a80bd00b200bc063849f2ee2031406080b5001e016c0cd802d028e4c24126818901c20c140f0802b12b2114c4cb924f0c12511405540c7800202f402c8041093e5dc450080d7306a01dc2ea944903365042062c0bd016a08ba061c4fd00ed030605680bc817f1f443e190dc817b00040d6409f814a0552031c5e10175011e0cd81ab00b607cc11780b1068a011c0168523046a52340ad89590dd627f42de930103ca0fc404f81e8808f02c4023825f3066018a023d833008d027e04f81c90535027e39e89fd132e0d7c43a864f271e08842af8135061e61bc03381a102ba007cabc843b013d02ee000801900ed02e601881e9035625ec0a3409186120242053c00100ed0296000877b00ed028e10680e88143205c40186a51b9102163938084813f043c08880d53011027696e82551039026603681ab045e))) (q (ReplayFast.packedGroup 6 0x7bc2a1801b002e02dc05392951196173caec928f066a161c057801f0aa218fc0599451004220741638845099600c40f9815b045e00b4184939f25be074a010d4510a86006c00b80a70b9e57640f7858700ca007c33a863f10065f2c8de80fd01f6591425e91da803f02bc037401b83de19d400b9479014d005e9258065002b02cc5d94013a502256c4ab89ab12a20ad4b0f8269091e04d40424011802202bc00240118022006403a40118ef6004404380a3000900462f080a6800f0834002c011014e001401680072c5e0382002c00701c2016c043801102b602f4002822f046a4e4c0f940059882001c0708005035602f40cd80ea800b001c07080050026038c02180bd00b2066c0cf832f049a25e40178555086e56ec372401380b6064c05e80b5045e00440ad81f3331e1c9c1848a530d2202f405a822f03e60c24008998f000e0384021808703364964039831505be00f40344011817a0234003c00500b602f412b800706be02d4058830f006200b401b801100ce5ad49908013011610640a381c912a645bcb7081ab003e005a008c0bd000e016c058815b315e08d40f681f300ba5c440224007800a157c02d80bd000e0044016831b2556005400d81f332c61cdc05c868f014d006e1178007002200b418d801500620ad4955814704ae016c18380a7038a52440d58187027a309c2088b94802b66f40534011800e056c11780050abe016c0fb81f90336067c05e803b060a013c047895b12ae288c4d592e100220cd41a78c45003607cccc7809123020ddc1bc95f310521a5413082ad091e124400a814703f606ac07880f5026e032c06889c32c4a1ff44478008802b0c14027803b011e256c4d583352d9e07940ad809111161c9c05e834f12ae4b844a9808704ae066c0cf801503d2029c2f0803d0ce2027cbcd81ab00d60eec0fe80208037004419a822f00b60c14027803b011e256c4d580070e6e0c7400d837706f20adc24e81d303ca0fe4053401b8f5a355c0534011817a0044032805917650046008873703e6144c117805b009e021c00380050336067c05e80ab0192072400d81ab0d6e029a00dc3050076023c4ac8997017a006c0a387010185006e182803b011e255c970895b1356254c15f809e802308bc02d8305009e00ec047895725c225444a9916f12b626ac0438081000e056c12b8005017a004400d82fd06020c7401481f3004606ac0648025004e14442de80ab2f2607b41cd9500804f02f422b8543015207a40c1944d028d00960f980870a4618042f09489013e051a011c05b04ae08bc182804f0076023c4ab89510022006c17e831d03e60c04014985512a6021c00380c902b61c9c0cd819f017a07ec0a3801503d2029cb7881c315a9006e117805b060a013c01d808f12a645bc0438007000a02f40cd819f0832109c214814702de07a42a180ab01920724b70816b0356032c0538041005e15ac2b682f50139004611780bd0046006c012806500b20bec180810300f200c421f8135021a0262003c00500b6001c01880370192009c39e80bd06ae0134117831b25564fb497f92f5028e0024123802508324c140e493570022260c0f2899f00721d6c0e940278e7a02f41ab804f005a4aac9f6814703160022003c22f017a02b401680270356001c0c48197028e5c1c0044007845e009c05e80ad005a01642af803b009a08bc18380bd011625644cb895b133e26ac51183570a8a006412b80a103ca00e40e98057056e54ec15e96a9000e1d64281872b11ce1da201cc9d50461009e05e80ad005a00ec026830700b2022c4ac899706ae064c01c803f028d007e01680bd016a00c40c498dd12b2265c4ab895112b6267c0cd819f028613bc97681ed03d214fc2e7801f02b608d40f9885d0a3a115a00fc0bd016a00c4026811900a9005e00480bd045e02d40188063008d0016007802d000a0184117400580b6005c0d5801f03d2003c0168123000a00c409e800f005a51340e78187031a009c8b7849d0012264c0f281c51166183c11040278c9e51340e7804a802f007c0f4805b001e00b405e8077045e02940a381cf01821d0c01380090022005c0498071060e0384bbe83c1252e4c64bf44093837e001401882ab056a038419683c110f501c600f81e900b601dc0528147039e08bc0608027001200440f2818b0c9e017c062823102b614d4393934713f226940c5800f005a06fc0388005017a0cd418d87030126025c61383bb2ea5031602d801f00ee02940a380270012062c0f4800f005a06fc0e780050636309c60a8d07090d009e007802700590306007802d32c607ca052c00f255600b2030c0b10179007e007802d00ee08bc9558061009a003c0168077045e4aac00f81c5014d01de05e80b100df003c0164061801e00b400f81c5017a018418380e12632029a030c00f005a007c0df81c50636016c0028031035604f4004815900de2f2200fc05b028e0184007802d003e02540f2831b00ed02563e587bf009a056a03bc0050062003c016809501c20ad402d807706be02ec0f9953b331a0c1c0e98c27014a025c03881ab082204f45ca40a5a4b6049204ac0bd27d607cc98c998c803f016c0a3806100ee003c016801f012a029c98c80bc812b003c01681e5017607cc1af80050062038415a8307014e0c6c6258c270fc20baa00fc06100ee) (q (ReplayFast.packedGroup 5 0xa400e803300720724326825c8017001c0018001014e00ec0f24009800e000c00280010016003c053803b001253c488e400f8006001c00080130415002e00380050002004400c800b001e005410b8017003603cc27882c8803700cc19a80490591005e0038031000208040e48021260e417a00ac00505920014000808300220054007c019004e006c0074015b14213e402140138076029a001c007017623840098087000e001402280010005004e0168023000900460538007800a0044c9b8001000e07cc01f8045004e00b4037804125a2157c0f6895725c200549199589006e012c67a80348023001c0f98023008a009c00080e1005a01bc00b82b5008207b48d0801d003e0cd401595890029001e0228011005e00fc0228125008a355c00c800702821f9c0008011005a147400f8015074a48cc03781e502b607a401b917d1182194c67a8c0d04722eba003c001002200640e9800700de040400a939b0026011a017c06d005d012e14a80048093467c0134047803e09e201dc0190075005e00b8026808b0b240024043800e40aa01fc007035500c60038178801b001c0ba400982e6001e0048005048600c40008007003a007c0118027005a01bc26f92332b1245f444280331d1a0382003c027000a00343d68007000201ec00c819f03ca029c0db80e6801b00140f98001002d002e3d6800d04a61eb401f800a800f001c148400f8612014a004c1ed00820012001c02703d200b40f9800f00120794968855f0005010612198ac802f005c02f403f802e02fa01ec0170111003600b800c8077005c096400b802e002a01cd3b1017900debce80bc80674a3c05e402f802e0322015c0ab017900a62a280bc804f005c117402586ae02f2011c0af017900860f180bc803f14fc05e401d80ca02f200dd6270179005e0158004802b55b405e4013902e200c2ba4001817a005c00985e10001004e03e801b10a622fc00e8015002e02cc0f785430026134403280b7251e49cc19a88d91026200440880a7099a07940ad822f03e600c404a872706124b440199257233e256c4488a23135628b48c08377049e1e2a009c013016e08ba009c0b30062007c2758305002a19cc0f281ed012a0144009401f8012026c33985cf0066006c45f8015002e13f40f281ed02b607cc04a85310e4e0c24968925712b6222c51697d5264d006e00b801a803b005400b83d9102a236400dc90f014d00560f78017014e006c00a81bd116612e4aad964500d64844231845d05e64a3a00ac015003e157c00b80b303de02dc05780a700420074024932309fa00c40f9822f005a06ac968829519ea01fc4ab40218cea) (ReplayFast.packedGroup 0 0x28009000e002c05d8003000200f401182c9004a0a040038faf001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42058 : (runProg 6 (evenMask 217) (s42058,get4 s42058 0) p42058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2931 121),(R (R Z7178 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z771,Z3750,Z771,Z771⟩,⟨(R u27 Z1404 27),Z5033,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2373,Z5814,Z2373,Z2373⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u121 Z3142 121),(R (R Z7424 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z929,Z4100,Z929,Z929⟩,⟨(R u91 Z1586 91),Z5162,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6178,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z497,Z3280,(R (R (R Z7742 u34 34) u98 98) u104 104),Z497⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4364,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5349,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u36 Z2666 36),(R Z6569 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z669 u69 69),Z3446,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1231,Z4704,Z1231,Z1231⟩,⟨Z2207,Z5508,Z2207,Z2207⟩,⟨Z2811,(R (R Z6907 u34 34) u98 98),Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z2947 57),(R Z7230 u104 104),(R u65 Z23 65)⟩,⟨(R Z799 u8 8),Z3811,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5070,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2406,Z5854,Z2406,Z2406⟩⟩,⟨⟨Z326,(R u94 Z3188 94),(R Z7467 u104 104),Z326⟩,⟨(R u91 Z977 91),Z4160,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1629 u30 30),Z5183,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2568,(R (R Z6309 u34 34) u98 98),Z2568,Z2568⟩⟩,⟨⟨(R u91 Z541 91),Z3301,(R (R Z7764 u34 34) u98 98),(R u91 Z541 91)⟩,⟨(R u94 Z1132 94),Z4472,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1941 101),Z5386,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2698 u100 100),Z6676,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z699,Z3508,Z699,Z699⟩,⟨Z1254,Z4913,Z1254,Z1254⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5589,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z2853,Z6940,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z2980 121),Z7279,(R u65 Z63 65)⟩,⟨Z822,Z3859,Z822,Z822⟩,⟨(R u94 Z1535 94),Z5090,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2432,(R (R Z5991 u34 34) u98 98),Z2432,Z2432⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3219,(R (R Z7527 u34 34) u98 98),(R (R u72 Z401 72) u104 104)⟩,⟨Z1011,Z4248,Z1011,Z1011⟩,⟨Z1657,Z5239,Z1657,Z1657⟩,⟨Z2616,(R (R Z6454 u34 34) u98 98),Z2616,Z2616⟩⟩,⟨⟨(R u44 Z580 44),Z3319,(R Z7807 u104 104),(R u44 Z580 44)⟩,⟨(R u85 Z1175 85),Z4592,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1998 101),Z5416,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6787,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z715,Z3577,Z715,Z715⟩,⟨(R u94 Z1350 94),Z4935,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u37 Z2284 37),Z5688,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2869,(R Z7014 u104 104),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3096,(R (R Z7357 u34 34) u98 98),(R u65 Z125 65)⟩,⟨Z898,Z3883,Z898,Z898⟩,⟨(R u94 Z1551 94),Z5120,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u44 Z2448 44),(R Z6070 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨Z455,Z3264,(R (R Z7651 u34 34) u98 98),Z455⟩,⟨Z1033,Z4299,Z1033,Z1033⟩,⟨(R Z1814 u100 100),Z5296,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2650 36),(R (R Z6547 u34 34) u98 98),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R Z617 u108 108),Z3384,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1202,Z4656,Z1202,Z1202⟩,⟨(R u44 Z2118 44),Z5479,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2790,(R Z6848 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z751,Z3666,Z751,Z751⟩,⟨(R u91 Z1388 91),Z4989,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z5751,Z2329,Z2329⟩,⟨Z2890,(R (R Z7108 u34 34) u98 98),Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2935 121),Z7186,(R u1 Z7 1)⟩,⟨Z775,Z3757,Z775,Z775⟩,⟨(R u91 Z1424 91),Z5039,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,Z5820,Z2378,Z2378⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3155,Z7431,(R (R Z269 u8 8) u38 38)⟩,⟨Z933,Z4112,Z933,Z933⟩,⟨(R u91 Z1596 91),Z5168,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),Z6210,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z501,Z3284,(R (R (R Z7746 u34 34) u98 98) u104 104),Z501⟩,⟨Z1111,Z4388,Z1111,Z1111⟩,⟨(R u101 Z1890 101),Z5354,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,Z6586,Z2677,Z2677⟩⟩,⟨⟨Z673,Z3454,Z673,Z673⟩,⟨(R u72 Z1235 72),Z4720,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2217 u108 108),Z5525,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2827,Z6915,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2951 57),(R (R Z7252 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R u72 Z808 72),Z3820,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5074,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2415,Z5866,Z2415,Z2415⟩⟩,⟨⟨(R u72 Z335 72),Z3195,Z7478,(R u72 Z335 72)⟩,⟨Z985,Z4180,Z985,Z985⟩,⟨(R u94 Z1636 94),Z5189,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2580,Z6316,Z2580,Z2580⟩⟩,⟨⟨(R u91 Z550 91),Z3305,(R (R Z7768 u34 34) u98 98),(R u91 Z550 91)⟩,⟨(R u94 Z1136 94),Z4504,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1960 37),Z5400,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2706 37),(R (R Z6721 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u94 Z703 94),Z3548,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4917,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2235 44),Z5596,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2857,(R (R Z6972 u34 34) u98 98),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 (R u27 Z3003 27) 57),Z7293,(R u65 Z69 65)⟩,⟨(R u1 Z840 1),Z3864,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u94 Z1539 94),Z5096,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u44 Z2436 44),(R Z6000 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3239,(R Z7531 u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1015,Z4256,Z1015,Z1015⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5251,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2626,Z6472,Z2626,Z2626⟩⟩,⟨⟨Z592,Z3339,(R Z7812 u104 104),Z592⟩,⟨Z1181,Z4608,Z1181,Z1181⟩,⟨(R u36 Z2028 36),Z5445,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2762,(R (R Z6819 u34 34) u98 98),Z2762,Z2762⟩⟩,⟨⟨Z724,Z3593,Z724,Z724⟩,⟨(R u27 Z1363 27),Z4957,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),Z5703,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2873,Z7025,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3102 u108 108),(R (R Z7361 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z905,Z3930,Z905,Z905⟩,⟨(R u27 Z1558 27),Z5129,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2452 44),Z6094,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z475,Z3268,Z7673,Z475⟩,⟨Z1037,Z4304,Z1037,Z1037⟩,⟨(R u36 Z1824 36),Z5312,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2654,(R (R Z6552 u34 34) u98 98),Z2654,Z2654⟩⟩,⟨⟨Z634,Z3390,Z634,Z634⟩,⟨Z1208,Z4664,Z1208,Z1208⟩,⟨(R u44 Z2133 44),Z5490,(R u44 Z2133 44),(R u44 Z2133 44)⟩,⟨Z2795,(R Z6859 u104 104),Z2795,Z2795⟩⟩,⟨⟨Z755,Z3691,Z755,Z755⟩,⟨(R u91 Z1392 91),Z4997,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z5793,Z2345,Z2345⟩,⟨Z2898,(R (R Z7131 u34 34) u98 98),Z2898,Z2898⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2939 121),(R (R Z7192 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z780,Z3780,Z780,Z780⟩,⟨(R u91 Z1428 91),Z5049,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,Z5843,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z285 72),Z3169,(R (R Z7448 u34 34) u98 98),(R u72 Z285 72)⟩,⟨(R u27 Z941 27),Z4128,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1614,Z5173,Z1614,Z1614⟩,⟨Z2541,(R (R Z6254 u34 34) u98 98),Z2541,Z2541⟩⟩,⟨⟨Z508,Z3293,(R (R Z7756 u34 34) u98 98),Z508⟩,⟨(R u85 Z1124 85),Z4440,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1895 101),Z5361,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2684,(R Z6614 u104 104),Z2684,Z2684⟩⟩,⟨⟨Z680,Z3465,Z680,Z680⟩,⟨Z1240,Z4904,Z1240,Z1240⟩,⟨Z2222,Z5535,Z2222,Z2222⟩,⟨Z2831,(R Z6924 u104 104),Z2831,Z2831⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2956 57),(R (R Z7256 u34 34) u98 98),Z35⟩,⟨Z813,Z3829,Z813,Z813⟩,⟨(R u94 Z1527 94),Z5081,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2421,Z5872,Z2421,Z2421⟩⟩,⟨⟨(R u72 Z382 72),(R u94 Z3199 94),(R (R Z7502 u34 34) u98 98),(R u72 Z382 72)⟩,⟨Z995,Z4212,Z995,Z995⟩,⟨(R u94 Z1644 94),Z5201,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2589,(R (R Z6364 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨(R u91 Z558 91),Z3310,(R Z7774 u104 104),(R u91 Z558 91)⟩,⟨Z1140,Z4528,Z1140,Z1140⟩,⟨(R u37 Z1970 37),Z5405,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),Z6746,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u94 Z707 94),Z3564,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1307,Z4921,Z1307,Z1307⟩,⟨(R u44 Z2239 44),Z5650,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2861,(R (R Z6996 u34 34) u98 98),Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u121 (R u91 Z3029 91) 121),(R (R Z7310 u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3874,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1543 94),Z5101,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u44 Z2440 44),Z6016,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u1 Z415 1),Z3247,Z7554,(R u1 Z415 1)⟩,⟨Z1022,Z4271,Z1022,Z1022⟩,⟨Z1765,Z5278,Z1765,Z1765⟩,⟨Z2639,(R (R Z6535 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨Z603,Z3353,Z7845,Z603⟩,⟨(R u85 Z1187 85),Z4624,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2093 121),Z5460,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2771,(R (R Z6839 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z729,Z3614,Z729,Z729⟩,⟨(R u91 Z1379 91),Z4962,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z5734,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2877,(R (R Z7058 u34 34) u98 98),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u57 Z3112 57),(R Z7372 u104 104),(R Z162 u8 8)⟩,⟨Z911,Z4064,Z911,Z911⟩,⟨(R u27 Z1565 27),Z5136,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2464,(R (R Z6131 u34 34) u98 98),Z2464,Z2464⟩⟩,⟨⟨Z482,Z3272,Z7682,Z482⟩,⟨(R u85 Z1069 85),Z4320,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u36 Z1828 36),Z5321,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2658,(R (R Z6556 u34 34) u98 98),Z2658,Z2658⟩⟩,⟨⟨Z643,Z3417,Z643,Z643⟩,⟨Z1216,Z4672,Z1216,Z1216⟩,⟨(R (R Z2165 u98 98) u108 108),Z5494,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2801,Z6870,Z2801,Z2801⟩⟩,⟨⟨Z760,Z3697,Z760,Z760⟩,⟨(R u27 Z1396 27),Z5005,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),Z5800,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z2908 u104 104),(R (R Z7135 u34 34) u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2943 121),Z7199,(R u1 Z18 1)⟩,⟨Z787,Z3787,Z787,Z787⟩,⟨Z1447,Z5061,Z1447,Z1447⟩,⟨Z2398,Z5850,Z2398,Z2398⟩⟩,⟨⟨Z300,(R Z3181 u30 30),(R (R Z7452 u34 34) u98 98),Z300⟩,⟨(R u91 Z967 91),Z4144,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1624,Z5177,Z1624,Z1624⟩,⟨Z2559,Z6282,Z2559,Z2559⟩⟩,⟨⟨Z512,Z3297,(R (R Z7760 u34 34) u98 98),Z512⟩,⟨(R u85 Z1128 85),Z4456,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1901 101),Z5371,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2694 u100 100),Z6660,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z689,Z3475,Z689,Z689⟩,⟨(R u72 Z1244 72),Z4908,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2227 44),Z5579,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2840,Z6931,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z2976 121),(R Z7268 u104 104),(R u1 Z40 1)⟩,⟨(R u72 Z818 72),Z3837,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u94 Z1531 94),Z5085,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2428,Z5966,Z2428,Z2428⟩⟩,⟨⟨(R u72 Z390 72),(R u94 Z3203 94),(R (R Z7522 u34 34) u98 98),(R u72 Z390 72)⟩,⟨Z1004,Z4232,Z1004,Z1004⟩,⟨(R u94 Z1648 94),Z5227,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2593 u98 98),(R Z6371 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u44 Z569 44),Z3314,(R Z7803 u104 104),(R u44 Z569 44)⟩,⟨Z1156,Z4540,Z1156,Z1156⟩,⟨(R u37 Z1974 37),Z5412,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2738 101),(R (R Z6769 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u94 Z711 94),Z3570,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1344 94),Z4928,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5677,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2865,(R (R Z7000 u34 34) u98 98),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3052,(R Z7335 u104 104),(R u65 Z115 65)⟩,⟨Z885,Z3879,Z885,Z885⟩,⟨(R u94 Z1547 94),Z5108,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2444,(R (R Z6061 u34 34) u98 98),Z2444,Z2444⟩⟩,⟨⟨(R u65 Z441 65),Z3259,(R (R Z7647 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1028,Z4284,Z1028,Z1028⟩,⟨Z1791,Z5290,Z1791,Z1791⟩,⟨Z2646,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R Z613 u108 108),Z3376,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1193,Z4640,Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z5474,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2779 u38 38),(R (R Z6844 u34 34) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z739,Z3642,Z739,Z739⟩,⟨(R u91 Z1383 91),Z4977,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z5747,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2884,(R Z7074 u104 104),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R u121 Z3132 121),Z7385,(R u72 Z179 72)⟩,⟨Z922,Z4088,Z922,Z922⟩,⟨(R u27 Z1572 27),Z5157,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6138 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z488,Z3276,(R (R Z7737 u34 34) u98 98),Z488⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4353,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5338,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2662,(R (R Z6560 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z660,Z3437,Z660,Z660⟩,⟨(R Z1225 u8 8),Z4688,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5504,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2805,(R (R Z6891 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨Z765,Z3742,Z765,Z765⟩,⟨(R u27 Z1400 27),Z5026,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2362,Z5809,Z2362,Z2362⟩,⟨(R u57 Z2923 57),(R Z7146 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2932 121),(R Z7180 u104 104),(R u1 Z4 1)⟩,⟨Z772,Z3752,Z772,Z772⟩,⟨(R u91 Z1421 91),Z5034,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2374,Z5815,Z2374,Z2374⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u121 Z3143 121),(R Z7426 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z930,Z4104,Z930,Z930⟩,⟨(R u91 Z1590 91),Z5163,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),Z6188,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z498,Z3281,(R (R (R Z7743 u34 34) u98 98) u104 104),Z498⟩,⟨Z1095,Z4368,Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z5350,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u36 Z2667 36),(R Z6570 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z670 u69 69),Z3447,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1232,Z4708,Z1232,Z1232⟩,⟨Z2209,Z5509,Z2209,Z2209⟩,⟨Z2815,(R Z6909 u104 104),Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z2948 57),(R (R Z7248 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R Z801 u8 8),Z3816,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1476 94),Z5071,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2407,Z5857,Z2407,Z2407⟩⟩,⟨⟨(R u72 Z331 72),Z3192,Z7474,(R u72 Z331 72)⟩,⟨(R u91 Z979 91),Z4164,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1631,Z5184,Z1631,Z1631⟩,⟨Z2571,(R (R Z6310 u34 34) u98 98),Z2571,Z2571⟩⟩,⟨⟨(R u91 Z544 91),Z3302,(R (R Z7765 u34 34) u98 98),(R u91 Z544 91)⟩,⟨Z1133,Z4484,Z1133,Z1133⟩,⟨(R (R Z1957 u98 98) u104 104),Z5388,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2699 u100 100),Z6678,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u94 Z700 94),Z3512,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4914,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5591,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z2854,Z6942,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z2981 121),Z7280,(R u65 Z64 65)⟩,⟨(R u72 Z823 72),Z3860,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u94 Z1536 94),Z5091,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2433,(R (R Z5992 u34 34) u98 98),Z2433,Z2433⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3225,(R (R Z7528 u34 34) u98 98),(R (R u72 Z402 72) u104 104)⟩,⟨Z1012,Z4252,Z1012,Z1012⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨Z2618,(R (R Z6456 u34 34) u98 98),Z2618,Z2618⟩⟩,⟨⟨(R u44 Z583 44),Z3327,(R Z7809 u104 104),(R u44 Z583 44)⟩,⟨(R u85 Z1176 85),Z4596,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1999 101),Z5417,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2753,Z6789,Z2753,Z2753⟩⟩,⟨⟨(R u94 Z716 94),Z3579,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1351 94),Z4937,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u37 Z2285 37),Z5689,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2870,(R Z7015 u104 104),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3099 u108 108),(R (R Z7358 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z901,Z3884,Z901,Z901⟩,⟨(R u94 Z1552 94),Z5121,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2449,Z6078,Z2449,Z2449⟩⟩,⟨⟨Z459,Z3265,(R Z7661 u104 104),Z459⟩,⟨Z1034,Z4300,Z1034,Z1034⟩,⟨(R Z1815 u100 100),Z5297,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,(R (R Z6548 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z618,Z3385,Z618,Z618⟩,⟨Z1203,Z4657,Z1203,Z1203⟩,⟨(R u44 Z2121 44),Z5480,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2791,Z6852,Z2791,Z2791⟩⟩,⟨⟨Z752,Z3670,Z752,Z752⟩,⟨(R u91 Z1389 91),Z4993,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2339,Z5752,Z2339,Z2339⟩,⟨Z2892,Z7109,Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2936 121),Z7187,(R u1 Z8 1)⟩,⟨Z776,Z3763,Z776,Z776⟩,⟨(R u91 Z1425 91),Z5040,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2379,Z5837,Z2379,Z2379⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3158,(R (R Z7444 u34 34) u98 98),(R (R Z270 u8 8) u38 38)⟩,⟨Z934,Z4116,Z934,Z934⟩,⟨(R u91 Z1597 91),Z5169,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),Z6226,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z505,Z3288,(R (R (R Z7747 u34 34) u98 98) u104 104),Z505⟩,⟨Z1114,Z4412,Z1114,Z1114⟩,⟨(R u101 Z1891 101),Z5356,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2678,Z6596,Z2678,Z2678⟩⟩,⟨⟨Z675,Z3456,Z675,Z675⟩,⟨Z1236,Z4724,Z1236,Z1236⟩,⟨(R Z2219 u108 108),Z5526,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2828,Z6916,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2952 57),(R (R Z7253 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z809,Z3823,Z809,Z809⟩,⟨(R u94 Z1483 94),Z5075,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2416,Z5869,Z2416,Z2416⟩⟩,⟨⟨(R Z352 u69 69),Z3196,Z7479,(R Z352 u69 69)⟩,⟨Z989,Z4184,Z989,Z989⟩,⟨Z1641,Z5190,Z1641,Z1641⟩,⟨Z2582,(R Z6318 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u91 Z554 91),Z3307,(R Z7770 u104 104),(R u91 Z554 91)⟩,⟨Z1137,Z4508,Z1137,Z1137⟩,⟨(R u37 Z1961 37),Z5401,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2708 37),(R Z6723 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z704,Z3550,Z704,Z704⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4918,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2236 44),Z5633,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2858,(R (R Z6992 u34 34) u98 98),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u57 (R u27 Z3012 27) 57),(R (R Z7297 u34 34) u98 98),(R Z87 u98 98)⟩,⟨(R u65 Z859 65),Z3866,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1540 94),Z5098,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2437,Z6006,Z2437,Z2437⟩⟩,⟨⟨Z406,Z3240,(R Z7540 u104 104),Z406⟩,⟨Z1016,Z4264,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5253,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2627,Z6484,Z2627,Z2627⟩⟩,⟨⟨Z593,Z3341,(R Z7813 u104 104),Z593⟩,⟨Z1183,Z4612,Z1183,Z1183⟩,⟨(R (R Z2035 u8 8) u38 38),Z5456,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2764,(R Z6821 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z726,Z3595,Z726,Z726⟩,⟨(R u27 Z1364 27),Z4959,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2294 37),Z5705,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2874,Z7026,Z2874,Z2874⟩⟩⟩,⟨⟨⟨Z139,(R Z3103 u108 108),(R Z7362 u104 104),Z139⟩,⟨Z906,Z4052,Z906,Z906⟩,⟨(R u27 Z1559 27),Z5131,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2453 44),Z6112,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z478,Z3269,Z7674,Z478⟩,⟨Z1038,Z4308,Z1038,Z1038⟩,⟨(R u36 Z1825 36),Z5318,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2655 36),(R (R Z6553 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z639,Z3412,Z639,Z639⟩,⟨Z1210,Z4665,Z1210,Z1210⟩,⟨Z2150,Z5491,Z2150,Z2150⟩,⟨Z2796,(R Z6861 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z757,Z3692,Z757,Z757⟩,⟨(R u91 Z1393 91),Z4999,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,Z5796,Z2348,Z2348⟩,⟨Z2900,(R (R Z7132 u34 34) u98 98),Z2900,Z2900⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2940 121),(R Z7194 u104 104),(R u1 Z15 1)⟩,⟨Z781,Z3783,Z781,Z781⟩,⟨(R u91 Z1429 91),Z5052,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z5847,Z2388,Z2388⟩⟩,⟨⟨(R u72 Z287 72),Z3172,(R (R Z7449 u34 34) u98 98),(R u72 Z287 72)⟩,⟨(R u27 Z945 27),Z4131,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1615,Z5174,Z1615,Z1615⟩,⟨Z2542,(R Z6262 u104 104),Z2542,Z2542⟩⟩,⟨⟨Z509,Z3294,(R (R Z7757 u34 34) u98 98),Z509⟩,⟨(R u85 Z1125 85),Z4444,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),Z5362,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2686,(R Z6618 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z682,Z3469,Z682,Z682⟩,⟨(R u72 Z1241 72),Z4905,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2224 44),Z5555,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2834,Z6926,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z2973 121),(R Z7257 u104 104),(R u1 Z36 1)⟩,⟨(R u72 Z814 72),Z3830,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u94 Z1528 94),Z5082,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2424,Z5954,Z2424,Z2424⟩⟩,⟨⟨(R u72 Z384 72),(R u94 Z3200 94),(R Z7504 u104 104),(R u72 Z384 72)⟩,⟨Z1000,Z4220,Z1000,Z1000⟩,⟨(R u94 Z1645 94),Z5215,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2590 u98 98),Z6366,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z560,Z3311,Z7782,Z560⟩,⟨(R u94 Z1141 94),Z4532,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1971 37),Z5408,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2732 101),(R (R Z6754 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z708,Z3566,Z708,Z708⟩,⟨(R Z1329 u30 30),Z4923,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5674,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2862,(R (R Z6997 u34 34) u98 98),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u121 (R u91 Z3038 91) 121),Z7311,(R u1 Z99 1)⟩,⟨(R u65 Z872 65),Z3875,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1544 94),Z5102,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u44 Z2441 44),Z6018,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨(R u1 Z424 1),Z3251,(R (R Z7643 u34 34) u98 98),(R u1 Z424 1)⟩,⟨Z1025,Z4272,Z1025,Z1025⟩,⟨(R u36 Z1771 36),Z5281,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2641,(R (R Z6536 u34 34) u98 98),Z2641,Z2641⟩⟩,⟨⟨Z605,Z3372,Z605,Z605⟩,⟨(R u85 Z1188 85),Z4628,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2096 121),Z5461,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2776 u38 38),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z731,Z3615,Z731,Z731⟩,⟨(R u91 Z1380 91),Z4964,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z5735,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2878,Z7059,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R u57 Z3117 57),(R Z7374 u104 104),(R u72 Z172 72)⟩,⟨Z913,Z4072,Z913,Z913⟩,⟨(R u27 Z1566 27),Z5141,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2465,(R (R Z6132 u34 34) u98 98),Z2465,Z2465⟩⟩,⟨⟨Z483,Z3273,(R (R (R Z7733 u34 34) u98 98) u104 104),Z483⟩,⟨(R u85 Z1070 85),Z4328,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5328,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2659 36),(R (R Z6557 u34 34) u98 98),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z644,Z3420,Z644,Z644⟩,⟨Z1219,Z4676,Z1219,Z1219⟩,⟨(R Z2166 u108 108),Z5495,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2802,Z6873,Z2802,Z2802⟩⟩,⟨⟨Z761,Z3703,Z761,Z761⟩,⟨(R u27 Z1397 27),Z5021,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),Z5805,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z2909 u104 104),(R (R Z7136 u34 34) u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z2944 121),(R (R Z7205 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z789,Z3789,Z789,Z789⟩,⟨(R (R Z1469 u21 21) u30 30),Z5062,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2401,Z5851,Z2401,Z2401⟩⟩,⟨⟨(R Z322 u8 8),(R Z3183 u30 30),(R Z7453 u104 104),(R Z322 u8 8)⟩,⟨(R u91 Z970 91),Z4147,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1625,Z5179,Z1625,Z1625⟩,⟨(R Z2562 u34 34),Z6286,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u27 Z518 27),Z3298,(R (R Z7761 u34 34) u98 98),(R u27 Z518 27)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4460,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5372,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2695,Z6664,Z2695,Z2695⟩⟩,⟨⟨(R Z694 u30 30),Z3489,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u72 Z1246 72),Z4909,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5582,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2841,Z6934,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z2977 121),(R Z7269 u104 104),(R u1 Z41 1)⟩,⟨Z819,Z3841,Z819,Z819⟩,⟨(R u94 Z1532 94),Z5086,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2429,Z5982,Z2429,Z2429⟩⟩,⟨⟨(R u72 Z391 72),(R u94 Z3204 94),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u72 Z391 72)⟩,⟨Z1005,Z4239,Z1005,Z1005⟩,⟨Z1650,Z5228,Z1650,Z1650⟩,⟨Z2594,Z6378,Z2594,Z2594⟩⟩,⟨⟨(R u44 Z572 44),Z3315,(R Z7804 u104 104),(R u44 Z572 44)⟩,⟨Z1157,Z4544,Z1157,Z1157⟩,⟨(R u101 Z1995 101),Z5413,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2740 101),Z6773,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z712,Z3572,Z712,Z712⟩,⟨(R u94 Z1345 94),Z4930,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u44 Z2246 44),Z5678,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2866,(R Z7010 u104 104),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u44 Z3069 44),(R (R Z7353 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z892,Z3880,Z892,Z892⟩,⟨(R u94 Z1548 94),Z5112,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2445,(R (R Z6062 u34 34) u98 98),Z2445,Z2445⟩⟩,⟨⟨(R u65 Z443 65),Z3260,(R (R Z7648 u34 34) u98 98),(R u65 Z443 65)⟩,⟨Z1029,Z4288,Z1029,Z1029⟩,⟨Z1811,Z5293,Z1811,Z1811⟩,⟨Z2647,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z614 u108 108),Z3378,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1194,Z4644,Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z5476,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2781,(R (R Z6845 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z745,Z3653,Z745,Z745⟩,⟨(R u91 Z1384 91),Z4979,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z5748,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2886,(R (R Z7085 u34 34) u98 98),Z2886,Z2886⟩⟩⟩,⟨⟨⟨Z181,(R u121 Z3136 121),Z7388,Z181⟩,⟨Z924,Z4092,Z924,Z924⟩,⟨(R u91 Z1580 91),Z5158,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6139 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z489,Z3277,(R (R Z7738 u34 34) u98 98),Z489⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4355,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u36 (R Z1841 u34 34) 36),Z5340,(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨(R u36 Z2663 36),(R (R Z6562 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R Z665 u69 69),Z3441,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1226 u8 8),Z4692,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2170,Z5505,Z2170,Z2170⟩,⟨Z2806,Z6899,Z2806,Z2806⟩⟩,⟨⟨Z766,Z3743,Z766,Z766⟩,⟨(R u27 Z1401 27),Z5027,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,Z5811,Z2367,Z2367⟩,⟨(R u57 Z2925 57),(R Z7149 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2933 121),Z7182,(R u1 Z5 1)⟩,⟨Z773,Z3754,Z773,Z773⟩,⟨(R u91 Z1422 91),Z5036,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2376,Z5816,Z2376,Z2376⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u121 Z3144 121),Z7428,(R u37 (R u1 Z212 1) 37)⟩,⟨Z931,Z4107,Z931,Z931⟩,⟨(R u91 Z1591 91),Z5165,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2497 57),(R (R Z6194 u34 34) u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z499,Z3282,(R (R (R Z7744 u34 34) u98 98) u104 104),Z499⟩,⟨Z1107,Z4372,Z1107,Z1107⟩,⟨(R (R u37 Z1888 37) u38 38),Z5351,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2674,(R Z6571 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z671,Z3449,Z671,Z671⟩,⟨(R u72 Z1233 72),Z4712,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2211,Z5514,Z2211,Z2211⟩,⟨Z2821,Z6911,Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2949 57),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u65 Z26 65)⟩,⟨(R Z803 u8 8),Z3817,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1477 94),Z5072,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2411,Z5863,Z2411,Z2411⟩⟩,⟨⟨(R u72 Z332 72),(R u94 Z3193 94),Z7475,(R u72 Z332 72)⟩,⟨(R u91 Z980 91),Z4168,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u94 Z1634 94),Z5187,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2574,(R (R Z6311 u34 34) u98 98),Z2574,Z2574⟩⟩,⟨⟨(R u91 Z546 91),Z3303,(R (R Z7766 u34 34) u98 98),(R u91 Z546 91)⟩,⟨Z1134,Z4488,Z1134,Z1134⟩,⟨Z1958,Z5389,Z1958,Z1958⟩,⟨Z2700,Z6682,Z2700,Z2700⟩⟩,⟨⟨Z701,Z3545,Z701,Z701⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4915,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2233 44),Z5593,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2855,(R (R Z6949 u34 34) u98 98),Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z2982 121),Z7281,(R u65 Z66 65)⟩,⟨Z826,Z3861,Z826,Z826⟩,⟨(R u94 Z1537 94),Z5093,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2434,Z5994,Z2434,Z2434⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3233,(R (R Z7529 u34 34) u98 98),(R (R u72 Z403 72) u104 104)⟩,⟨Z1013,Z4253,Z1013,Z1013⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5244,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2621,Z6458,Z2621,Z2621⟩⟩,⟨⟨(R u44 Z584 44),Z3331,(R Z7810 u104 104),(R u44 Z584 44)⟩,⟨(R u85 Z1177 85),Z4600,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2000 101),Z5424,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2755,(R (R Z6796 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u94 Z717 94),Z3589,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1352 94),Z4940,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u37 Z2287 37),Z5690,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2871,Z7023,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3100,(R (R Z7359 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z903,Z3886,Z903,Z903⟩,⟨Z1553,Z5122,Z1553,Z1553⟩,⟨Z2450,Z6080,Z2450,Z2450⟩⟩,⟨⟨Z471,Z3266,(R Z7662 u104 104),Z471⟩,⟨Z1035,Z4301,Z1035,Z1035⟩,⟨Z1817,Z5305,Z1817,Z1817⟩,⟨Z2652,(R (R Z6549 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨Z621,Z3386,Z621,Z621⟩,⟨Z1205,Z4659,Z1205,Z1205⟩,⟨(R u44 Z2129 44),Z5484,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2792,(R Z6857 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z753,Z3689,Z753,Z753⟩,⟨(R u91 Z1390 91),Z4994,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,Z5789,Z2341,Z2341⟩,⟨Z2894,(R (R Z7128 u34 34) u98 98),Z2894,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2937 121),Z7188,(R u1 Z9 1)⟩,⟨Z777,Z3775,Z777,Z777⟩,⟨(R u91 Z1426 91),Z5041,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2380,Z5839,Z2380,Z2380⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3160,(R (R (R Z7445 u34 34) u98 98) u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z935,Z4120,Z935,Z935⟩,⟨(R u91 Z1598 91),Z5171,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),Z6238,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z506,Z3291,(R (R Z7754 u34 34) u98 98),Z506⟩,⟨(R u85 Z1122 85),Z4416,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1892 101),Z5358,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2680,Z6598,Z2680,Z2680⟩⟩,⟨⟨Z676,Z3460,Z676,Z676⟩,⟨(R u72 Z1237 72),Z4728,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2220 u108 108),Z5527,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2829,Z6917,Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2953 57),(R (R Z7254 u34 34) u98 98),(R u65 Z33 65)⟩,⟨(R u72 Z811 72),Z3824,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u85 Z1487 85),Z5076,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2418,Z5870,Z2418,Z2418⟩⟩,⟨⟨(R u72 Z380 72),(R u94 Z3197 94),Z7482,(R u72 Z380 72)⟩,⟨Z990,Z4188,Z990,Z990⟩,⟨Z1642,Z5191,Z1642,Z1642⟩,⟨Z2585,(R (R Z6362 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R u91 Z555 91),Z3308,(R Z7771 u104 104),(R u91 Z555 91)⟩,⟨(R u94 Z1138 94),Z4520,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1962 37),Z5403,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2712 37),(R (R Z6738 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u94 Z705 94),Z3551,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4919,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5635,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2859,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z88,(R u57 (R u27 Z3014 27) 57),Z7301,Z88⟩,⟨(R u85 (R u65 Z862 65) 85),Z3868,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1541 94),Z5099,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2438,Z6010,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z408 1),Z3245,(R Z7543 u104 104),(R u1 Z408 1)⟩,⟨Z1018,Z4268,Z1018,Z1018⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5255,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2630,(R (R Z6533 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨Z596,Z3351,(R Z7815 u104 104),Z596⟩,⟨Z1184,Z4616,Z1184,Z1184⟩,⟨(R u57 Z2067 57),Z5457,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2766,Z6824,Z2766,Z2766⟩⟩,⟨⟨Z727,Z3596,Z727,Z727⟩,⟨(R u27 Z1377 27),Z4960,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),Z5725,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2875,(R (R Z7043 u34 34) u98 98),Z2875,Z2875⟩⟩⟩,⟨⟨⟨Z141,Z3105,Z7365,Z141⟩,⟨Z908,Z4056,Z908,Z908⟩,⟨(R u27 Z1560 27),Z5133,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2454 44),Z6122,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨Z480,Z3270,Z7675,Z480⟩,⟨Z1040,Z4312,Z1040,Z1040⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5319,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2656,(R (R Z6554 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨Z640,Z3413,Z640,Z640⟩,⟨Z1212,Z4667,Z1212,Z1212⟩,⟨Z2162,Z5492,Z2162,Z2162⟩,⟨Z2797,(R Z6862 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z758,Z3694,Z758,Z758⟩,⟨Z1394,Z5000,Z1394,Z1394⟩,⟨(R Z2350 u38 38),Z5798,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2903,(R (R Z7133 u34 34) u98 98),Z2903,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2941 121),Z7196,(R u1 Z16 1)⟩,⟨Z783,Z3784,Z783,Z783⟩,⟨(R u91 Z1430 91),Z5058,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z5848,Z2389,Z2389⟩⟩,⟨⟨(R u72 Z289 72),Z3175,(R (R Z7450 u34 34) u98 98),(R u72 Z289 72)⟩,⟨(R u27 Z954 27),Z4132,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1616,Z5175,Z1616,Z1616⟩,⟨Z2548,(R Z6264 u104 104),Z2548,Z2548⟩⟩,⟨⟨Z510,Z3295,(R (R Z7758 u34 34) u98 98),Z510⟩,⟨(R u94 (R u85 Z1126 85) 94),Z4448,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1898 101),Z5366,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,(R Z6622 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z684,Z3470,Z684,Z684⟩,⟨Z1242,Z4906,Z1242,Z1242⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5556,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2837,Z6929,Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z2974 121),(R Z7266 u104 104),(R u1 Z37 1)⟩,⟨Z816,Z3833,Z816,Z816⟩,⟨(R u94 Z1529 94),Z5083,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2425,Z5958,Z2425,Z2425⟩⟩,⟨⟨(R u72 Z385 72),Z3201,Z7506,(R u72 Z385 72)⟩,⟨Z1001,Z4227,Z1001,Z1001⟩,⟨(R u94 Z1646 94),Z5217,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2591 u98 98),(R Z6369 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z565,Z3312,Z7788,Z565⟩,⟨Z1148,Z4536,Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z5409,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2734 101),(R Z6756 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u94 Z709 94),Z3568,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1330 u30 30),Z4924,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5675,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z2863,(R (R Z6998 u34 34) u98 98),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u121 (R u91 Z3040 91) 121),(R Z7312 u104 104),(R u1 Z100 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3876,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1545 94),Z5103,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u44 Z2442 44),Z6022,(R u44 Z2442 44),(R u44 Z2442 44)⟩⟩,⟨⟨(R u65 Z434 65),Z3257,(R (R (R Z7644 u34 34) u98 98) u104 104),(R u65 Z434 65)⟩,⟨Z1026,Z4279,Z1026,Z1026⟩,⟨(R u36 Z1773 36),Z5283,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2642,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2642,Z2642⟩⟩,⟨⟨Z608,Z3373,Z608,Z608⟩,⟨(R u85 Z1189 85),Z4632,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2100 121),Z5462,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2777 u38 38),(R (R Z6842 u34 34) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z733,Z3616,Z733,Z733⟩,⟨(R u91 Z1381 91),Z4967,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z5736,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2879,(R Z7060 u104 104),Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z175,(R u57 Z3118 57),(R Z7375 u104 104),Z175⟩,⟨Z918,Z4076,Z918,Z918⟩,⟨(R u27 Z1570 27),Z5144,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2471,Z6134,Z2471,Z2471⟩⟩,⟨⟨Z484,Z3274,(R (R Z7735 u34 34) u98 98),Z484⟩,⟨(R u85 Z1073 85),Z4344,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5331,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2660,(R (R Z6558 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z654,Z3432,Z654,Z654⟩,⟨Z1223,Z4680,Z1223,Z1223⟩,⟨(R (R Z2167 u98 98) u108 108),Z5496,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2803,Z6874,Z2803,Z2803⟩⟩,⟨⟨Z763,Z3706,Z763,Z763⟩,⟨(R u27 Z1398 27),Z5022,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),Z5807,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z2910 u104 104),(R Z7137 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2945 121),(R Z7207 u104 104),(R u65 Z21 65)⟩,⟨Z796,Z3792,Z796,Z796⟩,⟨(R Z1470 u30 30),Z5065,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,Z5852,Z2403,Z2403⟩⟩,⟨⟨(R Z323 u8 8),Z3186,(R Z7462 u104 104),(R Z323 u8 8)⟩,⟨(R u91 Z971 91),Z4148,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,Z5180,Z1626,Z1626⟩,⟨Z2563,Z6288,Z2563,Z2563⟩⟩,⟨⟨(R u27 Z522 27),Z3299,(R (R Z7762 u34 34) u98 98),(R u27 Z522 27)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z4464,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1939 101),Z5383,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2696 u100 100),Z6666,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z695 u30 30),Z3491,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u72 Z1247 72),Z4910,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u44 Z2229 44),Z5583,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2842,(R (R Z6936 u34 34) u98 98),Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z2978 121),(R Z7270 u104 104),(R u1 Z43 1)⟩,⟨(R u72 Z820 72),Z3854,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u94 Z1533 94),Z5087,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2430,(R (R Z5989 u34 34) u98 98),Z2430,Z2430⟩⟩,⟨⟨(R u72 Z393 72),Z3205,(R (R Z7525 u34 34) u98 98),(R u72 Z393 72)⟩,⟨Z1007,Z4240,Z1007,Z1007⟩,⟨Z1651,Z5233,Z1651,Z1651⟩,⟨Z2600,Z6380,Z2600,Z2600⟩⟩,⟨⟨Z576,Z3316,(R Z7805 u104 104),Z576⟩,⟨Z1158,Z4548,Z1158,Z1158⟩,⟨(R u101 Z1996 101),Z5414,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6774,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u94 Z713 94),Z3574,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨Z2276,Z5680,Z2276,Z2276⟩,⟨Z2867,(R Z7011 u104 104),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3074,(R (R (R Z7354 u34 34) u98 98) u104 104),(R u65 Z117 65)⟩,⟨Z894,Z3881,Z894,Z894⟩,⟨(R u94 Z1549 94),Z5115,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u44 Z2446 44),(R (R Z6064 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u65 Z447 65),Z3262,(R (R Z7649 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1030,Z4292,Z1030,Z1030⟩,⟨(R Z1812 u100 100),Z5294,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2648,(R (R Z6545 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨(R Z615 u108 108),Z3380,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1199,Z4648,Z1199,Z1199⟩,⟨Z2112,Z5477,Z2112,Z2112⟩,⟨Z2783,(R (R Z6846 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨Z747,Z3661,Z747,Z747⟩,⟨(R u91 Z1385 91),Z4983,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z5749,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2887,Z7086,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R u121 Z3137 121),(R (R Z7401 u34 34) u98 98),(R u72 Z184 72)⟩,⟨Z925,Z4095,Z925,Z925⟩,⟨(R u91 Z1584 91),Z5159,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u104 104),Z6154,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z492,Z3278,(R (R Z7739 u34 34) u98 98),Z492⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4356,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z5341,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u36 Z2664 36),(R (R Z6564 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z666 u69 69),Z3443,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1227 u8 8),Z4696,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2175 44),Z5506,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2808,Z6901,Z2808,Z2808⟩⟩,⟨⟨Z768,Z3746,Z768,Z768⟩,⟨(R u27 Z1402 27),Z5028,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,Z5812,Z2368,Z2368⟩,⟨(R u57 Z2929 57),(R Z7150 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2934 121),Z7185,(R u1 Z6 1)⟩,⟨Z774,Z3756,Z774,Z774⟩,⟨(R u91 Z1423 91),Z5038,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z5819,Z2377,Z2377⟩⟩,⟨⟨Z247,(R u121 Z3150 121),Z7429,Z247⟩,⟨Z932,Z4108,Z932,Z932⟩,⟨(R u91 Z1592 91),Z5167,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R (R Z6196 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z500,Z3283,(R (R (R Z7745 u34 34) u98 98) u104 104),Z500⟩,⟨Z1108,Z4380,Z1108,Z1108⟩,⟨(R u101 Z1889 101),Z5352,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2675,Z6582,Z2675,Z2675⟩⟩,⟨⟨Z672,Z3451,Z672,Z672⟩,⟨Z1234,Z4716,Z1234,Z1234⟩,⟨Z2214,Z5523,Z2214,Z2214⟩,⟨Z2824,Z6913,Z2824,Z2824⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z2950 57),(R (R Z7251 u34 34) u98 98),(R u65 Z27 65)⟩,⟨(R u72 Z805 72),Z3818,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5073,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2414,Z5864,Z2414,Z2414⟩⟩,⟨⟨(R u72 Z334 72),(R u94 Z3194 94),Z7476,(R u72 Z334 72)⟩,⟨(R u91 Z982 91),Z4176,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u94 Z1635 94),Z5188,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2578,(R (R Z6312 u34 34) u98 98),Z2578,Z2578⟩⟩,⟨⟨(R u91 Z548 91),Z3304,(R (R Z7767 u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R u94 Z1135 94),Z4500,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1959 37),Z5399,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2703 37),Z6692,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z702,Z3546,Z702,Z702⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4916,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5595,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2856,Z6953,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2998,Z7282,(R u65 Z67 65)⟩,⟨Z830,Z3862,Z830,Z830⟩,⟨(R u94 Z1538 94),Z5095,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2435,(R Z5998 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3234,(R (R Z7530 u34 34) u98 98),(R (R u72 Z404 72) u104 104)⟩,⟨Z1014,Z4255,Z1014,Z1014⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5249,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2623,(R Z6462 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z586,Z3337,(R Z7811 u104 104),Z586⟩,⟨(R u85 Z1178 85),Z4604,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2009 u104 104),Z5427,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2758,(R Z6798 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z719,Z3591,Z719,Z719⟩,⟨Z1357,Z4945,Z1357,Z1357⟩,⟨(R u37 Z2290 37),Z5699,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2872,Z7024,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3101 u108 108),(R (R Z7360 u34 34) u98 98),(R u65 Z129 65)⟩,⟨Z904,Z3891,Z904,Z904⟩,⟨(R u27 Z1554 27),Z5124,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,Z6086,Z2451,Z2451⟩⟩,⟨⟨Z472,Z3267,(R Z7663 u104 104),Z472⟩,⟨Z1036,Z4303,Z1036,Z1036⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5308,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2653 36),(R (R Z6550 u34 34) u98 98),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z630,Z3388,Z630,Z630⟩,⟨Z1206,Z4660,Z1206,Z1206⟩,⟨(R u44 Z2130 44),Z5489,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2794,(R Z6858 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z754,Z3690,Z754,Z754⟩,⟨(R u91 Z1391 91),Z4995,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,Z5792,Z2342,Z2342⟩,⟨Z2896,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2896,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2938 121),Z7190,(R u1 Z10 1)⟩,⟨Z778,Z3776,Z778,Z778⟩,⟨(R u91 Z1427 91),Z5043,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2381,Z5841,Z2381,Z2381⟩⟩,⟨⟨(R Z272 u38 38),Z3166,(R (R Z7447 u34 34) u98 98),(R Z272 u38 38)⟩,⟨Z936,Z4127,Z936,Z936⟩,⟨Z1606,Z5172,Z1606,Z1606⟩,⟨Z2537,Z6248,Z2537,Z2537⟩⟩,⟨⟨Z507,Z3292,(R (R Z7755 u34 34) u98 98),Z507⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4428,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1894 101),Z5360,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2682,(R Z6606 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z678,Z3463,Z678,Z678⟩,⟨(R u72 Z1239 72),Z4732,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2221 u108 108),Z5529,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2830,(R (R Z6922 u34 34) u98 98),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2955 57),(R (R Z7255 u34 34) u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨(R u72 Z812 72),Z3825,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u85 Z1493 85),Z5079,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2420,Z5871,Z2420,Z2420⟩⟩,⟨⟨(R u72 Z381 72),Z3198,Z7485,(R u72 Z381 72)⟩,⟨Z993,Z4192,Z993,Z993⟩,⟨(R u94 Z1643 94),Z5196,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2588 u98 98),(R (R Z6363 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u91 Z557 91),Z3309,(R Z7773 u104 104),(R u91 Z557 91)⟩,⟨(R u94 Z1139 94),Z4524,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1969 37),Z5404,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),(R Z6740 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z706,Z3563,Z706,Z706⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4920,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5636,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2860,(R (R Z6995 u34 34) u98 98),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u57 (R u27 Z3015 27) 57),Z7304,(R u1 Z89 1)⟩,⟨(R u65 Z866 65),Z3873,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1542 94),Z5100,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2439,Z6014,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z411 1),Z3246,(R Z7544 u104 104),(R u1 Z411 1)⟩,⟨Z1019,Z4269,Z1019,Z1019⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5261,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,(R (R Z6534 u34 34) u98 98),Z2632,Z2632⟩⟩,⟨⟨Z602,Z3352,Z7836,Z602⟩,⟨(R u85 Z1186 85),Z4620,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2086,Z5459,Z2086,Z2086⟩,⟨Z2768,Z6825,Z2768,Z2768⟩⟩,⟨⟨Z728,Z3613,Z728,Z728⟩,⟨(R u91 Z1378 91),Z4961,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z5729,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2876,(R Z7045 u104 104),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u57 Z3106 57),(R Z7371 u104 104),(R u36 Z161 36)⟩,⟨Z909,Z4060,Z909,Z909⟩,⟨(R u27 Z1564 27),Z5135,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2455,(R (R Z6130 u34 34) u98 98),Z2455,Z2455⟩⟩,⟨⟨Z481,Z3271,Z7678,Z481⟩,⟨Z1041,Z4316,Z1041,Z1041⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5320,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2657 36),(R (R Z6555 u34 34) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z642,Z3415,Z642,Z642⟩,⟨Z1214,Z4668,Z1214,Z1214⟩,⟨(R (R Z2164 u98 98) u108 108),Z5493,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2800,Z6869,Z2800,Z2800⟩⟩,⟨⟨Z759,Z3696,Z759,Z759⟩,⟨(R u27 Z1395 27),Z5003,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),Z5799,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2907,(R (R Z7134 u34 34) u98 98),Z2907,Z2907⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2942 121),Z7198,(R u1 Z17 1)⟩,⟨Z784,Z3786,Z784,Z784⟩,⟨Z1446,Z5060,Z1446,Z1446⟩,⟨Z2392,Z5849,Z2392,Z2392⟩⟩,⟨⟨(R Z298 u69 69),(R Z3180 u30 30),(R (R Z7451 u34 34) u98 98),(R Z298 u69 69)⟩,⟨(R u91 Z964 91),Z4140,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1623,Z5176,Z1623,Z1623⟩,⟨Z2554,Z6270,Z2554,Z2554⟩⟩,⟨⟨Z511,Z3296,(R (R Z7759 u34 34) u98 98),Z511⟩,⟨(R u85 Z1127 85),Z4452,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1899 101),Z5370,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2691,Z6654,Z2691,Z2691⟩⟩,⟨⟨Z686,Z3472,Z686,Z686⟩,⟨(R u72 Z1243 72),Z4907,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u44 Z2226 44),Z5568,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2839,Z6930,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2975 121),(R Z7267 u104 104),(R u1 Z38 1)⟩,⟨(R u72 Z817 72),Z3835,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u94 Z1530 94),Z5084,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2427,Z5962,Z2427,Z2427⟩⟩,⟨⟨(R u72 Z387 72),(R u94 Z3202 94),Z7507,(R u72 Z387 72)⟩,⟨Z1002,Z4228,Z1002,Z1002⟩,⟨(R u94 Z1647 94),Z5218,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2592 u98 98),(R Z6370 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z566,Z3313,Z7789,Z566⟩,⟨Z1154,Z4539,Z1154,Z1154⟩,⟨(R u37 Z1973 37),Z5410,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6764,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z710,Z3569,Z710,Z710⟩,⟨(R Z1332 u30 30),Z4925,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u44 Z2242 44),Z5676,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2864,(R (R Z6999 u34 34) u98 98),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u121 (R u91 Z3041 91) 121),(R (R Z7333 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z883,Z3877,Z883,Z883⟩,⟨(R u94 Z1546 94),Z5107,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2443,Z6046,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z437 65),Z3258,(R (R Z7646 u34 34) u98 98),(R u65 Z437 65)⟩,⟨Z1027,Z4280,Z1027,Z1027⟩,⟨(R u36 Z1775 36),Z5285,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2644,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2644,Z2644⟩⟩,⟨⟨Z612,Z3375,Z612,Z612⟩,⟨(R u85 Z1190 85),Z4636,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2102 121),Z5463,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2778 u38 38),(R (R Z6843 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,⟨(R u91 Z1382 91),Z4975,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z5737,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2881,(R (R Z7072 u34 34) u98 98),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R u57 Z3123 57),Z7384,(R u72 Z178 72)⟩,⟨Z920,Z4080,Z920,Z920⟩,⟨(R u27 Z1571 27),Z5145,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2477,(R Z6137 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z485,Z3275,(R (R Z7736 u34 34) u98 98),Z485⟩,⟨(R u85 Z1079 85),Z4348,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u36 Z1837 36),Z5333,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2661 36),(R (R Z6559 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z656,Z3433,Z656,Z656⟩,⟨(R Z1224 u8 8),Z4684,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2168 u98 98),Z5503,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2804,Z6877,Z2804,Z2804⟩⟩,⟨⟨Z764,Z3727,Z764,Z764⟩,⟨(R u27 Z1399 27),Z5025,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,Z5808,Z2361,Z2361⟩,⟨(R Z2911 u104 104),Z7140,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2946,(R (R Z7228 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R Z798 u8 8),Z3810,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1472 u21 21) u30 30),Z5066,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2404,Z5853,Z2404,Z2404⟩⟩,⟨⟨(R Z324 u8 8),Z3187,(R Z7463 u104 104),(R Z324 u8 8)⟩,⟨(R u91 Z973 91),Z4156,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1628 u30 30),Z5181,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2565 u34 34),Z6304,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R u27 Z531 27),Z3300,(R (R Z7763 u34 34) u98 98),(R u27 Z531 27)⟩,⟨(R u85 Z1131 85),Z4468,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1940 101),Z5385,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2697 u100 100),Z6674,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z698,Z3495,Z698,Z698⟩,⟨Z1249,Z4912,Z1249,Z1249⟩,⟨(R u44 Z2230 44),Z5584,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2850,(R Z6938 u104 104),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z2979 121),(R Z7271 u104 104),(R u65 Z62 65)⟩,⟨(R u72 Z821 72),Z3858,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u94 Z1534 94),Z5088,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2431,(R (R Z5990 u34 34) u98 98),Z2431,Z2431⟩⟩,⟨⟨(R u72 Z396 72),Z3211,(R (R Z7526 u34 34) u98 98),(R u72 Z396 72)⟩,⟨Z1008,Z4244,Z1008,Z1008⟩,⟨Z1652,Z5235,Z1652,Z1652⟩,⟨Z2615,Z6394,Z2615,Z2615⟩⟩,⟨⟨(R u44 Z578 44),Z3317,(R Z7806 u104 104),(R u44 Z578 44)⟩,⟨Z1168,Z4552,Z1168,Z1168⟩,⟨(R u101 Z1997 101),Z5415,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6783 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u94 Z714 94),Z3575,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1348,Z4934,Z1348,Z1348⟩,⟨(R u37 Z2278 37),Z5684,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2868,(R Z7013 u104 104),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3089,(R (R Z7356 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z896,Z3882,Z896,Z896⟩,⟨(R u94 Z1550 94),Z5119,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u44 Z2447 44),Z6066,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u65 Z450 65),Z3263,(R (R Z7650 u34 34) u98 98),(R u65 Z450 65)⟩,⟨Z1031,Z4296,Z1031,Z1031⟩,⟨(R Z1813 u100 100),Z5295,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2649,(R (R Z6546 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R Z616 u108 108),Z3382,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1201,Z4652,Z1201,Z1201⟩,⟨Z2117,Z5478,Z2117,Z2117⟩,⟨Z2784,(R (R Z6847 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨Z749,Z3663,Z749,Z749⟩,⟨(R u91 Z1387 91),Z4984,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z5750,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2889,(R Z7087 u104 104),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R u121 Z3138 121),Z7405,(R Z191 u100 100)⟩,⟨Z927,Z4096,Z927,Z927⟩,⟨(R u91 Z1585 91),Z5161,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6176,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z495,Z3279,(R (R Z7740 u34 34) u98 98),Z495⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4360,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z5345,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2665,(R (R Z6565 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R Z668 u69 69),Z3445,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u72 Z1230 72),Z4700,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2181,Z5507,Z2181,Z2181⟩,⟨Z2810,Z6902,Z2810,Z2810⟩⟩,⟨⟨Z770,Z3749,Z770,Z770⟩,⟨(R u27 Z1403 27),Z5029,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2371,Z5813,Z2371,Z2371⟩,⟨(R u121 Z2930 121),Z7173,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42058 ok42058)
