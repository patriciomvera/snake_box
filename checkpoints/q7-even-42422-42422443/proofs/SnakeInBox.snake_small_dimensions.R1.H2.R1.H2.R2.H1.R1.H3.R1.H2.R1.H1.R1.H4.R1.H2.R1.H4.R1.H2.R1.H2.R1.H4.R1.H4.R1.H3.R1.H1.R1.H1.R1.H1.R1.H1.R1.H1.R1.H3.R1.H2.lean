import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 1116999921246863400) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567457) (lf 8781316786604770230280) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642341) (lf 129755660517446) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92369178402950) (lf 3195163) (lf 92369178402950) (lf 92369178402950)) (node (lf 59926672416805) (lf 1144037463741677664) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465167) (lf 103363488743436) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930598572) (lf 8560226107782356140102) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31338296188949) (lf 3391829) (lf 31338296188949) (lf 31338296188949)) (node (lf 106114751783081) (lf 138550545711156) (lf 106114751783081) (lf 106114751783081)) (node (lf 9224371956933029675162) (lf 130851414065166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 132507057660081)) (node (node (lf 52228882915343) (lf 3539325) (lf 52228882915343) (lf 52228882915343)) (node (lf 104466222637210) (lf 9297996777246626889772) (lf 104466222637210) (lf 104466222637210)) (node (lf 123709890896033) (lf 120957017227296) (lf 123709890896033) (lf 123709890896033)) (lf 17114816699))) (node (node (node (lf 1597575) (lf 141304358904033) (lf 1597575) (lf 1597575)) (node (lf 3154436131) (lf 1026927929101942830) (lf 3154436131) (lf 3154436131)) (node (lf 141300197695665) (lf 120955406614536) (lf 141300197695665) (lf 141300197695665)) (node (lf 136905372803301) (lf 129757136912476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961593097067773902854) (lf 3440943) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130303739076749) (lf 92369177608216) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 8117459182130410602508) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 8781650087062056714310) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 828750302635278484) (lf 3408225) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363716799950966136868) (lf 138552693194836) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1826911) (lf 120956211920916) (lf 1826911) (lf 1826911)) (lf 2056403)) (node (node (lf 122606218043535) (lf 11543863340) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658900736126696767540) (lf 7084387492795500675124) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7315693667) (lf 108862657576996) (lf 7315693667) (lf 7315693667)) (lf 139105067049149))) (node (node (node (lf 172037) (lf 9482770506746634698944) (lf 172037) (lf 172037)) (node (lf 57727649128485) (lf 1135014320964337722) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912794631) (lf 9445624753240890982408) (lf 6912794631) (lf 6912794631)) (node (lf 16040960235) (lf 8117504237917893689392) (lf 16040960235) (lf 16040960235))) (node (node (lf 945840594210685075) (lf 3359035) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11142328850567594819598) (lf 102265856147496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134155184283796) (lf 8560289126291302236172) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129856946225) (lf 8560289163674697580624) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094669) (lf 3195245) (lf 10403094669) (lf 10403094669)) (node (lf 1515687) (lf 138555109113976) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 129752305074196) (lf 123710025162911) (lf 123710025162911)) (lf 16712114357)) (node (node (lf 1297089473536073752) (lf 15436636262) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12685058221) (lf 9150666030031676768320) (lf 12685058221) (lf 12685058221)) (node (lf 1099008067021611234) (lf 8781541981979301953572) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 2089087))) (node (node (node (lf 11208302727) (lf 3162383) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1035944475614822484) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047094281) (lf 8781695088973470040072) (lf 7047094281) (lf 7047094281)) (node (lf 13429788193594314407980) (lf 8781713125362212110384) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230218758660702340) (lf 3293509) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 125355869110316) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241869851) (lf 1163278) (lf 6241869851) (lf 6241869851)) (node (lf 70926083956785) (lf 130857453863016) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 846764701211852940) (lf 3473779) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8120639513) (lf 8855446054063609479208) (lf 8120639513) (lf 8120639513)) (node (lf 53332689952801) (lf 103364428267546) (lf 53332689952801) (lf 53332689952801)) (lf 1153058410180968632)) (node (node (lf 124255955353763) (lf 1026927927625547800) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575583) (lf 9372063005305799114848) (lf 12953575583) (lf 12953575583)) (node (lf 1071984270166999238) (lf 108863462883376) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 1153061708313116862)))) (node (node (node (node (lf 155655) (lf 70926621089857) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 878304193461829676) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 6936696422425988169736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500738601) (lf 122059750096976) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 221195) (lf 3178785) (lf 221195) (lf 221195)) (node (lf 33538124849165) (lf 1135032463510175844) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 122055186694156) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 120959567364166) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833321) (lf 138550948364346) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441861204) (lf 8781695092272004923406) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141303419117745)) (node (node (lf 88521357615247) (lf 3441023) (lf 88521357615247) (lf 88521357615247)) (node (lf 137451705688218) (lf 8855446056262632734764) (lf 137451705688218) (lf 137451705688218)) (node (lf 1013431976714698912) (lf 8191201133424225517600) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2072701))) (node (node (node (lf 1335443) (lf 141304224751841) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 1144021519413788718) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545776) (lf 96766150443016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1117024664621465828) (lf 129757942218856) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 86871016292486) (lf 3309873) (lf 86871016292486) (lf 86871016292486)) (node (lf 1062946280693858444) (lf 105563317338136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 114358605185036) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 9445777909713082318918) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404224882845061103626) (lf 3162467) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134702859493557) (lf 138553498501216) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332690001951) (lf 103364025614356) (lf 53332690001951) (lf 53332690001951)) (lf 8389599349)) (node (node (lf 8191210140627843104918) (lf 13087703092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 8855301945472603127860) (lf 106115557187765) (lf 106115557187765)) (node (lf 7047258149) (lf 122056797306916) (lf 7047258149) (lf 7047258149)) (lf 141304224653533))) (node (node (node (lf 11074084997) (lf 3227907) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582308) (lf 1008911878976176192) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117661100425350) (lf 120955406614536) (lf 117661100425350) (lf 117661100425350)) (node (lf 16846282987) (lf 8781587024572645507120) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981044251920580612) (lf 3309885) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 131404458762415) (lf 125355600674856) (lf 131404458762415) (lf 131404458762415)) (node (lf 1540282755446259734) (lf 6051198666989325418510) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 70926084202577) (lf 9445777915210640457808) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14832328845) (lf 3342701) (lf 14832328845) (lf 14832328845)) (node (lf 1368215) (lf 7822194189957278826520) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 87971265249306) (lf 140202699612319) (lf 140202699612319)) (lf 16443547861)) (node (node (lf 106113677910169) (lf 16644137080) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 9372062987713613070400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611172) (lf 122056797306916) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 14093889002892771967038))) (node (node (node (lf 13355835527) (lf 3293455) (lf 13355835527) (lf 13355835527)) (node (lf 128105521225897) (lf 1008923977362178134) (lf 128105521225897) (lf 128105521225897)) (node (lf 647179) (lf 78074720927756) (lf 647179) (lf 647179)) (node (lf 139104396091627) (lf 114361826410556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893331) (lf 3457353) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446959) (lf 138550008840236) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586587) (lf 96766553096206) (lf 6107586587) (lf 6107586587)) (node (lf 132507192107217) (lf 140753461313646) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282450497676) (lf 3408249) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16711622837) (lf 9371972902526925963304) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 8781541976481743814682) (lf 70925010313249) (lf 70925010313249)) (lf 2056315)) (node (node (lf 55528894308389) (lf 954870333990141982) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 9150666050922397696102) (lf 17114325179) (lf 17114325179)) (node (lf 1071983720075411622) (lf 122057602613296) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 70927023841393)))) (node (node (node (node (lf 1106053) (lf 116061638510497148122693696) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1026927928967725100) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 90169080578056) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584161833) (lf 1802332) (lf 7584161833) (lf 7584161833))) (node (node (lf 1155085) (lf 3195173) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1135033563021803622) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223439) (lf 96766418878476) (lf 6510223439) (lf 6510223439)) (node (lf 69826438324327) (lf 130855172161606) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84122774184073) (lf 3244381) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320616) (lf 125357211287616) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1567320846489067604) (lf 87970862596116) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 9445818464106941382832)) (node (node (lf 122606352326807) (lf 3309953) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311931) (lf 9298185928430976794668) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778806307) (lf 122056528871456) (lf 6778806307) (lf 6778806307)) (lf 68726792364093))) (node (node (node (lf 872488965) (lf 141304224555201) (lf 872488965) (lf 872488965)) (node (lf 11745419399) (lf 1008913530995081268) (lf 11745419399) (lf 11745419399)) (node (lf 9445602263833815416992) (lf 8560136001704948105224) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1117024664621465768) (lf 8707709976285125509168) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (node (lf 5704933397) (lf 9445669791436188024844) (lf 5704933397) (lf 5704933397)) (node (lf 1080995317913796782) (lf 122059750096976) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12550660251) (lf 3539301) (lf 12550660251) (lf 12550660251)) (node (lf 1098981675520925860) (lf 136354743648356) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 105785658228184424664186958) (lf 8781541973183208931348) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8389566565)) (node (node (lf 53328528793625) (lf 13087801408) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021045) (lf 8265006138411358617658) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 140748495257636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 139104664395965))) (node (node (node (lf 738671712145571973) (lf 3178761) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 92919941079177) (lf 1116998270033264704) (lf 92919941079177) (lf 92919941079177)) (node (lf 860231) (lf 130851011411976) (lf 860231) (lf 860231)) (node (lf 68726792478821) (lf 129754184122416) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10268876947) (lf 3408193) (lf 10268876947) (lf 10268876947)) (node (lf 855780697969049742) (lf 138549740404776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122060220809366) (lf 87970459942926) (lf 122060220809366) (lf 122060220809366)) (node (lf 62129722695761) (lf 129757136912476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832378005) (lf 3285391) (lf 14832378005) (lf 14832378005)) (node (lf 3825639465) (lf 8855301930079440338968) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479582) (lf 90170288537626) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 2039929)) (node (node (lf 15100813465) (lf 17046790270) (lf 15100813465) (lf 15100813465)) (node (lf 8523358271) (lf 9298167936022699835476) (lf 8523358271) (lf 8523358271)) (node (lf 13208364209916567371814) (lf 140748495257636) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304358985919))) (node (node (node (lf 2751668233) (lf 3227925) (lf 2751668233) (lf 2751668233)) (node (lf 8560118009301034123428) (lf 1144031966183538774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925315) (lf 8559955859918876213260) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 129754989428796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 3260747) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446953) (lf 123156980039726) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853203) (lf 108861181181966) (lf 14832853203) (lf 14832853203)) (node (lf 141303419363537) (lf 8781695135152958406748) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18144022454287) (lf 3506553) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 9150666016837537234984) (lf 12416524441) (lf 12416524441)) (node (lf 12987084341976450596896) (lf 120956614574106) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8523833435)) (node (node (lf 88255274414894044026257412) (lf 1135014319085289502) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588751483038) (lf 9372081028500401651824) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047274597) (lf 1540156) (lf 7047274597) (lf 7047274597)) (lf 70927023808609)))) (node (node (node (node (lf 1597573) (lf 141304359002305) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1144021519279570988) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 9445471630853560107016) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608659625) (lf 1949806) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1206988890263601156) (lf 3408169) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812916909) (lf 1135043458626453624) (lf 130304812916909) (lf 130304812916909)) (node (lf 1835217) (lf 103363488743436) (lf 1835217) (lf 1835217)) (node (lf 110621361578709332567638062) (lf 8707854103567829532742) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 101715094446217) (lf 3211615) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080969475564863656) (lf 138551351017536) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101305045) (lf 96766955749396) (lf 15101305045) (lf 15101305045)) (lf 2056437)) (node (node (lf 87421577519247) (lf 10604339230) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 9298023799943902789678) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772475619) (lf 140748226822176) (lf 15772475619) (lf 15772475619)) (lf 141304224768221))) (node (node (node (lf 1409392645) (lf 141303419248833) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 1144021519816441908) (lf 26940786663461) (lf 26940786663461)) (node (lf 827477) (lf 8191246156226359771144) (lf 827477) (lf 827477)) (node (lf 7315742819) (lf 8191246178216592326704) (lf 7315742819) (lf 7315742819))) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 125354929586206) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283858) (lf 129751768203276) (lf 134155184283858) (lf 134155184283858)) (node (lf 1974385) (lf 140751448047696) (lf 1974385) (lf 1974385))) (node (node (lf 10805797013) (lf 3457383) (lf 10805797013) (lf 10805797013)) (node (lf 466967) (lf 136354877866086) (lf 466967) (lf 466967)) (node (lf 123710025195735) (lf 9445669795834234535956) (lf 123710025195735) (lf 123710025195735)) (lf 7852433461)) (node (node (lf 1297089471455674392) (lf 15033524320) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 106115557138605) (lf 8855446067257749012544) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081112293) (lf 103365099356196) (lf 134706081112293) (lf 134706081112293)) (lf 9445872513900345000124))) (node (node (node (lf 2617368583) (lf 3244301) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 1144021520621748288) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047012361) (lf 8781641045777941495816) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 8781641067768174051376) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147957909) (lf 3178821) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715618958) (lf 102266124582956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 96766553096206) (lf 1794139) (lf 1794139)) (node (lf 62129722499121) (lf 129757271130206) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12684796045) (lf 3457393) (lf 12684796045) (lf 12684796045)) (node (lf 4362543129) (lf 8265006128515753967656) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 114359544709146) (lf 53332690051153) (lf 53332690051153)) (lf 1693419988130267192)) (node (node (lf 6644080675) (lf 878297595049787416) (lf 6644080675) (lf 6644080675)) (node (lf 8523341871) (lf 9150666047623862812768) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 8781695104366632828964) (lf 131407277777095) (lf 131407277777095)) (lf 140203773386943))) (node (node (node (lf 756688309476966532) (lf 3424537) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118009301034107016) (lf 1117015862219309152) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128657491771530) (lf 90169349013516) (lf 128657491771530) (lf 128657491771530)) (node (lf 139104127590573) (lf 8781695117560772362300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333661736) (lf 105565196386356) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16846151899) (lf 120955809267726) (lf 16846151899) (lf 16846151899)) (node (lf 132507057856721) (lf 9445795942803289505896) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636831121423) (lf 3375485) (lf 34636831121423) (lf 34636831121423)) (node (lf 1531963) (lf 6862999537914772619308) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 130852219371546) (lf 141302345490641) (lf 141302345490641)) (lf 16980599003)) (node (node (lf 99517413499043) (lf 954870334661230632) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862583857) (lf 78074452492296) (lf 70922862583857) (lf 70922862583857)) (node (lf 62129454243881) (lf 130854501072956) (lf 62129454243881) (lf 62129454243881)) (lf 70927023611969))))) (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 1144021519011135528) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953509409) (lf 7305604282303086018568) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584161893) (lf 140750776959046) (lf 7584161893) (lf 7584161893))) (node (node (lf 92369178402948) (lf 3244315) (lf 92369178402948) (lf 92369178402948)) (node (lf 33538393350157) (lf 1035953271707844708) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 114358605185036) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399366828) (lf 8707800060372300988486) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 31337759285257) (lf 3359063) (lf 31337759285257) (lf 31337759285257)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810525) (lf 140747018862606) (lf 1810525) (lf 1810525)) (lf 141303419314385)) (node (node (lf 52228882882575) (lf 3359103) (lf 52228882882575) (lf 52228882882575)) (node (lf 137451705696443) (lf 8265006130714777223212) (lf 137451705696443) (lf 137451705696443)) (node (lf 141302345474209) (lf 130852622024736) (lf 141302345474209) (lf 141302345474209)) (lf 16846250171))) (node (node (node (lf 1204363) (lf 141304358904001) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 1035935128356700206) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 122054918258696) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789388457) (lf 130856648556636) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105863866925062) (lf 3457327) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304812884109) (lf 94568200896536) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470404365078758055954) (lf 8560181039900245147660) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140203907735783) (lf 9445732873716808532038) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 828750302635278472) (lf 3490145) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363716799950966136852) (lf 125359358771296) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 69825498701915) (lf 129752305074196) (lf 69825498701915) (lf 69825498701915)) (lf 1859795)) (node (node (lf 122608365592719) (lf 13087637548) (lf 122608365592719) (lf 122608365592719)) (node (lf 11658900736126696767532) (lf 8264979113515059462196) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6778806309) (lf 114360215797796) (lf 6778806309) (lf 6778806309)) (lf 141304224719085))) (node (node (node (lf 303109) (lf 9482770504547611443392) (lf 303109) (lf 303109)) (node (lf 57727112224777) (lf 1144021520219095098) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504854511622) (lf 114358336749576) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726115) (lf 8191291214212866113584) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 105564391079976) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 8781650055176219508748) (lf 1761367) (lf 1761367)) (node (lf 70926084202601) (lf 8781650092559614853200) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12684845205) (lf 3244397) (lf 12684845205) (lf 12684845205)) (node (lf 1515671) (lf 139654620758136) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 130851816718356) (lf 140202833862815) (lf 140202833862815)) (lf 16980549861)) (node (node (lf 10805829785) (lf 16107044875) (lf 10805829785) (lf 10805829785)) (node (lf 139100905971885) (lf 9298239982621621616704) (lf 139100905971885) (lf 139100905971885)) (node (lf 1062977070778040484) (lf 9445624768634053771300) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 70927023726687))) (node (node (node (lf 13355786375) (lf 3211535) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 1080980471888609364) (lf 128105521160357) (lf 128105521160357)) (node (lf 1477237857751449608) (lf 9445777875628221857800) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 13429788191944845590572) (lf 108864268189756) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080579607) (lf 3342661) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688749) (lf 126455380754476) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376087635) (lf 120955809267726) (lf 6376087635) (lf 6376087635)) (node (lf 111225898279995991999184976) (lf 140753058660456) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 990879889287708812) (lf 3506547) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953526453) (lf 8486529186987256873000) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 8117414153830718210074) (lf 70925010329633) (lf 70925010329633)) (lf 140754200461496)) (node (node (lf 1351717) (lf 1080971123154092056) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 8855473108646722584676) (lf 17114341567) (lf 17114341567)) (node (lf 1071984270166999206) (lf 114361021104176) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1148555359906676926)))) (node (node (node (node (lf 286727) (lf 70926620958785) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 878307491996762156) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241696) (lf 87970057289736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258153) (lf 127557308317776) (lf 7047258153) (lf 7047258153))) (node (node (lf 1155211) (lf 3211553) (lf 1155211) (lf 1155211)) (node (lf 59927477723173) (lf 1144039662764933220) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989263) (lf 129751768203276) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574823) (lf 122059079008326) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10330428900450345598984) (lf 3490139) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (node (lf 1567305453124927572) (lf 9445777878926756741134) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 9445818464107210014928)) (node (node (lf 105014166282395) (lf 3473791) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 9150593961442522431532) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 108862389141536) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889492573))) (node (node (node (lf 1597587) (lf 141304224751809) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 878304193998700596) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 8560081958509419560968) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9150666052579048063144) (lf 130857453863016) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 95667109314694) (lf 3326257) (lf 95667109314694) (lf 95667109314694)) (node (lf 1062952877965025420) (lf 116558433779736) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698569875) (lf 8117504218126684389388) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 8781713137456840015942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10404368998033136959498) (lf 3309923) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101716973625493) (lf 139653010145376) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701855) (lf 108861583835156) (lf 69825498701855) (lf 69825498701855)) (lf 8121131109)) (node (node (lf 8191210140627843104910) (lf 12483387450) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187757) (lf 9298023803242437673012) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852630117) (lf 127554355527716) (lf 7852630117) (lf 7852630117)) (lf 141304224653501))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 1008913531800387648) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 126457193447558) (lf 122054918258696) (lf 126457193447558) (lf 126457193447558)) (node (lf 1126030764565946594) (lf 120958090969136) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10182981059645284720658) (lf 3326269) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 131403519221903) (lf 126455112319016) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631495) (lf 81373390077966) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202545) (lf 9445804936808404729936) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14832607387) (lf 3162479) (lf 14832607387) (lf 14832607387)) (node (lf 104465954029718) (lf 8855211858086892765208) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202699579551) (lf 90170288537626) (lf 140202699579551) (lf 140202699579551)) (lf 16443547829)) (node (node (lf 123705863954585) (lf 16644595832) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592315) (lf 9372081002112122585152) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 127554355527716) (lf 1892455) (lf 1892455)) (lf 14093884496544365527102))) (node (node (node (lf 13355901063) (lf 3326223) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289417) (lf 1026938375871692886) (lf 128104984289417) (lf 128104984289417)) (node (lf 876635) (lf 8190993956846249820172) (lf 876635) (lf 876635)) (node (lf 132507057873069) (lf 120958896275516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671562903) (lf 3162443) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 139649520484396) (lf 35737416605737) (lf 35737416605737)) (node (lf 8255135771) (lf 8191147080333092323342) (lf 8255135771) (lf 8255135771)) (node (lf 141303419363561) (lf 8560289170271767347292) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 990895282853150860) (lf 3424633) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953526441) (lf 8855473075661373751336) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 114359544709146) (lf 70925010214945) (lf 70925010214945)) (lf 8523849851)) (node (node (lf 55528894341157) (lf 1008913529518686238) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 9372026979807314968678) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 129754184122416) (lf 1908841) (lf 1908841)) (lf 70927023841377)))) (node (node (node (node (lf 1138821) (lf 141304359002361) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1080971124496269356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 8117306057544056471560) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032745) (lf 1818718) (lf 8121032745) (lf 8121032745))) (node (node (lf 147335430619140) (lf 3227941) (lf 147335430619140) (lf 147335430619140)) (node (lf 97318390243469) (lf 1117024662070427760) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096337) (lf 8707655913298387664908) (lf 7584096337) (lf 7584096337)) (node (lf 69826438291503) (lf 140750776959046) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954929289) (lf 3277149) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080961229026328744) (lf 126456722931776) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103322218715) (lf 90169885884436) (lf 139103322218715) (lf 139103322218715)) (lf 1007733)) (node (node (lf 105014166282383) (lf 1597451) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 9371972904725949218860) (lf 33539064504365) (lf 33539064504365)) (node (lf 7181492323) (lf 127554087092256) (lf 7181492323) (lf 7181492323)) (lf 114852675792889672658419772))) (node (node (node (lf 1409359877) (lf 141303956250849) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 1026927929504596020) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 7674737322161552801800) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449384) (lf 7674737344151785357360) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 61026184060967) (lf 95668115193886) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241820693) (lf 120955675049996) (lf 6241820693) (lf 6241820693)) (node (lf 1144046262788374702) (lf 127557308317776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14698143899) (lf 3359079) (lf 14698143899) (lf 14698143899)) (node (lf 1098981675520925844) (lf 138553766936676) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 105784551419033653416149022) (lf 9445624759837960749076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8389566549)) (node (node (lf 53330676293663) (lf 14228217940) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107373) (lf 8855301948771138011194) (lf 12685107373) (lf 12685107373)) (node (lf 130307766132963) (lf 6936768495413189017636) (lf 130307766132963) (lf 130307766132963)) (lf 139104127525053))) (node (node (node (lf 1105927) (lf 3227913) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 1116999922857476160) (lf 128104447402149) (lf 128104447402149)) (node (lf 581641) (lf 140746616209416) (lf 581641) (lf 581641)) (node (lf 68726792478765) (lf 130853695766576) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190675) (lf 3440961) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176731410598) (lf 139649252048936) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 118211594469526) (lf 90169483231246) (lf 118211594469526) (lf 118211594469526)) (node (lf 62129722695729) (lf 130856648556636) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12684894349) (lf 3309935) (lf 12684894349) (lf 12684894349)) (node (lf 3825639449) (lf 8265096191712208519192) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446814) (lf 8117306067439661121562) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1693423836756607080)) (node (node (lf 15101075617) (lf 17047249022) (lf 15101075617) (lf 15101075617)) (node (lf 4228341807) (lf 8855464092651374805076) (lf 4228341807) (lf 4228341807)) (node (lf 13208337187768711561254) (lf 8781641061171104284708) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 141304358887647))) (node (node (node (lf 9740061028098481635332) (lf 3277077) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 1026943873429831776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925339) (lf 87970325725196) (lf 1925339) (lf 1925339)) (node (lf 139104396091621) (lf 130854501072956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 3293515) (lf 10671546503) (lf 10671546503)) (node (lf 11215908654132681343016) (lf 131953073193006) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846135515) (lf 8781541969884674048014) (lf 16846135515) (lf 16846135515)) (node (lf 141303419363505) (lf 9445777921807710224476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 34636831121435) (lf 3539321) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622825) (lf 9372026945722454507560) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212113) (lf 122056126218266) (lf 123710025212113) (lf 123710025212113)) (lf 8523833403)) (node (node (lf 88255274414894044227608580) (lf 1144021518340046878) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 76974940848136) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 120958896275516) (lf 57731273498665) (lf 57731273498665)) (lf 70927023808577)))) (node (node (node (node (lf 1138823) (lf 141304358969585) (lf 1138823) (lf 1138823)) (node (lf 2751782947) (lf 878300895061114926) (lf 2751782947) (lf 2751782947)) (node (lf 106115557105825) (lf 103363220307976) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803303) (lf 2097280) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94567463469188) (lf 3424553) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304007577741) (lf 1144050654123114616) (lf 130304007577741) (lf 130304007577741)) (node (lf 1966289) (lf 8707709956493916209164) (lf 1966289) (lf 1966289)) (node (lf 110621361578709332299202606) (lf 8781641079862801956934) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 101715631349897) (lf 3277151) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 16980386013) (lf 108861583835156) (lf 16980386013) (lf 16980386013)) (lf 2007267)) (node (node (lf 105014032031887) (lf 13087522846) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 9371810776238875213870) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 9445804910420125663264) (lf 15504007331) (lf 15504007331)) (lf 141304224768189))) (node (node (node (lf 2483134469) (lf 9482770506747171700960) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 878307492936286266) (lf 26940786663433) (lf 26940786663433)) (node (lf 178127595274244) (lf 8560181037701221892104) (lf 178127595274244) (lf 178127595274244)) (node (lf 8255283307) (lf 8560181059691454447664) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (node (lf 61026049777679) (lf 131951999451166) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960574963860) (lf 130851279847436) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129856946281) (lf 8560280156475442823248) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805797005) (lf 3506535) (lf 10805797005) (lf 10805797005)) (node (lf 516135) (lf 136355548954736) (lf 516135) (lf 516135)) (node (lf 140202833862875) (lf 120956211920916) (lf 140202833862875) (lf 140202833862875)) (lf 16980582645)) (node (node (lf 10625756967207516225560) (lf 15033983072) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953559221) (lf 9150593972437638709312) (lf 12953559221) (lf 12953559221)) (node (lf 130307766132901) (lf 8707709969688055742500) (lf 130307766132901) (lf 130307766132901)) (lf 9445872513899808129212))) (node (node (node (lf 4764852231) (lf 3260685) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 963886881576763476) (lf 101716705222821) (lf 101716705222821)) (node (lf 860241) (lf 9445723832432693313544) (lf 860241) (lf 860241)) (node (lf 68726792429613) (lf 8781650074967428808752) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295441557) (lf 3195205) (lf 14295441557) (lf 14295441557)) (node (lf 1071961176664227982) (lf 105564659515436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 103363622961166) (lf 6376104027) (lf 6376104027)) (node (lf 70926084153425) (lf 130856782774366) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14832279693) (lf 3482023) (lf 14832279693) (lf 14832279693)) (node (lf 8120705081) (lf 8855301938875533361192) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 1261594) (lf 70925010329693) (lf 70925010329693)) (lf 141303956283625)) (node (node (lf 1306097770557636643) (lf 878307490654584856) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 8523341855) (lf 9298240000213807661152) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 9445777891021384646692) (lf 128108608413863) (lf 128108608413863)) (lf 1153061709118554334))) (node (node (node (lf 83572078723204) (lf 3490073) (lf 83572078723204) (lf 83572078723204)) (node (lf 1417261) (lf 1117015865977405536) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8117306059743079727116) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399416036) (lf 114362497499206) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143619768341) (lf 3293521) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 116560312827956) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070875) (lf 122055320911886) (lf 14967070875) (lf 14967070875)) (node (lf 132507057856689) (lf 9445804950002544263272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52229017165839) (lf 3391869) (lf 52229017165839) (lf 52229017165839)) (node (lf 1414197357364871227) (lf 7084360466799689891884) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123710025113761) (lf 140747824168986) (lf 123710025113761) (lf 123710025113761)) (lf 16980598971)) (node (node (lf 125905692565667) (lf 1008913530189774888) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222010401) (lf 8559928836122088685576) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121032807) (lf 114362497499206) (lf 8121032807) (lf 8121032807)) (lf 70926889590897))))) (node (node (node (node (node (lf 286725) (lf 70926889394241) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 878297596391964716) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862469153) (lf 84671522357256) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454227497) (lf 1704016) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 106507) (lf 3277083) (lf 106507) (lf 106507)) (node (lf 59927477755949) (lf 1080989267981631588) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 1146892) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 8781587036667273412678) (lf 1957999) (lf 1957999))) (node (node (lf 10330320810210796666888) (lf 3408215) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607919) (lf 123157785346106) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725987057755) (lf 8191345238716696985614) (lf 68725987057755) (lf 68725987057755)) (lf 141303419314353)) (node (node (lf 52231030431759) (lf 3383707) (lf 52231030431759) (lf 52231030431759)) (node (lf 1126004373065261210) (lf 8412580083304722071596) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 141302345375905) (lf 96767761055776) (lf 141302345375905) (lf 141302345375905)) (lf 16846119099))) (node (node (node (lf 1335435) (lf 141304358772929) (lf 1335435) (lf 1335435)) (node (lf 11342766243) (lf 1080971124630487086) (lf 11342766243) (lf 11342766243)) (node (lf 141300197630113) (lf 127552476479496) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899561) (lf 140752253354076) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105864873598986) (lf 3178801) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 846773498580074636) (lf 95667712540696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 8707754992490189996044) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 8707908146763358076998) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828750302635262088) (lf 3514795) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363716797751741415444) (lf 131956428636256) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332690034719) (lf 140747421515796) (lf 53332690034719) (lf 53332690034719)) (lf 137455329886418)) (node (node (lf 7010483411371519295630) (lf 11678081070) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900734477227950124) (lf 9297996781644673400884) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315726437) (lf 1343524) (lf 7315726437) (lf 7315726437)) (lf 141304224719069))) (node (node (node (lf 9463472261) (lf 9482761497348356702400) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 954870336271843392) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023044231) (lf 8560226073697495678984) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 8560226095687728234544) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3440955) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221927) (lf 116559507521576) (lf 131403519221927) (lf 131403519221927)) (node (lf 1540282755446358038) (lf 8707908114877520871436) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 62129856913489) (lf 8707908152260916215888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832328853) (lf 3260781) (lf 14832328853) (lf 14832328853)) (node (lf 1564839) (lf 139654889193596) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 140747421515796) (lf 140202699612375) (lf 140202699612375)) (lf 16980549845)) (node (node (lf 12953329823) (lf 16107266160) (lf 12953329823) (lf 12953329823)) (node (lf 16980091061) (lf 9372026958916594040896) (lf 16980091061) (lf 16980091061)) (node (lf 1099005867797004452) (lf 114360215797796) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 14093889002893577404478))) (node (node (node (lf 10134610055) (lf 3244303) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 1135023667417153620) (lf 128104447385737) (lf 128104447385737)) (node (lf 745551) (lf 9445804897225986129928) (lf 745551) (lf 745551)) (node (lf 13429788193594314358828) (lf 8560181066288524214332) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5838675991) (lf 3162439) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622121) (lf 131952938975276) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255168603) (lf 122055320911886) (lf 8255168603) (lf 8255168603)) (node (lf 111225898279995991999184944) (lf 130857722298476) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 990895282853200020) (lf 3252619) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12416622761) (lf 8855464068462118993960) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 108861986488346) (lf 70925010313297) (lf 70925010313297)) (lf 136905574121656)) (node (node (lf 29140078370853) (lf 1144021517937393688) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 9150621013826612281444) (lf 12819325103) (lf 12819325103)) (node (lf 1044962122311188646) (lf 1441840) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 2105473)))) (node (node (node (node (lf 286739) (lf 70926084087873) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 954870334929666092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268019740704) (lf 90169080578056) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121098345) (lf 130855843250256) (lf 8121098345) (lf 8121098345))) (node (node (lf 1171595) (lf 3277089) (lf 1171595) (lf 1171595)) (node (lf 59926403915789) (lf 1080990367493259366) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 7305703363693911605260) (lf 7449731087) (lf 7449731087)) (node (lf 62129856897071) (lf 127556637229126) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10330428900450345582600) (lf 3178845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607913) (lf 117660629778496) (lf 132504104607913) (lf 132504104607913)) (node (lf 1567320846489067610) (lf 84672327663636) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9445818464107210014896)) (node (node (lf 122606352326811) (lf 3539327) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 9371954890327439704108) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564843680) (lf 114359947362336) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 70926889492541))) (node (node (node (lf 1597603) (lf 141304224686305) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 878307492533633076) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 103363220307976) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1080992019110461608) (lf 140753461313646) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95668115988618) (lf 3375413) (lf 95668115988618) (lf 95668115988618)) (node (lf 1062952877763625100) (lf 125354526933016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8043744303020015894674) (lf 8560226075896518934540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 9445795924111591833670) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404369013426299748362) (lf 3391845) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451359) (lf 8560181044298291658772) (lf 69825364451359) (lf 69825364451359)) (lf 8121131093)) (node (node (lf 1318945) (lf 13087752250) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 8855446060660679245876) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 129753378816036) (lf 7315693605) (lf 7315693605)) (lf 139104664527069))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 1026927930309902400) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575395639430) (lf 127552476479496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 122057602613296) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 3350935) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131403384938639) (lf 131952670539816) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 7305604285601620901902) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856716849) (lf 122060555403356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805747853) (lf 3211631) (lf 10805747853) (lf 10805747853)) (node (lf 1515577) (lf 7822203197156533583896) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 6936714446720102334490) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 16443416757)) (node (node (lf 123708011454623) (lf 16912572540) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 8412724220483030745172) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616163) (lf 129753378816036) (lf 61029942616163) (lf 61029942616163)) (lf 141304358985967))) (node (node (node (lf 13356032135) (lf 3178773) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 1080981571400237142) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246157188972554) (lf 8781289767206029213708) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139104127639781) (lf 122058407919676) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429659287) (lf 3195211) (lf 14429659287) (lf 14429659287)) (node (lf 62125695672361) (lf 105564793733166) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357961242) (lf 8781442890692871716878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 132507192074449) (lf 8781650099156684619868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 9150620980841263448104) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695248) (lf 8191291202118238208026) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8389615707)) (node (node (lf 88255274414894044227608610) (lf 1026927928028200990) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 9298276037806919712880) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243941) (lf 130853695766576) (lf 62129454243941) (lf 62129454243941)) (lf 70927023841345)))) (node (node (node (node (lf 1204357) (lf 141304359002353) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1116999921515298860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 8191093033839028895752) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789404901) (lf 1900648) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1206988890263601156) (lf 3309861) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304007577765) (lf 1135039060579942512) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 8781442889593360089100) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110621361578709332567834702) (lf 8191345269503022563398) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 88520954912905) (lf 3342685) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564880044) (lf 131954281152576) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101305051) (lf 7305649324896429572116) (lf 15101305051) (lf 15101305051)) (lf 1007715)) (node (node (lf 122606352326799) (lf 10201686040) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 13060772241828668530722) (lf 129753110380576) (lf 13060772241828668530722) (lf 13060772241828668530722)) (lf 114852675792889672658288700))) (node (node (node (lf 2483101701) (lf 141303956250817) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 1080971125033140276) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 108860778528776) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 108863462883376) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (node (lf 34637904994319) (lf 105563719991326) (lf 34637904994319) (lf 34637904994319)) (node (lf 7852433429) (lf 122055186694156) (lf 7852433429) (lf 7852433429)) (node (lf 1144046262788341934) (lf 129756331606096) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 120407194820755) (lf 3408231) (lf 120407194820755) (lf 120407194820755)) (node (lf 1098979476296204436) (lf 139653278580836) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 105785658228184424664121374) (lf 114359142055956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8389566517)) (node (node (lf 53330676293657) (lf 14228676692) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021037) (lf 9298023806540972556346) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474425509) (lf 96768029491236) (lf 128108474425509) (lf 128108474425509)) (lf 9445872513900345131228))) (node (node (node (lf 1006706695) (lf 3178765) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824393) (lf 1135014321366990912) (lf 97318121824393) (lf 97318121824393)) (node (lf 7047094343) (lf 8560280116893024223240) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930661) (lf 140749300564016) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12147925139) (lf 3522881) (lf 12147925139) (lf 12147925139)) (node (lf 1071953480082833550) (lf 95669054717996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122060220711062) (lf 90169483231246) (lf 122060220711062) (lf 122060220711062)) (node (lf 70926084186193) (lf 140752253354076) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14832377997) (lf 3342703) (lf 14832377997) (lf 14832377997)) (node (lf 8120639541) (lf 8855392002071987912728) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 96767358402586) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 13872528070710125199416)) (node (node (lf 123708011454617) (lf 878294296514854936) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 9371972926716181774420) (lf 4228341791) (lf 4228341791)) (node (lf 13208364209916567142438) (lf 9445723847825856102436) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 141304358887615))) (node (node (node (lf 92919001325703) (lf 3326229) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 1035951072684589152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794187) (lf 90169349013516) (lf 1794187) (lf 1794187)) (node (lf 132507057823917) (lf 140750105870396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429708439) (lf 3342667) (lf 14429708439) (lf 14429708439)) (node (lf 11216124826914795126824) (lf 138550143057966) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832853147) (lf 114358739402766) (lf 14832853147) (lf 14832853147)) (node (lf 132507191877809) (lf 9445804943405474496604) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52229017165851) (lf 3187075) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 9372062974519473537064) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 127553684439066) (lf 141302345490653) (lf 141302345490653)) (lf 17114833147)) (node (node (lf 95119098552483) (lf 878296496611885096) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356260913) (lf 76974940848136) (lf 35738356260913) (lf 35738356260913)) (node (lf 66528037642343) (lf 127555966140476) (lf 66528037642343) (lf 66528037642343)) (lf 70927023743073)))) (node (node (node (node (lf 1204359) (lf 141304358969569) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 954870335063883822) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728417) (lf 114358336749576) (lf 141300197728417) (lf 141300197728417)) (node (lf 132506789404841) (lf 122060555403356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3457321) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 1144050657881211000) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107962577) (lf 7674737324360576057356) (lf 16107962577) (lf 16107962577)) (node (lf 132507192090855) (lf 9445723866517553774662) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286613) (lf 125358553464916) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353237) (lf 114359142055956) (lf 16980353237) (lf 16980353237)) (lf 2007251)) (node (node (lf 122606218076303) (lf 11275427880) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 9298239972726016966702) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 96768029491236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 139105067180253))) (node (node (node (lf 106501) (lf 9482770506747171700928) (lf 106501) (lf 106501)) (node (lf 31339370061861) (lf 1008913531397734458) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 8707754990291166740488) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 8707755012281399296048) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403111059) (lf 3506487) (lf 10403111059) (lf 10403111059)) (node (lf 61027123585039) (lf 94569274638376) (lf 61027123585039) (lf 61027123585039)) (node (lf 134154714497172) (lf 140746884644876) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084202605) (lf 8781641085360360095824) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12684894363) (lf 3539303) (lf 12684894363) (lf 12684894363)) (node (lf 1396149973103722518) (lf 138554572243056) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 123710025195679) (lf 122055723565076) (lf 123710025195679) (lf 123710025195679)) (lf 16712114405)) (node (node (lf 1297089473536073758) (lf 15301959780) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12953559213) (lf 9298167925027583557696) (lf 12953559213) (lf 12953559213)) (node (lf 134705812644005) (lf 108862657576996) (lf 134705812644005) (lf 134705812644005)) (lf 9335178535360133824700))) (node (node (node (lf 9597689991) (lf 3293453) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 1008922877850550356) (lf 97318121808009) (lf 97318121808009)) (node (lf 663561) (lf 8560289124092278980616) (lf 663561) (lf 663561)) (node (lf 13429788193594314408036) (lf 8707908134668730171440) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117110136316053) (lf 3227973) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 6241869907) (lf 108861181181966) (lf 6241869907) (lf 6241869907)) (node (lf 70926084153393) (lf 140752387571806) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14832607381) (lf 3359091) (lf 14832607381) (lf 14832607381)) (node (lf 3825541145) (lf 9371810772940340330536) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051105) (lf 120956614574106) (lf 53332690051105) (lf 53332690051105)) (lf 141303956185273)) (node (node (lf 11208532131) (lf 954870333587488792) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 9372026976508780085344) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 9445795905419894161444) (lf 131407143526599) (lf 131407143526599)) (lf 1153061709118554302))) (node (node (node (lf 92368171745412) (lf 3522841) (lf 92368171745412) (lf 92368171745412)) (node (lf 33538393350181) (lf 1135030264486920288) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376005711) (lf 8707601870102859120652) (lf 6376005711) (lf 6376005711)) (node (lf 1080994218402152620) (lf 8117504250012521594950) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 18143619768329) (lf 3342673) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 123157382692916) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569883) (lf 127552879132686) (lf 14698569883) (lf 14698569883)) (lf 141303419347153)) (node (node (lf 17044242358287) (lf 3416479) (lf 17044242358287) (lf 17044242358287)) (node (lf 11585104751533025091610) (lf 9297969755648862617644) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 141302345490593) (lf 90170691190816) (lf 141302345490593) (lf 141302345490593)) (lf 17114816747)) (node (node (lf 99517413531813) (lf 1026927928699289640) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 8781289765007005958152) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500754985) (lf 1622086) (lf 66527500754985) (lf 66527500754985)) (lf 70926889590881))))) (node (node (node (node (node (lf 90119) (lf 70926621089889) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 878300894926897196) (lf 99517413499013) (lf 99517413499013)) (node (lf 96716463925156082222497824) (lf 8117261021547782684680) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121032805) (lf 120960238452816) (lf 8121032805) (lf 8121032805))) (node (node (lf 122891) (lf 3326235) (lf 122891) (lf 122891)) (node (lf 59926672416781) (lf 1117018065000661092) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 120955675049996) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574827) (lf 9445669823322025230406) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330428900450345598996) (lf 3490135) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057749) (lf 8781650056275731136526) (lf 68725987057749) (lf 68725987057749)) (lf 132506789224625)) (node (node (lf 88521357615255) (lf 3408255) (lf 88521357615255) (lf 88521357615255)) (node (lf 137451571470490) (lf 9298023798844391161900) (lf 137451571470490) (lf 137451571470490)) (node (lf 1153045214564942032) (lf 103364830920736) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9372081034554964132026))) (node (node (node (lf 1597579) (lf 141304224751857) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 1135014320159031342) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 140746616209416) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136905372803241) (lf 129757271130206) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938911367) (lf 3211569) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877965025444) (lf 98966247473176) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698602707) (lf 9445624755439914237964) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735727) (lf 8781695123058330501190) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 3539297) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 136354475212896) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 96766955749396) (lf 69825498701911) (lf 69825498701911)) (lf 2007157)) (node (node (lf 8191075032088930599054) (lf 13087653934) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126696718380) (lf 8265006135112823734324) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 59930430971941) (lf 120957285662756) (lf 59930430971941) (lf 59930430971941)) (lf 141304224719037))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 963877535526600768) (lf 57727649128457) (lf 57727649128457)) (node (lf 126458200121538) (lf 9445669789237164769288) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040943843) (lf 8707800048277673082928) (lf 16040943843) (lf 16040943843))) (node (node (lf 10182836929063844724740) (lf 3178813) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015240155279) (lf 123156577386536) (lf 105015240155279) (lf 105015240155279)) (node (lf 1540278906820018198) (lf 8781713105571002810380) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 62129856913457) (lf 8781695128555888640080) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684845197) (lf 3309933) (lf 12684845197) (lf 12684845197)) (node (lf 1564823) (lf 7822131139562495524888) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 8781713109969049321492) (lf 122610245099679) (lf 122610245099679)) (lf 16980549813)) (node (node (lf 15100813471) (lf 16107724912) (lf 15100813471) (lf 15100813471)) (node (lf 16980091053) (lf 9298276011418640646208) (lf 16980091053) (lf 16980091053)) (node (lf 1099008066820260004) (lf 120957285662756) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 14093889002893577273406))) (node (node (node (lf 11208351879) (lf 3260687) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 1144030866671910996) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 78074720927756) (lf 876623) (lf 876623)) (node (lf 132507057873125) (lf 8781541995173441486908) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 5838725143) (lf 3408201) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 136350985551916) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376087579) (lf 140747018862606) (lf 6376087579) (lf 6376087579)) (node (lf 132507192107241) (lf 140753327095916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282853200012) (lf 3375481) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12416622745) (lf 9150611973642008690728) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 8707755000186771390490) (lf 53332555735073) (lf 53332555735073)) (lf 140754200363192)) (node (node (lf 55528357437477) (lf 878296495940796446) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 9150666049822886068324) (lf 12819325087) (lf 12819325087)) (node (lf 1071984270166769830) (lf 120958090969136) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 70927023841401)))) (node (node (node (node (lf 9518673074317735018500) (lf 116061638510497148659695680) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8412526040113757855906) (lf 1008913530458210348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 6936714436824497684488) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642281) (lf 140751448047696) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269899) (lf 3457315) (lf 1269899) (lf 1269899)) (node (lf 59927477723149) (lf 1117019164512288870) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 7674638245168773726220) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 129755660517446) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88520954929301) (lf 3195229) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544936) (lf 123158187999296) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1567320846287716436) (lf 84672327663636) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 9445818464107209818288)) (node (node (lf 88521357582479) (lf 3277185) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026797) (lf 8855464070661142249516) (lf 35738222026797) (lf 35738222026797)) (node (lf 6913040483) (lf 120957017227296) (lf 6913040483) (lf 6913040483)) (lf 70926889361469))) (node (node (node (lf 7158066364012550996100) (lf 141304224686273) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 954870335466537012) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 8117414143935113560072) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1117020816129425576) (lf 103365904662576) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 783713206178758790) (lf 3391797) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 131951596797976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 8781587004781436207116) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 120960238452816) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671579283) (lf 3457381) (lf 10671579283) (lf 10671579283)) (node (lf 846777897163456660) (lf 131956697071716) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 69825364418591) (lf 8707754996888236507156) (lf 69825364418591) (lf 69825364418591)) (lf 8121131061)) (node (node (lf 35736342749209) (lf 12886040640) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685107381) (lf 9298167918430513791028) (lf 12685107381) (lf 12685107381)) (node (lf 7852564517) (lf 130852890460196) (lf 7852564517) (lf 7852564517)) (lf 139104664527037))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 1080971125838446656) (lf 97318121824421) (lf 97318121824421)) (node (lf 663623) (lf 129751499767816) (lf 663623) (lf 663623)) (node (lf 68727060930667) (lf 127555160834096) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981059645284720644) (lf 3375425) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131404458745999) (lf 136350717116456) (lf 131404458745999) (lf 131404458745999)) (node (lf 122060220809414) (lf 84671925010446) (lf 122060220809414) (lf 122060220809414)) (node (lf 70926084186217) (lf 127558113624156) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12684894357) (lf 3260783) (lf 12684894357) (lf 12684894357)) (node (lf 4362543157) (lf 7822284261949826400280) (lf 4362543157) (lf 4362543157)) (node (lf 1008928926708973726) (lf 7305649328194964455450) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9298276040562678857908)) (node (node (lf 12953329817) (lf 16913031292) (lf 12953329817) (lf 12953329817)) (node (lf 4362592287) (lf 8855446078252865290324) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616135) (lf 130852890460196) (lf 61029942616135) (lf 61029942616135)) (lf 141304358985951))) (node (node (node (lf 1122313) (lf 3195157) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 1135024766928781398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794243) (lf 81373255860236) (lf 1794243) (lf 1794243)) (node (lf 130307900350637) (lf 127555966140476) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671546515) (lf 3244363) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446957) (lf 116559910174766) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967087323) (lf 103363622961166) (lf 14967087323) (lf 14967087323)) (node (lf 132507192074417) (lf 8707908158857985982556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18144022454295) (lf 3473785) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711688377) (lf 9371981909726180720680) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695200) (lf 8781587012478017601562) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8389615675)) (node (node (lf 88255274378863047984037892) (lf 1080971123556745246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9372063014101892137072) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 108864268189756) (lf 66527500755045) (lf 66527500755045)) (lf 70927023808625)))) (node (node (node (node (lf 1335429) (lf 141304359002337) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1135014320024813612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 8781388844198808289288) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835916005) (lf 1933420) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 147337511018506) (lf 3375401) (lf 147337511018506) (lf 147337511018506)) (node (lf 103915728511117) (lf 1144046259834699888) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107962577) (lf 7305757406889440149516) (lf 16107962577) (lf 16107962577)) (node (lf 110620845065368920025317422) (lf 8560280150977884684358) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715631349909) (lf 3162463) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080969475564880040) (lf 136352327729216) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103322218709) (lf 90169885884436) (lf 139103322218709) (lf 139103322218709)) (lf 1666398940121808978)) (node (node (lf 122608365609119) (lf 13087473688) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 8855301942174068244526) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023779) (lf 130852622024736) (lf 15504023779) (lf 15504023779)) (lf 141304224768237))) (node (node (node (lf 73733) (lf 141303956119745) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 1116999922052169780) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 8117459179931387346952) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 8117459201921619902512) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (node (lf 61027123601455) (lf 123155906297886) (lf 61027123601455) (lf 61027123601455)) (node (lf 12544308438262509879316) (lf 127552744914956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144045712696983726) (lf 130855843250256) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043618172539877081226) (lf 3424615) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466983) (lf 131956831289446) (lf 466983) (lf 466983)) (node (lf 105785658228184424395685918) (lf 8781587009179482718228) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 7852564533)) (node (node (lf 1297071879269629976) (lf 14362894422) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 16980091067) (lf 9298167921729048674362) (lf 16980091067) (lf 16980091067)) (node (lf 130307497681061) (lf 8707655926492527198244) (lf 130307497681061) (lf 130307497681061)) (lf 9445872513900345131196))) (node (node (node (lf 1543626759) (lf 3195149) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289447) (lf 1144019867797536832) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436399625) (lf 8707854069482969071624) (lf 5436399625) (lf 5436399625)) (node (lf 62129722662957) (lf 8191345257408394657840) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10268876933) (lf 3547567) (lf 10268876933) (lf 10268876933)) (node (lf 1071961176731410574) (lf 98967589650476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 999917328870719638) (lf 8781388847497343172622) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926084186161) (lf 127558247841886) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14832607393) (lf 3441009) (lf 14832607393) (lf 14832607393)) (node (lf 4362543145) (lf 9298113859841822457880) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 108861986488346) (lf 1843297) (lf 1843297)) (lf 1693423836756607032)) (node (node (lf 1008911880453079192) (lf 878296495538143256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 8855464099248444571744) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 8781650068370359042084) (lf 128108608643271) (lf 128108608643271)) (lf 141304358756543))) (node (node (node (lf 92919001325701) (lf 3375385) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 1080987068958376032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925259) (lf 6936714439023520940044) (lf 1925259) (lf 1925259)) (node (lf 139104396091565) (lf 8781641074365243818044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642887) (lf 3178833) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333678124) (lf 102266661453876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070931) (lf 8781587005880947834894) (lf 14967070931) (lf 14967070931)) (node (lf 141303419347177) (lf 8781713156148537688168) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 18144022421519) (lf 3219847) (lf 18144022421519) (lf 18144022421519)) (node (lf 9150449853405299277976) (lf 9372080988917983051816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 129752707727386) (lf 123710025212065) (lf 123710025212065)) (lf 16980599019)) (node (node (lf 125905424130211) (lf 878300894658461736) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356162593) (lf 6051171642093026263048) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584161895) (lf 129754989428796) (lf 7584161895) (lf 7584161895)) (lf 70927023743041)))) (node (node (node (node (lf 1335431) (lf 141304358969537) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 1008913530592428078) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 1114120) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915945) (lf 127558113624156) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961448981879698046982) (lf 3522857) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304812884133) (lf 1144052856904466556) (lf 130304812884133) (lf 130304812884133)) (node (lf 16107962577) (lf 108861046964236) (lf 16107962577) (lf 16107962577)) (node (lf 140203907735787) (lf 8560289158177139441734) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 720660063086346376) (lf 3342687) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33538661720085) (lf 131955623329876) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135030266232520916) (lf 1212436) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2056419)) (node (node (lf 122608365592731) (lf 13087604776) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 9372026949020989390894) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 103365099356196) (lf 1876069) (lf 1876069)) (lf 139105067180221))) (node (node (node (lf 2483200005) (lf 9482770506747171569856) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 1080971125435793466) (lf 26940786647049) (lf 26940786647049)) (node (lf 6912925767) (lf 8781541966586139164680) (lf 6912925767) (lf 6912925767)) (node (lf 8255299691) (lf 114361021104176) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161240211) (lf 3522871) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567662002214) (lf 95668786282536) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1098999269653364884) (lf 8560280119092047478796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946257) (lf 9445723872015111913552) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14832378011) (lf 3178861) (lf 14832378011) (lf 14832378011)) (node (lf 1564857) (lf 139654083887216) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 127553281785876) (lf 140202833862871) (lf 140202833862871)) (lf 16712114389)) (node (node (lf 10625756967207516225560) (lf 15302418532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16980123837) (lf 9371954901322555981888) (lf 16980123837) (lf 16980123837)) (node (lf 134706081079461) (lf 8707755005684329529380) (lf 134706081079461) (lf 134706081079461)) (lf 9445872510601273245884))) (node (node (node (lf 10134560903) (lf 3326221) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289445) (lf 1026937276360065108) (lf 128104984289445) (lf 128104984289445)) (node (lf 860169) (lf 8781650052977196253192) (lf 860169) (lf 860169)) (node (lf 13429734148749317144620) (lf 8781695110963702595632) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14295670933) (lf 3260741) (lf 14295670933) (lf 14295670933)) (node (lf 26941189365801) (lf 123156845821996) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255152219) (lf 114358739402766) (lf 8255152219) (lf 8255152219)) (node (lf 62129454063665) (lf 129757942218856) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832607373) (lf 3391859) (lf 14832607373) (lf 14832607373)) (node (lf 8120639529) (lf 8412670153098246389800) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 96767358402586) (lf 70925010329681) (lf 70925010329681)) (lf 140754200461544)) (node (node (lf 15235063971) (lf 1008913529116033048) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 9298276029010826690656) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 103365904662576) (lf 131407143297191) (lf 131407143297191)) (lf 1153061709118423230))) (node (node (node (lf 756688309476966532) (lf 3162395) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 1144037459983581280) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 96766418878476) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399415980) (lf 8191291226307494019142) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 18143619751945) (lf 3342675) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846119067) (lf 129751902421006) (lf 16846119067) (lf 16846119067)) (lf 141303419347121)) (node (node (lf 34636696870927) (lf 3473789) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001528610971) (lf 7084387488397454164012) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345474257) (lf 1310752) (lf 141302345474257) (lf 141302345474257)) (lf 17114816731)) (node (node (lf 95119098552453) (lf 1080971124227833896) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862567473) (lf 81372987424776) (lf 70922862567473) (lf 70922862567473)) (node (lf 7047274537) (lf 120959567364166) (lf 7047274537) (lf 7047274537)) (lf 70926889590849))))))
set_option maxRecDepth 524288 in
private def p26973 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x419e2a6906581ea134a438c96510e121fe43f897511b1418e11382d2a0c30174022807ca0bf0234056505d87fa06f282dc42306961d7442250599d423a142448e7e9d4311fc23e8ea0a0af03fc01990558166031a829c581093140762be901ca0a31f642a8504f8e361c7c3de504d8de2380a825c6a108f1412639d87bca08f1dec1c15045886e1c92821c36d084d41062ad850c9fb31614430446988d211947ec503f8b0a127281ec11500f540ee1558ae4822f045c1a5503980ba3dca81bc579093940d614282831949217e466885ea06706f4446c951111940c64bb890e917322e419e502f926e25b44c4502d89ee134a815c4ef0fa615d42a850278116409a814c08d204f0174054502580620252811c8a911f540862339014a03f40240598fd4910b2544442501d8fa615423cdc79b0f4e1c9280dc063089540661208f68a02b405404a50178f220a3c3308f1d012d108e20a84230695405678e8660a02717642255011908a1a9c41f48a9923a22a2807c1950a9d40362278e92a01709b408c807ea013021401c8092a00f01f403d8371024140160c781930695400e10f8efca00300e404c8fff9e3a197a4a3c91d128d3ff6239854e9ff71dfc410853b0fb51a7e34f84789ff303c42684f8f87d23e3a7fbc76b0fd21a3c3e24ff581b23fce1b383329fe3023c7f448618de21272428c86112ea21427f7c703093923d647a846c9fdb217c46688fc9fd30f9c1c0485392ca214a7d9c7190ec511d623a85511fd215324c1cfb3130525064bb89409303023c04689809fd70dd47a14fe9811e02341f080f503493f9e3138fe09fcb0f8c411842e9fc70d0c19f81a4930b26144c14fe186e61d827efc4e7030204aa7eec347085d3f6e0e9842c9fb302cc0954fd79fa6025246dc97711b53f560958f2110a93f4e42f88cd11c526061f582d10692069246ac8d511ae26027e8c999035e2652458c96d11613f3e0628322918326144604fcd87d60b427e5c61d1f910ec604783b11efd3916722844f1c753f2611585e49f8f080c33e4fbf87be3efa7e2c5b30e493f0e07384a1098d3f061b98f8a9f7f089c18082d09f7b18943b04fbb87c210ba7cec3551f393ee61f686a71f6f089c16d4fb586e61cec31387609f5f0fb43584a4986d60f8c1868428931729244c54f358e5a3c543ac89039f66240a52bc33d1e6a225a524ca4914ad22d61f48fae909b213445a4fab8eea1f6a480c97d120104267d581089f6726144b34fa986be3ea244ec95b11393ec6047808d0a86069a7d7c08f0f020e2253fc6770f75295e52b880b14fd3eb6469896b92da25aa7d5c84b12e129263f887f314913e4e0478f929f5309347d3c7591f4b22744ad896e9f470d8c1994fa18cee0aaa7cfc35f0e5e07947cec759064206ae4578968834f069c1a381aa9f37215c7ccc97711153e5e3a387b89f2b213446a487992da21e27c9c3dd070124e64ad893892bb1cf47c883410ec121de3a083690ec1041e43b8106909f213c4ae87169f23165c2f248af92fa22ba7c7c7810fbd22de42788b706793e36469889b92da226a499c98512653e2e39d876092b3256c4ac4f898e960cd27c3c8cf080d21ee1f687e1058b0b141a5484b909621ea7c2c7810e4936766ce8deb051a31fa6efc28f1bbd0f4e1e98f838ede0dea7c0c98512050b5e3ba87dc85ab0b541a282d690e7032446f87bf92a221ca3ddc7bf0e321eea7bfc77b070d17263a287bc8b870f34206833d1e6a233a218c22f0b36178a092c5c30e36172208fc1250686047a216c431067e10b25f6cbbf17ba20245f04bc1867e0d1413a4b8d97822fb43f68bee97072e0c3f98b8c9efb20941f187de884301347b044138842104c1a5409b81160a84026809a9ef7250c46ec96511b93de61b5827715370d142144a7986de1d9a225c433089529461b9876693172a6c53c87f914a1130626883470fbd12ee25d871d0981228e38c872109710a4e149809a84f3262c4ad88a284e709cc1a082789eef0dcc3b240dd81ba12f27bac3750ecd3dce04680aa9ee308cc7b7c5970bc53db639e875e9ed703d42a583ef09a21c843ef4f69807609fc04a8f6785ea3d9642b8977114d3d8e04680a9015601f403d80f507d60dc47894f618116026a7afc5a50cbd3d7607f8d449eb7216c7acc95112253d5e3a187249eab190423c4f538e0212727a8c8e1112b247444a4f4f8dd2190433e4f4d8572028a7a5c4fb08f13c6e01d8f1b01293d26376849a9e8f1e443314095810a02527a2c6f90cf93d0e39d87628147021c05141ef808609042d481ee9e83007c00b8f3f84d601f279ec36d085d23964ba88e49e77007c00b807c9e731b0432f4f37867a22b479ac985116d3cce2298e929e63097403e4f2f8b4a3b8a796c05b01453cae132807c9e531ba424d40d787de1dd406b4f2790aa3c964ba88609e47044c1a54f2192ea21fa78fc88112ee218a78ec947123a217278dc1ef1e332164449c96511253c5e28387330f29248e49289229e2b128426240d78a86205c3ef40d181a2035c0174f1384560d2a788c1f7040a00ba787c36d039e0482786c3cf03661032785c6ad1e1308cc2f44f079e0e2fa43028b6c9e0f17b42f98b709e0b08ac2f14f038bda163c2d84f0181da134212bc26904ae0d2a77fc34f071a102277ec58f0ba107fe0fa81ff005d) (q (ReplayFast.packedGroup 6 0x45f60048072a2f7251c45d5179808616b421d517780b6121c050517584120cc28b9c1a3204d45c629984c3089145be15c80a4a2db018c225895f08913d362468f4ca2d71e2c2b48510a2d30d543aa516786920b4a482c0b3120945963c083e90fb9458e0ce9026a2c324743c9515f85363d828aec17b0aba451289ec055227941be837807aa2b705c47b15159845e166c0f051578b5a3ce28aac0f509a93ce631b8f3884db096413651538912223a85dc0a921763dca43ac87512290b3616682cf069542ee1f590baa2a3012402e8f30a29f12a426950e98aba43a28a6c4ef0a3d22b64568320a0b30cfc0d4490582ea139c095490187e60c420cdc19b20b112de25084c5096e2404482514b803e084a8a4c8b7112e09328a3c4331ea9451689c81b9228722344335141809201ea89fc06d069544e62459138a27b05c4234c469014144ee05980c8a27305ec050513780b6121c89ac17122670284898cf2701253d2e320808f1e9544be2ad8508a25b3f4c85e512b812644a63df885a910721c4441512784fe0252885c7412215449688d8f2ca2470dac138512189160604052511f832a40a288ec0ab200a40a288dd0ff10c5446632291178c861c9288ac0b31249444e10682110b7e0cca888c85f11e9443e27887250c8a11e2886c5e31fbf1c8c26846e78c821b9c7ef4851a196214403951038916440a885c3690ec542de85b8332a21313f43925107926a245c2d8510587ca411a881c1810141440625980c8a1ff215c04a50fd8f461c9287dc7a90cf51516253854509a143e63c4867aa1ef215404a50f5908a210c3ba87e2a1e70fa43c087e29f8b16e47e250f192722122877c0a900ca0d2a449c89310b20252865c48d21952216442846ca1db167c33e50eb89ce23d4443812aa1d3136c2854f2382363c8a471c8e321cf217c04950e58df616ec33e487f90fe4372867c041219d438e031807aa1c303bc079802ea1bf3c9405050dd816604aa86dc78b0dae1992328c6510a1d21fe43f90bca1b3007403d50d78bb2111a86ac78b0dae1982869c90d0a1543468598078a19f197c7bd90bca19b097c18c50cb80aa3d32864c42503ad431e1358316a18b01a415880aea187077401750c18072025285fc46b0a19407627d901ca17b12cc21d50a78226258a221c5cb0885422e4a98696a03f018c03e412d89c202cc096500b8062024a800c11521153fe61658f729fbf17643584f9d89ce02627b1c0550141045e1439024821f043c08b4eff80aa028a750c069015d264604a80010145263e2a8897d8f020fa41c1497b85723cb24bbc181124a25d600480a092db18dc15c869892cb01a4809496384aa099c1a5496180d202a2110c91d0f29086e110821b05e9257e02e8f6292b7022480f4951810a400204cc0390131252e14290a6925f1cbc7ce492d808e402a492c0891fbd03763a680dc8527022c1494129811204a2096c089025904ae044812a814b021c052409f810e027a050c0870141235e1e58efe812702140494097810a025a241c483119b11ec750489f91ae227a43ec8d710f922e64b688b8919723344654887919a221a43ac8cd10e921ae466886a917b25dc45e489192ee2242276c92509d9241e492890683b7256c0ed492b92b624ba474c95b11d124a64be895e923b25f44bd491792fa24b2461c97d1185165648e8594921724744c848c9923a232247fc951131d003e4b2800e91db25d4476488f92ea223a423c975108d23ce4ba894a91e325d448b471792c61c5a477c9610e2d1656495859491db24a42ca44ed921613b2251c8ff094511b6478846c91d723bc23648bd91da11b245dc8f308d9223e475846c867b22f419e484991760cf20edc88f03b5003e424800e908f211c0074f2d890e021c7964ff787b23fda7eac4a91ff13ef61b98fbc92bb185c4ae4a499046292209bc08f026d111e2198446815f023405744ad886a12b2226c4330899112621984488b3b10dc2ce40a9811a02a27dac8271f69246e4a8891a813302140598fd5013113ce2eb872489e313cc27850bb85860d2a4a9c91d12a542e63e18698a01f13bc2bb900ea16f013c10850b380be42ca85ac41105920c5a859c061069542c631b86989b3f0a346cf408384d602060408011010542be2bf849c842f1e44286420f84c60d2a00bc217002e083a055c08d00ce0b3405550ad8e861ef282cc199069513c627887248907416424184851d8509b6136834aa093249c45fc33d11ae22fa7ccc8412092210a440c9771101243e7cc890ea15718cc31885970bd142a63ad8844a14f0a1c640485792ee215a852c20104e5428e202878b163142861438df6a13f101473a509d8ae6126284dca4b14b21fc452949139226254446f50998efe1f7a84bc7910cc142560188247012a3d9417c50938af61262848c4b31a85423e7b282f6972b0aac5ca508d80ba422e0238078815b02340564a0b93ea282c1728a04a1131e3c71050878f222c62842cb1b161e1fc458b50838ad21432825c57910c102b605480ad0042412a840c31b01c141fe44681b6a0fb0ff417b507b902a0b5a49bc96d126d22ae46688aaa0f3114c6fe5077802241c283ac4a50e49257e4af8716a0e7007c1085071803e0832463cf21118d41be0759006a0db0ac417b486f92ee21ba835c85b111a0702834c6ed092d) (ReplayFast.packedGroup 6 0x1d94339830d042102de6f889af016e26841ce838f139a0ec44d540b7a25626544d783591be24a04009801b04f6170c15883cd116a01e44ce8c1f06ba0874172803100aa26ac6f2809507220c5c42a89cd0d7219dc7928f211c2e02dc80a86371172228415f40b781c602dc23280a0916b11dc045836503fa0a94156833106121d2c3a3867a8b8709ec940912b0116004c00d89a50b86307c03c81fd05f60a922e1ce311c2600c404a88551e4a027c77f816d02e212046bf8e050af6075a1aec99506ba023c45a8f9307623fc41c083e513a226bc4e68fd1133226943f680e30b851d9623b90e50cfe271433e8fc70e8e080c1b18765133a183c4e44fc788ee3f1c18c4fa38e9a037c7d1528987523e4a895c0d922551bfe37f87ab0cfd4a1e39087dc99f74a1c668817519f54a1e0c081711b214a161438e16a257022c642808f2256356a941c7b30cfd4a060478d5aa2570c6c07c8d1f007202cc89580c6a4ff3eb43ab48eb91ba23aa909c433086a484a837c9bb137200ba079c3eb00f601f4079906f0232089c1a5527d8fae065c2a852579eea29440404533a4ae14ca48fc86b123d49ee1de842ca4f302948c382f6a4ef0ffc3c78810a4eb155c2a842f585ea0d5c17b527384fa41f2938c283012d449e01d91268f631ec4392526d89de49b2937c23f04fe0be205bc0b701c604aa936c5730aa13d8e2458f62a4d7461c17a52698ace125214ec04d053a3d82933c4710d6d499603382d2a4c71e64392526186ce0cba0f0c1e1005d496692c80a2a4bf03e40e0525d88e200ba92dc05702ee0282839c01120e5496643489530d31007e00f84310895495e48f886b014149560228f60a4a70ae47b38096a4a30d94197524f84a20774106411181720444070524d84ba0c62925c5bf0b6e1c92924d1d52011491e0e38960a48b1564921c47d092949063c8923f8c6e405291ec21f2477163c2e9523988fe1afc24a5237892e14fc86b52358df2126a919c9890f8d48c6270812a842f157426d8216a2e3136c4788f250aba44e40bd805322e148be143809488cf119c146865ea0430a1c810522d92261422915c8e1128e1972914c0f509a1489e2dd8682a44b01ec076c44901da401a911c50d21cf439c48a44ad89f6132c05f84aca44315e437e84969e2b06544b04339a3e2025a086c0e71e2904160868339020944fe1aa875680d701ac89f521f92ee215225bc52f096d487690b8eb4a43710cc23c521980d2112290bc45d189d48561b6842aa42703b42695211868e0cfc091520f922e25a2906c01122950c960d58324805300a4109520b871e2be27b1c1811ec548263968756a407150c854c3ef0fc137ae57f8b15071a2c1a5bec28f16f9326e1418ddf1bd5324e9018c9a970f36dc6494b819d1e113c75a4b7f8f4a42a25bdcb7916f6322c5bec2891b592dee5bc828b051e31d25bccb79170e2df41c68b8096f32de45bf839516f52de61c8839b16f1481e229845d1cf548167478453189d480e1438db692ef3c84792848b12ed4806120831f03e547fe2d984f09c6344848ff8863000643fa6ddc0f1005d36ce147828d1b6536de6dd8e31051236da6ddc28304fe36ea64dcc77193631f613e8c7c813f015404f4f8d879a0b9410e8f8c8b870b9410e85c298ef0a1c140828518ed45a6397916892af25ac4ab4611918225e22fbc5f70c1a18445b6446180d6112a22ac45508b2310a22ace7b08aa118461a51ffa242249678f89248c0747fc90086110c062d9a900d1ff16e2182c5f351ff8c1a184c3038b64a3fb18dc23f888ea3f71b6424a50df80aa437c42a51f9850e1b0433051f792ea04aa8fac04500f547ce80491f19eb6142a8f7c4db08fa22f28f6c3eb05a503ce07980eb00f547ae7ac8510a3d301148af51e78f8614d28f2c4fb031a153a859d0b300f9478e27090dca3c3244c28751df919624528eec8871229476e0c480a8a3b3062481451d785863c8a8eacfed0929474e01e80928ca3194421d513d81fe02cc064886d1e4a3c8489e4f8d86ae3e328e8c20d0422188443b51cf8fc21f6c19f8fb2a39b1cac3a951cb889e114c62151c98d4a3ea611985e29efb01c43098fa8924f1dd429f8f7c90fb21f449351c7805e08b41a54f8d849a3e34206410b81c606c408547778eee1de423c51c587b21f128e1c011003e0852167c2cf2383064c82f51bf80c6404a7bbc84310821cec7bb51bd8076169c8c651bb8b0212728dcc72f0eb146de0348f72a36b20541f686a705ad130638c871d0a7e130234fc69f0fb93fd61e28ff488171ffc1ad87571f5a102a8d9c6410cfd46c63ba87dea35f1be424b504189b641028bac0870302139c8ba80a0a35b13bc23c51ab807646a61468094a34f00040494f1b8b4e3c6a8d2c3ef0fc5445e2569116a347223c49f86608527013414951a19ffa15341f787dca33f07a41908249116722744594899849222642d8519d88e619f244cc9171131466e0b890dea3331d547d6840888db11b48cbcf590a11445e341867d0eee445a8cac1950151464e391864a91fb21ac47e519182e202828c7cfed0125463632f918b9e3a02528c4c4e1117943ae05990eaa30f3c944525185891605ec05251838bb60d2a8c0c6410d6545d643588f4a1171d2c8ba48bba11622ea1c2c77b070945fe140863722f6455a0d0c1a10151))) (q (q (ReplayFast.packedGroup 6 0x4b829a5c22704e14d261ef82d2a0ab03fc18f9054a68f3dec33153458c6e454a242c637090a223a38bc3e30fc113b62768716a3d747ac46f43878f060e1a9a1c4b31b1d167605d81a883bf077c2ce533981124ce29a0c6370cc1441e2c791070ba124e649c896e8b1b15042c652f181124bc299fc7c10d6d4cf6158907ca6770f04109533989c247f26c1c6371b05459e1a39166a66f251c33250eb811243aa99ac3e1077a109a999c39b035502f605e802ea66316b46da532f82be36e2996c6cd1dc94cae1a281a8a6530984128834aa64f22dc44b824aa64b03ac1a5507d850a41f28c1c6d10d7e397a77bc6cd0dbe3bda496c92d2306112a991c3e505a5431617b816d2189440601b80ff0166440284bc285212d4b8e0ce92e3026d4c7621c850e99533a448ab8dbc98670ac48db495f92be4c746549207239630ca987c1c1121e14428d1c6370d82468a465c8cb129132a69878ca8a2ff0224273917e99534c7465450d3880a158c0de425389b6157425990d2841f094c10752758c6e23e44a6923924ea1a62990c0bd026d4c7e2278c9ea4eb1f0493a531d889e11744af8c35261e113c4af8c9ea637251c33148858112139c4428904a63325044535315896643a2977c08925dd4b5627d92d492bf4c544af53178b5a0a0432f531580d2112c2ed896523db25848f691b6a6274c446fdce0b08a237ea988c45b188b113c746495f92be3112740c3e1084d31169889313261e115622a8e8108a63112989ccad08a23272988c45d08b6113c61d8ca3261f0174022902701e640e24afc0690892112c9878c8312be310a987c45d08b63134034844b0892257c65b530d828e06a282ec40505f1085e2ae8217121e4172985cc43260b1174982530988b632da983cc1d260b116c61253038ad24c0620081bca5ff3d6c04a41a180ca068297ec4e10a194bee239867ea17701a44b0818f21754bce9798daea5f30b1c0c980ae9e273c4c04052f7a36e0b1c1618f1325eb3c8c040447b88fe11ec61f52f3851237e2789d1b7058e258402e82670896112407a8f12a5e311f4977c4e7111d310e759845f18854bb637d92269adb138426d8d6ca5d701740238f3ea5d310e428852e788fe350a972c19d01514b8e00e80a8a5c3098403c4893807a09fc44981eea5bf01248b6510989fe442296ec05d2079490e2b09242a5b7475404952d9832a417a96bc019005a083296ac0bb026d4b4e3a5833087130f2409e8388a1df1c6438f85c4a00b401487752d181ea0d2a967c131079142e624490b8a59b1f0c59f52cb81d60482920c28f2481480601f9200a2eb122c8ba495f808a257a43fc04110fd44ae398912a9fa30bc47e84991890226428dec28d237925b6360896ca02f021480b41ab86aa06aa93ec57d24f944f6019913c99370e2c64d4db3850e36ca6efc2871bbd367e1478d9ea17b010485e521587c2485289fc5ed227d044602381109c630d54718524f8092493a4d2c3d1134922861eb88a0a47b17cc91e51b986aa46e280ec18d2039400e2f990029f470eec7d14feb90523faa7fac7471fe93ef639e8fbca5932d0c58d87ff16894b1e20d83189e57012479550b7a16e005a962c0631e614b0e2bd8f52a583216c8e952bf8ac61f0c29b52bd87be0b6295dc71d0ec54ae63608696a56f099404052b580c640f2959c68f0a694ac6023807a9f5f3ebc35749b981061c1c13589b9093d4abe2cb86191e0944b601e912d20114ab637e867ea55712cc8bc52a981fe031a953c6d30cbd455e1409156a14f4a9c03d90a700f94a9e030805f1e46258c04052a585463d82951c55d2543136c8f9529f922a217c804529d8ae6127294dc701093540f6023903c9e6301247985299a05247b481c529785723da294ac3750ec54896022806324494a4e24488ba8a27144c23c497980aa44e2427c84f12f21e52948c479208b10d4822513b81fe44ea947c73f0ebd4a362a187dea517122c8b8453382f6122c2ae84db0a654a26383849ea503072c03d515389b6454a93fc6f509353fe602e8ff8a28b05ec8a25215839248521dac3b5220906ae71881ab22d1430e219806d218549663558478a3531cc43b786550f254666294810ca27f088c3468efca2570e7432d8792a1cb1cac304835f0ea9437e1b09208875f0f5c1d750cd9e3a025a7f8c8c11f053f461ab860f0e5e20248cc424d80e209327e3c3e505a13ec610e82489f271cd41914f198c4e2942718c72f064127463a38330939b20ac1b78f4293931cbc89f49c58e761d7a4dcc1d5063126be3b7837c93570fb43f049a58fda26863b587c6933b0f941c44999a1be402a4cac9850f89234638290cc9187123492c401b8116006c64248b9807a46a47e99178916b3c640f8440b8e52102a450c7730f8d1d960bd8d728b8749fc206440786ca1d2c1018334876337941418df0875f1dcc29587c686f7015c02c88b886bb0da419942bf86d21d0419840b788ee0a5433f40258dea46ea00dc08d19c244ac23b801b07160f041e283bb075e26844e689af13561dbc1e5837b11862344012828704fe0bac70b8da5133a080c3404025932a0d6420484070fda20140d68fd113a23ec44dc401ba2562654009801b1be202dc01288b500f226740388c1e804b4a244d58477004a004c4d0828905060a3c1cb8da51bca385c4e690e51c2a) (ReplayFast.packedGroup 6 0x230a7ebc5cf1bfd3ace31b86bd0cb93a1631b86bb0cb9142626d85089b8b16b42d28daa96471e2c6f946f38d7a18dc37949638af6127a4a8c11501051bce3c69014858b00f480a42558d7a4d020f8c1f120da453412a828d058a116c6fd92c51b890b168a68267963a018c7988dca84ab41b40f8826708b6169412a86f30d7245346fd8eb700c618dc81e89511a69099e12a86f3229a2c740318f3126be3acc01e80951e3a4d8212ac26708b61694212914d25be37ec6e28063207a34d459182550226046c1628f7712c61f5474242c5a29a169469a8425062e0b14742ceb7188b18dc35d8950964700f42c18fd684cf099c0e8914d25be4d7c32681251d662cbc2498b2284cf45341338b1d988a37ea133d14d25be4d7c04082370c9a0494031903d04aa160c25d803d012a21745568b1d1b9634fc44a8e8484ab018c040826704aa10947bb935d21914d867f98ee0a6bf16b46e5535d87de4b4422452df8092097403e8063262541b683681f1229a310a162d0b505894536384903ea0db07c498242c987362b5a0f8c42501221c1416492df04d60c640f8914d20da020408a935d0c9a055c156535d84f600f47ebcfd722f2490e75784b31a6941b68a68dc483e3109496f870504d60c6413d90c705620b2401e8ce10902025442e885510b2251c44a8f2511ba028c00580531b4a16b40f8903d0c623fcc8368d4302ae0c7c7394631a37e42c212bc7050bb218c4230924304ad4cf66088c510b5a3fce31b86bf0cbd0b26382825f0592160c24f92df0092407c7a0d0b11c0918c638286308593097c382842501224b7c02490c7249a020403e8f41203e0a4408a801d00c20b2416d83e507d642ac3ad8ff3042616d4853c169221204da67ad33d19e90b2638292df0092109486382c9214d4cf62278cf0a5bf4b7c60f532786820b6a96fd14d231949d62cb87430c6518c62ec90130c621184036875d0696490e16487d50d69165e31986310b2e171a8c6c45d1c0945b62d68662a29b1c1481f45bd8b7a16d43924651807a12cc8678651218144762bf88608ca311ac42d8f5910b2237432850838f16420a87bc4511dc141b66a190bd1da532a61f981c09867011c496c05d207203ce0799028917715fc7f744e98ae64532233c6bf0c6e463207dc0fb1bc90ace8b690f681f7381445d803d01f63d9c2f582b308ba113c836892d0db20a1c9178c3310ba215c4a388f91952119c034844b0922172c274915718a23b6c814903d02da06246a18f9d1af113a66e784e91b9124b65c0921d1b9a01a488f9029207a09fc76c816d031235047ce8d768b2b09fc1438dcc85673d9c2f580fb117600f422e844f0b2a24b436c82871866411c62882b3189611fc034844b0b9613a2823c05d1e5530ce01e922f10ae215436c8085223e065462882b31d4211fc8fe82b109b249d2496cb8125be48722cac5eb26be0174970911c81f735fc45d8e171ece03ec2ca4467a47212546e785ad08cd165601e922f10ba251c83682870b2a455c6d245959b9e16b42ca40fb9176385c36c803d245e215c47c92431c2622ec7b38e1720da00f4917885711f203ec91c8e1881f7159c708856b0aae22ec7b38e1720da42c40348449099a112c2e586d9007a48bc22e885d12a613bc07d892d18660ada496c0691dd231446a1892d03461f5c2a845959e72386207dc56711763d9c70b906d2162078c36c803d245e215c47c924308ba216446e88551e4221744548947050e17ac0428595087616ac2d08e1901f647f22cac59508723ce432f846b21ba411c6bc50b1889e37f2836c44f12ca37f2823c19d02963a8499e8e728b2b05b40d9906d1d4113ae059895321ba04a423584eb0d2a22844c3892903b216527b3c45b1c293d7e76f85a91b99167631b86bb1ebd02e605c859c875b0eb48234e85818a07ca61bc78b202924d649a8ec6980710140e041bf8ac610140df493588a23a12272c63f09ca223a291c2330bcd13a631b86bf010a025442e885510ae254c8fe88f90d2a148c24a447b93061f12159c03d245e215c47c885d12a6251c42a8287010a11ec61f84950c6e47f479c85570cc21db42d585a10a0a30dc2748c390a46138c858869512520acc49a923a89d3136431b819524ea154415987c10d2a48ec09f8935180613a449444ed9ece48ba15bc47f26c103ee31b922f10ba251c8fc876d10b221c4454828709da03240da810101f60bdc17c82b705664c9a276c0b5016613b29adc27f1b7d4d4e2d6887f89c221fa949c08909ce4a4a977c069089645fe8db823323d922ee45d8e04a2db1224977495f8aee13bc82848bb92be321422e844f117638d46148c5f808a45b245dc44f08ba4d4c9ae88bb008a01349ad921d180a317c6288c4b22fe304245dc45d089e4d749a9813b02aa4d8c36c9365186a301462f8c51189601a48db844b0112139c31b82b10b9622ea9b2c05d207a45b47458e891d2235946958559267224349ac5363a43a45b45c051dda6b247748f153618c6e1a5a9a9c44f08b611749af804526a54d7e626896518694d7688f8f1518694d6e00891daa6b313849abc4b30a154d562698554a6a7017405582cf1e4601ea9a8c125165d317e23f847d08f63c5462f4193889625842ed8193031e4bd613692f4a69f139c45e894c85af206416b534d9faa1132970c0490236)) (q (ReplayFast.packedGroup 6 0x84a61dc0632281309e1f186b2937300f487f48d19ce646fc731470b8f322102315c4af09d1109688580168657398c3798e92859f155c24f42c7804a302a0f8c78d08020e9a0e5c7c1210a1fcc3fc8b26804b00940e5903903e109a622d844f08ba30ea0f8c025039646dc0f88269229a43da134c025039646dc80741cb83e200940e5826922a20b1c8a690531bb60b3c6dc8fd31da90b1e01281cb04d24bdc9038dfa8567117c6234269839607c4134914d18a509a60e58025240e310a0e5c025059602140e5911f25d6454497b8267239641b41598fff0c6e454c42a90c11a3a113c69541cb804a0b1c16582c30c9a09a412f870b084a1c148a688d1039642ec80741cb811a0d0c3ae90ab1e2a25840348189039509a6012832b04d20b1c16190048657009416382c30c9a0cac382914d201e3c544b09219031e134438e89b90b2d0cae0f8894f184e117470742cf851a36c2103c5ad1b4907e616780ab2009072e219875d21ea072c1bb81f9040e0824195802f0c5603042eb87210956192c23c49b98eba4012385ce1b03e300940f8870b05963fe47b8470b804a1c2c82981f11e5e017488f91d92072454481e92f70562352c88689b91c56114474d8fd31a614436012870b1e5e47648a8911f20720ac46a581f125ee414c01e923f0f16495a797c02503e23cbc7b8d1b71b553cbe6d582c31e2a258403492190896063c8864d4b810a0a347978da91a9618dc35e8f70a47f1af491f4f7189124d3c85c470b83e20094920870b17ef4bdc6fd470ba48207c43f280250c9a11548db806908960b2c7b8870b17ee4a1c5974bf78fca2fdc3678ec6a50f1694705524183e20094903c45b08ba2c7497b8c4c84ab1e3412a4f2f851a36ba0f8c94f03e1305e2298e8a83e307c40128f2f182e3ffe0128fff201e3fe49034fffa5ee25948884f2f9e5e403c88f91ca9e5f3c5497b8f2e83e307c44a7c707093507c601281f11ff2259480741f18fca00947ff904703e23cbc80791110f8625848db80692432112c31b86bd091205b40c482b10986172c85c9293129e35ac48d855f0a6d3ffe012906d0566444435e8ffe8567009488f92f723960acc903ceb723af113c74842b3807a18dc8eb8eaf056604fc6b551d7807a113c744813f056635928e5ceb1089e3a2a7ffc7e503e23cbc8078fff22233adc22e8c50a01f472c61ad20718693ffe31b8961236e01a422581890562172c85c9293129a35ac4a0845d26793cbe75888c388ba312a0f8cf15240e07c46244651a18e072405742c5a5f2475a133c7072052020c0e5849e83e315dc8ca900f032a13bc96c806509a615441639286804b07c44618267058a3ffc32880251daa36e47978fd29b73314c77184511a8a4ad474946519ffe0b140f88ee90ca21aec771465183e20b147ff8c531dd2230c01e9111248236e473a829104ba3cc40409073022a167c3284c539dc6117c6294db99bb636e2888c2c504ce07c48298ed49bb716b42d28dda9fff099c93f8ffea1ef3ccc6294fff83e2230c16282670e0e127c2bd8fff21ee314c0e880829fa743047e990bc8ca3194469250f7810a340c76e8ee9204a123426d863722213ffe1338707093e160416281f11da930662d6865e858b099c93f8c1911860b147ff92df0f164c1c99b86bd0d9e43dc62892c51d4d4cde4618c19058a3ffc96f878b260e00f499b825d258a020408a935f0b4a11443288d2aa6bf3b849aec637186d4cde3c5803d247e3142983c45f1dc2409478e8254a5bf432462492c524af3b3c8c6c4511d11432622f8ece9fff414c1334dab8c6236ac2288c349b573134318c45f08a63a32162cc19058a1af43678ee0858b30641338631093e230c2c08dab0f160b1431b89b91bb343343324dab9b8e3b4c2d686370d7a36aa318c6311832230c35c8dd91ffe0b1431b90f71d22018c81e8dc50ca2350a162c78b05893ffe3c58c51219a09526ecc6b91186099c8298dc70b5a3b4c6dcc6371b57433432f49b98b5a16946ec46319832230c22f86311dc2372c35c90250c6e26e260cc2670e0e49fc318c8c304ce127c2c08630982f12248644631807a025442e89471c3238443c5825484cf099c70244679dc6314c8df8e9284cf117422d863103c6119c1338c4c8dab0a4418846319c0a117422d88c303e2193401e8467024a4d7c67e8c4d1dc6025424086d510ba215c92b894711f22cc433287fd0929119e22e844f08ce305c3188c34982f46fc60f44679c0a119c22e845b26ba3852233ce051c32230c01e84671b49305699b885c88cf16b42334bf78d761af476449b98b5a3ffa461c8c308a2117c8368c1f258a37f2461c28f051a09ec4618e151be2106c377831904be3692461c28f118626e47348df5051e07c473a8707093e16042bd8cef1ce639ac8c68e6c93730a3c461844f08ba39bc147828d1b7230b496f8e629187106c6d58e15051a09ec0f887071372127c18c83150b0215ec12f82b11186304c60a8bf7182e30648c6c48b2191230e4618cd49b57106c146827b03e219348c6870b1b564934983918d08ba382a8c6d06d231a38149aec44f1bfa4b7c60f53419eb2143a96fc25f0092407a1f8c0630899062e0c583f0a1931e2c31b80850ab6136c8a9846d127e10e475947b58e421ed2836c28d1b49230e02a8dcf1ba2372431b86bd0f86) (ReplayFast.packedGroup 6 0x1df423c51a7a036011424d861d203d45c68b8853310aa469a294c5291cd94dbe2458087111d0ade35f82b69bef377c6fb536d84ca407a795c0631e554cce47c933311ed4dae2e78acaa6d33ebc16853678d5e3ebc84c51f98c6e47e29b2c6c7057240629b1c6dd20b94d86030805f010242ae62390aaa6bb0a3435e935ca3771bb48dd516f891a45ba83fd07f10cd4d7e381903ea6b71e2c753534f850e4d6a86cc01521b14d0e1a382d0a50340a402e928099e333c42288cfca6774cec1084db78d4e0fb43ee4db39b6636da7afd29305a52fc62d68fd2978f37147af4b8da5922f1c5c68bf126852f1e3f787f70fd22f1a9a5c7231e012fc640487f317e14d0e3f787e717852fc63ff8bf0a67b0fac968526b9c9612cc6934b1d807a2c7404a48e3807a238c21d51c9a4d6028a181c303269542a62b187c3156e42a45954fdfa43201a4225849b12c23dcc07a8fdf23911aa635482330b314cde27d808f24354cce4408f2512e94c8e031844b255e01f2983d2e5033a4674033932320bd425e31b86c1212d43563609278a1070a1c04b885d10b6251c7ac90d508d6420a97fc9610932150490c52f98dd2127297bc6cd08fe1252975c42d15b5166e117859b0bc942fe04b885d10b6251c7ac90bf0cc51d8e1b7873d106e1d8a971c7ff26652f8619088b304952f263108f6c977f2efc5e48bbb0fee2f825e4c7f5101a2f225dfc809100e1fbc5df52c7a58e3b542ac8eb8a5bf1f9c58c52cf83962caa963c55b0abe3aba950cedd1d62159476652939ee60fac054514b8092452c03f5291895203c406052878e7e1d8a93acacd15860ba455f524187c60f743c3523f80d2112a095c88102552bee259831f15f548c618f8afea42b048407d4b05960a2bf41ca8b2880ef1564950407580ee01d40175187a30e0bca903c045254947fe57c8b03072a2c628ecd18720f922f6235850e8c9f3c9c8e9450da0621204043856709c249a445e864f0a1946ae47b9238a33b13ec9715193960a2bf41c68b0e83c301a4219808d2432112c7ea85db03c13fce14691ab1e3a3fca62ec45b18b9001e00391fc8e171c1426684cb0bae176c385515190aa474a87ac79b10813fe68a9885490832114420875d0fae0d2a385c4130aea2dfc39287cf0e153e7614782548bc71c848c945998b32178a7b5c8e911dd2df62dc91fe91ff0484610481188021e3412a881111fe251258ecb1d10b105d60ba890509ce2df2465c31f05161e344654f1386f204da762c1751f3915ae2b586c909293ace27090829d4f1e4473a4ea58f1a4672741cb3f24062aea716c78b1d65232e0f888cb0cc9367e1af82489b131c742684c4580f20d049654c33940e07a45084443888618b245ac31f116a02525fbc04918f12e2e79180789707113c22d8ea682430484022805d00fa495417d903897032e0476284511d052e06227845b1d492df644089190a692dee2358534963b237421d47b1a3d231e2090c12119091eb693080808b2f4b3c0b144eb85123692248c7ad25210c3e9a18d10858703ac0d4426783d2372a090c26718664544090929b04ce0c3c81c82c320523fe4248845109d63c4c90c901b01d6178c39184d10a821262275ce8f1d222c7469585a51889124613381211c2a0c3e81c82c3253640a48a88ff925d609ac3838081093e03ac62390ab0b2e486438e854109a10486090845b1c09048670a826700ba4bac1358081061e048414c86fb0632105c5fb4121861e09ac04080f925d6099c8a8803d00ba3fe47a089612432112c0b680eb0b96048420b83750f62165c319927506321c74393859f04f61344290819d0a82152c41f809510ba215442c885b128e3c8446e888d087638145bd81b9092643d4248856b096238b46e884eb1af52dee6cb8ff31b291ec6135808104ce3d044b0805d0896172c0b69039056203e401e8ff90d721c147028d7f0126217442d8953111a06e42b58ee7056e38b23d0c7a10f612c76700828d1b4116360f4892e861f099c187896124323fe402e809122a24bac1358081163a0cac15680eb02420db418c87050b1a3dac1b3837500fa00640468161026204cc5be819d16f52df63bb84790f6e1c6c3254651a3aa0252195cd9f16f90c3e58e826b01024bac13391510122017419580af0ca21c1490a82ad061d0cae58e8b8104ce45447fc82c31b3e2e0c3828e05007a113c19591d697070174135808125d647625bdcb7b1cea39a46c48b83171547667fc90ab06ea2fde09080eb01512c7602e826b00fa006404092eb04ce02347a08961243203ac37d812106da0dd418c86330cde11e4253854709a1194602e80af062e03ac1b68120858b12cc695426784ce2fdc133802500ba476458e80830df6194402e8267163a0b1404151e7826e05a25fbc5eb08b62fda58ed2f71639476697b8b8084cf009494d826725ee38a670084511c51472e3a484b90e4617128cec40107452df65be8df6a22f12cc768424f84b6093c1a5497582e225d4918510d80c6112287fc3490682048287acd110ad63512118d1c704620d2a85dc311200b0d0419f82da9b1339d42b5855f1b113ffe13586fb05324b1a7b8c03d25fe1e3c8204f2f8f1e144274dd19d222d38ae0b892309bf704540404db98f2e1c926a5c7b30d01314e24684e70302479a623c3750241310e88587630e7a)))) (q (q (ReplayFast.packedGroup 6 0x19fa9eec7970f464112914c79f0f5e4112897c4db0f1644ba2a3c5472451367e10e82e71b3d4f6e11186931df94f6610e82e504914f5e1e6840aa7ab0ffc13e82f687e31f0c85c869b08d6172c29884c307e143b6259850b121a244444788dd0c6a43b485e536f89b64dba85ac78b15611bbe377826b216a09628dec63723794f4e1438f39127e2524792885f1e9a000491753d18a6a0ac43e086b2a79f1b7c3688e2f23d239c29e6c81f0fb94f2e1b5822704dd04ae0958862a79312a42264fdf89ee11e22dcc6f90b723f7c33f53c7894e492a9e2c48b05721f0c34d5197a52606a22efc06d0bbe112a282c50523f118f631e85d2928b136c86d878b0ab6465c4a2400785721b6449f8949128e001c47988ab11f625b417b87f924714f0e07c9128a37b1aec8de4fdf8f3e1c92481d2ff1fbd07260e492ca821b1cb408689030ead4c961b78760906f0dbc41b928687d70fac99252f58e6a0e6c19050b786d21d0485b82bea4c31cfc94a4f97878a3e5a087cbe507720d24930810f20850d763a0835c9fd304c47f44dbb8e820da419a47598e561d6207bc0f71b750e161db838497df3d547d5867e97d709ac80f432d81c20cb40b34b738bd61a143f286c30f863eac5f585fb0bfe2fbc7f08b7284b30964030805f25e9096603d807d04b23c8a9e0c59f1639145e28b84b8a77f036c08e48f58c6e123447a4f998fa63e629dec7c302e94eee2fa89c6839b073405452338be6099a3b8d0251e3a3ce2296c2b9091a47221bdc05b2391001e23f893f11e625244558f25057225b47a680a505ee0bd41e880070a5a0dec3b89232a77311fc79282b912da3d3405282f705ea1dac1e880070a5a0dec91953b78fe6272a584cacf159617bc5644b0196020e3458453b58a960fbc07a87df0e42135a9d9cb2716521f9c59553b1886e11c42e285c70dee4eaa9c9c121272610ba9d7c787208916562ca8c84a75b1f9c56953ab8cfe171a9d4c3df060a10ba9d3c35f0c261d629d2cc871bce09fc6d353a387c6207c21753a180924e82436cf2510d944a601c9128a7270f841ef939297e30a345f8539d84ba4e7292ec2871c41367623b925c8b2b16546ce53a184a22fa29cfc18123b94e76024907300f94e6e2598d0ea73311c43405129a01244a406744579bfe115c61053978a560f6c4d053958e5a4a829c9c05d015d4e4634791c4a5431fc49504fa59f4a4e3e1af821d0495036606c816496c717ac2f28b62a5431d4c4c1c98311413e9e73a8e6d0abe39a25b6c0a905a10d9e1b380d316d93c3e96392a09e0f1c2424e4be983ba08425f3c21d1b3e0d7c3968fa696e3113c731410d8a5e04325b5c5bb0c6517de5b885f70bf6184c5b54b718bee2fa42ff8b709793167c5f38bc897cb03647874b6d86661c740604b6781b249825b1cb630be2182c3038b6c96c72d8c2fd85ff16cd2d8e5b1861317c92f9e304860113fd2f265008a930c0a2a1a5b2cb651e0e2f9c5e48be4a71b1a4c88350bf851e1e4485f538b87ba0e0a9c4c067015108a61af8f34844b08a411252b389b6156467d46718ce21eea7fec6a705a51aae23985551ffa1aac1f685790fb924660bd84db0902159c43188f9123202949599268a70f15e47f753858f1641029c1cf272271446e01e911b22714e0637e8e70a36b46d4274506b8ebe3db439d867a8a1b41ac80540a1890205c405088631e4a23dc286537f82f645ba9bece6908b6113c732537b83fa3be2112c225005d462e28b84baa2c31cac30087548f931a3c3f783d90eaa260c3e44f558efa1f6a6dcc32d249d33ee25991f283db1bdc0f642d9844e0b623b2c03d23161672397c08d1ea913564b080a900ca135233eccfb1a921d9466741f38e5e45a48b0896883db07b488c87a30b721a0a0f6c67d0cfe16e42d98db8800b07cc00281ec85ff4de417f937b0f22056c708537b8096457c70b537982b237c25d7cbaf071a2ef29bbc54122a94dd6391871f0a014dce384903697c715a42b18ecc979317e45b34b6597922f8c5b285ef16d52f8e30485fd17c52f2630785f50c022d8a17fcbc905fd4cf630f8fc89793056c0ac804b22be1eec599c70909352c863428f08888b3f54017844501ee1352091c06f02450bfe5908b4105fe126a590c04b1ec2056414982bf1602253c5908ad10612126a590c49b0e122bd45e48b3295eb182c13342ff80963d8417f8af506122b4410e870722be0a4c16e86131b962c8458081e9024a2cca590c0df01b22c84558872d1ef9460e1a2833f04dd1e761538f6089231e743348490931f13ec96a8143131d06460c88197265142262bd81950342417c24e90892306134a99ac6b30d5e08cc2f25171891645c28d5d1fd23554a8e4bb91509e3f445478f8f629fe716b47f9521f89664a8a29bc8bf111e14dc48484e3098d46a690f8092a3071c8427b8db70aa142262a7855309f236da46ac8030722102446a91a88c231dbc3c9861106f93be61b289d09bb7376c77c4f83844e4cf21eac3d51f052c8e8448b231ce142263c6908897430e7c1cb8ba0990310247d69168974b0e3c1ce839917490cae1958c809bef018c03f4c0f981e091e11f82471b95303e6188241181d326e64d8df69def1b6477b44558db2460a134c26908a94bb60e2933492db12344b6495f832e257a8a7c29525d903c6078914ea6e3) (q (ReplayFast.packedGroup 6 0x386c401847108662a3c901928d0e324a542f8895d144a1ac22f8ca590d4617c421c8a2113fa2a0c4f08a6b05ca17fc4f545f1943a27e453089dd0be2296c17289eb80e203948a4489f9f7a1884946871928823f82310ca8b0872299a126ce1b100a10cca18909b143e4ed45348f191c36426ca1889fb11320d5c10e82e50bd6186c3108a7514e6510c21f92612476277c49e889f0499079ea148e1b100a079ca18909b143e27ac78c89fb13de226644c8a73144b50e451249ef85ca17aca21926113be038c03891489133167c4fd802d003221dc7d78213146248cc53a41e7a85227bc78c942913da27bca24827b144a0e747c385eb0c36079c51089fd06ae22cc8858a3283cf1cc432d8439143a27e453082e106ae08740f3858f11313e1ea148019004210cc7ba807f1b5528967de862123a127bea148e1b100610dc21a9419144a27bc4f683cd14c610e45428fbd0e7a27fc94a8f8506ae087417289e3147e06bc1c893fb1f0d5126a1489ed134626d421c89bf287319d4a1e49ed886a1464a1c49e993da10e44f45447876625f2a22c0a905a94a361f7928ca887386c84d8a5d0c4210e453954419f7a189c52cca850872298a525d43114b229543f58a4aa85b1cec97a509ba1362a544068a7ca137200c4028a7694f729ec84d4a9fa85a1ffc3f98a9ea87f1d1421a84b8a87b10dc39e86210b81508601680192842085253dd43d15021fcc53d543d90161fe454e533b805a00643108627267550a6a148e1a951f10d42198a8ea8771d2c2e354398e7e12e2a1bc4370e7a171a96bc4370b82171c31292d6a86b00b400c836f1885309e23883df184d50ce32a8a109f5f10dc2198faea45b446c4e04f09950a196c54a4bc9979248b20e6c021039930ce21b84330d4a3c220f2cc3303ca079c5195431a8622a7c3fc8a7ca86320143f68a80a85f145c531475986c21d6228bc7450a2d50b654e87ed153150ae23886270c4a19eaa14c7ff13953ebe35185e095370d0454d4a8f8a7e133a300ca8f0c022a0a2fec471086e10cc7d745f98bf217f454952f58eea41121a7c34f25e9509e238940306d64ea435b45f18be2297aa12c7e71395446e88d899ea3a310dc016801923a2508e39e85c4a8433ef410645fd8bfa27faa0fc07d04d15076219825d04d1506e00c802100f94906238846f06de490421551e788de00ac0e191e6a83350643fb8803153d506654b87ed1529505e3fb89d2a82b05ec8995413850a39d2a08cfc91381503e26789b6a8171d244da511b8bfa272a2aac46f24261552500c05b223517e62fa85f91401501e11585e8a667270434589d2a64300647b04a3b945a0e5451d524b8a32036c25d522d950a27f43078a86940f0e3c1c68a06a45348a4504839f148148a61c98395142d47ae5b389a8a34b00641de8f609fbb159c9994f9193520e344d64c4188e20a649144c3f886609a261cc02d00320084015906e96e71d0c2e0410981ca0d84084875690fb0d0c7ee4861811e13d48a341058ade21f40824187830e4c82296c4db281513c636d8e548027501c8d284f1009e012402685bb00261eac0b585852615004e0098861009216dc2dd866d0ce6117c228852d18721d0c63885e118822dcc61f4c71923e3e4435740138032004c336924b18e1330625991eb217931c68d284f1009e01342dd87890b3e31c4767452d80260044336852d243531c62ab8c71225a34fa638ccbf18e2330426d84b3245a42f294fd29f0a1d50368f090bca817156c911540990564c928d2c0490b7619cc8d254078032004c336924b88f21ddc27b924a8a5b14b422453c789f2492a8d2c497261513c62db866d0e86006400984f108f1429e73a82831ca92b565728abd05ce2b52430c775009e013400a85b70e865024a0387ab0f5221848d290f3214d2186a03881710c21dd402485bb24964f1c1345407a8121dd42db85bb0cda19e433987df280e492aa04c66d0032004c3ba8fdf24953ebe1a285e51f5d501e1f683450032004c7ef8bef278e179435853c78026004422484a7228d14b63bc93c689db1b04143852d057200042765383a7064022a02c677104e1eea9f6c37127d91ede3ba873b10261eda213c3e1038a109aa01c36b061a3f9219dc2f104920cec206540187e61ae41789274a7ff1dec3de4b778ffe1fcc5bb40bd811e017c05e53fd87c20f7c82f53fb81c60f3c45b53f98e521ff43ab4fb187be0c0421748b38e6a079419088b31f614f2e18093caa7ef20d47f353f58a3620b453f50ad8cf242b22e4c51d0b910e1609883e707094dee1e1937a9fd30ecc7f453f383fa4942821c1cf20854fc630081eb03550ee61b183b9084d3eb61ad840d1f5a45827d8c2df1f6147be035844c89930cf448384c88d3f4dc434f4d6b9aca113c6b54be18e6e07a45f04fe384660d2a740cfe31d01247e35782330d650a5e14b9254923300ec14480948d0f166c2f28437005d14d626d8481010e159c48c91ef0d121a1c052891f0a694cce2409333092945261e6821d06ae45229f4c6d90f1615949f44f2f8ad23cba94cd039044e4a629f7c70725394fb611383eaa7d700f49174651890219429f4d0211fd94f9e5ec8bdb0ffe2ee28ead1d5224d3fb69178fed23f54f0625793c0a7cb18dc44753e3a45e3c9c7a653e18f561bdc34153df86c60dac1095229a452) (ReplayFast.packedGroup 6 0xe745d0434d80720d32294c7eb272d0d9e1e393f483930db40e440e981d20d9a1e9c72d274d0e5e1cb83d289cb1ceca0444c7894e151a16bc3e305ad03763c480dc89430a2445a442b807230da20bc03325510eee23f856a869b0a3c379433389121392185cb8312690c1e01a9054860b1bb491b42fd84fa4802126c43708664cf20f3c9cf01bb386c0f380dd005a0064010802b13961ff483740dd81ba079c4e540dd9c3603743fd89c681bb0394183833308de10d4010802b086603741b5830d28063ec443e842f07c20f744f980af026e4d5433e40dd83ce039418380dd0a52267c00c8021049a0db47f2807d08661284383900e849b09344e5872905fa0874182842d132e3df416f83bd13450c1616e8f7d132d0bf639482fd05ba0c144ec8a23043e3df217ec6131fca10b41b1838b05fa286c7cf83bd14090bf67f2834107c63ff206ec1e701ca0c1c19982fd153a18845458a030e520c2c9d48a29043a0d3451c874d01ba13244f2842f05ba3df21a6c1e9069a492c4f2434d8c0e1d640388fa486172a2c54e8607140600b400c836d06c64f7c4f28a390eb201c457a81e912de18bc44e8c33271e28a217ec1e701ca0c1c21b843305fa0d045b1830b01ca0c1c0f3842d07160bf421b843306822d8c1b189cb133e26fc2c689a8861703941b1834d06160c1420b897d133e268c4d389a9245222ca17ec019004210cc7f2807d0656403c1f186f50e2e1f7484e88a283cf079c4f682fd0753289419542fd83ce27b4072836f060e0ccc17e924108560f8c822873d0c4107960f289fd13ee07ac4fa42fd83ce27b4072833305fa1d8c31042fd860e03940f3836f274631041d489ed07760bf4195873d22164b5a1ddcc4106260a44a1b832a875327b47de832b937e10e44da41e79c3600b400c802100560cac072836f03ce0eec51280e5060e0ccc238846f0c4228e439f83a9275d0eee072830707c610ac1dd89a883cf03941b783072752289419984c7095e10e43108a2107c63f94a0181e708560c2c4fe8a83071628441a885ff1165131e072836f060e4ea45128333098e49843108a5f143a0f8c7f2940303ce10ac18589f914c20e2c50683510be622ca263c0e506de0c1c9d48333098e4c949fb904512ba17ac92089e513b227541c58fe506a222cc18589d6898f28941b7873f098e297a4aec35301ca0dbc18393a9144a0ccc99293f7208a17ac30d92410716267c4ae8a8b14423f94459830b142125761a9807117c2087410f8a22913306046a4430781ca074c18345298666274a183c899066611bc21a8433060e0d1c1f183e107ba13242078a81148627cc2a8874109ae28e453883950a510c1e183889906de10a40ab895d077a22641839321144a4e641dd814f2842165450889dd087228324eec4350e7e12fa4aec307113225749908e1b13be11c433f89dd0b29277e507880114252576183889906de0ef421444578866403a195c9c7100241ba183ce1b00320084219841b13be0cac990815522be0c1c0e7849d00f2115a195ce1b0666277c4f4841111320dbc1958fb327990cae4ef889908e210cc19582fd0d62257433d889906560c1c20d943505590cae4f0832a93d32a5c4008a8093c322644eed10b2841115e22b878f0f1a315c2298e9888af39c4734878b08ad0cae23889df0cfe106c44c836f066611bc01582bf065625f40e781c5026e4a1c2378019005627724efc41b11320dbc199846f005a00640158a2506160c349cc8211264242dc0e781c5065625f409b928713bb038428f81688657286451c839f0655039607289b0913303944d889cb1c361ff444c489f8446269a44cc1d3187117c62a081a886670ccc4e794251c350ea61b183dd075210aa264c47108de0f749d740dd886a0372250c019004210cc03e8daa8667386c25084c90be227b444c889f0ec60cca44fce1b099217c44f687e909421d8c52c489994ca1fa453145f18be21fa43f58a768be32a543fa8a7c899328942648a8909420dbc21c928714c9132651284a106de1f0470d847108661fac2648a73221617c40ea8f752752484c30d8a210d6e29ac5418693087e3a422f8ca25146627b452f8019004200ac4f080e1018a29e4313807f13fa01c45ff44c99c361fac250836f087213249438a5c899312841b787c1005a006421989ed221628bc26481d51eea4ea478c92131886186c9338a1d13f2296c530869303d210fc6e044c993da0dbc51784c793ba00b400c80211e32310c4fc807f03d201c460844a18f82039470d8a5514961fa44f68a4f148a289421c8a4c81cb386c1f980e50f821fb45258a9f283227b45128a65066710e454440e581ca273a126c6151f5d079e30d8fae81cb386c21b8433100a50a40f380e52862426c7858db7144a29d438c878114e63f9c51e89fb11320e441ab821f0be6510c93089df00e22f84518836901be0ccc99d833481cb079ca1489ed049a12846198621151e0fb43538db724061f8438c8521252a3f9c4f483cf098e27e453089dd01ca296a263c43913fa2a0c4f08a6b01cb0d5c10f80e5087e1322250c24d1c36200c52c424d9c36200c21b843508663ef439e895d252a2894a0c8a6313fe278c5468a8f1f0a0d5c10f8a6d147e128407283cb067a241c21f84c683cf50a470d880303ce09344f6889f0be2506451286208be3))) (q (q (ReplayFast.packedGroup 6 0x18042f685f5150d0ee63b9836188f645a2072c1a508e2039435984410dca273c4e989a7138e270406e87e91fee262449b896b227e26fc1cb883d1076272c39485f50eaa45a41b089a9132e080c3a581d5276213241dc43978c4a1d62072c1a5072e0f8c07287d707ae20744e783cd13610f5e1cb8437086a0f8c07287d10e4a1f544e7843f134d0e5e0d289cf01ba0f5c412881f072d14ce6f182b919bd0e5e06e87e5004200b400c802b134e271c83789cb0e5214cc2208397138214843e785f50ea6259c4b88933124644fc4df849301ba1f9421b84350ada1c94283940a8a671ca44e380dd0fca11c421b84330d0a1ac411585e50bd618643a989bf12de124c32a89590dc50e5e39480dd0fca10dc3f190f30e3226b422089c10d1a17d43a9896712de24cc4608959227e26fc1cb89a30402171c32684930dc5110621b8433280d0f5e4e780dd034a1b94238802d0032008401589b1134e271c17483d708820f34126881d0d62270424e906f0d1a39242b08e5a879b269c4e382e9079a03743f28471086e10cc4e5872906b614cc358822b0bca17ac30c875512ae18a2299c35b0e5203743f290f3135a0e4446a8409137e234c957896b138217d43aa4441936206944e380dd086e006421a80210a421f4c3e790370e4a10fc40e85430a7e272c4cd89b708ae0d6c073807b2496183479a89b487af1b944d389b1034a271c17489cf01ba10dc21a83d70fa61f3c392843f0afa361221fc9b1034a271c17480dd0dca11bc0168019004200ac422906f049a1cfc4e0851f136a1a342838e5887af269c4d881a5138e0ba41e680dd00421b94238802d003200ac1eb903f087e2114837824d0d622704879868d135a392472d83910ab238bc0ab8e58887f03743f2881d13961ca41ad85c287af1b946c241a5834a273a16cc29d02c9069616c843708663f2c06e81a507ae20cc2bf85850af2272c4e08019086617ec76b8e8d1d9e364c6d5843f088214cc2a38cf08a5f134c07a85508213031408444d79b2611446c5432586aa0c944e443d7893206921d7c435086603d426b430b8e6a1ca451b41a5834a0b6421b84331f961f042388019004210cc4e08c3f00f60ebc9f686b7134e1a4c18543af93821f0421a84331336155478089b7087e14bc73f845b1d3d0b868d29042834b03741d783d701ba0b6421b84331f961b9417089d3103620847dc8335136206b406e87e5005a0064010802b086627044e5906f134e0d6c39485fb03660f34722875513360ff44b383ef01d623040d28127026226bc4d64335805a0064010802b06690b861eb89d31f72037440d82d9086e10cc7e586e5003200842c7807b1382272c4d889a70bf639149eb82e107160e6c4d189a903fa2d9a2c7c2d9187d0f5e37280211ee6089c37989d2866b26c483781b5132d0b6619a89cf05b203741d7c82313a50b6619a89cf01ba1bac3f283af07ba188c2f5843708663f2c372876b07ae0b644e089bf134e4f6c349902f23890f5e4e780dd0dee1b942c743af866a0dac31186270bd610dc2198fcb03ce1f9441c882313a60f5c5488a991512290453e91cd12ce24cc4c293db11420ebc513852713e23e0c53743d78bd6189c311833506d6079c41c882313a61f943b5843708663f2c0168019004200ac4e089cb137e26b483783d7239a259c499898527b61f1c29489a70a4e266c7c189b68b1f00847b9929320c61bb407d43358dca006407286f70b1e0cd4496cf610ffb16544d1474d9ebe0b5219ac0e50dd61b9401083351ee64a4c83145b1939626b41ad875507960e447f88966866b26c42c780e50dd61bdc3f286230c4e17ac21b84331f961b940168019004200ac19a89cf1382272c4df87fd06b61d544b3893305aa269c11183cd27b63bf491d89d3057210fc41089b720de196c4cd81b3081633441c5839b23d6075a19ac33501ca1bdc31186e50b621d344df45b1936210dc2198fcb13821b94072858f0dd61bdc3f286230c4e17ac21f89cf139626fc4db87fd06b616c432d87552306266c4b3897305b224cc7ca89a727b63c344e9882113751d3621985ad1c79196e21a843320c916c600c8021242601ea19ac9b1139e163c07286f70c4e1b944e586230bd64b8c4d4836506561d3419a833102b20aa22c7c6270bd6163c0fe89b1139e26a40f192e31395163e0f186230c4e17ac21b84331f9603943f289cf1382272c4df89b113461ca41ad865b0b1e1d5490785b08eb311c421b87590e7a080433f85c0916722cc50b9433142522ce78486590cae2a22372c8b3139e24b4135893508ad18a62f589c701ba1f9421b8433137e18a432a85e90d0a1b9249ac0dd0e0a126a496c9cf01ba1c14496849b187d24b6219843711663f244e089cf01ba1c144e3825d126a126c49649358bea17b44e58759137d24b64598433086e3f244e780dd0e0a271c238892d05f6268c33f8659170124b64e089c708e210cc4d386b10d1a2e0c763470588661c1438493129167273c06e88b30e0a22d6a0d849b08ad22ce00c802108662ccca0f47fd886e1c9c39887290b8e2a1a3b1c39b072228aa3acc4372845128601f84a08dff11cc8d045478a8e24b2379c3ed1ff913261f184c88c5f1cf496b462182424a62309c4351fbd181e1ab93d88bff183c6cf458d85321bfa2b5c3531f9d151e9408498873b) (ReplayFast.packedGroup 6 0x4ea44d341cd9c361fc43fa89cb0752271a087c0e501b200b400c8021005620bc40c88311056271c4e9906f1396183c1af872d01e61f2495089a7135a0f7c1d640f38412043a072c4af01b2267c07282d70882274c07989c7039a20c424e80d9005a00ac00c8021106241bc16b933309263ada0e6c0d91c361fbc4e58fc10c4a0caa079c0d9061a20bc079832a81cb267c06c84370866079c7e5882f1f6a509c70d89cb01ca274c93387f11f7e07344dd41e7933e12bc23882e1004e079c35742e1984e0c041b580d908e210dc0108433103246c421791951f7e0b82180c471086e10cc186830105c31ac47e481e78c320caa079c6230ce61c32072c0d9077e292206ed3311ca1036606c8019004201f40f3830b01ba03cc06c86e5005a0064010802b0fca267c4e7834f134e30cc4e080e51066206c41a943d20de274c4d889bf05d60d5c39889a3066e262449b90030d0a0ebc19b8987123a22bc3b582e0866f14a419b89a485c31e5478b8503136a277406180df1f2626a2072c0d9133e037417080f3139e0d3c4d3837113620bac4d187e513961ca41af875512ce2614372802101ca26ec41089d30ed60f443e2868507560ebe1c889ad1fd251121d5c9bb1042274c1a789a7186627043f2872906be1d544b389850ed60f443e28691134a0bac4b4891d13261e543c984db22a624fc4868f390a16167c1cbc4af0655039606c899f01ba0b8407989cf069e269c1b889b105d6268c3f289cb0e520d7c3aa8969123a1b942ab9011107e0e5ca2385571362272c4d6876f07963c5c20580e522ce26d40d6833506824efa1cbc38b072225f44d643718fca272c4e7872901b2267c1af875512ce261407986e5005a0064010802b104620e44e9906f0a52266c10488a1135a3fa44d1837107160e7c213836313510dc63b5872906be1d544b4891d1f3e3c5c4d48fa313690d3e3f2802d0032008401582e51362208c41c883513a641bc4e583d906be1ca43ab8967130a14a44d083378412266a170c30b01e610dc21985eb05c230fc4e086f10bc10c2e07981e70dee1bf461f40dd81e61b9421b8433139e037422b87030dfa1bc42f089c105c238ec2298c2a85c303644cf80f30be6446ca1e89be8413148429383af136d06ae10481aa83e7075479e41a5933e26a40f489be821f14ac4cd402788e200640138021005610cc48f86870d5d04264cf89c705e226c2079c8b501b306944e7810901b203cc08489cf034a043a079c201087d0396010874c81b30364084864d139e069437280e5055e043a072c0d90212193437280190f39036606c80e527961b941ef80190042132403d40d98212273c0d280d9072e10fa06cc9cf01ba069442280d901ca20f41f682270dca00840e38b6c81b303cc1a181f301b20f2407281a5139e037441e83ed108a042432682270dca008416880a90a860eaa0f9c1a5139e04241d9810f821e271a079c0e5044e1b94079826e821f19644d140f3939e03740d280e5107a0fb411386e505a2039400c802101e503660d28109021e0f0406c41ab886e50ea087c471086e22cc101874b275503661b281090c9a039411386e5003200840fe93f304de0abc0a6815b0282036403d4109834a11c40f9867b0cfe0cdc0848365211504260d2847103e6273c06e810f0cf60e5c41e833712fa0b8429f83371cd21b944e781a508e207cc33d83970616043c07280dd107a0fb433f81ab0fca089c21b843500420a945b690630992196c3e68fc50e4a42943a4806f07ae04249e7847a866f03940d289cf01ba043c23881f30cf60e5c41e83ed108a19fc0d582270dca00845b690630cb61f342a18435288e0cdc7e28270866f0f0418581c7071603743f28437086a0d0c1b881a91f8a1c9409390a50e9201bc08489ad07961842084c9db145a294c5238109148907ce08781ab139e03740728227034a1b9401081f3066e0d0c19f8373107a21145b68543069e0eae37282a9028e054c0d4434f834a043c29f86e5136210cc4e389a305de38f42278e46866f06ac3728019125a039411386e5035609bc0f9801900420aa40ac815300f6401c1a384c883e706ac37282a703e50b863b18a3a83e700647b0824d1345043e07282270dca06ac1b582710bd64f2c1ef89cf01ba1f940d284710032008419b867f2856272c03d810f13520b841c583ab03e61dbc4d642e187be0064010807b05c20a9219bd3cb07be0064010833705c201ea19bc2a90ff909367388db318fa2e1a0d5c9cf01ba1f940d284370866078c12683970402080c4e389cb134626a41cf81ab0bd617d4a08424d939e037407281a5086e10cc2a38337069e0934785883c869f078c06e87e5086e10d44e38997136226fc4e083590e623c0c4988917125621344b4897f069e45844d489cb0e8207f439289a30ed244aa19bc471034a19ec29f80e5044e1b9419b80fb25790cde07281e30a7e273c11381a5086e10cc4df83370aaa179219bc731138e1a1406e8471005a0064010802b0d5e270440f88250bda3c0c4e5906f220e245c19b896927f1132611380210991151e29f85470aab099422b45478042069407293ed0152089c37282d10bfa0b5229fc1a5093513269f68b6c88f703743f285b087af2a4c53689e3146a042453143cd879a0f5c549443f937e19544e343d7879a2a342f78a84879b)) (q (ReplayFast.packedGroup 6 0x6406c8817105a0082013c01901b2205c41685eb0043009c4e0401981ae26c40168019004200ac83780db01b20b5c40581d481b7386c06c80db0f321e9482240db81b2006406d8f61078e11bc0168435004200ac219906f01e6043433b9405064a272c3f2881501ce26a417089c90ef60e144b385c9133615447c089b52332503a073c0db01e6043406c80191ec20c9440a89d301ae26c41e3940513961f9433b802d0056008483787471fea039c3de8997136a1da41aa90de821b00b40158019004241bc7b080d9093a04344d48ff526f601e422b410d81ae26c44e3880d1c36036400c8f61078e08240e6873b0219082606c80191ec20f1c0f2838d042a39a2086c0d71362036421b84351c5e1c941c6877b135903ce06b89b101b2006406d8f61078e0b74149915f04120afc3dd87b70e7650144d487e513a64ffc3de849d138e0f444d687690219036e06b80d9086e10d406d82dd1362082439d83231c36209c409849d138e274c1e8872527ba1e6c3b4877b135a04344d483690662086418c80f3035706ac4df421984be5072079c43501b2082439d83231c3610dc16e8827093a1e6c9ee881313a6035c4d889c70e4a1da41e8877b135a04344d483690662078c016802b0032008483780f30f8e26347ca89891136267c18b83570c0a3c34206824913360cd410c83ea841300b40158019004241bc06b89b105ba03644e5880b1c3607344d4874725ea1c1442141cd81ae26c44e5835b101603644e489731f2a3c3446b899b070a26b2086c38d11ae39a473888cf0d7e265206dc0d71362082470d80db093a036408683c7039a38bc73489c7042b1b649ee8e70839b036408682091c36036c18581ad039a4f740f280d9078e26b44e3877b070a4ffc856899b0e7626fc1e78fad1395079606c89ad138e0ed417489a6839b082470d80d9071a0cdc9ee80db01b204341e387bd0eea271c10480d9021a0f1c15781e3071a0c2c0d6802d00320084015906f13a603cc4d488a11fea4dec0d58989131a265c4cf89bf11363e541ac8605067504361048e1b01b6036421b843505de1e6c9ee810d0e8e4ffc1a7410d81b60bbc21a82091c36036421b879b1c5e4f7418581ad005a0064503810d0e7618bc9ff821503ca2822086c2ef086a035c70d80d9086e1e6c7178a0727ba00b400c884325ea1d0c10a810d03ca284c50881cd079e3eb20f2c399049a28d432b8a32839b28241c289e6821b28dc1cc8a1481b7082470d830b01b210dc2198827102a0c340e68fcb03ca035c06c846f086a0b841c281d70aa2036c78089cb13a6266c4da810d136d0b860168019004200ac83789cb13a626b407989a9130627220f2c0d701b20f147fa8ef903ae080c1c281e484230f441e58a4283cb00b400c8021005641bc4e589d3135a03cc4df89c10e5617bc95041cd86be0c341048e1b01b210dc0168019004207343a38ff500f2079410886730b821c0c22b41e581b21d1c70d8815104e10dc21a839727ba1c942ca8769142a27d450c8a0f14220d5487241cd86be036421b802d003208340e681e50e860dc20e6c20906be07341d5802d0032083470d80d9104e035c17083d30e321d0c3d183d7075d04361ad810c87af0e0c2ca83e5142a27d45088a0d141628143048be685c30b8470d43d384120d7c0e683ab005a00641068e1b01b2008421983af27fe1bdc37e941e875f0c2c00c80210866479c03c8c11075b114c6de43ab8616006401580e1022a126422b4397886e0dc633985c686bf03641e38fa081cf037c073435587a2259c4c280f30f8d082606b8355136208244dd435581b21cec1914325878e29fa185c32506160c8e16b89ba8617036421b84351c361e6c19280d9086e10d4185877b0e490c2e70d830b01b20c8c41389ca86470c8c186834f05df268c17789c6869f38bc4d1838f13590c8e70d80d927ba0aaa185c3250616386c1918d7e86171d44185432381b2035c19a80db1fea26ec4d887e501b20d6c0d989b5135248244cd872d12d20e1445789ad071a0c8c71880c303c605ac1e387ab0ff90c9606c873b064a272c4dd8e1b01ae202c4d84325864a0cde06c874713510c9606c87a702d61cec4e580c301b21e8c3d387e50e861c9c06b89c9064a0d544b481e3115e0abc191833714220e64526433783d6268a186c0d713610c2e06b80d925ea29ea180c72b0bde1d52170c437086a1e6a16bc0d7136203643fc8229a5ea274a104c80b1395079e06c84350a2d0736a1f80d8821f10d4a1740db81b61d1407340d781b2035c21a89b50e8a147425c40e7886a147425f40e586da0faa013c4370866009c2f040d781ca036421b802d003210d4010802b021e386c0e6877505ae035c83780e7138e201c39281d58e76272a073c68501b21dd411b8437086a1a8c39289c10e861cec3a3911b137e272c4d49003127246e206bc0d9039a0f8c08791b10a420b5c0728237095e035c493899b136e039c0ea89c707521a8c4e5922d0451075606c81cd01ae266c49389b701ce0f8c08791b10a421dd40728237086e10d435c87250e861cec5e48229139507360878e1b01b2274c0e689c70fde27344e541cd895e043c0e689bb01ca036421b83a913960d7c1cb87430ce617042e385eb0c2a078c4e083d3043e259c4b78933113a092c22980710baa265c349836d03aa) (ReplayFast.packedGroup 6 0x15942af845b1dd519de9f3867717be20245de4677900620043fd8bba8ce720343fa8bca8ccb39a47178fa70dc22f6a159c66505661702332c45b0c31033e96480cf25be2c5a32dcad1275a2b3a1f7c3ef0399196622d8e6e8c5f3c3c317465780c64002324d3051d7110368538c848733103487e883c87270e641c9920a87332bdc1cc8b028c5f18bc5d78bb68c5f18bc1cd8395176118be5d18391174d18a658a8b170fde2c6a302c6051cd118963128e688b8317046564627a3fe2c041c8839b15ed189673688451c5e39d4370855f27cd188e6588ebf225a34e230acbbf17da2f643f98bb88c0b1174302439d8c2a2de41ce8bab07262ed230cc45d18c518561f98ba516f10bf62d482fc8c231e141c1460d8966344a305c0ff00aa4572302c45b186106be0cb87d90aa5041e0d781068c030154152458f8b1e38122ffc78f260610040b68f13074517f62b08d7e8b1f11742c78c1e8bf72c943fd8b268bf30154a0a45e5a32e02a22f0c1211bc915b62b68dfc85fb0bf485e45d5911622244408f2523ed174613f865087c7011c28242f387c60bca285c50b1c69172622d8dca8b8f42f448993568b8739547208f711c85170675d8ec91ee23b022d8c4b32819163e7028f410adb46fc7b3456788b633f22aac45b1d9d13c636f84f08a8f09fc37086508a7f0d0c2684225844a09c205ec3ff0f1e41048ef80bc8a6b158c9804529885a2ad217ecf5105f9149e0bd88988a3b19ec9e0851e8a2f12c425a89288a2710142b481bc8a17113c7024509a1de4dd4280871d0b89141604780bb005d133e9b486b08993220c8f144bf981e38ba25cc4ab01810f361e68e5c894f06ac91c447b9eb6102223cc6c91bd911c688c830a88df3d7c7b94457850637ca222c29f1a9511062ac85088053005401443b58c8a0ed20efc64303bd07560ea8686887f129c267443791fe33e2095c12b22ed10d605980cc8867161c5924427851237c2177c0b305dd10363cb883c8817159c96d44098f2222f480b43e3846e0bc492f807e87af09fc01d86e10aca19421e9cd4723d230021e8c09b1c2d0ebe1d78f98879b1b443628e6087970114952816485df016c17743c3850209f473843bb8db23b7a1dcc0fb19c10ed627c830a875f13e4324830a87570a7c9f043a986c239542008e2e872f1fb459f401980320d2a1c7c405109d0e1652b860686fb25ec15c91d886e303fc69d43699f8a43e21b0c3fd213d0d7e8a19302817b09f418f878f074d022604491888033006405e435b80321a7a1acc0190a250d5600c90e08463006411840f7803203da03ac01900e9089600c8224869f0064397433b8032111219bc0191e950cd600c910e8663006492c432b80321dda192c01923590c8e00c91c6861b0064788430b803211e2068c01901a107fe00c81fe805f00640174301853e489a17dd2510f590bbe492910285d3157c9ea902309290b8606680091e9900162d382410cca00141cd82f885af1e5c87e42bf87862742152c181091644ca126ce4b05fe32ca124c74920e908d6270895a845f00dc21d4229a49211948f940cf8fda1fcc5a040cb8a4205ec8544003819e000c065421991fa4dfa10ad18f077508461b2820325a5082654d92bc83cf1cdc305919e83cb187c7f041d5803208bc11a802e839b006484c93710fbd041e1ac93fb020d06ae042850523f906963699094821f0ef415240078c6e001c32f410d82f614d2084c7cf1f8903ce88b8d4081cf313c06dcd9501fe350206cc2851be1035e1418c9e805b00f4892402ba2f23dec98b4027889e38d2010c76f07960df200cc021004e00641d4802b0033079c00c402b86560c340108e1b276e03643a18228804f008470d80d701b226c44e38027101250b44e540278042386c06b89b1282e271a010c01901b210dc21a87e5105a20a440b830d0042172c013835b00561d1c01680e7138e274c99983d101b610249ee87250ed21dec3e289ad13120e3c4b589a3060206aa073c5cb086e17ac2fc83cd0406171206dc8cf130a234c4b5830d07a2009c1ad802101b2006441687e50eaa1c4c39687c50d16043a016c02b061a036400c882d01ae00b2015c01901b2205c4e980270042172c186801901b2205c41687e507a200ac17781e50ee6271c4d493330bea0d82015c0270042036400c882d0fca00ac4d480db131225ac9dd916881b70c341e8802706b600842e5801901b2205c41687e5138e4ccc4d685f50f8a45a4640871512ce0e6449989a30ba20ed444f402b861a0f4401380210b96006406c8829105a1f944d4835b086e0e3446b8c8111a617ac1e688b10e8617140f18e30804f006406c88291395008600c80d91052272c01080d9003220b44e34021804e00844e0802b01b60c3400c80d9102e1f9421b843513a626a44cf83d122d23f444b783991f2222744d1877b076a1c944d38743034a17fa06dc02b01b60c3400c80d9102e20b43f28471086e10d422086190d661e6c07389a9137e268c1cc93f081cf0c3406c83b505f63e4471740db861a006406c8817105a1f9406b810905de11040f289d313521a141e583b8805b04249bd82ee8057006406c8817061a1d1c21b84350e4a1dec10887690fca10cc0158967130a274c9c887c51642269a015c0d90e8e10dc21a87250f320c341ad87e50eaa1cb445189b48043))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc471c41cf8032489c2c7914f05aa0c0403581cf1cea395407b81fd040a383c100c6cd03af117463240f7a4ea03dca0082e6839f1a448e78f0f0eb103de58a82e515e501ae031910d0092099403f8b6b02364aec7804019a626080c108806b0b1e1c5c00c8a7901ee4c2c54d80630092075c0e7807883af08040fa867b1b3a16649a640f79536163c95e868325f619fc2db8f6f0c8a02dc124844d00c63de412d40b783a6147a035c2110406107c0358269052a012412e8f3b1bf6444a035c29504221a0c2db8411083e02dc2c7806b01ee075a108c211049f1b9470742118d2208447b683128423163c00c8203042221dc7b6867b0c0a082e313813f070d006604d82030032082c188839b049d0f7683892e0849f163c38b824f03ed0e6e2c7836f10ee4c9421485bf07ba1a0c13d872d26fa113c2e185c1072a1b1c36e8eca872b2c1c59e839515fd0c462c7820b0e2e006414a86830b7e4c94188432784ba0c9a188c25106223a1c2288ec88623113c39f42518b0e1152105c01904060944105831106250e2636186dd1c910e0637084f10d92397a189c72f04d10c4643b866f0b7e1d8419f82b30c4e4df2128c0190dc6082e34881f79c06113c70740198136080c2c780190e2e29e40fb806304160a549708f0f0b0e10a4314834707ba09440fe8b0484a3012403c8be51609082e0fb80490b1e4c8c34141f78032163c53c8717049e19220ebc44b1f520c4a00cc2030b1e07dc14a820b00c60124108831103ea07f413082510b0e189400c83e703ae04540b4901b0892023c19d43118b1e0844037829505aa06b478785870cee2bc45878ac70c1e3e3200cc01907010ace3088381011e0c2a108cf6d14a221dc0248063042610c43af8767089a1c7429f420b83ee09ec101820b14a21a441594205840a2cf2105c1f7052a163c16a82030416084434886031caa3b2477d8d0b0d9a0b6e15c8af284230a542c7858704220b263f087db067e1c643b0421190ee192435886730d1a0bb2105c2db0d221922102cb1507362bfa0fbc1f70d0616fc1018665040a3f8410886910591081634185bf040a1d7c348420583ee163c72a82d505bd07de34185bf0406163c92681f71fc208443248b8d21e60e747d385870ced07de92686830b7e16dc2c7831113563ea40fb833f0ec22e3470785f70c3107de2c78683062226ac92685bf041607da101c157040a054c14f86830b3e053c1f48203053e1a0c2df93250b1e1c5c1274203853e054c10286830b7e167c2c783891fc2080c1e49165029e2e341f44389853e054c10286830b7e167c1c4833f0ec2053c34883e987d2380a1c4c20504d201241c4871321650fa6227862287130a7c34182db8b7e1d7a105d3270ec108160a98157053e1a0c2df85b70b1e17ec23b9119040a0b5416d8419081e01ac10583e8864f1c1486842db840a163c2fd8f55053e1a0c2df911908ee16dc2cf875f1e1e161c5c684071caa018c379820b9e0a4f2418642058bf6191414f86830b7e446423b85b70b1e053c20d924d040a03dc1c486d504160c9c7d482db00d6113425490c28bf70a7c33f4407a76619221f4c58f0e2e0a7c34185bf264a096e16f8e55049f074c2fd420588361a0c19f8761040a0c4420383e903ed081619f8347083621ec0fbcb8d0c9103de0fb825b1e0a093c10280f723dd115622a862f16761fc459f445596562c9c3f78b24879b11541e641e786a2079a371cf6d0dc519ce40086728ad71ce42b541df8b6e077a2dcc6c127710fc624483f08b6716cc2dc4773810e4f92196c04f06591dbe36593c48ed7021c47a47699e2a42223b1c1d101011d662c386b085cf0b9c576475786ba00a46f58169026e071c8c98755901a1fd458d4753a2163d0c13180168e9b012443b8f8b241a0dd403c47498aca157c74a4745a41a4b82397c87714a23dd48a5468d9f4e0ffc3468bc31f1e1fac5e2472d8e7e1cbc3a2872d0e920ffc3a6878f16323f6c594474d88b639f23a4c45b1c651d163438fa7193a39fc7b88e7c81af035c6f7474380920d241a08251249e2f94868468d87fe1a3206bc0d71bc11d0674e8ca7225a34ca39fce8708b63aa239ad2b31a591cbe6518e971d3e3dc4732472d88b639a2395c55f0e53116c76b472797321fac5cd471580c6177c5c5471384c20c9c20c811b06ed0b8e1718e548e0b044c5f2924f1e451bce14f86f3029e188c36f8ee28de72ee45c482eb16c11b9622d8ee28d231a44372880310122d02372cb170ff62c6227bc4f7278d1b8e43b8a51002d0b8e56f82e315e11a4e5888b310fe62cd20e5d08503964b3c4058b4285db0bb42ad85651c850b7e16f8ad485db395c2af8e4085bf0bb456682df15e517ee34985fa8d6f2cec59f87e716791ace5ee8bdb0fda2ee2358cb0f164a1fdc59543e988360f241f4878107111a4e3178b3f0fd62cf2317c8070fea2d0a307cb25164e183c563438988360e22176c2ed05c62afa2fdc5fb165118963178624872f2c541cb8b3c8ccb39a47178e750d261b847de8b1515ca0bac56646299cd238bc73a8fa70dc219945ec87e717b91036314840d10121fdc5a1440d96761fcc59f42c9881a2b6c1648ae88d3f033c3138e748d2739a47178e750dc21a4659e8b3b0ffe2c52159c2b31ce91a365d98ba9072a2f0a2e1c5c3191d1a2e948802e8d0f) (q (ReplayFast.packedGroup 6 0x9fc89391d510ba22a49ea82f71f4e20143d982d51739082e847809683ef1fe43f583a6816f061c3f280130032163c2af847d016e07dc0c5820f0d92082a107c55f08fa1b248ea82b9089e0ba424a88fb11ee254c79288f121962fcc0ab83f1192d062e00c8de4816f11f42af8daf016e062a0e7c03b0ba1061e3f280130032163c0c381cf0d9211fc6d4820f19d631ac682856523a9083e6f48c8907ae38720e7ce5b1bae330c77683d71a0d061e2af847d00321f9400981870d9207dc0e78cd90417475463341cf83ee010c22d80190fca004c0c387c30d9211f42af81cf05721744227849511f223ec47b903111b622a44a98f2511e21dbc85c916f1e9a164c23581850306016429885d3127624f44838c870403113c7e1844108761e242cf88bf0d0609ec17a41cf83ee010c00c87e50026061c364855f039e31fa0fbc7e50026334c00c87e50026061c364847d0abe36d424a88f71e4a3d340008c750abe1b240e7c47d25b5061e23e855f0b1e373c0c3818b99da31b437091d4830f163c05bccbb0086157c2a38e52803300640aa814d053604ec05b8e090b1e061c66f8489010e347470384db0ab643b20c3cebd039e33dc6b7939f1a6d02de00c91e911861f942c7829b17de05340aa855f016e1b240c340b78abe47a405b845d17f902de23e829b23d21934043845d18b20f4c26d90ec8033321400c8e0480d7163c75b40198b1e00640ab87e5002601ac22e80b71cda3b6c3648dc91846254417d92311a7902de22e803d0b1e055c3f280130abe02dc36487c30316109c3288bf904d6254417d8df119960c7c3b18bac8317080460840b78b1e373c0c5826b12a20bec6f88d43063e1d8c57e406b8b1e00643f2801300d61ca401e81570abe082c22d820f016e39e40fb8d08841f1b24770420b8abe00f40ab8dcb0db602dc66b92f30ca101ae2c787e5002600640ab806b0416117462e420b807a157c2e4845b08ba18145fd81f78512194205bc7c3040100660fb8c8303ee3ac40fb80191cd202dc757420184022cfa05bc03d016d07de0fe858f03ee080465a8203197507de0fe87e50026163c00c820103ee3b6c364847f007a3874102c56525b507de0fb82038d924b320fbced31b9e07dc6f842018fca1c5c3ed8fab1356431c38c86911fc20c5a00cc1fd0fca3ffc00c41fd83ca38120fbc2891ee1079622e8c1e8317163c88841878f86161c5ee40b78f1e14b200cc019030e106c2c78fab016d061e20d82990032163c0fb4019802600642c7818b0d221c5c0c386b6831729e42c780130032061c164818b0b0e1aca0c5c18705aa1a1c0e78533173a201439340198b1e0a6420d868321de1f6c7b68b8c8027026c00c80130092383c127844f04ca407c7014019803207f400981e50b1e3eac0c541fd8032004c0f2858f03f907960f2820104ca3d0c885874484033f043a641e5809216ec33c8fbd1f1621dc1ee41d79bee4c4a0c3c3810712382a009c18702a2386c00c81870b1e3eac00989cd0315004e9858019030e1ecc009858f05aa3eac206835d03ae03dc1318f4283af163c00c8fab0026061c3d98e2f027e3dfc6f587550a361ac20c5c51b08a9061e009801903c608042dd8205030e163c16a81d70b1e3eac12885eb0f1204e410189cd0b1e0b547d5864d03160bb43ac418b8e761b8407b8b2f167e2bcc9bd81e515fe2cdc39b82232719061e00c8205053e08042dd80130b1e0b540eb8fab030e11540e9840c830f0b547d5873b0f721dec3bc89cd02d2061c0c5820f01ee0842102c2010026163c16a80190b76163c7d585871e1e1d4c592845505c50806009801904020a7c338858f1f56082c10284e503a61152102d06b08190806009858f00323eac1058201040908463ab8e2e84170b540eb42058dc61032009c019052a004c2dd825f0ea62daa101cc83007a381c6b692230ab63822009c29504060a54009939d2615004e00c820b052a004c102930a8417006414a858f1f5607dc20642038032080c105939d0c91082e14a80130c920816208841f064d080e14a924d0c9108062c384e508a907f67d5825083ef3f0485d8f8a839f3af42ad8ec2816f3c3c2c3861480d71b6c364845d18c1006610081f70032453c1008e55060239d42dd81cf0cf6191423992270b1e0b5403581fd271602dc88882030d9a383a101cfa3072907f607b81fd041508062c780190b76073c33d8f550c8a11cc8a782d506020804132806b040a142c10180f727160922101c6e104210806100938b016e096c1018b3d167e1f9c3f58b3b106e2c9212dce2f222209243648e3e84932cf459f83950fce442c59d4201872e0804101c6cb222108061cb84791bc5073e00c92270b1e453c150827b0602073c100820284231b2c706420383ee081424182d50406084470686cb0a662bca108c44f0e921b8424a821116790806913858f229e0b54150827b060201ac12481d79caa383c0eb820115e60ae467342498e2e092412d86e10d9639a46578ebd1ee23b0a12dc717167a2cfc3f58432849338bc2e182490d922cf459f878f0f86395a124cc951cb23dc472d41cf8032489c150827b0602453c2c781cf03ee081424182d504060ffc1248e0d0d9614cc5cb424987fe113c3a486e1092a2f0c108c8f90f1e215c04b8ca0840b2dc473442039c5e170c2278e37191a) (ReplayFast.packedGroup 6 0xfe4031832720023bdc77781912055103e18980130afa381429083878db20412180cdc50601041608a80c3035a01bc557810516490c4e6f88e05070e113c281831106263a3a1c3c115008e381420786d9089e0ce41c38c9e881f1e4414286d9008e49c480b8ae5167a216c2358f590a1e12bc86c808126f60382203c6cd0dbe331c8df8cc487f30a0c2278e8f055e15f408a80c30a4206b403783e90d9a1b7c1f8d01b1dca176476f43e9971204145a543e7889e33346b38d4f000e35a21edc449003e1a2a1e7d01f04b2406c3eb84150c3e210a1dcd10d2036133426582d78bae176c21182d710810e0636985a50421004e2c78013027605340aa8e051e82384425d83811bc90e6e03182d512c247b40e1822700f10e0668f8e190d9a384c6ad84b30ab24e7c5e7924719c108f62278e88802732147028013047a0e040c98026870338140fe858f002608f41c0844f03263a44366815102ae34ac73190471b7a0bec9184381889e0e6c227819307023a4a0c9c05d03250e6e02e81931d150e062c792dd09760fa43668b1f08fa113c02e8439208e2cbc1f38dc71d1209fc8ea8961247e2b942ab9293031e176c33c905a847b004c0c1c58f0771004e1ed80131c9a04fc8e9885519d225dc6af40139c0a0f6c1c08e1303fa11f42f5844f010a163c1f880131a063ba46e882b90d9a09fc89391d5252e217442a823d047222a44a98f2505ee45bc1e785250a56060c1cd43f18b061ea409f815723a621541fc8ccf19de4bc4141863507e10fe68e9885512ee356a1f8d0fb16fa14721eecd431a0244546bc43819c0a0f6c394813f23a6215422d838119f90f6e6f28e131c0a163c1ee83f1022a011c22783db064e37f21edc115008e00f422783f90d9a0f6c67c8e891b8e4a5c11b8df687f334046e7912710aa25dc09c8d7887bb38142c783dc87e30fa43668e1108fa15649248d1e87d3350c9598ed287cf11f42ac924923aa345a1eec03d07a61b342aa83db88fa156496d43d388b63b821dcd2ef26250e6e45f888f0d3624f431e41fd83fa37921cace4f237e394a1aecd85185203fc693421f9152254c792821e85930a1c86041fd83fa385a10cc561043107f60fe83b88533335414ad1571a0107f670981fd01f6381414a86d902aa052416442959c0a384c07d835d072a0a546348e131c0a0d741ca829508fa0a648fd88f71e4a31cc4bc8bf2852b11f401e8fed08ba0a521cace0501f60d74709839518d211f401e8fed0ac233421cace0506ba384c1ca839b074f012498f936d26110e6e14c86d904a24c7c8df8c73043232ea1cac6d9050e00f42fe865086bb07f40ab835c871309247744387864e4c221c0c9771ae90d76702894b0db240ea19cc2af18ee2b92193c2651bed00ae31b802a800b1b4c0024301824a0abc5c741fd83fa3b440fe921d01f607f467f83271c260c042ac81fd05d20c448df8d951dca086610c92f6864f0c040fe9217060207f417483110627018c8df903d097603cc9968b1e8623116c76f43019d6a07f670281e51c0a07f4171d0b11e563d9a0fece0503fa0b8c22e8c4885c707f407d8e050db209446e3844f1d1246fc67c80071da507f60fe8e051c2603ec18890b1060246fc36c84db08fa491447c88f712823c94189915705c6365a189ccd30ee636ba180c5590db204946e283008623381470986d909b615648588063062246fc81e84bb13862c7c8d5909086231b641284215842a432a180c58917ad0bb636985a5165e2cf48278b7285cb122c17242e9889e3a3a173c06923da45fc9a690c285cb00c42fc4005850a0012171cce126fe3862164c527034e2aea15bc247184a090460642998ac231ca14ac56118150a268aa84d484d318dc7fc426389b6157419c425b8062488a128cdc526a1093e14382411e350926276823705720a1c9e9859f0c5a172c15b894d12aa215c4358990800f1b6414085ad000d088e15c82b6843f0a1c3608637057212349e984ed1e9a25b44bd916f05ea1a5c10f923d00ae0f6c878421590d61daa108c03d050e3054917420f850a1e445ca420b891a456a104c03d0429080e9ab8875220108060bd8979228614d20c5c03d244501ae7aa87db0efe0c2a016c2b11201006623f82048003384c70280010fca163c00c8203030d00663f089ab238100060008e0900020064016806b03161b2c3e185330fca163c0a98e6907fe08044d58209178908065cf8717172d00b6000802d19bd02de021831f0166145c066402d800201ac0c580b7005a320a0c2c283041500b615c86cb09121f0c80c827f224e4a5c016885d10aa08f411c88a912a63c9417b876f0d3245bc1fc85930ba6060c87840b78fca004c6d1406b80d600060008ce5016e163c00c80011db61b2415c82d515e502de00c8e4d000302dc0aa8187016e1f94009820f0002054c3e186c908fa157c24a88fb1216336c93b8ce280031f0c364847d0abe0ae42278153092a23e447d88f72062236c454895312163c94478876f0d3245bc7a691210b2611ac0c2818300020164298821108b60ba42e9893b127a241c100813b1ac5084610892770276354a108c13b1a99083e00c8cd9003202dc0c386c908fa157c24a88f711e2314c09d8d54830f163c70c40b7816e32d400c87e50026061c05b858f1db637a4672847f0d921f942c782b91b52))) (q (q (ReplayFast.packedGroup 6 0x1dc2b28ea281af006470292dd223e116c22787351d3d00667088c85035e06ac79581af0002035c37b858f0d72381400c8e1b0aca075c0fb84b3045107de97391d51991075e24092491a2e0f5c6a241ab800206bc06b86f71c0a113c00c8cdd089e000435c84811a3649242b28e1a81af06bc702803d01ae075c8df8cff1a020a1c04a847f10ba21547f689470355075e67a80d7835e035c7958f40832335046a18169850e004c04a40d79c0a12040d785eb00021ae400c8169237e1c3c06b841d0322492489690090aae15642cf84bb03ae443480d84cb099a186c2ed85d70f3620fc3e787d70e4a0d2c194874e83af3b6c0098ed8832346fc68b8d411fe6350a06bc03d1926025c42a88591e4a21c40c884b3055e0fc46e680d71ce106461578d4082d31ae401e844f00de4d3c0fb80970ca2217442a885910b6251c45489531e4221c47ac81910dd6075c1028169043e04f41f3421f896600f406642058966113c9a7809710b221c442a8f25007a087c6df80d71d5505a60b48e7083af113c68a8d311fe634ba0c8c7411d5a16b46e1418d9e4e45ba06bc31f05c100660a780191966006467c8e05089e00642c78115008e000435c818d01ae0c9c74440d78b1e115c06b418d9b8e064476940199c0a00040eb801904da4c7a00cc0010456075c37b858f022a011c70286b9003208146808cd5031a340a00cc44f0b1e0c9c00c8e92840b120400086b9007a1bdc1028e1a83af321400086b91c0a163c1d88115008e159c06bc3d303ae08dc92940198aca113c01e801901ae194200cc44f003233ca115ce050002113c115824b04da3a22125c22b0002092c136c65704b3187480d424b9c0a113c00086b91cc60ba4227824b263e087e3c89271043e11ea125d0351ce20a1c64b422b9c0a155412480011c0a1ae432c83112612405c235822a8493252c64d8c8a84571e44115850f122a217c938930884574c2410fc4391bb108761cd91b680eb163c388401390ba087c42a40019bca01d42c780130002447c70282d519c21b8416d8e18841f12cc68f418d8aca06320fbc481089e1b842b2924907ae34520cbc5cb203501d66f28075002638140aa87e502a61eec3708b23167901d66f280751c2d063623f91d480eb321490a80751c0a004c0cb81af216246fc7958287012e21744a3829902ae06320d7cf671c0901d670280751296004c90a81af0dc20ce4795931e835f06bc0fb8cee835f113c01e86e100de19442af8249035e234203ad2151c0a004c03a82851bbe326203ac6e106020124984845b007a065c04b885d128e22a42aa8cfd089e1b843288e6f1d1a1cac1ff8f9d05f20f4c11b807483ef025c42e890b1152251c01e86e107fe1e347ce82f905ee40846ec9015046e08747f6859f0c76157c3198751101e0f6416082790f9506be04b885d12162324454803d0bd60ffc3c6818505f2376480a821d056a08dc2cf85ad0c7618cc3a8880f0f96262444d824b06a207da0cbc03d27d1044e91590bc820b1e2c860842b10b611ac9a0407592be1c52013c5a50b61004e70281050026053472a900d00c6011404580270276026c886901f203647d4948915900e9009e0aa81531daa1eec77386d926b62cf2009c1050026065c013826d0225065e009857d020a011401383cf032e009c0828155029a49ac25d8e05163e0f3434283950da239420cbce05002604140aa814d0afa15540cb86df0775065e25d8b25163e03cc28384b31a7e054c176411380c615f4022901b23ea01f408d8113045609c499484230fae3dda013ce05020a0554009814d0afa011498984bb004e113c0cb91d70d9a2c7c1628e88832f09641a3819720a240b40d741059c363d040828e05041e004a136c57d0771083e031857d2036112426684cb05ae3d9a0c8c2b90d9a449c7b48855046e3c9403f80531e9904160828de4825b088c70c40cd89c202cc8f1812d0a1e032406683d506a6231443c810a82d30a1c2278e670b7247e2082ce05002604140b48ee705d215f40318ed109de116c93e8edf221a112c26684cb041d05a67028013223e05a40098e05020a064488f8cb309de49f4634931f00c6116c65b910d237e112c2668cbb0bb609b40038f2317ee37da0c8ce050026041488f8191216213bc93e806308b615f4224844b099a132c70a820f8bb6175c211905b16fe498a0c8c555047a46fc67c818d84923b4a082ce171c0a004c88f810502d332f4227806f08b63d9c23383891a050416082841d002615f470290b11ece443480d84cd0996176c2eb90f4820b004c2be8503020a12ec702820f032205a498484fb031a4cdc25691e524fa15443be84cd203609b42ed85d708463c8c1a5905b0e4a1d743a3837682d3140c0b441918a060644157c2870db2025c42e885510b6215c4a38f5911f2129c6a18e7309661022107c44f1cc6327c36c8503202e064431b91d6832340740b44105820a39440828e051922009c08a804708b6393c1ca83271fe636d2082c14f020a3b9c0c881051cea0a1470286d90026045402380c30a4206b41078ed50aee01bc37283e9064e0aba107c44f02a23a720c8ce05020a3b9c28187bb1cea1b641074105802615f47028521062604141c38e70820b0c4c009857d1c0a1484207844f020a06442038ca4832314842be81050dbe113c08a80471d1e) (ReplayFast.packedGroup 6 0x4360038c1c8213034495840d985261c047a9829b03a60c640fb8314818f011492a849b0612407a05bc0071c0902960038eae8143001c71f40839b1a001e247858f000e3862006c5bb0755001e050803d010611fc00686cd081638440508083007a001c2b0847f001a1b3496d400d814a0032003d0b11c2602840418109000e00340f28f67247e175c046921909960cd426685db0242028404880b703ca3d9c13280070dee1d6c5b540b7800e3d9c37b87a90aea07b40878840814b17840f240a183ca00346428c5f2161020e24781e5001a0484176400d99c20794171800c80af007c1f1400d856602dc3668de5016e020c0068057021a384a02bc0571c21020e05b86c91c3602dc35c800d0d8a015c05081e5000e120470a826b089e37f4708806323a644342258855099a132c2eb85db1e4a3c84209808312ea1f5c6ad839909f6067c3ad86170aa2092c88c882905d1015e06c80c7016e00342278481007a124c6d28e132546356c02b814b1be1015e0bd8087123244cc42a885b00ae016479288f1111a02940de82bd0d121a3c1fd853681b302dc36680a11bc9031e05b86cd1bca02dc36481e52162018c0fe812d1c3502de15980b7001a12040638193007a102c0cb80d91c95065e0c98481001a00f420580c71b8d064e06380b7001a12046d28de5057232147088fdd24d223ec45492731ab6051c6f840c7816e00340638da51bca03660e7912704fe217442a88a91e4a0362063c00d018e064c10c8e12832702dc6f240c7801a06b40f28c85008a42c4031910d099a056c80340b78566003424080c7016e010c16b80a0816f003406380b7090200f42058dc6818f0284006844f08b637f470a80c70213082470d40c783ca018c01e8481025a384c2b092da816f031c0f2408383ca09ac0318007221a112c26684cb0bae104c1a5875d0c6604241cc400d9afe02dc247800703ca00040c981971ffe37c4041895101f2369448c885910e2003468f419783fa123c2c783d283273d9c24781e50002001c37d8fff1be2254417d8aff1b4a0c7c68f40c78f62001a006c31f007a000c0638439001a1282003c0071c2d04b6225870b0891001e003845b03ca42c47958e1481b30ae48b781b305ed001e0f290b1000e3d9c8df8da51fe6386205bc1e5091e0bb4050c1e5190a3d9c0228beb216101d614584b30325001e003848f1ece03ec0f280a1016e01d48588063237e112c2e58ce10db2120493488fb12a604b205bc0071bc90286003848f05da0792003cc850526079464280451ece2fac1358121000e123c05b8d7f032e03642278cf500fa014c0508d6b028e37c4145819309660504695419783ca01145f5823c816f32147b38153016e37c40f2804517d604ec3c881e5091e35ac37782ad23ad03662278dbc816f079464280451ece2fac003823c808312cc02040759c22001e00380b703c9001e03a82af000e3864247815f01f6379485880d919c207946bf81970d7e11fc15c822312aa254c455886b11f60bdc8b781b323f5001e0f283a7055e32ec24780fb18f231a40038c90855f0abc0af8c84855f07941578063190a022c022814902b62fac1ed42af855e0a4c98f42af80ea35fc988931f23ae079402281491be207941358121089e01f40298cdd0d7e18dc23f8da1055e355c8cd893e85db00046bf42e986fe1e1a170c05d0152068c7b99063188a0b4a16dd29121850b5e2058e10859313ec18542c58d520c2a160c5d921ae1184268418da3a605c40c642b5a18a06da159c48f030d0abe1458c18855b18dc35f84e1267224fc486931d0cb90a668b385e481bf037c25d4295885a0ea45a8427981fe345a136c0ff1a3d09661a4932a829f053c156424b89e618b211cce1d12f23602115c3e5040908a6263821fa2fe113210ec2a51aa9028e79288f1014614c4158933e835f1e0c0d7420587061e0c15941fd8d8a38520fbcbc11f6d075e8af804b02c906c68b28136835f1e1418540418166010427085c7217a21fc0d8887283571b0484b82b9129222ac83e41938f2216b48bc818311c211ac98d41918dd607f20c1d1e122f1055e360837c82a30174046916322e640e41e582d320c6423411680d08027004c164410b80924ca403c40e989c247c48e940019bca381400081af1e5642c205bc44f0ad9006614190a080033d0400c8001016e01d60aa8c848003018c000911f01f646dc0c989610b1e459c03a917f0b061ea422684d1098e129428f40b79b4a3384893885d115200040d780b70dee163c00c86b91c320ae40ab8e1b27aa37c205bc58f1c0a00f47a0801902aa000435c85950e1e02540ab80b719a636bc0098dac816f00f404a885d128e1f9405b829519fd02de01e809510b221c442a8f211e4a2174454894700de194405b8ff305724a5c8b78f4d1ce2061417a82370472002402b83f50cae0cf40c8884b063e042c06340b7807a140c0d68ee51ce64c5c31c863b027e05446bc83dd032202dc490856e81af0a1c58e402981d200a200cc01901ae0114702858f043a42c206bc0011c0a00647a0858f008a053406b856704b2407a06bc2d50976384468f84b315de0ae470c407789662bba00cc01901ae381411e801901ae381498f801900ee035e0c9818280ef381400086b9089e006407d858f223e233406b92dd0dee34ac22784b32492)) (q (ReplayFast.packedGroup 6 0x117c09f8f491dad07de22f8ed6827f01549c18d7e810707f4000808303da3c7c09f81f6810700040df805501064e0c0f641bf9a3e02dc00083d908be08048298ed708be364c0df911d1dc5080600083d9016e0e1c1ee82dd00de1bb48dd811f0402364407f911d02be0a5436b8edc84031bb416e8055013a0f8c2ec901300da44740af84cf029218d48ba8d491af608046b043e39b1606fc88e8e9287bb117c7a48cb6837f03fc0bd8979228606fa1ecc001016e347c93f8e4d1922414c6c2897910c6220448283d78292357a1c3c453000104ae059817102550e06245817b0aba136c9e8918484a735040128d108003094c0008dfd08a23d2470a431781020c5c07c8ca8867712cc8b5425380023d02128c59f0885093e2288e1483b316b4020410d8b5244b2002cbff18222fc46244001983e385c0008253016e49fc2ef901b237e0014829810d1a4e34fc69d83810da61e2c12886f11a8904366e28125021a0a347e98ecf1c9609043698ac904a2448c13886f10d460dcc3498ed4821b36d46e384b301ad001668f91bf0002371412980b724fe04941c3810d06764fac14380d7225a217418784b509623b3c4a388a9112a093c1c08241254e00140ec93630c76213a1eac17b21a50e1e8df8dc5137a406c24c849b0a2a0e1a19dcdc7225a345a129c0b7183e3214124c1d1244900060008c1e820b1b5c082402789b616940138fd3217a194c9b788d881db002c9c1400180020f5c1ea80ed20a612ec70b90531bca0a1c708820f0092407c4d98add03ea0cea076ce1700c60004886804907ae0f540768249099a401a124cd7f1c26094c68f410d9c9e49ac2d288e281db37946bf80ed221a132c80d85dd237e02447088e15049216943d0862b11c503b69f5885b111a38446bf8e13223a05ec8698e1a80030f54086800100c60124076914087af02dc60f83d70a0632140e8825487af321470881d10775094e945825287ab4b1460f43d38b5209045af41d1808a438c0e88498800f12ec0038bd0879f1c743da43cd8dda258a19dd09306750e2637685d9088e1abc230854484ab0e2412a43bb82b648921dcc47513150ec604784f506150ebe320808b06160c1c9ba85090b164cd440b867a87570c1c320853d0a860c2c4c091808223163c1838641221a406c24b85dd0b161eac956867b07820a7c8e581111b1217121d3c64101160c2c28a83108677443419d901a873719041839283053e163c3d9867b237e443480d85df092e44742ee85c50e3a1304268934323010e6616e8ab70afe0d8429443958de215e41d7438da09610b21c4c08b0932406c886849b0a720e1e34e921a86ff0b741bf40e19eea4a3c070424985ba0924155838720960d821c3d04b25d50e0e0b88eb3121e144a1bfc2ab04922b6a1becfcd1f8e04da1bdc57309de419c9364377880a1e2c9874353828e30ba12ac25509350bce0798aaa850b15cc192901b0d3a125a12ac4990de2162a0cbc04b0116469c031819680af018c02b4151a442395202cc6c10c6e0ae424683fd050a055c83e9279114e22940bd817912823c94479866104aa3ce47a6815112da168402c89a1205e174a141d1a7055d06161fe8283030a025c42e885b11522234179405fa58a0974024805e86a316b4716433d8112218c8c8405f8e0e3cfc02f92b680c3031c03040d9a3d20362157c063221a406c80f82af00f50ce62d6917905164d1a0a8c6372571028e24580a2820f47a40a840cb8fca032a071c0e3020d00ee01d935c865301bc1ae420389c2080a126c24d0149092616e8248864f11cc9b343139e9e163a188d2f90b1d0c26794858e860f1ba42c740cb8d0a032a180c5b31e890bbe24680870c6e0bba17dcfc51e890bd637e903e85df23ac8bc42e9a0a6000213ec28f012900d61568c85029209f400f815b006904a617f8de4806b02dc094815f129e00d45ff8d2905ea349a01ac2ef05d203fc01a42e985de0ae43428c2d05d23012177cc291abe37c4183886d041504a66a88d17182205c410580ff0166218c433886f1102223420b8129036e0e34997427d803e06b434280b7234e0524030909d0cfa069c17782b904f90bbe0ad8d271c9a38d41778d5e85d30ff40cfc2d5033d00d601a8055047e21420cfc38b035a05c45598e8115d9007e0cf8ce1003e385216bc3fd02e20c0200fc2e902be01340458685052602dc04d801f05f6393c74682d71cdd0bee17d82b908a2398c74786c7050a41f498c859c860341fc8b742d782ae3b7a13ec2d51565067e670819f05d907be22f8c10833f0b5c0458685008a067c92a801f04f6385424681ef1bca0ae4363824106f637f20f7c4511b79067e0f2815f04961234050819f05721b1c120827d24e64724453800b112207ba17dc4511c690bd615c823f21960ff413e918685af0b5c176ce1505d3117c60f42e388be313a16bc0b7018e0af670a84511bf90ace37e90ae855f4d2c782401fa21a406c00f909d06750ab60c98e1080571b04015427f88a6362a030c70705fe011413593611e7d017e030805f2155001e00392428497001c734423d800e15c2111c0071d69086600384628413001c65541fd800e34d20fbc0071ab107b60038e0883cb001c70541d3800e383a0e7c0071cf5067e0038da2832f01ec00f80d08327043c6bf412d88be302a087d053016d) (ReplayFast.packedGroup 6 0x23b2036c637237a0a3445c85ad043212cc25a84a10cbe198c47386bd0eda0882007c871001e03240ed81011091000e21c81e70005009e05b802700da07f402a803903da4f8c6f2402780da0064829914d1c22402442d8f59004e3ba49c290931db5009e013806d229a386c1a6813d1be101b60fe900910aa3c940fb8e170612085a013c08f20a607f402a81ad0072021c00c802723a6217442a885910b622a47928f2110e23d648658ee504063b4c6bc82870a4212cc89680b308d213849ac929f020a0324423817f02fa195411e810304364122013d09303fa015401c8151011e414c0fe806f007203a42ab928900da087478f8d71004e35da10ec0251db103a601291171aee03a4768408f843a474c42a8f2503fa095494d808e84ab08748e988551e4a07f48658309040508768e988551e4a07f42bd92c30622085e6f290cb1c31080e76d8f1f1af107f660f81ed03fa379417482b900ef030c25d8019013a0b5403b8e108403193c4bd41fd804a02dc0fbd29b1c2d07b600c8e1883cb2a6c9a441cfa702092a0dfc3b3233a058a0a8c21d1c9904a63268b231d4e3b52088c4591c2903866be91391b91027e07f84050a19023e7268f631abd01b66268ed70c0235d200cc309037d000618480e10b1e023c0368151007a3654768927f0126394442d888d000235dc0b88513013d00060a880e11b2a00f40478ed10126216c446885d119200042c7806d24fe394405d84fb028639c400c85ff013f412c773408f80da42742c7406d82a200f4070858f025204440f2864100da302c6c88055054a3524047914707120282036c0e102a204440e781e5060e04a404e81ed00da19f44cc91d309162154792809f05621b9c0fb406d825219042c7808f228e0e240fb830700da43220f6cc4b00da31220f2cd95189e0b9476c41cf82a20384000814506123b649518d768223054404881290002011c8df910d203617740e782dd03ca0c440f681110b16059c18386411faa177c03191bf011e451c27e910909a23c043d1834300fe19ec186827083db35fc04e80010b1e051433e8129223a073c16e81e507360c442ab815123a60ea4819885a83cb04a4070910d098605440008d951db24a8c8b88d77028a3b420e7c12901c2163c88684c302a2073c94d8d851c9a4a8c8b88d5f10c2392a0e7c58f24fe39420dfc0e11c2d064622f8ede81c3000409480b701c23d2495a82ec81c303840df80b681c302dc0e7819103ca03846bf904b1c22420c70d40e1825202dc80d8001008e07947a48285253a15cc88e802300361a8c70d80e1077107960e7803d032248bc42a8129000235fc70981e5028a4a2c7084191832237920f2cd5b2546384a0e7c1290002054405b814d256a0f745fa4151816e05440dfcf4905d902860508c0a82a302dc0948c8507760952094cdfd02a206fc09480b700b611448e988551e4a356c70a9103079a384a0dfc129027200020a8c12900020534642412982a204a46fe8d7f007a44dc6ad415182a20cdc70b8d7f1bfa04a405b815100020514000803d0286016c2438df1051e09f4899885d10b605b44648f5925aa0de475281bf0f220e8c0d992e9217d06fe8258ed482a304a404e8151037e36546c88d8b007a122c02d81cf0cfa44ca0e7c6410002023c0a2830b09b213fc27e8d8f007a0c1c32084510622364c2ab8fc50cf61e2491141bf825202740e7867d037d073e0a88129000205140e78e8f1d163a24183806c839f023c05b803d039e1904183830b08a2136427f84fd0622155c0f2806d03160da476b41e59d9a495c500827b05f5073e02d8487282a3b620a8c09d02a219f409481bf800e193c8bb41519afe00040a2812902a20a1c0e781bf02f6384a0e7c0b71d163a240369083209906fe8bb89b910c5054600080b7028a04a470881511d1638d437a806c82a3121c02d8e13007a5052094cd7f037e3214000815b03ca04a40a880b71bfa022c2438e170c820c2c26c8e111ab605c42ea85132442386a0a8c0b700020bfc7288e35049a357c0ac81711be2073c0a841e5825206fc0008337028232e2094cd7f037e32140948001016e0504000815b05fe022c3268159071a0e5470d8e110706356a094c0b7025200020e7c35f22ed06fe64281bf039e00040a080b71c2e3d2404d83af062106fe0df8c851bca384c6bf81cf000205ec0ac8e1103a7085c6f841cf82b600020dfc0b700020bfc642413fa10e39d2036d15111e23c949b786350701001e74592a31ac900061848e171a3e001c0518000800f001c05b86ed12c602dc3768191000e000404e81bf08a604fc2ec901320d20c14223801d00da155c29c86b506fa356c1018d7e827f12cc0378d8b1c6a03fc09f904b21ed06fe05b8001000e0644037809d023e1bb42298dfd0bb2404c182806d253a412c35a8e4b1b1e3b5416880ff0dae10141ef8b50832349fc05b418389c21e2c0c14105850e041209fc56906ed001e00080070147117c70a40a188be364a003cf49000d020e4828d70800f07f40f680830002001c22f81e500aa114c05282dd032212cc26d848b010e074c0e7878b0ab644bc2ec90d708da243426186350145001e000800708be0792003c08300020284052806f08a630d41608257079e161c96381d30f16001a041cd1f010600040df813f0b02117c8348e14827f)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c8b64001816e000468f80251ab6002c002800f0006004c9618039006201540f6848d09f602ec6bf900b2266217442d816d119222347ac898f02864b542bc8df106f2081470d92110bfe1e3c797840109d612bc1d0804f210100960018013000a003c9618127007200c40f680530125002e0058e10801f00e401881ed1bca44c4865400b8006427400940058006004c002802d001e088c6278e510ae6002a007c02d1bca000c016800f00ae02dc002801308be00949f78d9280af0b1c614400f800607b4246800f02e2266460f400f8006307c05b800f005a00140018013028a357c22f93ef1ae900b670b802d03d900ee04b8f1d23f1001605b80050006424c00940058006307c7088d7f1c2e07b4246900b10aa3c9477f82bb000626640bc817702da2164429885d119200c402a800f0026000401d845f25aa050c1bc8df1000a1e4414783a3074a0fec07188b700e6225c0f4860680a72154792803b9ab6082c6bf40398006307a003cf9b0a25001614790cd0009000e00380390006061a003c03d091a015c09380b700da44dc8e988551e4a3c844ba803b000e4274744403b891a015c036805f00a605c40d68063007202dc0938685013a4a6c962901b178e049421889bd1572069c084803a80db35fc03692b500c60af2036c0b70072000494d825280c700e44a780b680bf00f489a4057816e015c2288e15129e00e202bcdfd00ae02dc29086850072000494d92c500be011c6a08d17237a253c69f405f80c63cfc1574057816e384c01c92c52536015c01dd09d0002350468b8d3b007646f46a293871a7d015e962929b00c61a140238f3f00ae35d46bb91bd1aa100e605b8de50032386402f818d0572003c0238039003201b40318d5b00ae46bc0a18557030a37c2036c2011bf9017e00780391afe4ad46fe9235049d008e01180bf221211c201cc1ed1bca385c016c03d02d1009e00c8d968027004c60f401ba0da385a009c0011a3e384c01880132352356a009c13905ca35fa007c0011a3d002e94481908003003c000848b02f6266400540018002307c05180b7246a02dc00c800f01fe402442a8f250026006c84e8edb2196393200dc0270002030c08f801909762aac259843924d603cc9e98ed2802702dc383849f016e1c1c00c800f01fe015401c900910b2214c039823710b63d6444688551e4a155c009827b003607040168efe803711942468edb253a4d5c76940138aae003c07f902510b622340dc81c102ee05e400c800f204a216c7ac80b70e0e004c76d8ee526e64a74774833b1da5004e00780ff00aa00e4812885910a601cc1ab88551e4a21744a380b70e0e17ac2468eff0576384c9b9929d070a385c70883511c35002e60f8001803202dc000910d0986003c03f800b1176253c009801b2012215479288f11c2612340bd937f257e395200dc013016e01fc005894f1176394c007900910b6223476d83d51dd1004e70c80b700fe002c4a78573235e004a005c07f016e427402f800f20122154792885d12a6251c000901b00fe140c00d85cb00de009c0438bc711c612d42588e19091a01b46e58dc91b9a03843b283330c6e1aec742800b051e1a5404787c3109d01b60368ed7237a3b62036d00910ba251c42f8001087a4e0c005806d1c2d017e007801b016e4a6c02f8e531dc2373c76d80ed1125017e05b929b001e402442a8f2500bd01fe70c807f1c22402442f88550bd6006c000910d098601bc21e912d0432239c47480b3016a37343b585a10b5603a205ac4b3091a021c2d185af01d2223c31f8929016a128a074c4dd09be23ba059d12d0966402442d8f59016e46bc2ab8cfb0a22137426f87311b4a168c477407f9c32006c03f8e15021a369203fc01b016e371c76791bd26ca3b4494d8e4a803707b400080b70186009c07480910166406c88684cd003630ec13286f9188e2daa00dc6850092018c03f933707b6006c0b18161053e11149278f6e80ff190c2cc8f0521fe01fa074c001258a004e6f280131c2d02ce000800f2012215479292c500bf37949bf8e1280b7158c9de40018002003e0138d7e800b18dc1478f46800749fc70c40018166001471a80050166016c9c18de9016e009c000900910aa02cc001800508a23c948bb816d007244dc277857324da153c6af8e4f01e222ec0d84005800637f402d938308a202dc84e80b7129e3b5a001d00910b6223442a8f25016e040c00184531e5a0ac4074800f0186001402f9257178e44b202fc70704d6127c2ab8316800b0014902400f81d2000c229805b090e402442a88e5004e000405b80c30202017c383825f18923144896800f04a1040600184511c3e03a4259912d0b3e04146d5400fa25a167c25981e320122154792917702f2121c02d938324b63cb422988590072021c15d800f016a131448488bf020244a418d831d002e0a4460d40e981663792001c0b31c6a040c6ff84b30006380445c8dbc8007009c0008e91020637fc259912d0b3e0414804885910e202cc42988551e4a217c01380390186024424680e900aa03fc77f80730576000c1c5816a81d330f43b580e90b4216ac26e84df1ed50416798825d241a020418d93c280db01b43b54103816602dc94d8de4816702cc01380011c31003e4238591001d03a647185a5043102ce80488551e4a25ec6fe408f8b9a) (ReplayFast.packedGroup 6 0x92013c0b700260094025852100c60064001814d004e0a0c0ad81591d123b4c6c781571cd5009e01280130006056c6244013804a004c0a480b7002601542bf8025004e3fbc00f402780aa004c05b8025003235e40138e91049222ec628845f1dc1009e2738013004a01dc0958155004d016e01280190006000404e829300bd0156012801300b6052402a815f052601dc03180190006000404e8df1006a01b46bc8ee9063e0a2c88a88c703e1015602a80630032360c02a852700ee122c044405b80060ab40f68013004a01840af805a80c3018c245807703da18dc442801307ae009202dc17b0916018c02d80752825017e01a8e1880b70d840434055835a01fa009c07f004a02dc00181ad0106004c02d8055189209248c6405b8032000c0308c4880ab000c7674013810602dc009870900be01da009c0b7004a020c14980770006004c02a803301fe25e4432885300e6017c8a287070ac637541218ef2802702dc012808302f606b403b80630032000c009805b0e0e018462d87c30d7a3a0c065405b80ee009405b808300b6004e14981ad00c600640018dd31dea316414b80611cee3bc4367801280b7016c92a829704f6000c71280630ac61f0c35e88111be1016e0128083052601dc24580630006316c6098c5500b61af42d38c0711960d4a041c01900063b4c03180031c961b049bf82b910d222a483e8e6b004a01dc00181470126218c44080828127000c9bf8de6811343ac6a44077800634ec0008c6f011201dc149815502be023e031801f1a22349c69485eb00b101de00c80771a85022600c8d42810f018c15c90d480c7021c03181e30006000404e803503d9021e0018e1080ff000c1564075a6fe0ae403a4077813a000c000803480c7018c1e88024803f000c04e801f055901d63658867123621a44a9848d0f86158c0bd8b7b217101b60018001013a371c01a8dce80c7000c000809d1b8e00d400c8dce80bf015407f82cf2289014e07f80c88027169c465400f8dfe00c42a640058c9a0b740d685030f7610b41d490a3027d000e0f68003035a009405b850300a6049c00982ff000a0a5c0b2400580a6000c00780050a0600940298003002602dc17f8d4101e644f462740058a0600940298127000606b400980b705fe05c42468685000a022c04e81d707960a6c02f86351ea6155c031820b0112218a031d1dd17fd017e380858d0cfe0efc18a8319200a089c13a83010c26015e2c5849e80273794001801307fa014c15c81270d0a02740cf4013804a000c02984e102e245bc431888121ba004a029c0531bca015c0028003035a009405b850305fe47a408f84bb00c6017c68b8c1101fe183455540638a0612ec00181ad023e343c60280ff27362aaa02fc057004a02dc17f8503097647a4380829b000a051c6f8805f00c62bec5ff4063816e009417f800304da000c02a8005016e009417f829b0e02051c02f81ad23d2047c045915d154e2a8c0f5839f063e2ab45588d3d0cda0b2202fd251065e0d8c18c405780a6001400181ad004a02dc281805700be373472882ff028e35046f8831f00c6039c08f8aa701be0bca031c685000606b401280b7018e0184714405f8d0a001400181ad004a02dc02f8db5028e37c43c88063018e01846de84511b95018e00280b7004a0bfc68b8003035a140c608811f0c1609e46e48ab126e61eea02fcde5004a051c6f880b7004a0bfc03a8d1e80af014c0028025016e35446af8d7705fe343c9cd92ab05de238426d89471ae60d449b98d7a80a70ae416e80250a06356c0a080771a3d004e9bc8d1e800b00940098004809f357c6b08d6502ae35da002c005000606b4012850305b100e639084f9006214bc2a6403189f21df4185402d8e46192c3094013813600940ac82930032004a002c025028e050400c802505260014009c0031c2e38646f881ab1bc9001628184bb003200941498003035a027415092551c320b5468f8de5183e047c15c8004800735fc001802d1c2e009405b814d0df2026c0a989630062356c6f88da51a3e384c01f831f0966004a018c13b004900b60168e14800707b40128d7f02a6000a005c045183d000e6bf8003001600c410a848d005a009405b8503010e30b4737925526be09ec09491a28063009405b8d7f09c2136c09d80308017000c84b893f1e4a432c31b8025016e35fc01680870276002c01884e1090a307c70a91a71bf9000e01280b7005a000c6f28293129e372a001c0031afd00c68498d72800718dc2468025029a021c0188df10f22000c19c84e102764e6a018c153004900b6228802d00320094018814d00723a4469586370d761694089879102a6398a01cc025016e05340e8803908be00640128c5118522ffc31b86bb0b4a12cc867802b04f610840f74039816e00940e8814d0526054c6f8845f009e01d45ff4031804a362c0189225025900c600c85eb004a02dc0cb80a0805b07b4228802d0d0a009405b803108be00e46c58c0b032e092201cc45f004a02dc04d8153009e00e461681d11cc5013e60881d11b7900e601280b7029a117c17e8c1f03a234aa018cd7f0d0a17ac01280b7013a03646f2402d804a02dc7478d9503a20b8a012c0011909004e0c084c90869000e8bd8002801f138431b848d067a1dac00488871c55002e0439152800b03fc2598b4c8007)) (q (ReplayFast.packedGroup 6 0x32e76a8d451ba23b9c9a98d7a8187363c6ca8d7d1b32365c18780df06a1029605280c30195038600a838b02c9037e4a188dd22f103760008e4b1a4e49ac6da8e5101ba22e40208c9100da357a06cc06d0001034e5a38b5303662d3a065d3070001030e00080c3016e13ec04986a10935031e0d084d2818700040ce905e817f0edc88240a5816e0004045819d20be0b2c94d8001011a067427d801d026e01940348093035e00b426986aa81174b94000402d811a1c840164029811a000401485730072022c325802d014a0dec27487d720f61272046c08d000102ee143877081730a1c79c40b58aae1262059c1250cce142418540a58e461c6c25e40a1a5260c8c7b9409d8dae417204dc5731176022a04bc32b1ead024e046830a80ab47b416d8054811f35fc044c0890001022e2778003007200b4269837b068e1f72044c0b70ed2022c05b8f15034240b493e914d25b206549c4808905a5022e047808b2329023e2be8f07016d022e2be81950aa61f5c044926525b1022605b904b0ed1021e7ae8d9881070134149808d05cd01fe034896124324a4c07a85f080ef0234248851e80eb0d24032846e80db06748ce81470456417a031c15900960bfc3ce404f8fba068c027406180de047a02fc5f51c29016e37e849a80a7459c05385e508de04bc116802e80330fb40e640158002193404580150e321c7c3228053076a016c1258e6d01360cac185877f00be1a0433d829b039e0c1c37c8e75003209cc25f8df51bf21f0c5b4806103ca2a6c99291b70bd22dd42f78b6e80c32d745bb875f16e9017e00a805b0496026c91a90ee80b7191439082a30f3e1a0405b809b060243ba029c0150e3e1c64390808b0669005605b929b000200540a4815b00a6011402e83a702aa0b8402c4053802a414c91a801500020acc0af842d213a38bc73a809b011609cc25f80530c820c1c1a78311064e49d41ac86ad20d62e32029c0530001016614c8f7280a74bbc6d54015802a37c2027c3ed20bd005600080b7009e19040a992a5028e00447b980150bca4a6c8b34015809e000405b92a5002202a40a38f73133a4a4c903815902a6026c32186410a42005491a8fa9097611342a0854b1ea612748f6906300a61bf41a08fbb0ece01640e58e5480b30adc5608ad316122b145679395158d005605b8001254a00447b9804f028e267494d920700a6005437c8daa802b00049528011015200540ac82a3093a1a0c2a087af23163a6a029c0010c824a94008846f068202a40ac81530546026c333866d1f1240dc7dd83c8809f02dc045830b009e184c27e80531be10156034821e80a700040a992a5002217941a480550e02014a02ac1530546127433f87ab0b15014e183846e809f022c1858053009e39aa029d23501160c2c184801900a64a6c000804f1bde01a411489608033000481391e900ba40e400c810702660a62029c08b0616013c04d929b04e612fc029849d0dfa39d402a842d00b2114c6044059875215a45ac4055800204ec3b4850080a7022c1858309009e4a6c029813b0af61402029c08b00020c2c24d86fd1cea3fec04d84bf04e6162c29e80a920be4e2400882d31ec20cfc1b387670cb5013e00092a5028e004428080a90a7a126201fc4b3262a24444298871006900ee37c8246806b00fc11f80ff22fa0092019d0e721d100a604683248003000467040278f8612242b18174804b00cc029401f850e00ea007c00f1c96000421b4019a052017402281c30c4201e2007cc49001e006402e801f00921a14310807c803f000467186850c4241846d386c10c6e321c893885d128e4c5a007cc49003e003c0128e21016e006402e801f05ba1a1481c86212526459c16982332036009c0148ae31fae387a014c01f005219d424d40298d0a0b74014903900ba4a4c169823320360d0431080350dfa387c6ff85cf15962cb43048767167100d659b8acd0cf62cbc15f85f304ce2bfa014d03900ba4a4c16982330c4219bc3358b37159a2cbc2f98e1e804f40e4119822d00ba4a4c814808d0092042c0ef802f004e0a7c01a830b0cde04bc0144035821604d42558029018213dc80080b8804f0124572820d2742199c3a580d30616442425c4025816e48d4710401f9da21b1c05b92351d9d004e381875d0c65003e0078c21002609ec175801924aa0b749d28685009202943109039246a407c70f852326d637fa00cc00119c5003e0008c4919c6003c009d25d04f64954643400f814a003c02e827b05ba1a1491a902920724a4c0098019009201e480f85231c3e37fc16984570b9e36e40e48b12803309ec92a93a480271a14310400f8d0a188402e827b24aa0824949903920520b740078ac3274a01243a180e500f1003e02e868524aa48d481c9293197e090463d804900f2407c65085230b9e2c4c59b870506da1bf49c94003801e0c2a000c0031c2202dc01382dd013a000c00081ed055a06b4012803502be007c00980630c9a00640a483bb256e013c84e80f905ae39b200cc09d000607b415681ad00aa047c012802705ba057c04782b900c6007c2f5801905aa016461680ff1549009e02d8de48027004c012815b002600940a6802700be1484031801900063b4c6c782390d820ae443488a902b241f4735405f8026000c000805e804f004c0018001004e017e126805582b6) (ReplayFast.packedGroup 6 0x135c02ac149009a056c0348199031a01540dc820b041a06a424e80f5033a1aa422340ad8056015c0418149053a056c030909d093612642bf8515031206140f480ad0156044c06181568107385c092815101ce091c6e28ac880af00ac02b8063024a04ac020808301ce091c0a88bc71591015e051804d0056017410e80a90372015c029820103ca034402040578842013402e80a901de06e4070802b00ae412c37881a9028204bc017817503aa07ec03c92cb06ea03b202bc0ab0842013402e80a901de087414e805702ca046608c81ae80af0174054821d00ae04cc111412b82a605a47b0800b0452039a041c05d001602a40dc8f6101de4c32015ce1702a6414c041814d1c2202240738d1f1c26369425985ad0056251470c8fd91c35020e0419079009a017410e8217015206e409581c28107022404181910449070e0f2813b838601e2095cfd901561084026814d0276017410e80a90256070c0e38079093a05d425c82228453091c0a88abc81a308b4068807882330464113c21900f10896106849c82a709ec11280b70842039c0a982811b49054e112827b1ec2002c073804b084236b469183c302a6057c6ca8e21008200fc7134225990a089414380e6844b060c9428c8483eb0dd409141f19e92366a0cec515033903be1a180ef01d6076c03c81f503e1088e0bf81090d420612106c20d0331088603280ab069504b602e80a9025a43fc040421f86820cfc0be42178092085c03e421d80ba04da10dc05d008e02a409b811d80fa4fb403d406f80de0472028c06f00a1055e037815682ab01bc0aa415180de054203dc07b183d01f603e8c1e80f301e460f40818102307a08dc11b183d046608c8c1e8433098460f421784ca307a08ac115183d011e0238c1e8093012460f405d80ba307a10ac1ad0731059e0d68166837f06fc0b5405781b2015a035d09501cd013e027806a80c7018c05b4021872200820d5cf49035507f604481fc80f7017403d407d80ba01f203cc05d00f1084e1b58176841b1a840cc818d00d21a9422684c70339082e0cc81f90d424a72027c031009d082629d8543033e04e2020c0d90081080e18391b28213073c10040df80ea04dc10081b903ca0d0408480d503b102ce277843e813b045c7b2809c811b0234059407f811a0fba000c07f0001014e06f8001011a014a02cc0df00b20002027c04f0001006604680188403037c237800080ab023400080df00a9025e04680968107020c000407780ee000204dc08d013500e604680388063023401841ff851200020dfc1bf000107f606f83aa83f3023419241f7856a00020f9c0df269107c604680df044907be06f832880d7023403541ed83f200020f5c5e5000107a606f83a883cf037c0f941e581be418a0f1c0df10f9075604681d483c302341ad41dfa7fa00020edc08d06a90766046823083af037c9d241d1a3b600020e7c34f000107369c480008397037c72a41c981be49aa0e0d23f000106e694980008343068400041b383c200020d8d219000106be16680008357037c977800081f7000406f80fa834f037c976419b833600020d1cea10001067e0468330833b023490d4199a36e00020cbc9650001065606f927a8323491c000418f811a0caa0c6c961000102ae0558000815b02b4000418981be3f6a0c3c08d0619061606f870c815f02bc000406780ce00020c1c0df1ca1060606f8e4c82ff023418540d1811a03420bec0df05a505ee06f8d5e814f029c000417981be10b20bbc0df085d05d604681fe82e3037c155416981be0a9a0b0c0df1a31055e06f827682ab037c137405d80ba00020a8c0df04e504fe06f8db4805f02340174139a0be0002054c0a9000104de7b98000826b0674000412d83120002095c18f000101a603480008243037c725411fa36a4a72089caa900e22b0a063c001018e0a22088cd7b1daa08d465e410d8002148c2f380671ee5041e00080df020d042e1ba83ea8143000404680a08213000406f8213241a0774237410797d241cc23740758002037c03a41058002019c1138f728207037c1a08345085d0406046800107de006482f40f186e203fc1318d3c81270004323809281db2d9470a40e981be0aa200fc001050e474c42d888d10ba22a44a38855010a122479c86c1003e0ccc44785a10b560ad427183fd071d039e06f8de481c300040469219247e46dc4b084c70589037e05b80df1bfa00040908c1f129e044206fc001129e240a001c08d0ae613bc00140dd893602da049d3750125030e1a19058817f02fc09b40578276015a032c00100ca0664054406d8ab63642022cddb1b8a16a46ee4041808a412c0708e1100da02240208d491afa36546cc830f03050106022904b01c2384403680890082030c70d40419a8235dc020849b0dda2f1a061c0df1b4a076468f4045808a253c000804502424bfc6d5404580020384708808902ca011460f80dd023e039c7b0801101523dcc949846f02da418c1a080c281cf0224022811f183e0f1c1de80e91c3603b40738d7e81db2ac455484050f163652074c11f06ba395485a8e5081cf021c85180da808b0004044804505c103762bc8498818703840368089019610bc06180dd080a03965548ac3047e09e2070c08901c1038e97f800080db0004044806d05b1037e3c58d491a1e35442b485ad1981))) (q (q (ReplayFast.packedGroup 6 0x3b642578069015e047c93640198072039c00c805f021e05e40c981e906fd01fe051801680fb0a1c0d2407b8bae0702037cd9518063b9a02fc0b70afe126200cc039004d005e01c80fb20a602dc00b805d037208747a4820103ca020410d90fe802f005c0378498802f005c02e81b9043a4a7424e90af00323dd40f3840d1c350116116850521fd005e02e81b90152087401c8027093215cc2bf80e100de01140f2810d00f2005c02480e8808b1264037821d0ae615fc00c80e100ba02a401c8153004e017c1d88c710d5e07ac061859b03c61d9c0ed840d009201140748ae080bf126403785730afe0174054821d0072009c354801701d201ec02480ef03d5005e01c815315ca2b8c00b805f15cd01ee02e81b90072009c0748075044101be2bf857300ba06e4054821d007201bc0c286a1076101de56f8aa3036a2b6a03ac049044d016607581228073037401c80b70df218c402c4039807202da02cc05900c700a405b405981ba016405b86f901c1016602c84f500ba04240a281050259016602e80dd016e1bf406e830701520164031800280df0b0c061807b01020124181406381ba4ddc05980c7094a01da02bd235043a087c3b3405380ce01748e1907306ca055a026c49d016d012e91a80b6801704dc054800b1ec2014c07781cf026607aa021c0eb03e9005e0a9802700fe21dc3af876706e60dbc39e89c5067e030c0a58171040a0e7400b8e711cea37145c98b850fda2e4201fc1df02ed00ae0ef82128053414c002c02b0096001491a808900ba07440548029009202340e3849c8053017404481d1246a0bd408080e100fa08740dc81e5027602a2007c66702fd0016708803f005202240078ed91a82001426d8c85008602a40e8816d1aee054c04c404380d201bc02e400f801e01340e8400f801e00e691a80e0801f003c01f804b00ba02a40b682171c2a347c01c84511ac900e605a91dc801f00fc014808900861f9402b803900ba02a40e8816d00c648d408080e11c2a16a403e800f00ea058443f817a80fb19041838093266901d60218039011200a401f805d03a202a40b68063246a385436e80570b521f9408084bb1a3e12cc43f8bd317aa35cc18387c31af1018e76c8ed11a8235dc2ad91dc807300fc0218057097600a47088d1f01ce022425980390aae156c76c849d0df238540a883d2807312cc0738089007202a40e8816d23ba35dc6b984db017a47cc00a8c84807301a4031803900df114c7474057805202246e68dc71b92345c2ad804d00ad018e22f805c80af02a40e8816d23ba3542021c0290086373417a8dd0808700fc25d80290086015c2f585a900c6060c7688d4101e63b9c17e90bd07a6161473888d911be05445e68f210f7e3d6409e80cd1aed018e17a8e1a80af00a470a923526be3b9a01fc02b009600fa026c05d0097117c01c402b9c2e00a60148e15035637f402580291c2a114c10b4029809600ac32680288057117c015404b8c9a012c073804d03a201a402e805703a2017408b885d128e01a4143806f1c21013670880e7050e01340b680a9031a017408b885d128e018c037d0db01464d7c7994063809a05b4054805d031a015e2d683ac809b38440738287007a013404a88551e42015c2d68d5123c6345a02bc03d1c22039c143804d012a21744a3864d1fa602e486d8d431fb2032a026ce1101ce0a1c01e809510ba21644a388dd007e117c103822f0172436c02685851c2a3d24774404d850e0244326849f0d720844283814f15bd012e0028c84801f003c769403f808e045403d4039a46a3852018c10502ad00a603a80310146017410e8049005207440dc81e500f2076408a84b90182178c0bf4031806203ec0a981ab042e00b470c902510aa02140448e11268a305a018d05301f500b60138c84805707b4014c0490236089a013c0b7000b00a47a4802900ae00ac00280110096013409b81b9043e0794013802d009e05dc03a806f01ce00c411f8d7c80632b4c5508ac3010e1fcc3f68acf1e862b42016c027005200ac002804b01ce385c45d87030976365c18786c1163d009e01480270e06126a013c02900ae039c0158005009601d40088137043e01bc0dc81e5009a05dc01384051c35009e07280e6800b00a40158e171ec200b40188005007200fc0ac815f028e01046908e231c3a38940138d5c807f385c014803100563d8401680050072013c0d5817903d200fc031809b1c21018e58d8e130f86386201fcf61005200c470b802b005a001470d803991763842002c0e7027205b401c80050e0640dc0e98e128073140c02b80e7026e019c09c829d02b2051c1de83c70082030c851815501ee1c0c6d88d25007e3b72016c02d006300a402b81ab005609fa016cf61093612641b380290e0600b4033817d07da07cc053821f00ea015c0d5802b1c2e00c42c5804102b207a40948b188063039c24c855709361c0c281815b213a057c28c821500de07fc0f48b0b15522c6458d8b0d0e6603fc07e84b6805b087c7b08075005206ac01580a9037208047f48053034e079411680d9005a0284060815900c6037c06a85bd0b6a025c01880390af2310c34f405780ba087400581b91e9201560f2807c805300ac02b815b0106017410e800b01523d840a480ef02be07ac09581f9253a015435080288107015c0158083015a) (ReplayFast.packedGroup 6 0x3b4a00fc003003206b400f81ef01b60a1c078401f803206b40308b55003e000c00c8ed102420a1c06b865507fa2d245ab83c71cd5007e01b801923a600cc42c8d1f0302214c43880c905e245f2006c0150016002400c801f01ce0ff468f80e723a6216443888530966487c01a8e6d001a372200fc003002a001c00c800b0012007c1fe8120803f000c7358453001a3a24028807b0365005670a845f0015001e00c80e707fa001a005c019035a017400a801f0016009a00fc00900b6054c00184bb003e0174054821d001200640d6802121fe4fb4074820115ba2af437881c905e22b92010c003003206b40b180010006008c25d801f00ba02a400c81ad024e03a456e8aa315ce072486f83fd12ce25a40b58131118222bc56c80210ad62ba41e28ad68047007c02e80a9043a002400c81ad0046000c6dd84bb003206b41f9815301d22b5c56e81c907fa2a8c03b80c51052165c6944023a1fe042a00fc019035a007c024821d02a6008c00180090de212ec032821700ba02a40dc821d003206b41f9816b026604bc0128add15ca07241788abd030e08645708fe315c617b470a402581561bc4024805d015208741e3817500f2042c0cf883c804701740dc820103ca011403c401f8006058a00ac00300ba00640d680410116058a004c0010032072c1fe80150002007c76e809100120174054808b02da347c0018001022100260008019039600748e9885910e2214c01e83f707fa100c68f84b301fe002401282eb22f9002600081cb23a621644388853007a12cc7e980ff006a0094894800901621cdc039832104763cda00fc019003a487c0008d24803b00040018e248033018c6bf4015800e3212008c0011b31002e91a800a801f000c7694007802a009a002cb5100e22d6a000c7e5016e000413d800702a6080c0028057016e00a4002801d043900163f280b70002054c034800704f6080c002802901ce003c07380b70002001c0148d7f080a1f940a98069003e1be4051400f83be040c015804302fa196c01d82de800b000c05b80050032003c0088137003b001c000827b016e1f940a9820300d2087c01f80ce801f003c003800104f602dc0a982030d061be4083810500390066007800104f6001c0a98683001e000413d87e51e321092007c00104f602dc00387e502a6080c2df85bb00d2008c0078011026e02a4100821f0032071408140198fca1d8400c40238fca02dc000815300d2001c13d8203020a3f84100805d00620dac067400f800602dc003800104f6054c10185bb0fca003c100907710ee008c1b18005007d008e3f280b700d2006600380ce801f000c05b800102a616dc2df806703ba00bc01180050b7e1f942dd83410ec202dc0e68069000e040c12c8b8d09ee003a003c001000e09ec00c84211909007618980530401001e000827b003210840318789008e039c6bf8405009e001c2b491d30072096c286816d10b6136427080f9015204e47ac801d0a2212bc00180bf065a343202ac0030b15011e023804f80063842023c0631afe0174054816d00321e243f28569000e4b0402e80a902da22347ac92fd0a2212cc02380f9037607a40bd81431a3d011e02e80a9009201e403a8105033605ea003c00723a500660318d7f0006006400081d702a61e242b480dd0cd205fc26c818b19090066001800102a6063c031827b0fca3d8400a801100323e5c1c58137220a0e4a021c36f007d000600180b7000a000200fcb19072e200c3f48b1a8003000c02f80b70fca01fc00f806f008e013c0008a7f031e1ee439d840c8003000c05b804700821f94027804301b2068410d80cf03ea126c06780e70fca3c64000840502250006000827e808702dc03787e50085011e00180b700de1f942c58101008701ac040401f800601fc3f2801f0086162c02a80e7008e2c3a035c00314fe127202ac00317c601b40018be31b1d011e3f281e907fe361a021c0a50006059c047401f80fe017c1c5801f0106011c07383c700aa023c2028c8500860f0457c404380fe039c202902510ba01ac45482f924de0bdc11b82b1125e04e458b8043022501560738055080a023a02ac0b70fca2c643f4804f1635011e02e80a9043a068402a804703fa0c42023c047023203a202ac04700ba06e402a821c8107020c00187e50b160f1c04040838fca040200fc0830fca007c0804083878e000c3f2801f0b1602060408b1b16321fac587408181022d144028b2a81031fb43fc8b2880ff017c3f2819480df0a8c013405f80de2bac03f8adb0fee1fb43fc87f315ca2ba456f8ae71f6a3fac02f407f80c61f9401f802b06da017a037c0b70fca01a6027810080bf2a8c55e80710101013e02782090fb212740f086a70a9204e201cc569013d007e0018089037d00661df8178802f18dc00f4003802e00e405b8193006e017c073807f0032057c0ae814b190a474c42c887100d23b9c6a28d7b1e660a1c89d8ec51e9212bc76e800300f613a426587a080d3064c00b80e70032057c64291d310b6223442c887110ba22a40a5815d071610140348287013a1b5c11f8245047609b401b8453036e07dc6b2816f02e634ac82b88b722761ce4456406981ce064c20280170032057c64291d310b6223442c88710296057402f8037016e043c01c80db00de35046bb8453036e158c89d8e8f02da)) (q (ReplayFast.packedGroup 4 0x4fc955821b02c1004e024811c8023003c004801a801f321401380098012008406e400d82da0012005c2b1000d001600280a8800f000410e400580ba00062298dfd01ce001c326800f001a065c0138001190a0a1c6cb800500210006003864d001a009c0448029001e0094031800b000e3214000808504d2045a007c00d035a00ac019805500450036003864d001a00b2005c031190a039c005800d800e00bc70a400b80060034229800a801b001c3268153032e00740188063190a003c002c0070d8207042ed81b1001a045c05d885d0b3e22a400a8017046e0ac400981a300b24b441f080048067003406e4031800e193401340079c2e012c0514005800e0012017c00700f9000605b800103e100ae07180b680534d7c05b402580023b72009c013016d008e24c80b680431bf405b401f800e06f2001c0030241005e00382f6802b001c17c400d8e0602da003c0b7001a086c003400d88a637f40d580a28017000c74440098002386a003c003000e002c0048019035a0fcc25d8061001a15e4136801501a604d40b1401580060064006800b1a3e114c0048579002a1c0c1f981c909660ff47358e8900f606c40e084cb099a176c87a400d8006006400584bb001200543818007190a003400f81c901e609b4229820f00063b347448f49002e) (ReplayFast.packedGroup 1 0x1c00280010026002c006800f0022000c8e9885b111a21744548019002e007c35c85570099000e0048153000600240078001007a025442c88dd0306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26973 : (runProg 6 (evenMask 217) (s26973,get4 s26973 0) p26973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h78 h85 h98 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u34 := (R (R (R (R (R Z7590 u21 21) u44 44) u85 85) u98 98) u108 108)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,Z4304,Z922,Z922⟩,⟨Z1622,Z6762,Z1622,Z1622⟩,⟨Z2658,(R (R Z7602 u21 21) u85 85),Z2658,Z2658⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3443,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨(R u37 Z1962 37),(R (R Z6960 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2804 u102 102),Z7772,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,⟨Z1232,(R (R Z4836 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2325,(R (R Z7156 u44 44) u108 108),Z2325,Z2325⟩,Z2901⟩,⟨⟨Z739,Z3879,Z739,Z739⟩,⟨(R (R Z1494 u85 85) u89 89),Z5452,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2476,(R (R Z7417 u21 21) u85 85),Z2476,Z2476⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3298,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z947 27),Z4400,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1650,(R (R Z6812 u21 21) u85 85),Z1650,Z1650⟩,⟨Z2684,(R (R Z7620 u21 21) u85 85),Z2684,Z2684⟩⟩,⟨⟨(R Z322 u8 8),Z3539,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1140,(R (R Z4735 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u57 Z2067 57),Z7003,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2836,Z7789,Z2836,Z2836⟩⟩,⟨⟨(R Z614 u108 108),Z3759,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1329 u25 25),(R (R Z4874 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2382,(R (R Z7221 u21 21) u85 85),Z2382,Z2382⟩,(R u121 Z2940 121)⟩,⟨⟨Z768,(R (R Z3990 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1523 u14 14),Z5587,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u34 Z2547 34),(R (R Z7492 u21 21) u85 85),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3194⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3314,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1002,Z4508,Z1002,Z1002⟩,⟨(R u36 Z1775 36),Z6855,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u101 Z2729 101),Z7661,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z455 u89 89),Z3589,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1174 u21 21),(R (R Z4787 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7027,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2863,Z7808,Z2863,Z2863⟩⟩,⟨⟨(R u78 Z702 78),Z3811,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1380 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,(R (R Z7275 u44 44) u108 108),Z2415,Z2415⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z4032 u8 8) u72 72),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u78 Z1543 78),Z5747,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2588 u98 98),Z7537,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z4604,Z1029,Z1029⟩,⟨(R u36 Z1837 36),Z6879,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2777 u38 38),Z7685,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z509,Z3639,Z509,Z509⟩,⟨Z1203,(R (R Z4807 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u37 Z2285 37),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2879,(R (R Z7828 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z718 78),Z3839,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u27 Z1404 27),Z5399,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2444,(R (R Z7346 u44 44) u108 108),Z2444,Z2444⟩,(R Z3100 u123 123)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4100,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1585 91),Z5851,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2641 u123 123),(R (R Z7569 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3282,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z4324,Z927,Z927⟩,⟨Z1628,Z6782,Z1628,Z1628⟩,⟨Z2662,(R (R Z7607 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3469,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1112,Z4688,Z1112,Z1112⟩,⟨(R u37 Z1972 37),(R (R Z6966 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2810,(R (R Z7776 u44 44) u108 108),Z2810,Z2810⟩⟩,⟨⟨(R Z589 u44 44),Z3724,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1240,(R (R Z4847 u8 8) u72 72),Z1240,Z1240⟩,⟨(R Z2350 u38 38),Z7168,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z2905⟩,⟨⟨Z752,Z3883,Z752,Z752⟩,⟨(R (R Z1499 u85 85) u89 89),Z5490,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2483 u108 108),Z7439,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),Z4420,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1654,(R (R Z6822 u44 44) u108 108),Z1654,Z1654⟩,⟨(R Z2694 u100 100),(R (R Z7627 u21 21) u85 85),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3550,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1144 u85 85),(R (R Z4740 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z7009 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,Z7793,Z2845,Z2845⟩⟩,⟨⟨(R Z639 u14 14),Z3765,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1346,(R (R Z4887 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2389,(R (R Z7241 u44 44) u108 108),Z2389,Z2389⟩,(R u57 Z2947 57)⟩,⟨⟨Z773,(R (R Z4000 u8 8) u72 72),Z773,Z773⟩,⟨Z1527,Z5604,Z1527,Z1527⟩,⟨(R u34 Z2557 34),(R (R Z7496 u21 21) u85 85),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1011,Z4526,Z1011,Z1011⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6863 u44 44) u108 108),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u101 Z2740 101),Z7665,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z481 u14 14),Z3603,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1183,(R (R Z4793 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R Z2195 u44 44) u59 59),Z7039,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2867,Z7814,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z706 78),Z3817,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u91 Z1390 91),Z4957,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R (R Z7300 u44 44) u108 108),Z2424,Z2424⟩,(R u121 Z2980 121)⟩,⟨⟨Z809,(R (R Z4038 u8 8) u72 72),Z809,Z809⟩,⟨Z1548,Z5751,Z1548,Z1548⟩,⟨(R Z2593 u98 98),(R (R Z7547 u44 44) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3388,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1033,Z4624,Z1033,Z1033⟩,⟨(R u37 Z1881 37),(R (R Z6894 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2781,(R (R Z7705 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z541 91),Z3656,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1210,(R (R Z4811 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z2294 37),(R (R Z7111 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2888,(R (R Z7832 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z722 78),Z3859,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u91 Z1424 91),Z5407,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,Z7368,Z2451,Z2451⟩,Z3105⟩,⟨⟨Z898,Z4220,Z898,Z898⟩,⟨(R u91 Z1592 91),Z5863,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2646 u123 123),(R (R Z7573 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3288,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z4348,Z932,Z932⟩,⟨Z1640,(R (R Z6799 u44 44) u108 108),Z1640,Z1640⟩,⟨(R u36 Z2666 36),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z247,Z3489,Z247,Z247⟩,⟨Z1132,Z4704,Z1132,Z1132⟩,⟨(R u36 Z2016 36),(R (R Z6975 u44 44) u108 108),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2817,(R (R Z7780 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z593,Z3745,Z593,Z593⟩,⟨Z1249,(R (R Z4853 u8 8) u72 72),Z1249,Z1249⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7195 u44 44) u108 108),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z2910⟩,⟨⟨Z757,Z3891,Z757,Z757⟩,⟨Z1504,Z5497,Z1504,Z1504⟩,⟨(R u57 Z2497 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3178⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z979 91),Z4444,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1658,Z6835,Z1658,Z1658⟩,⟨(R Z2698 u100 100),Z7640,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z408 1),Z3566,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1148,(R (R Z4749 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u34 Z2126 34),Z7015,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R Z2855 u103 103),(R (R Z7798 u44 44) u108 108),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u78 Z647 78),Z3783,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R Z1355 u89 89),(R (R Z4891 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2403,Z7263,Z2403,Z2403⟩,(R u57 Z2951 57)⟩,⟨⟨Z784,(R (R Z4008 u8 8) u72 72),Z784,Z784⟩,⟨Z1533,Z5656,Z1533,Z1533⟩,⟨Z2563,(R (R Z7500 u21 21) u85 85),Z2563,Z2563⟩,Z3203⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3351,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1018,Z4542,Z1018,Z1018⟩,⟨(R u36 (R u34 Z1821 34) 36),(R (R Z6867 u44 44) u108 108),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2758,(R (R Z7670 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u78 Z486 78),Z3615,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1195 u85 85),(R (R Z4797 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7075 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2871,(R (R Z7820 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z710 78),Z3823,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1396 27),Z5008,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2432 u103 103),(R (R Z7313 u44 44) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3052⟩,⟨⟨(R u78 Z816 78),(R (R Z4046 u8 8) u72 72),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u27 Z1560 27),Z5800,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2616 u59 59),(R (R Z7551 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3241⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3415,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1037,Z4648,Z1037,Z1037⟩,⟨(R u101 Z1899 101),Z6913,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,(R (R Z7715 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z554 91),Z3666,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1219,(R (R Z4819 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u101 Z2307 101),(R (R Z7138 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2893,Z7838,Z2893,Z2893⟩⟩,⟨⟨Z726,Z3863,Z726,Z726⟩,⟨(R u91 Z1428 91),Z5412,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2460 u44 44),(R (R Z7377 u44 44) u108 108),(R Z2460 u44 44),(R Z2460 u44 44)⟩,(R u57 Z3117 57)⟩,⟨⟨Z908,Z4248,Z908,Z908⟩,⟨Z1603,Z5871,Z1603,Z1603⟩,⟨(R u36 Z2650 36),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4368,Z936,Z936⟩,⟨Z1644,Z6805,Z1644,Z1644⟩,⟨Z2677,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3509,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1136,Z4724,Z1136,Z1136⟩,⟨(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),(R (R Z6985 u44 44) u108 108),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103)⟩,⟨Z2830,Z7784,Z2830,Z2830⟩⟩,⟨⟨Z605,Z3752,Z605,Z605⟩,⟨(R Z1253 u72 72),(R (R Z4857 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u78 Z2368 78),(R (R Z7215 u21 21) u85 85),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R u121 Z2931 121)⟩,⟨⟨Z761,(R (R Z3982 u8 8) u72 72),Z761,Z761⟩,⟨Z1511,Z5540,Z1511,Z1511⟩,⟨(R u121 Z2525 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3187⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3310,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z4468,Z990,Z990⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6851,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u37 Z2706 37),Z7655,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3575,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,(R (R Z4778 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7019 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2859,(R (R Z7802 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z698 78),Z3789,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u27 Z1365 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2409,Z7271,Z2409,Z2409⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z4022 u8 8) u72 72),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1537,Z5734,Z1537,Z1537⟩,⟨Z2578,(R (R Z7515 u44 44) u108 108),Z2578,Z2578⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,Z4552,Z1025,Z1025⟩,⟨(R u36 Z1828 36),Z6872,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2768,Z7676,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z497 78),Z3632,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1199,(R (R Z4801 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2276,(R (R Z7095 u21 21) u85 85),Z2276,Z2276⟩,⟨Z2875,(R (R Z7824 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z714 78),Z3829,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u27 Z1400 27),Z5366,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,(R (R Z7324 u21 21) u85 85),Z2437,Z2437⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u1 Z840 1),Z4068,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1571 27),Z5847,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2626,Z7562,Z2626,Z2626⟩,Z3257⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3434,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1041,Z4662,Z1041,Z1041⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6952 u44 44) u108 108),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2797,Z7728,Z2797,Z2797⟩⟩,⟨⟨Z565,Z3690,Z565,Z565⟩,⟨(R Z1227 u8 8),(R (R Z4827 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2316 101),(R (R Z7152 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2897,Z7850,Z2897,Z2897⟩⟩,⟨⟨Z732,Z3873,Z732,Z732⟩,⟨Z1447,Z5431,Z1447,Z1447⟩,⟨Z2469,(R (R Z7381 u44 44) u108 108),Z2469,Z2469⟩,(R u121 Z3137 121)⟩,⟨⟨Z914,Z4280,Z914,Z914⟩,⟨Z1615,(R (R Z6741 u44 44) u108 108),Z1615,Z1615⟩,⟨Z2654,(R (R Z7586 u21 21) u85 85),Z2654,Z2654⟩,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4312,Z924,Z924⟩,⟨Z1623,Z6770,Z1623,Z1623⟩,⟨(R u36 Z2659 36),(R (R Z7604 u21 21) u85 85),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3445,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1109,Z4676,Z1109,Z1109⟩,⟨(R u37 Z1969 37),(R (R Z6963 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2805 u102 102),Z7773,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z579,Z3716,Z579,Z579⟩,⟨Z1234,(R (R Z4838 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2329,(R (R Z7157 u44 44) u108 108),Z2329,Z2329⟩,Z2902⟩,⟨⟨Z742,Z3880,Z742,Z742⟩,⟨(R (R Z1495 u85 85) u89 89),Z5457,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2477,(R (R Z7421 u21 21) u85 85),Z2477,Z2477⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3299,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z954 27),Z4404,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,(R (R Z6813 u21 21) u85 85),Z1651,Z1651⟩,⟨Z2686,(R (R Z7621 u21 21) u85 85),Z2686,Z2686⟩⟩,⟨⟨(R Z323 u8 8),Z3540,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1141,(R (R Z4736 u8 8) u72 72),Z1141,Z1141⟩,⟨(R Z2086 u33 33),Z7005,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2837,Z7790,Z2837,Z2837⟩⟩,⟨⟨(R Z616 u108 108),Z3762,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1330 u25 25),(R (R Z4883 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2385,(R (R Z7224 u21 21) u85 85),Z2385,Z2385⟩,(R u121 Z2942 121)⟩,⟨⟨Z770,(R (R Z3992 u8 8) u72 72),Z770,Z770⟩,⟨(R Z1524 u14 14),Z5591,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u34 Z2551 34),(R (R Z7493 u21 21) u85 85),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3195⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3315,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1005,Z4512,Z1005,Z1005⟩,⟨(R Z1791 u33 33),(R (R Z6856 u44 44) u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u101 Z2732 101),Z7662,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z459,Z3591,Z459,Z459⟩,⟨Z1180,(R (R Z4788 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2170,Z7029,Z2170,Z2170⟩,⟨Z2864,Z7810,Z2864,Z2864⟩⟩,⟨⟨(R u78 Z703 78),Z3813,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1381 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,(R (R Z7276 u44 44) u108 108),Z2418,Z2418⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z804 78),(R (R Z4033 u8 8) u72 72),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1544,Z5748,Z1544,Z1544⟩,⟨(R Z2590 u98 98),Z7538,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,Z4608,Z1030,Z1030⟩,⟨(R (R u36 Z1843 36) u44 44),Z6880,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2778 u38 38),(R (R Z7698 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3641,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1205,(R (R Z4808 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u37 Z2287 37),(R (R Z7101 u21 21) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2880,(R (R Z7829 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z719 78),Z3840,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1421 91),Z5403,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,Z7347,Z2445,Z2445⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z883,Z4108,Z883,Z883⟩,⟨(R u91 Z1586 91),Z5853,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2642 u123 123),(R (R Z7570 u21 21) u85 85),(R Z2642 u123 123),(R Z2642 u123 123)⟩,(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3283,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z4328,Z929,Z929⟩,⟨Z1629,(R (R Z6786 u44 44) u108 108),Z1629,Z1629⟩,⟨(R u36 Z2663 36),(R (R Z7608 u21 21) u85 85),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3470,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1113,Z4692,Z1113,Z1113⟩,⟨(R u37 Z1973 37),(R (R Z6968 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2811,(R (R Z7777 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨(R Z590 u44 44),Z3739,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1242,(R (R Z4850 u8 8) u72 72),Z1242,Z1242⟩,⟨(R (R Z2351 u14 14) u38 38),Z7169,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z2906⟩,⟨⟨Z753,Z3884,Z753,Z753⟩,⟨Z1500,Z5491,Z1500,Z1500⟩,⟨(R Z2484 u108 108),(R (R Z7454 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3172⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3303,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),Z4424,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,Z6825,Z1655,Z1655⟩,⟨Z2695,(R (R Z7628 u21 21) u85 85),Z2695,Z2695⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3551,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1145 u85 85),(R (R Z4742 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2109 121),Z7010,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2847,Z7794,Z2847,Z2847⟩⟩,⟨⟨(R Z640 u14 14),Z3773,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1347,(R (R Z4888 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2392,(R (R Z7258 u44 44) u108 108),Z2392,Z2392⟩,(R u57 Z2948 57)⟩,⟨⟨Z774,(R (R Z4002 u8 8) u72 72),Z774,Z774⟩,⟨Z1528,Z5606,Z1528,Z1528⟩,⟨(R u34 Z2558 34),(R (R Z7497 u21 21) u85 85),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1013,Z4528,Z1013,Z1013⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6864 u44 44) u108 108),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2748 u85 85),(R (R Z7667 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z482 u14 14),Z3604,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1184,(R (R Z4794 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2207,(R (R Z7046 u44 44) u108 108),Z2207,Z2207⟩,⟨Z2868,Z7817,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z707 78),Z3818,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4962,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2427,(R (R Z7307 u21 21) u85 85),Z2427,Z2427⟩,(R u121 Z2981 121)⟩,⟨⟨Z810,(R (R Z4040 u8 8) u72 72),Z810,Z810⟩,⟨(R u27 Z1554 27),Z5752,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,(R (R Z7548 u44 44) u108 108),Z2594,Z2594⟩,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3390,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1034,Z4628,Z1034,Z1034⟩,⟨(R u37 Z1885 37),Z6896,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2783,(R (R Z7712 u44 44) u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u91 Z544 91),Z3661,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1212,(R (R Z4812 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z2296 37),Z7113,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2890,Z7833,Z2890,Z2890⟩⟩,⟨⟨(R u78 Z723 78),Z3860,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u91 Z1425 91),Z5408,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,(R (R Z7370 u44 44) u108 108),Z2455,Z2455⟩,(R u57 Z3106 57)⟩,⟨⟨Z901,Z4228,Z901,Z901⟩,⟨(R u91 Z1596 91),Z5865,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,(R (R Z7575 u21 21) u85 85),Z2647,Z2647⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3291,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z4356,Z933,Z933⟩,⟨Z1641,Z6800,Z1641,Z1641⟩,⟨(R u36 Z2667 36),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3491,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1133,Z4712,Z1133,Z1133⟩,⟨(R u36 Z2028 36),Z6979,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2824,(R (R Z7781 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,⟨(R Z1250 u72 72),(R (R Z4854 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2358,(R (R Z7202 u21 21) u85 85),Z2358,Z2358⟩,(R u57 Z2915 57)⟩,⟨⟨Z758,(R (R Z3894 u8 8) u72 72),Z758,Z758⟩,⟨Z1505,Z5498,Z1505,Z1505⟩,⟨(R u57 Z2499 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3180⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3307,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z4448,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6848,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2699 u100 100),Z7652,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z411 1),Z3568,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1155,(R (R Z4770 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u34 Z2135 34),(R (R Z7016 u44 44) u108 108),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R Z2856 u103 103),(R (R Z7799 u44 44) u108 108),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u78 Z648 78),Z3784,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R Z1356 u89 89),(R (R Z4892 u8 8) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2404,Z7264,Z2404,Z2404⟩,(R u57 Z2952 57)⟩,⟨⟨Z787,(R (R Z4014 u8 8) u72 72),Z787,Z787⟩,⟨(R u78 Z1534 78),Z5659,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2568,Z7501,Z2568,Z2568⟩,Z3204⟩⟩,⟨⟨⟨Z88,Z3353,Z88,Z88⟩,⟨Z1019,Z4544,Z1019,Z1019⟩,⟨(R u36 (R u34 Z1822 34) 36),(R (R Z6868 u44 44) u108 108),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2762,(R (R Z7671 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z488,Z3616,Z488,Z488⟩,⟨(R Z1196 u85 85),(R (R Z4798 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7082 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2872,(R (R Z7821 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z711 78),Z3824,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1397 27),Z5022,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2433 u103 103),Z7314,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R u78 Z819 78),(R (R Z4048 u8 8) u72 72),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u27 Z1564 27),Z5803,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2618 u59 59),Z7555,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3245⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3417,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1038,Z4652,Z1038,Z1038⟩,⟨(R u101 Z1901 101),(R (R Z6939 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2790,(R (R Z7716 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z555 91),Z3668,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1222 u8 8),(R (R Z4822 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2310 101),Z7143,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2894,Z7839,Z2894,Z2894⟩⟩,⟨⟨Z727,Z3864,Z727,Z727⟩,⟨(R u91 Z1429 91),Z5414,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2463,(R (R Z7378 u44 44) u108 108),Z2463,Z2463⟩,(R u57 Z3118 57)⟩,⟨⟨Z909,Z4252,Z909,Z909⟩,⟨Z1606,(R (R Z6718 u21 21) u85 85),Z1606,Z1606⟩,⟨Z2651,(R (R Z7582 u21 21) u85 85),Z2651,Z2651⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3295,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z938 27),Z4372,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1646,(R (R Z6807 u21 21) u85 85),Z1646,Z1646⟩,⟨Z2678,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3510,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1137,Z4726,Z1137,Z1137⟩,⟨(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),Z6989,(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103)⟩,⟨Z2831,Z7785,Z2831,Z2831⟩⟩,⟨⟨Z608,Z3754,Z608,Z608⟩,⟨Z1307,(R (R Z4858 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u78 Z2371 78),(R (R Z7218 u21 21) u85 85),(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R u121 Z2932 121)⟩,⟨⟨Z764,(R (R Z3984 u8 8) u72 72),Z764,Z764⟩,⟨Z1513,Z5541,Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z7488,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3188⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3311,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,Z4472,Z995,Z995⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6852,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u37 Z2708 37),Z7656,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3577,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1167,(R (R Z4780 u8 8) u72 72),Z1167,Z1167⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7020 u44 44) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2860,Z7804,Z2860,Z2860⟩⟩,⟨⟨(R u78 Z699 78),Z3791,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u27 Z1371 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2411,(R (R Z7272 u44 44) u108 108),Z2411,Z2411⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z800 u14 14),(R (R Z4024 u8 8) u72 72),(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u78 Z1538 78),Z5735,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2580,Z7519,Z2580,Z2580⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3376,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,Z4592,Z1026,Z1026⟩,⟨(R u36 (R u34 Z1830 34) 36),Z6873,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨Z2771,Z7680,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z498 78),Z3633,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1200 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7096 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2876,(R (R Z7825 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z715 78),Z3830,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u27 Z1401 27),Z5369,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2438,Z2438⟩,Z3089⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4080,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1572 27),Z5848,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2630,Z7563,Z2630,Z2630⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3437,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1095,Z4664,Z1095,Z1095⟩,⟨(R u37 Z1959 37),Z6953,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2800 u102 102),(R (R Z7769 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z566,Z3694,Z566,Z566⟩,⟨Z1228,(R (R Z4829 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z2317 101),(R (R Z7153 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2898,Z7851,Z2898,Z2898⟩⟩,⟨⟨Z733,Z3874,Z733,Z733⟩,⟨(R (R Z1469 u21 21) u25 25),Z5432,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2470,(R (R Z7382 u44 44) u108 108),Z2470,Z2470⟩,(R u121 Z3138 121)⟩,⟨⟨Z916,Z4288,Z916,Z916⟩,⟨Z1618,Z6744,Z1618,Z1618⟩,⟨(R u36 Z2655 36),(R (R Z7597 u21 21) u85 85),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3280,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z4316,Z925,Z925⟩,⟨Z1626,(R (R Z6772 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2660,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3446,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1110,Z4680,Z1110,Z1110⟩,⟨(R u37 Z1970 37),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z7774,Z2806,Z2806⟩⟩,⟨⟨(R Z587 u44 44),Z3718,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1236,(R (R Z4842 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2332,Z7158,Z2332,Z2332⟩,Z2903⟩,⟨⟨Z744,Z3881,Z744,Z744⟩,⟨(R Z1496 u89 89),Z5458,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2481,(R (R Z7427 u44 44) u108 108),Z2481,Z2481⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3300,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z964 91),Z4408,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1652,(R (R Z6814 u21 21) u85 85),Z1652,Z1652⟩,⟨Z2688,(R (R Z7622 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨(R Z324 u8 8),Z3545,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1142 u85 85),(R (R Z4737 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2093 121),Z7006,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2839,Z7791,Z2839,Z2839⟩⟩,⟨⟨(R Z617 u108 108),Z3763,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1331 u25 25),(R (R Z4885 u8 8) u72 72),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2386,(R (R Z7226 u21 21) u85 85),Z2386,Z2386⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z771,(R (R Z3994 u8 8) u72 72),Z771,Z771⟩,⟨(R Z1525 u14 14),Z5596,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u34 Z2553 34),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,Z4520,Z1006,Z1006⟩,⟨Z1811,Z6859,Z1811,Z1811⟩,⟨(R u101 Z2734 101),Z7663,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z3593,Z475,Z475⟩,⟨Z1181,(R (R Z4790 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R Z2193 u44 44) u59 59),Z7031,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2865,Z7812,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z704 78),Z3814,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1387 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R (R Z7277 u44 44) u108 108),Z2420,Z2420⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z806 78),(R (R Z4034 u8 8) u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u78 Z1545 78),Z5749,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2591 u98 98),(R (R Z7539 u44 44) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,Z4616,Z1031,Z1031⟩,⟨(R u37 Z1879 37),Z6883,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2779 u38 38),Z7701,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3642,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1206,(R (R Z4809 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z2290 37),(R (R Z7102 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2881,(R (R Z7830 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z720 78),Z3854,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1422 91),Z5404,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,(R (R Z7363 u44 44) u108 108),Z2449,Z2449⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z894,Z4120,Z894,Z894⟩,⟨(R u91 Z1590 91),Z5854,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2644 u123 123),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3284,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,Z4336,Z930,Z930⟩,⟨Z1631,(R (R Z6793 u21 21) u85 85),Z1631,Z1631⟩,⟨(R u36 Z2664 36),(R (R Z7610 u21 21) u85 85),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3472,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1114,Z4696,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z6973,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2813,(R (R Z7778 u44 44) u108 108),Z2813,Z2813⟩⟩,⟨⟨(R Z591 u44 44),Z3742,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1245,(R (R Z4851 u8 8) u72 72),Z1245,Z1245⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7175 u21 21) u85 85),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z2907⟩,⟨⟨Z754,Z3886,Z754,Z754⟩,⟨Z1501,Z5493,Z1501,Z1501⟩,⟨(R Z2486 u108 108),(R (R Z7461 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3173⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3304,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z973 91),Z4428,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1656,(R (R Z6832 u44 44) u108 108),Z1656,Z1656⟩,⟨(R Z2696 u100 100),(R (R Z7632 u21 21) u85 85),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3563,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1146 u85 85),(R (R Z4745 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2112,Z7012,Z2112,Z2112⟩,⟨Z2850,Z7795,Z2850,Z2850⟩⟩,⟨⟨(R Z643 u14 14),Z3776,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1350,(R (R Z4889 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2398,Z7261,Z2398,Z2398⟩,(R u57 Z2949 57)⟩,⟨⟨Z777,(R (R Z4004 u8 8) u72 72),Z777,Z777⟩,⟨Z1530,Z5634,Z1530,Z1530⟩,⟨(R u34 Z2560 34),(R (R Z7498 u21 21) u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1014,Z4532,Z1014,Z1014⟩,⟨(R Z1815 u100 100),(R (R Z6865 u44 44) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2753,(R (R Z7668 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z484 u14 14),Z3613,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1193,(R (R Z4795 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2214,Z7059,Z2214,Z2214⟩,⟨Z2869,(R (R Z7818 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z708 78),Z3820,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1394,Z4970,Z1394,Z1394⟩,⟨(R Z2429 u103 103),Z7309,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u121 Z2982 121)⟩,⟨⟨Z813,(R (R Z4042 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1558 27),Z5796,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2595,(R (R Z7549 u44 44) u108 108),Z2595,Z2595⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3412,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,Z4636,Z1035,Z1035⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6899,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2784,(R (R Z7713 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z548 91),Z3663,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1214,(R (R Z4815 u8 8) u72 72),Z1214,Z1214⟩,⟨Z2299,Z7116,Z2299,Z2299⟩,⟨Z2891,Z7835,Z2891,Z2891⟩⟩,⟨⟨Z724,Z3861,Z724,Z724⟩,⟨(R u91 Z1426 91),Z5409,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2456 u44 44),Z7372,(R Z2456 u44 44),(R Z2456 u44 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z905,Z4232,Z905,Z905⟩,⟨(R u91 Z1597 91),Z5869,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2648,(R (R Z7576 u21 21) u85 85),Z2648,Z2648⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4360,Z934,Z934⟩,⟨Z1642,Z6801,Z1642,Z1642⟩,⟨Z2674,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3495,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1134,Z4716,Z1134,Z1134⟩,⟨(R (R Z2035 u8 8) u38 38),Z6980,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2827,Z7782,Z2827,Z2827⟩⟩,⟨⟨Z602,Z3749,Z602,Z602⟩,⟨(R Z1251 u72 72),(R (R Z4855 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u78 Z2359 78),Z7206,(R u78 Z2359 78),(R u78 Z2359 78)⟩,(R u57 Z2923 57)⟩,⟨⟨Z759,(R (R Z3974 u8 8) u72 72),Z759,Z759⟩,⟨Z1507,Z5504,Z1507,Z1507⟩,⟨(R Z2511 u33 33),(R (R Z7471 u44 44) u108 108),(R Z2511 u33 33),(R Z2511 u33 33)⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3308,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z982 91),Z4456,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6849 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R (R Z7653 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z415 1),Z3570,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1156,(R (R Z4773 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u34 Z2137 34),(R (R Z7017 u44 44) u108 108),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R Z2857 u103 103),(R (R Z7800 u44 44) u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z657,Z3786,Z657,Z657⟩,⟨(R Z1357 u89 89),(R (R Z4893 u8 8) u72 72),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2406,(R (R Z7265 u44 44) u108 108),Z2406,Z2406⟩,(R u57 Z2953 57)⟩,⟨⟨Z796,(R (R Z4016 u8 8) u72 72),Z796,Z796⟩,⟨Z1535,Z5661,Z1535,Z1535⟩,⟨Z2571,(R (R Z7505 u44 44) u108 108),Z2571,Z2571⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1021,Z4548,Z1021,Z1021⟩,⟨(R u36 Z1824 36),Z6870,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2764,(R (R Z7672 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z491 78),Z3619,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1197 u85 85),(R (R Z4799 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7088 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2873,(R (R Z7822 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z712 78),Z3825,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1398 27),Z5025,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2434 u103 103),(R (R Z7320 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3074 u59 59)⟩,⟨⟨Z822,Z4060,Z822,Z822⟩,⟨(R u27 Z1565 27),Z5806,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2619 u59 59),Z7556,(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3246⟩⟩,⟨⟨⟨Z175,Z3420,Z175,Z175⟩,⟨Z1039,Z4656,Z1039,Z1039⟩,⟨(R u101 Z1902 101),(R (R Z6946 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2792,(R (R Z7717 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z557 91),Z3670,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1224 u8 8),(R (R Z4824 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2311 101),(R (R Z7145 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2895,Z7842,Z2895,Z2895⟩⟩,⟨⟨Z728,Z3866,Z728,Z728⟩,⟨(R u91 Z1430 91),Z5416,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R (R Z7379 u44 44) u108 108),Z2464,Z2464⟩,(R u121 Z3132 121)⟩,⟨⟨Z910,Z4256,Z910,Z910⟩,⟨Z1608,(R (R Z6724 u44 44) u108 108),Z1608,Z1608⟩,⟨Z2652,(R (R Z7584 u21 21) u85 85),Z2652,Z2652⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z4388,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1648,(R (R Z6810 u21 21) u85 85),Z1648,Z1648⟩,⟨Z2680,(R (R Z7618 u21 21) u85 85),Z2680,Z2680⟩⟩,⟨⟨Z300,Z3512,Z300,Z300⟩,⟨Z1138,Z4728,Z1138,Z1138⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7001,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2833,Z7786,Z2833,Z2833⟩⟩,⟨⟨Z612,Z3756,Z612,Z612⟩,⟨Z1319,(R (R Z4870 u8 8) u72 72),Z1319,Z1319⟩,⟨(R u78 Z2374 78),(R (R Z7219 u21 21) u85 85),(R u78 Z2374 78),(R u78 Z2374 78)⟩,(R u121 Z2933 121)⟩,⟨⟨Z765,(R (R Z3986 u8 8) u72 72),Z765,Z765⟩,⟨Z1515,Z5582,Z1515,Z1515⟩,⟨Z2537,(R (R Z7489 u21 21) u85 85),Z2537,Z2537⟩,Z3192⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3312,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1000,Z4488,Z1000,Z1000⟩,⟨Z1765,Z6853,Z1765,Z1765⟩,⟨(R u37 Z2712 37),Z7657,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3578,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1168,(R (R Z4784 u8 8) u72 72),Z1168,Z1168⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7021 u44 44) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2861,Z7806,Z2861,Z2861⟩⟩,⟨⟨(R u78 Z700 78),Z3792,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4899 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2412,(R (R Z7273 u44 44) u108 108),Z2412,Z2412⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R Z4026 u8 8) u72 72),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u78 Z1540 78),Z5736,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2582,(R (R Z7532 u44 44) u108 108),Z2582,Z2582⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,Z4596,Z1027,Z1027⟩,⟨(R u36 (R u34 Z1831 34) 36),Z6874,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R Z2774 u38 38),Z7682,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z501,Z3635,Z501,Z501⟩,⟨Z1201,(R (R Z4804 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u37 Z2281 37),(R (R Z7098 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2877,(R (R Z7826 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z716 78),Z3833,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u27 Z1402 27),Z5372,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2439,(R (R Z7326 u21 21) u85 85),Z2439,Z2439⟩,Z3096⟩,⟨⟨(R u65 Z859 65),Z4088,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5849,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z7565,Z2632,Z2632⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3439,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1106,Z4668,Z1106,Z1106⟩,⟨(R u37 Z1960 37),Z6956,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2802 u102 102),Z7770,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z570,Z3696,Z570,Z570⟩,⟨Z1229,(R (R Z4831 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u101 Z2320 101),(R (R Z7154 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z2899⟩,⟨⟨Z735,Z3875,Z735,Z735⟩,⟨(R Z1470 u25 25),Z5441,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2471,(R (R Z7404 u44 44) u108 108),Z2471,Z2471⟩,(R u121 Z3142 121)⟩,⟨⟨Z920,Z4292,Z920,Z920⟩,⟨Z1620,Z6746,Z1620,Z1620⟩,⟨Z2656,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z2656,Z2656⟩,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3281,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,Z4320,Z926,Z926⟩,⟨Z1627,Z6773,Z1627,Z1627⟩,⟨(R u36 Z2661 36),(R (R Z7606 u21 21) u85 85),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3449,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,Z4684,Z1111,Z1111⟩,⟨(R u37 Z1971 37),(R (R Z6965 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2808,Z7775,Z2808,Z2808⟩⟩,⟨⟨(R Z588 u44 44),Z3722,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1238,(R (R Z4845 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2341,Z7165,Z2341,Z2341⟩,Z2904⟩,⟨⟨Z751,Z3882,Z751,Z751⟩,⟨(R (R Z1498 u85 85) u89 89),Z5462,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2482 u108 108),(R (R Z7437 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3301,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),Z4416,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,(R (R Z6817 u21 21) u85 85),Z1653,Z1653⟩,⟨Z2691,(R (R Z7624 u21 21) u85 85),Z2691,Z2691⟩⟩,⟨⟨Z343,Z3546,Z343,Z343⟩,⟨(R Z1143 u85 85),(R (R Z4738 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2102 121),Z7008,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2841,Z7792,Z2841,Z2841⟩⟩,⟨⟨Z618,Z3764,Z618,Z618⟩,⟨Z1344,(R (R Z4886 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2388,(R (R Z7231 u44 44) u108 108),Z2388,Z2388⟩,Z2946⟩,⟨⟨Z772,(R (R Z3996 u8 8) u72 72),Z772,Z772⟩,⟨(R Z1526 u14 14),Z5601,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2554,(R (R Z7495 u21 21) u85 85),Z2554,Z2554⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,Z4524,Z1008,Z1008⟩,⟨(R (R Z1812 u100 100) u103 103),Z6862,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u101 Z2738 101),Z7664,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z480 u14 14),Z3598,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1182,(R (R Z4792 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z2194 u44 44) u59 59),Z7034,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2866,Z7813,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z705 78),Z3816,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u91 Z1388 91),Z4928,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,Z7290,Z2421,Z2421⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z807 78),(R (R Z4036 u8 8) u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u78 Z1546 78),Z5750,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2592 u98 98),(R (R Z7546 u44 44) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3386,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,Z4620,Z1032,Z1032⟩,⟨(R u37 Z1880 37),(R (R Z6888 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2780,Z7703,Z2780,Z2780⟩⟩,⟨⟨(R u27 Z531 27),Z3653,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1208,(R (R Z4810 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z2291 37),(R (R Z7106 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2886,(R (R Z7831 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z721 78),Z3858,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1423 91),Z5405,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,Z7367,Z2450,Z2450⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z896,Z4196,Z896,Z896⟩,⟨(R u91 Z1591 91),Z5857,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2645 u123 123),(R (R Z7572 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3286,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z931,Z4344,Z931,Z931⟩,⟨Z1635,Z6795,Z1635,Z1635⟩,⟨Z2665,(R (R Z7611 u21 21) u85 85),Z2665,Z2665⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3483,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1115,Z4700,Z1115,Z1115⟩,⟨Z2011,Z6974,Z2011,Z2011⟩,⟨Z2815,(R (R Z7779 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z592,Z3743,Z592,Z592⟩,⟨(R Z1248 u72 72),(R (R Z4852 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z7181 u44 44) u108 108),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z2909⟩,⟨⟨Z755,Z3890,Z755,Z755⟩,⟨Z1502,Z5495,Z1502,Z1502⟩,⟨(R u57 Z2490 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3174⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3305,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z977 91),Z4436,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z6833,Z1657,Z1657⟩,⟨(R Z2697 u100 100),(R (R Z7636 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z352 u103 103),Z3564,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1147,(R (R Z4747 u8 8) u72 72),Z1147,Z1147⟩,⟨Z2117,Z7014,Z2117,Z2117⟩,⟨(R Z2853 u103 103),(R (R Z7797 u44 44) u108 108),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u78 Z645 78),Z3780,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R Z1354 u89 89),(R (R Z4890 u8 8) u72 72),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2401,Z7262,Z2401,Z2401⟩,(R u57 Z2950 57)⟩,⟨⟨Z783,(R (R Z4006 u8 8) u72 72),Z783,Z783⟩,⟨(R u78 Z1532 78),Z5636,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u34 Z2561 34),(R (R Z7499 u21 21) u85 85),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,Z4540,Z1016,Z1016⟩,⟨(R u36 (R u34 Z1819 34) 36),(R (R Z6866 u44 44) u108 108),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨Z2755,(R (R Z7669 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z485 u14 14),Z3614,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1194,(R (R Z4796 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7061 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2870,(R (R Z7819 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z709 78),Z3822,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u27 Z1395 27),Z5003,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u103 103),Z7311,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z2998⟩,⟨⟨(R u78 Z815 78),(R (R Z4044 u8 8) u72 72),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u27 Z1559 27),Z5798,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2600,(R (R Z7550 u44 44) u108 108),Z2600,Z2600⟩,Z3240⟩⟩,⟨⟨⟨Z141,Z3413,Z141,Z141⟩,⟨Z1036,Z4644,Z1036,Z1036⟩,⟨(R u101 Z1898 101),(R (R Z6910 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2786,(R (R Z7714 u44 44) u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z550 91),Z3665,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1216,(R (R Z4817 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u101 Z2304 101),(R (R Z7121 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2892,Z7837,Z2892,Z2892⟩⟩,⟨⟨Z725,Z3862,Z725,Z725⟩,⟨(R u91 Z1427 91),Z5411,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2458 u44 44),Z7375,(R Z2458 u44 44),(R Z2458 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z906,Z4240,Z906,Z906⟩,⟨(R u91 Z1598 91),Z5870,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R (R Z7579 u21 21) u85 85),Z2649,Z2649⟩,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3293,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4364,Z935,Z935⟩,⟨Z1643,Z6804,Z1643,Z1643⟩,⟨Z2675,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3508,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1135,Z4720,Z1135,Z1135⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z6983,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨Z2829,Z7783,Z2829,Z2829⟩⟩,⟨⟨Z603,Z3750,Z603,Z603⟩,⟨(R Z1252 u72 72),(R (R Z4856 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2367,(R (R Z7208 u44 44) u108 108),Z2367,Z2367⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z760,(R (R Z3976 u8 8) u72 72),Z760,Z760⟩,⟨Z1509,Z5538,Z1509,Z1509⟩,⟨(R u121 Z2516 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3186⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3309,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z989,Z4460,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6850,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),Z7654,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3572,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1157,(R (R Z4777 u8 8) u72 72),Z1157,Z1157⟩,⟨(R Z2140 u44 44),(R (R Z7018 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2858 u103 103),(R (R Z7801 u44 44) u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z670,Z3787,Z670,Z670⟩,⟨(R u27 Z1364 27),(R (R Z4894 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2407,Z7270,Z2407,Z2407⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z4020 u8 8) u72 72),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u78 Z1536 78),Z5691,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2574,Z7509,Z2574,Z2574⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3373,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1022,Z4550,Z1022,Z1022⟩,⟨(R u36 Z1825 36),Z6871,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2766,Z7673,Z2766,Z2766⟩⟩,⟨⟨(R u78 Z496 78),Z3620,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1198 u85 85),(R (R Z4800 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2222 u123 123),Z7093,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2874,(R (R Z7823 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z713 78),Z3828,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1399 27),Z5027,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R (R Z7323 u21 21) u85 85),Z2435,Z2435⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z828 u72 72),Z4064,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),Z5839,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,Z7559,Z2623,Z2623⟩,Z3247⟩⟩,⟨⟨⟨Z181,Z3432,Z181,Z181⟩,⟨Z1040,Z4660,Z1040,Z1040⟩,⟨(R u101 Z1903 101),Z6948,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2794,Z7721,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z558 91),Z3689,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1225 u8 8),(R (R Z4826 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2313 101),Z7150,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2896,Z7849,Z2896,Z2896⟩⟩,⟨⟨Z729,Z3868,Z729,Z729⟩,⟨Z1446,Z5417,Z1446,Z1446⟩,⟨Z2465,(R (R Z7380 u44 44) u108 108),Z2465,Z2465⟩,(R u121 Z3136 121)⟩,⟨⟨Z913,Z4264,Z913,Z913⟩,⟨Z1614,Z6734,Z1614,Z1614⟩,⟨(R u36 Z2653 36),(R (R Z7585 u21 21) u85 85),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3297,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4396,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z1649,Z1649⟩,⟨Z2682,(R (R Z7619 u21 21) u85 85),Z2682,Z2682⟩⟩,⟨⟨(R Z321 u8 8),Z3515,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1139,Z4732,Z1139,Z1139⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R Z7002 u44 44) u108 108),(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨Z2834,Z7787,Z2834,Z2834⟩⟩,⟨⟨(R Z613 u108 108),Z3757,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1324,(R (R Z4872 u8 8) u72 72),Z1324,Z1324⟩,⟨(R Z2376 u102 102),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z2939 121)⟩,⟨⟨Z766,(R (R Z3988 u8 8) u72 72),Z766,Z766⟩,⟨Z1518,Z5583,Z1518,Z1518⟩,⟨Z2541,(R (R Z7490 u21 21) u85 85),Z2541,Z2541⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3313,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z4500,Z1001,Z1001⟩,⟨(R u36 Z1773 36),Z6854,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u37 Z2714 37),(R (R Z7660 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3579,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1170 u21 21),(R (R Z4785 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2168 u98 98),Z7023,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2862,Z7807,Z2862,Z2862⟩⟩,⟨⟨(R u78 Z701 78),Z3810,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1379 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,(R (R Z7274 u44 44) u108 108),Z2414,Z2414⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z802 u8 8),(R (R Z4028 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u78 Z1542 78),Z5737,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2585,Z7536,Z2585,Z2585⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1028,Z4600,Z1028,Z1028⟩,⟨(R u36 (R u34 Z1834 34) 36),Z6876,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R Z2776 u38 38),Z7683,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u78 Z504 78),Z3637,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1202,(R (R Z4806 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u37 Z2284 37),(R (R Z7099 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2878,(R (R Z7827 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z717 78),Z3835,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u27 Z1403 27),Z5384,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,(R (R Z7336 u44 44) u108 108),Z2443,Z2443⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u65 Z866 65),Z4096,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5850,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R (R Z7567 u21 21) u85 85),Z2639,Z2639⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3441,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1107,Z4670,Z1107,Z1107⟩,⟨(R u37 Z1961 37),(R (R Z6959 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2803 u102 102),Z7771,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z576,Z3706,Z576,Z576⟩,⟨Z1231,(R (R Z4834 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u101 Z2322 101),(R (R Z7155 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z2900⟩,⟨⟨Z738,Z3877,Z738,Z738⟩,⟨Z1489,Z5443,Z1489,Z1489⟩,⟨Z2475,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z2475,Z2475⟩,(R u121 Z3143 121)⟩,⟨⟨Z921,Z4300,Z921,Z921⟩,⟨Z1621,(R (R Z6757 u44 44) u108 108),Z1621,Z1621⟩,⟨(R u36 Z2657 36),(R (R Z7599 u21 21) u85 85),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3277⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26973 ok26973)
