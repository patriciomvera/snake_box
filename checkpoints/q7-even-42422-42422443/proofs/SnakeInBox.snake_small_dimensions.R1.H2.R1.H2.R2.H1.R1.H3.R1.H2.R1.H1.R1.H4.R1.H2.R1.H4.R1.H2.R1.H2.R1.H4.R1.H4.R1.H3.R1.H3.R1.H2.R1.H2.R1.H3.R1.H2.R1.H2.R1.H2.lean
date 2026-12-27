import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s38954 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8560081968405024210970) (lf 155653)) (node (lf 7010483411371519295630) (lf 117653515976711) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638307647519) (lf 1135006070465806388) (lf 34638307647519) (lf 34638307647519)) (node (lf 193520221224992) (lf 124809469231136) (lf 193520221224992) (lf 193520221224992))) (node (node (lf 1646745) (lf 3408193) (lf 1153049058962374692) (lf 1646745)) (node (lf 3825606697) (lf 1026938371845161046) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1080983764853276726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 127558584352872) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5570256915) (lf 3285391) (lf 999913478834225208) (lf 5570256915)) (node (lf 8781505959783715618958) (lf 7600842271570151194654) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 1080977168320561230) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419117745) (lf 6051252710184853962766) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 1035914784774340638) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 810743594062610478) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 124807857881100) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 855765299235373076) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204359) (lf 3162391) (lf 1153011675298037792) (lf 1204359)) (node (lf 2617548835) (lf 139646432886789) (lf 2617548835) (lf 2617548835)) (node (lf 4228325425) (lf 9298086853637220974644) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 1044959919260631078) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1206973497100812292) (lf 3408207) (lf 8560145025396877279270) (lf 1206973497100812292)) (node (lf 3959808043) (lf 1080983766396960858) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 138546787582006) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 720658405899026444) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220755) (lf 3424633) (lf 1153030368875036732) (lf 1220755)) (node (lf 1466419) (lf 9371756724247253647390) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 9298239994716249522262) (lf 14027448465) (lf 14027448465)) (node (lf 111830139851395718072385586) (lf 6936804512115580141582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776331) (lf 963865983540641799) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638710399003) (lf 1035923578652377134) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401673) (lf 124804099964942) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050138345532) (lf 7010483406417541988374) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1351813) (lf 3260709) (lf 999900283083882528) (lf 1351813)) (node (lf 11342749859) (lf 1080966172666970119) (lf 11342749859) (lf 11342749859)) (node (lf 14161584323) (lf 9371981916323250487348) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1130531062167699512) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 96217938911371) (lf 3227993) (lf 7010609521500759752752) (lf 96217938911371)) (node (lf 12685025445) (lf 1135032459349426276) (lf 12685025445) (lf 12685025445)) (node (lf 1663115) (lf 9298122885732774887482) (lf 1663115) (lf 1663115)) (node (lf 7584211023) (lf 122058139172876) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 1153035866567475262) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 8855274911780210950174) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1144034160576233562) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 1153030365788028942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121435) (lf 1144009971924451374) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224218816401005428890) (lf 8486430111093989425198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584816600607743361050) (lf 124809469132820) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358887615) (lf 7010591492808599076886) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 598033) (lf 3424565) (lf 999913477223612448) (lf 598033)) (node (lf 88859811084653856798556166) (lf 1026933973664432206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 963883575726948406) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500754985) (lf 124809469542470) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288604689) (lf 3514795) (lf 999902483717783608) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 131950456012912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197523471) (lf 1080966173204283450) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718383) (lf 140753058463756) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 86865042718725) (lf 140752388145222) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 8855419026968287068190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154915709076) (lf 1144040757646000230) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121147495) (lf 6789122476433113088020) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521357582479) (lf 1035926879402246196) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341815) (lf 9298185929530488422446) (lf 4228341815) (lf 4228341815)) (node (lf 122610245034143) (lf 1022405086678351898) (lf 122610245034143) (lf 122610245034143)) (node (lf 3162371) (lf 1153030366324899862) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 8560117997202043240474) (lf 548871)) (node (lf 8191210140627843072142) (lf 125353386082358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911243935) (lf 8043618184630142189620) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491))) (node (node (lf 1006739467) (lf 3547567) (lf 7010591501604692099110) (lf 1006739467)) (node (lf 11879653543) (lf 117655797940229) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1035953265466703926) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 140753059471464) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 3457393) (lf 1153040264211398712) (lf 12013723795)) (node (lf 7583703087) (lf 783713204634501150) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 8412697199984778100822) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153054011731607728) (lf 7674566188674247294990) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10404224882845061103626) (lf 86870479274014) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3825655833) (lf 8043591159733843034158) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 15235530764) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1153040261795479572) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3293463) (lf 7674638256163890004000) (lf 1335435)) (node (lf 12013838499) (lf 927843786880041018) (lf 12013838499) (lf 12013838499)) (node (lf 4094107681) (lf 963869284357554228) (lf 4094107681) (lf 4094107681)) (node (lf 1099005867797004484) (lf 1022435874480783408) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1171471) (lf 3178833) (lf 1153035864956862502) (lf 1171471)) (node (lf 1433771) (lf 119855828107354) (lf 1433771) (lf 1433771)) (node (lf 14564335817) (lf 8043708259921224646714) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 738678302235164684) (lf 1958059) (lf 1958059))) (node (node (lf 12147957909) (lf 3539321) (lf 999917877149237308) (lf 12147957909)) (node (lf 3557187603) (lf 981871586225602590) (lf 3557187603) (lf 3557187603)) (node (lf 1080978823360086160) (lf 9372081014206750490710) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007251) (lf 8560117990604973473806) (lf 2007251) (lf 2007251))) (node (node (lf 12684894363) (lf 1026916381478387758) (lf 12684894363) (lf 12684894363)) (node (lf 94905178115550791936065562) (lf 1144009971319881774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882073) (lf 140754333843470) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975676) (lf 999887088273063958) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 188423) (lf 3260711) (lf 999902482107170848) (lf 188423)) (node (lf 12148088997) (lf 102262634921991) (lf 12148088997) (lf 12148088997)) (node (lf 8338874188302428700867) (lf 1135006070466347060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1022421581634715708) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 855780692398161968) (lf 7600770206283894702214)) (node (lf 12617859236) (lf 1080990361923141639) (lf 12617859236) (lf 12617859236)) (node (lf 14698504387) (lf 981886981401952314) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 1044938474622779404) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171532435) (lf 3539327) (lf 122058542121022) (lf 118208171532435)) (node (lf 93091568025196665124454420) (lf 7896134291938117009438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352197) (lf 9298194966416557129828) (lf 14564352197) (lf 14564352197)) (node (lf 8121131061) (lf 1153040261392826382) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 837768495797583924) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107771) (lf 8043744282121173909550) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 140754333892628) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099734106334) (lf 8560117995003019984918) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1187975) (lf 3424567) (lf 122056528855072) (lf 1187975)) (node (lf 8486285992611741450374) (lf 1080977169192976462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 1080977167783411766) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 1022435876628267088) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456911) (lf 3457381) (lf 7305766438277950718008) (lf 11879456911)) (node (lf 97318524477583) (lf 1144046255808168048) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758518798) (lf 1144016568390189114) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129454063665) (lf 5903633721598635327502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 837756401035460638) (lf 122059750080592) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 8855464062964560855070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 9372081028500401651824) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 8560036929110215540756) (lf 8523800663) (lf 8523800663))) (node (node (lf 122606352326799) (lf 1080962875676033076) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228309039) (lf 1080959576134516782) (lf 4228309039) (lf 4228309039)) (node (lf 140202699579551) (lf 140752723329050) (lf 140202699579551) (lf 140202699579551)) (node (lf 3416479) (lf 1153040261929697302) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3293455) (lf 8560145018799807512602) (lf 286739)) (node (lf 2214846481) (lf 131950321729590) (lf 2214846481) (lf 2214846481)) (node (lf 105015844126878) (lf 837768494790950964) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892579) (lf 1044959919126413348) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3260741) (lf 8560118003799113007142) (lf 1812062219)) (node (lf 12416524453) (lf 1135024762902249558) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1144039658134208566) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 792711602964119564) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 140752388030520) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 6862999530218191224862) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 8560009904213916385294) (lf 958547) (lf 958547))) (node (node (lf 12550660251) (lf 1144001175831429150) (lf 12550660251) (lf 12550660251)) (node (lf 94300641405253634983526424) (lf 810743598491795502) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804116066455) (lf 1022398488803180558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 140752387735572) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597603) (lf 3244315) (lf 8560081971703559094304) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1026922978548154426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010400) (lf 9298140896832749518900) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1099004218327990436) (lf 140752723509296) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81604190059559036492267526) (lf 3359063) (lf 140752387883046) (lf 81604190059559036492267526)) (node (lf 11745452195) (lf 1144034161180262490) (lf 11745452195) (lf 11745452195)) (node (lf 5302214723) (lf 927843785873408058) (lf 5302214723) (lf 5302214723)) (node (lf 1663147) (lf 1044923081459761164) (lf 1663147) (lf 1663147))) (node (node (lf 47830836387863) (lf 3391869) (lf 140752388063292) (lf 47830836387863)) (node (lf 12148170899) (lf 86869472100382) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 9371972930014716657754) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 8560136005003482988558) (lf 2023635) (lf 2023635))) (node (node (lf 10738679956) (lf 1080959577141149742) (lf 10738679956) (lf 10738679956)) (node (lf 105016045559963) (lf 8412553062806469427246) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141422) (lf 6789149499130388987926) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1237127) (lf 3457327) (lf 7674701306558673305632) (lf 1237127)) (node (lf 1368103) (lf 1144016568860000314) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 963872580610506806) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 140754334220348) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3539291) (lf 999913478297354288) (lf 1187857)) (node (lf 34637904994343) (lf 1135033558256893957) (lf 34637904994343) (lf 34637904994343)) (node (lf 13960298692) (lf 8855464078357723643962) (lf 13960298692) (lf 13960298692)) (node (lf 16175194343) (lf 107758314094604) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191877664902) (lf 125353386082309) (lf 140750642446404) (lf 963857191877664902)) (node (lf 103915996995749) (lf 927828392710619166) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564237461) (lf 9372026978707803340900) (lf 14564237461) (lf 14564237461)) (node (lf 16980549861) (lf 140752387686414) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551816850933027127318) (lf 963869285364187188) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12685107381) (lf 963865985822670894) (lf 12685107381) (lf 12685107381)) (node (lf 1126020317460381850) (lf 1022420479572934678) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9408965512754617893054) (lf 1153024868766679062) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1187973) (lf 3359035) (lf 1153018272636338212) (lf 1187973)) (node (lf 1384489) (lf 113258624122958) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 981902372551442486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 124809066020952) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027202705) (lf 3457383) (lf 999903583229427768) (lf 14027202705)) (node (lf 131403519221903) (lf 139647037456504) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945543) (lf 9298122896727891165262) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488242360368) (lf 7674521152677973508110) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877015) (lf 927828393717252126) (lf 122060286951512) (lf 14563877015)) (node (lf 34638441930775) (lf 1035914783767707678) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713690646) (lf 124804636262412) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986667575) (lf 999900282278576148) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606218076311) (lf 1135006071070359604) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530088606) (lf 1022413883174158368) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178761) (lf 1153049058022850582) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 140747823874074) (lf 1204357)) (node (lf 10805829785) (lf 8053506055) (lf 10805829785) (lf 10805829785)) (node (lf 139650795946142) (lf 8043708256622689763380) (lf 139650795946142) (lf 139650795946142)) (node (lf 59930430971941) (lf 1022420480646676518) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13624270987) (lf 3227975) (lf 8560136018197622521894) (lf 13624270987)) (node (lf 15637881001) (lf 1026940570868416602) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1144040757645852726) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 720657306387382284) (lf 909355) (lf 909355))) (node (node (lf 10182836929063844724740) (lf 3539315) (lf 8560145037491505184828) (lf 10182836929063844724740)) (node (lf 132503030849681) (lf 8486313008707584557086) (lf 132503030849681) (lf 132503030849681)) (node (lf 7583965257) (lf 8855473100950141190230) (lf 7583965257) (lf 7583965257)) (node (lf 974899) (lf 1153012773601722382) (lf 974899) (lf 974899))) (node (node (lf 12550627467) (lf 837765192095219719) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 927837185984872494) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076770979996205891734) (lf 1022418280012775438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329366109) (lf 8559982887014198624278) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 172037) (lf 3490079) (lf 7231952427191074488352) (lf 172037)) (node (lf 10773132748219717271556) (lf 1035930175722176519) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1597507) (lf 9298185932829023305780) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1022421581366280248) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044522893318) (lf 3490135) (lf 828759094633889840) (lf 81605370723245044522893318)) (node (lf 12550758539) (lf 1080989263820882020) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 8412679170193105797178) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 936845484885409804) (lf 8389501029) (lf 8389501029))) (node (node (lf 47832446984211) (lf 3506557) (lf 1153030369009254462) (lf 47832446984211)) (node (lf 1482805) (lf 7896044219945569435678) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 1080983765390327898) (lf 1794259) (lf 1794259)) (node (lf 2056371) (lf 8560145012202737745934) (lf 2056371) (lf 2056371))) (node (node (lf 12617777300) (lf 1135002772535476270) (lf 12617777300) (lf 12617777300)) (node (lf 105015911211163) (lf 9297996778346138517550) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278171) (lf 1022420479438716948) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544902529086) (lf 6789194535126662774806) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335879) (lf 3260721) (lf 1153025968949411872) (lf 335879)) (node (lf 56628003266595) (lf 981897974504865797) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369576645) (lf 1080966172666970166) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 140754334236734) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957263) (lf 3408225) (lf 140749300269104) (lf 5435957263)) (node (lf 34637770743823) (lf 1144040758250029158) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 8855473085556978401338) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 140751984590860) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 783713205641134110) (lf 999917877820325958) (lf 2214797335)) (node (lf 103916265447573) (lf 8855401012569777553438) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761350267028) (lf 1080990362460094566) (lf 118761350267028) (lf 118761350267028)) (node (lf 16443547829) (lf 8559964871516177481748) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615255) (lf 1026919680013271092) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980091061) (lf 8855419035764380090414) (lf 16980091061) (lf 16980091061)) (node (lf 122610245099727) (lf 124809469149206) (lf 122610245099727) (lf 122610245099727)) (node (lf 17249059068) (lf 8560145016600784257046) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1253521) (lf 3506491) (lf 1153024869706203172) (lf 1253521)) (node (lf 7046766631) (lf 1144027564110495822) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 117655797940278) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 140752723837016) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812127763) (lf 3309929) (lf 1153029269094957112) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 1144052852877934716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 9298185947122674466894) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 1153003977508569102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 981871589245796382) (lf 127558247841884) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 9372026940224896368670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 124805710135308) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528305946681) (lf 7674692292762348781588) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 105014031999119) (lf 1144013269854748679) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 981883680853508148) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241853473) (lf 1022425977802244128) (lf 6241853473) (lf 6241853473)) (node (lf 3293449) (lf 1153009475872096282) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3260685) (lf 1153018271965249562) (lf 90119)) (node (lf 8191075032088930599054) (lf 117656804573238) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672815) (lf 1144013269854765108) (lf 69823216672815) (lf 69823216672815)) (node (lf 193520221159456) (lf 1044959918857977888) (lf 193520221159456) (lf 193520221159456))) (node (node (lf 1646761) (lf 3440961) (lf 6789194543922755797030) (lf 1646761)) (node (lf 7046832169) (lf 1035945571099918422) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 119854821228598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 17181728990) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 3375473) (lf 1153035866164822072) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 7895990176750040891422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491791) (lf 9298239990318203011150) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011731804368) (lf 6493974567954688507918) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 50031738740763) (lf 1080950780913909790) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655861) (lf 6862999539014284247086) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 124808529051660) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543862660726840) (lf 8560145015501272629268) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335431) (lf 3211543) (lf 6789149504627947126816) (lf 1335431)) (node (lf 2886000675) (lf 139646903238710) (lf 2886000675) (lf 2886000675)) (node (lf 4228325409) (lf 9371873829932193398836) (lf 4228325409) (lf 4228325409)) (node (lf 134705812644037) (lf 140752723427366) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1206973497100812292) (lf 3440975) (lf 1153025969352065062) (lf 1206973497100812292)) (node (lf 3154468875) (lf 119854821228549) (lf 3154468875) (lf 3154468875)) (node (lf 14027399365) (lf 139646433427510) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 1044917583901540364) (lf 1958115) (lf 1958115))) (node (node (lf 12147925139) (lf 3449251) (lf 936852082760745020) (lf 12147925139)) (node (lf 3691421747) (lf 837756396002263070) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595473) (lf 9372026971011221946454) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023669) (lf 7010591488410552565774) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 963865986829303854) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 1080959575597170734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901719) (lf 124809469083662) (lf 8120901719) (lf 8120901719)) (node (lf 114852565098911132447113276) (lf 7674566193072293806102) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1613957) (lf 3309861) (lf 8560118000500578123808) (lf 1613957)) (node (lf 12148056227) (lf 1080966174210916410) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 1080962874669400116) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 140749837197368) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113810124955787) (lf 3277145) (lf 999902483180912688) (lf 113810124955787)) (node (lf 103365905563812) (lf 1135032459483644004) (lf 103365905563812) (lf 103365905563812)) (node (lf 13893198019) (lf 8412697184591615311930) (lf 13893198019) (lf 13893198019)) (node (lf 7584210991) (lf 1044936275599491084) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546408279848181766) (lf 3441023) (lf 972881979291402302) (lf 84023517546408279848181766)) (node (lf 93089501971846011145191444) (lf 837756400163045406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 9372081016405773746266) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 999913476015652878) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 98964972421172) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227823600260169882) (lf 927837188803641390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 1044959918052671508) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358756543) (lf 7674674279463350894614) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 598041) (lf 3522869) (lf 1153035864554209312) (lf 598041)) (node (lf 88859811120685952419553286) (lf 1026933973798649934) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 981897974504865846) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 1044959921408114758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 3375461) (lf 8560136028093227171896) (lf 5436088337)) (node (lf 97318524510375) (lf 1135039056419192944) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551622) (lf 9298239979323086733370) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040714415) (lf 5903624714399380570126) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 86870344515614) (lf 1153049061244076102) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 981871588239163422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 9372081023002843512934) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8560009907512451268628) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014166282391) (lf 1080962874132037637) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341807) (lf 8855473078959908634670) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612319) (lf 1022420479841370138) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 999913476552523798) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 1153022670011826202) (lf 155659)) (node (lf 8191210140077751713934) (lf 126450682740741) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866543) (lf 8412553066105004310580) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 1022413883442593828) (lf 843875) (lf 843875))) (node (node (lf 1812045835) (lf 3178821) (lf 7674674288259443916838) (lf 1812045835)) (node (lf 12416524455) (lf 117655797940231) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1080989262411497526) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 140754334580840) (lf 893027) (lf 893027))) (node (node (lf 14161207443) (lf 3482023) (lf 122058139467832) (lf 14161207443)) (node (lf 7583703081) (lf 9297942726354516951070) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 8486484176279750525014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011328954544) (lf 7969714093854136991758) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10404368998033136959498) (lf 1134993976442454046) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8120639543) (lf 8412526041208705155118) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 127558583386124) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007707) (lf 122055723548692) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597579) (lf 3326231) (lf 7969786161343779700768) (lf 1597579)) (node (lf 11476983971) (lf 963872580610506759) (lf 11476983971) (lf 11476983971)) (node (lf 4094042145) (lf 9298122882434240004148) (lf 4094042145) (lf 4094042145)) (node (lf 1099005867797004452) (lf 124806381666352) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 43432789811215) (lf 3211601) (lf 1153040263003439142) (lf 43432789811215)) (node (lf 1400995) (lf 1135026961187028997) (lf 1400995) (lf 1400995)) (node (lf 15638077641) (lf 8412643141396086767674) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 792721498568917004) (lf 1859787) (lf 1859787))) (node (node (lf 1482901) (lf 3187075) (lf 1153040264479834172) (lf 1482901)) (node (lf 3959873587) (lf 1026907583170396190) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8855464095949909688410) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1153022669206519822) (lf 2007219) (lf 2007219))) (node (node (lf 12684845205) (lf 1035923580733145134) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124557991190806554) (lf 7600896323561772761134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901705) (lf 1022399588717477908) (lf 8120901705) (lf 8120901705)) (node (lf 140754468946108) (lf 8560009908611962896406) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 319495) (lf 3309863) (lf 8560136014899087638560) (lf 319495)) (node (lf 15369314469) (lf 102263642062906) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 1144013269855305780) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1044959920737026108) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 1153025970023153712) (lf 7600842263877932630150)) (node (lf 12617908388) (lf 1080990363466727526) (lf 12617908388) (lf 12617908388)) (node (lf 14698504331) (lf 9298140900131284402234) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 140750105313292) (lf 8523735119) (lf 8523735119))) (node (node (lf 711652314142883974) (lf 86870478536709) (lf 140750239793214) (lf 711652314142883974)) (node (lf 103916265447603) (lf 8043708244528061857822) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564352149) (lf 9371981942711529554020) (lf 14564352149) (lf 14564352149)) (node (lf 8389566565) (lf 122055320895502) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 927840484519739397) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860085) (lf 8412679163596036030510) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126021967331868874) (lf 1022405086409916438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445881521099734106302) (lf 1153022669743390742) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1253511) (lf 3473719) (lf 140748226527264) (lf 1253511)) (node (lf 1035920284480454790) (lf 1080977167783411719) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 113257751363638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 124808529150032) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940559) (lf 3359079) (lf 7674701319752812838968) (lf 14026940559)) (node (lf 131403519221927) (lf 138547391594616) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920480632667160590) (lf 9372080998813587701818) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992464) (lf 6124994650483552600078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 837756396002066439) (lf 140751447752784) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 1026907584512950302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1144052852273938552) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 1153018271562596372) (lf 8523800631) (lf 8523800631))) (node (node (lf 122608365609119) (lf 98964972961844) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 140202699514015) (lf 140754333941786) (lf 140202699514015) (lf 140202699514015)) (node (lf 3514795) (lf 122055857766422) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 1153025968546758682) (lf 548899)) (node (lf 270367) (lf 131948911968263) (lf 270367) (lf 270367)) (node (lf 139650796044462) (lf 9297996781644673400884) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 140752723410980) (lf 1859779) (lf 1859779))) (node (node (lf 2885902347) (lf 3342661) (lf 1153022670817132582) (lf 2885902347)) (node (lf 15637749925) (lf 1144031961552699397) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1080990361923141686) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 936826793187459084) (lf 909411) (lf 909411))) (node (node (lf 1220629) (lf 3391859) (lf 1153049060304551992) (lf 1220629)) (node (lf 11879702673) (lf 7600869293167915466782) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 1026938370838528086) (lf 5436465225) (lf 5436465225)) (node (lf 958515) (lf 1153009475066789902) (lf 958515) (lf 958515))) (node (node (lf 14698143899) (lf 810743593928343557) (lf 14698143899) (lf 14698143899)) (node (lf 101716906541208) (lf 9297969756748374245422) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 1153049057888632852) (lf 2056411) (lf 2056411)))) (node (node (node (lf 7158066364012550996100) (lf 3277083) (lf 1153018272367902752) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1026922978682372154) (lf 1351717) (lf 1351717)) (node (lf 1441185969645944864) (lf 9371927873127721943092) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1892455) (lf 140754334122032) (lf 1892455) (lf 1892455))) (node (node (lf 81605370651179753903570950) (lf 3408215) (lf 1153049059096592422) (lf 81605370651179753903570950)) (node (lf 12550791339) (lf 1035953265466703877) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 9298086856935755857978) (lf 6107553867) (lf 6107553867)) (node (lf 1126030763894587562) (lf 140748226035724) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 47832447000599) (lf 3416479) (lf 1153049060572987452) (lf 47832447000599)) (node (lf 12550824099) (lf 1134993975837900830) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 8855473103149164445786) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 1153024868229808142) (lf 2023603) (lf 2023603))) (node (node (lf 103364831690900) (lf 95666438078510) (lf 103364831690900) (lf 103364831690900)) (node (lf 103916399648939) (lf 8486340039101441851438) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 1022408384810631188) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 7674593214670058078230) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3506479) (lf 7969849211738563002400) (lf 1368199)) (node (lf 30239724216359) (lf 1144016568994218042) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369543875) (lf 981886979388424246) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 124809469476926) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3277149) (lf 1153035865627951152) (lf 1140973581)) (node (lf 26941189316623) (lf 1135033558861054054) (lf 26941189316623) (lf 26941189316623)) (node (lf 1704138) (lf 1026922977675739194) (lf 1704138) (lf 1704138)) (node (lf 17114734831) (lf 140750642249740) (lf 17114734831) (lf 17114734831))) (node (node (lf 963857191810515078) (lf 126452897726469) (lf 1153049061109858372) (lf 963857191810515078)) (node (lf 103915996995733) (lf 9298086841542593069086) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449493) (lf 1135032458745413732) (lf 16443449493) (lf 16443449493)) (node (lf 2072821) (lf 1153049057485979662) (lf 2072821) (lf 2072821))) (node (node (lf 10551816850933027127310) (lf 981883683739484212) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548475) (lf 9298122879135705120814) (lf 1548475) (lf 1548475)) (node (lf 9224371956382669815962) (lf 1022421579084578838) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304359002353) (lf 7674701301061115166742) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1253509) (lf 3391803) (lf 8560118002699601379364) (lf 1253509)) (node (lf 2751782949) (lf 113257751363591) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 1026938369496236086) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 122060287008856) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1204243) (lf 3506535) (lf 8560145035292481929272) (lf 1204243)) (node (lf 105015105904783) (lf 1144052852273938437) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 981897976518230094) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312604388730732592) (lf 7969669057857863204878) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 963857190602063902) (lf 140751984623704) (lf 10805780629)) (node (lf 31339772698647) (lf 9298194927933650157598) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 124804904730636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783975) (lf 8560117993903508357140) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014032031887) (lf 1135006071204577332) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 837768490630168628) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915530023070) (lf 1022418281220735008) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211529) (lf 7010483408616565243930) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 140752387784730) (lf 1335429)) (node (lf 10805829777) (lf 9060679734) (lf 10805829777) (lf 10805829777)) (node (lf 4228358201) (lf 8486430114392524308532) (lf 4228358201) (lf 4228358201)) (node (lf 57731139018789) (lf 1022421580158320678) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476885643) (lf 3260743) (lf 1153024869840420902) (lf 11476885643)) (node (lf 8560118009301034123428) (lf 1035947767908483077) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 131949449314358) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 846758097832804364) (lf 811083) (lf 811083))) (node (node (lf 1243022085866012676) (lf 3252619) (lf 1153025970828460092) (lf 1243022085866012676)) (node (lf 16174686377) (lf 8855247890182446678046) (lf 16174686377) (lf 16174686377)) (node (lf 12396716465226540187664) (lf 1035945570093285462) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811091) (lf 7010555459613533536270) (lf 811091) (lf 811091))) (node (node (lf 14698111115) (lf 837765197262700590) (lf 14698111115) (lf 14698111115)) (node (lf 12416516248) (lf 963865983540707374) (lf 12416516248) (lf 12416516248)) (node (lf 9076798002144061472918) (lf 1022420479036063758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347548) (lf 1153006177068728342) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 303109) (lf 3178789) (lf 7674674284960909033504) (lf 303109)) (node (lf 10773348921001831055364) (lf 1035930177937129530) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4765294659) (lf 9371972909123995729972) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1022435875017654328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96217938927759) (lf 3539287) (lf 999900284157624368) (lf 96217938927759)) (node (lf 11879669925) (lf 125353252028516) (lf 11879669925) (lf 11879669925)) (node (lf 1695947) (lf 8486466146488078221370) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 140749299908620) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 3539325) (lf 7969930293024530235454) (lf 47832447049751)) (node (lf 33538930286629) (lf 8043618172535514284062) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 9298239996915272777818) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795))) (node (node (lf 1302559) (lf 1135002771930857479) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029098) (lf 9371783754641110941742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388745191374922) (lf 1022425976996937748) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304358953183) (lf 8560081966206000955414) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 598023) (lf 3309873) (lf 1153029267484344352) (lf 598023)) (node (lf 56628540137507) (lf 981897977390645326) (lf 56628540137507) (lf 56628540137507)) (node (lf 1876165) (lf 102262634922038) (lf 1876165) (lf 1876165)) (node (lf 62129454243913) (lf 140752723673156) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 3440993) (lf 140752387964976) (lf 2214731789)) (node (lf 34637770711055) (lf 131949449314309) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139599) (lf 1035930176930496570) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 14898921484) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410071) (lf 810734797835190277) (lf 1153040265150922822) (lf 3825410071)) (node (lf 101716973625493) (lf 963857189729648670) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154915823764) (lf 9298240003512342544486) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007221) (lf 1153003977911222292) (lf 2007221) (lf 2007221))) (node (node (lf 88521357615247) (lf 1026919677798285319) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091061) (lf 981880384332185646) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612375) (lf 1044959918186889238) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304291885296) (lf 1153025968278323222) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1384593) (lf 3522875) (lf 1153025969217847332) (lf 1384593)) (node (lf 3288670245) (lf 981902375437156438) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1135024762163740726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 140754334449752) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422740499) (lf 3359083) (lf 7969885253729721565240) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 6641611579735509680158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439695047) (lf 8855473096552094679118) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419314385) (lf 5903651735997144842254) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563942553) (lf 1026907585385365534) (lf 17181687900) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 1134993975838441502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 124806381305868) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 999902481301864468) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606218043535) (lf 1144013270459334708) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576082975) (lf 1026919677798301748) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241787937) (lf 1022431475360464928) (lf 6241787937) (lf 6241787937)) (node (lf 3326217) (lf 8560036932408750424090) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 7010591495007622332442) (lf 155655)) (node (lf 8191210140627843104918) (lf 119855827861558) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 7600896326860307644468) (lf 69823216672799) (lf 69823216672799)) (node (lf 193519952724000) (lf 140752723378208) (lf 193519952724000) (lf 193519952724000))) (node (node (lf 7379454317793767374980) (lf 3473729) (lf 8560081975002093977638) (lf 7379454317793767374980)) (node (lf 7046897705) (lf 1080981567239487574) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1135026961187029046) (lf 1646665) (lf 1646665)) (node (lf 1080992019110232232) (lf 17181925598) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403094675) (lf 3408241) (lf 999917876880801848) (lf 10403094675)) (node (lf 1450033) (lf 8043564129339985739806) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1135020364117508174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804336) (lf 6789122473134578204686) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 50031738707987) (lf 1080950781048127518) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 7600869301964008489006) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976631495) (lf 124809065988108) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496542763149099064) (lf 1153025968144105492) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597575) (lf 3227927) (lf 1153012774809681952) (lf 1597575)) (node (lf 11208532131) (lf 139646432886791) (lf 11208532131) (lf 11208532131)) (node (lf 4228259873) (lf 8043744285419708792884) (lf 4228259873) (lf 4228259873)) (node (lf 134705812644005) (lf 1022418282294476848) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 147335430619140) (lf 3457359) (lf 1153030367398641702) (lf 147335430619140)) (node (lf 3959775267) (lf 119855693889626) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 1144052852273938486) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 140747554865164) (lf 2056431) (lf 2056431))) (node (node (lf 12147957909) (lf 3473785) (lf 1153035866433257532) (lf 12147957909)) (node (lf 3959857203) (lf 927828389891850270) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 1135024762164019286) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 7231952417295469838350) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 981880385204600878) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 95665565122606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 1044959917650018318) (lf 5973401625) (lf 5973401625)) (node (lf 140754468946164) (lf 7969714098252183502870) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1153022670414479392) (lf 1105927)) (node (lf 15369281699) (lf 102262634921989) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 9298239976024551850036) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 140752723574840) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113811198828687) (lf 3342681) (lf 1153024870511509552) (lf 113811198828687)) (node (lf 11812552868) (lf 1144039658604183652) (lf 11812552868) (lf 11812552868)) (node (lf 14698537163) (lf 8486484160886587736122) (lf 14698537163) (lf 14698537163)) (node (lf 8523735143) (lf 140749836845068) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546408279781031942) (lf 3473791) (lf 999917877283455038) (lf 84023517546408279781031942)) (node (lf 93091568025198314593337380) (lf 9297996769550045495326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 1153035863346249742) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121431) (lf 98965106638900) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548349) (lf 9298086850338686091310) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 1130531059751780372) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 828744800982728726) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 598057) (lf 3359031) (lf 999917875270189088) (lf 598057)) (node (lf 127005338427555) (lf 1035941173053407310) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834057990211) (lf 1026933971449659446) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454227529) (lf 140750776721478) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436219409) (lf 3391845) (lf 1153024871048380472) (lf 5436219409)) (node (lf 97318524510351) (lf 1135039056553410672) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322785372643846045710) (lf 9372026955618059157562) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 1153002877996924942) (lf 1974385) (lf 1974385))) (node (node (lf 3825475609) (lf 86865042718727) (lf 999917878491414608) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 9298140884738121613342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1135039055815180400) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 1153009475469443092) (lf 8121147447) (lf 8121147447))) (node (node (lf 122606352326807) (lf 1080962875541815348) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 1035923579860729902) (lf 4228341791) (lf 4228341791)) (node (lf 140202699579599) (lf 1022425977399590938) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227907) (lf 1153035863883120662) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 1153024869035114522) (lf 286731)) (node (lf 1318945) (lf 126452897726518) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 8486340042399976734772) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 1022418281489170468) (lf 811043) (lf 811043))) (node (node (lf 2885787659) (lf 3195205) (lf 7969822193439333613606) (lf 2885787659)) (node (lf 15637749927) (lf 117656804851798) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 125352379449398) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 720654007852449804) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 3506545) (lf 140749837140024) (lf 12013756563)) (node (lf 7583703057) (lf 9371729702649489375262) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 8855419057754612645974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 720654011879129102) (lf 974965) (lf 974965))) (node (node (lf 10671579283) (lf 1134993976576671774) (lf 10671579283) (lf 10671579283)) (node (lf 3825639449) (lf 8486313017503677579310) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 17181728780) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 140747421220884) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335443) (lf 3162395) (lf 792721501521838112) (lf 1335443)) (node (lf 12013854883) (lf 963872583899070522) (lf 12013854883) (lf 12013854883)) (node (lf 3825606689) (lf 8412697181293080428596) (lf 3825606689) (lf 3825606689)) (node (lf 1044961022799544484) (lf 124809469362224) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 43432789794827) (lf 3244369) (lf 122056931508262) (lf 43432789794827)) (node (lf 1532075) (lf 1135026961187028999) (lf 1532075) (lf 1532075)) (node (lf 15638143177) (lf 8486430117691059191866) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 828750296124751884) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 3219847) (lf 122058407903292) (lf 1237015)) (node (lf 12550840499) (lf 1035914782559354910) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1026940569861783642) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 7010609502809062080526) (lf 2056439) (lf 2056439))) (node (node (lf 12684894357) (lf 1035923580867362862) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559987) (lf 7896044228741662457902) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901657) (lf 1022401787740766228) (lf 8120901657) (lf 8120901657)) (node (lf 139105000128700) (lf 1153009475603660822) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 581639) (lf 3359023) (lf 1153024869437767712) (lf 581639)) (node (lf 15369412773) (lf 1135009369605242938) (lf 15369412773) (lf 15369412773)) (node (lf 1459205866317692932) (lf 9372080995515052818484) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076843046387410583718) (lf 140750105632828) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574581174406) (lf 3473755) (lf 1153029268558086192) (lf 7600842271574581174406)) (node (lf 1433647) (lf 126452763656294) (lf 1433647) (lf 1433647)) (node (lf 14027415749) (lf 9371927876426256826426) (lf 14027415749) (lf 14027415749)) (node (lf 8523735087) (lf 1044939574134423564) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 9060139013) (lf 140752388079678) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 8412643126002923978782) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 1080989262948466788) (lf 14161584277) (lf 14161584277)) (node (lf 8389566517) (lf 140747018567694) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696870927) (lf 927840488210939956) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107765) (lf 8486466139891008454702) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868826) (lf 1022408384944848918) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099733975230) (lf 999902481436082198) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1384583) (lf 3522871) (lf 140752387833888) (lf 1384583)) (node (lf 1035923583082487942) (lf 1080977169327194190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 1135020364117164086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 140752723771472) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879587985) (lf 3408231) (lf 7969849224932702535736) (lf 11879587985)) (node (lf 105015240155279) (lf 138547525812344) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945547) (lf 8043744299713359953998) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510992432) (lf 6789077437138304417806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 837756401169678366) (lf 140752388227152) (lf 10805780631)) (node (lf 31339772796951) (lf 9298185920734395400222) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788998) (lf 124804099325964) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 7010591491709087449108) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421577519247) (lf 98964099989511) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341879) (lf 1135002771931463726) (lf 8523341879) (lf 8523341879)) (node (lf 1144036915530088654) (lf 1022407286104293408) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3547567) (lf 140747555438614) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 1153035864151556122) (lf 77978150488493595035746308)) (node (lf 270361) (lf 131950455947318) (lf 270361) (lf 270361)) (node (lf 139650796044446) (lf 9371783757939645825076) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 1022413883576811558) (lf 1859747) (lf 1859747))) (node (node (lf 10403045515) (lf 3162439) (lf 7010609516003201613862) (lf 10403045515)) (node (lf 12416589993) (lf 1144031962157006934) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 126451891093558) (lf 5973352521) (lf 5973352521)) (node (lf 1007727) (lf 122055320256524) (lf 1007727) (lf 1007727))) (node (node (lf 10182836929063844724740) (lf 3424627) (lf 7674701321951836094524) (lf 10182836929063844724740)) (node (lf 16174686383) (lf 7896017198347805163550) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 9298185951520720978006) (lf 7583965263) (lf 7583965263)) (node (lf 974947) (lf 6789140487533087719438) (lf 974947) (lf 974947))) (node (node (lf 12550627475) (lf 95666571755566) (lf 12550627475) (lf 12550627475)) (node (lf 12416614568) (lf 9371756733043346669614) (lf 12416614568) (lf 12416614568)) (node (lf 8191327264458147414166) (lf 1022405085873045518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 5903651740395191353366) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3408159) (lf 6936804522011184791584) (lf 1089541)) (node (lf 55528894275619) (lf 1035930175722176517) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441185969377509408) (lf 8855464075059188760628) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 1022420481854636088) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3424599) (lf 7010591507102250238000) (lf 81605370723237347941498886)) (node (lf 11745452171) (lf 1035953267547095140) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 9371873833230728282170) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 1044926379994693644) (lf 7584194661) (lf 7584194661))) (node (node (lf 30238650327059) (lf 3441021) (lf 1153029269497610302) (lf 30238650327059)) (node (lf 12550824083) (lf 1144001175226859550) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 1035947769116541018) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 7674701296663068655630) (lf 2056419) (lf 2056419))) (node (node (lf 12617777306) (lf 95666572296238) (lf 12617777306) (lf 12617777306)) (node (lf 105015911276715) (lf 8855274920576303972398) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311374549144) (lf 1022413882368851988) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141374) (lf 8560036930209727168534) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1630343) (lf 3522863) (lf 855771896305139744) (lf 1630343)) (node (lf 56628540153895) (lf 963883578881130574) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369543875) (lf 1026922976333217846) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 1044959920871243838) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 3318163) (lf 1153040263674527792) (lf 2214731791)) (node (lf 34637904994319) (lf 1135033558995271782) (lf 34637904994319) (lf 34637904994319)) (node (lf 1654980) (lf 9298185936127558189114) (lf 1654980) (lf 1654980)) (node (lf 16175194319) (lf 140750776483852) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 9060679685) (lf 999913479773749318) (lf 1253401)) (node (lf 99517816152213) (lf 9371873817837565493278) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 1144039658134372452) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 5903633724897170210836) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551816850933027094542) (lf 981883683873701940) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 16980091067) (lf 9371909855430677545006) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1022425977131155478) (lf 8389369947) (lf 8389369947)) (node (lf 141304291885296) (lf 855766398747000854) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1384581) (lf 3440955) (lf 1153022670682914852) (lf 1384581)) (node (lf 3288670247) (lf 113258758340686) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1035945568885194806) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404901) (lf 1044959922616074328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1543675923) (lf 3539303) (lf 1153025970560024632) (lf 1543675923)) (node (lf 105015105872015) (lf 1144052852743716988) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606508239) (lf 9298140911126400680014) (lf 131406606508239) (lf 131406606508239)) (node (lf 132507192074449) (lf 675618015605342222) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393365) (lf 963857190736281630) (lf 140752388292696) (lf 12416393365)) (node (lf 34638307581975) (lf 1080950780041494558) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 124805307432972) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 1153022669609173012) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218076303) (lf 1144013269854748677) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148527) (lf 927840484519755828) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144036915261587614) (lf 1022420480244023328) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227913) (lf 720660608948895770) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 1153049058291286042) (lf 1597573)) (node (lf 88521290481808) (lf 138547391594550) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228358193) (lf 8855364995867386429492) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280644) (lf 1022425978204897318) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624369291) (lf 3342663) (lf 7674701309857208188966) (lf 13624369291)) (node (lf 1400875) (lf 1035947770123173978) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 1135039055815114806) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1044916484389896204) (lf 811051) (lf 811051))) (node (node (lf 1243022086067363844) (lf 3375481) (lf 1153029269363392572) (lf 1243022086067363844)) (node (lf 16174686353) (lf 810734802398773278) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 9298194958719975735382) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 8560081961807954444302) (lf 811059) (lf 811059))) (node (node (lf 14698373275) (lf 927837189676056622) (lf 14698373275) (lf 14698373275)) (node (lf 101716906541208) (lf 981880382318624814) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076798001593970114710) (lf 1022425976594284558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 6493974572352735019030) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 565253) (lf 3195173) (lf 7969822190140798730272) (lf 565253)) (node (lf 88255274414891845003001860) (lf 1080966172666970117) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 8855473082258443518004) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 122058139525176) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113810124972175) (lf 3178841) (lf 8560118009296671146032) (lf 113810124972175)) (node (lf 12685025451) (lf 125352379449351) (lf 12685025451) (lf 12685025451)) (node (lf 1663171) (lf 8855401027962940342330) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 882806686598234124) (lf 7584211047) (lf 7584211047))) (node (node (lf 84022336846697872777953286) (lf 3359103) (lf 936853182272372798) (lf 84022336846697872777953286)) (node (lf 33538930286613) (lf 8412553054010376405022) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 9372026973210245202010) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 1153029266276384782) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454295) (lf 1135002772669693998) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029082) (lf 7896134300734210031662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388745191374874) (lf 1022431474555158548) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304358953151) (lf 1153018271696814102) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 204817) (lf 3375413) (lf 999907979665391648) (lf 204817)) (node (lf 56628540203047) (lf 981897974504865799) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1135009369000722486) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 1022435875957178438) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288473613) (lf 3473761) (lf 1153049059767681072) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 131950321795184) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 9298194943326812946490) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 17180622860) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 810734797835190279) (lf 122059078991942) (lf 5972893719)) (node (lf 134702591025317) (lf 9298122870339612098590) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070428668052) (lf 9372026979807314968678) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023543) (lf 8559982885914686996500) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282395) (lf 1035926877187244037) (lf 105014166282395) (lf 105014166282395)) (node (lf 2072765) (lf 9298140893534214635566) (lf 2072765) (lf 2072765)) (node (lf 122610245099679) (lf 140752723296278) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249059056) (lf 1153029266813255702) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1646737) (lf 3350935) (lf 1153035864822644772) (lf 1646737)) (node (lf 3825541157) (lf 981902375571374166) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1026940568519524406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 17180680284) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5570224147) (lf 3391851) (lf 891813887463702584) (lf 5570224147)) (node (lf 8781442908838841073806) (lf 783713200205316126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 1035941172046774350) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419314353) (lf 7010456380421731205134) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14564139161) (lf 1026907585519583262) (lf 140753058463836) (lf 14564139161)) (node (lf 93696104703966975552176150) (lf 1144001175227400222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 124806918242316) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 8560136008302017871892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122608365592727) (lf 102263641554998) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705583) (lf 1080962874132054068) (lf 69823216705583) (lf 69823216705583)) (node (lf 5973352481) (lf 1022435873407041568) (lf 5973352481) (lf 5973352481)) (node (lf 3178765) (lf 1153012774407028762) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286727) (lf 3326221) (lf 999900282681229338) (lf 286727)) (node (lf 8191210140627843104910) (lf 125353251864630) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216607263) (lf 7896044232040197341236) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585317652275527712) (lf 140754333990944) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 1138699) (lf 3522881) (lf 1153018272770555942) (lf 1138699)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1144034160575987766) (lf 4899528773) (lf 4899528773)) (node (lf 1080992018976014504) (lf 140753058463843) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10403111059) (lf 3441009) (lf 8560262128882793775160) (lf 10403111059)) (node (lf 3288719401) (lf 8855220868584682405918) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 9372081009808703979598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1085498367650955440) (lf 7010483402019495477262) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 50031738707979) (lf 86870345056286) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655849) (lf 7896017207143898185774) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 15234465804) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 1153035863748902932) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204363) (lf 3277079) (lf 7010555469509138186272) (lf 1204363)) (node (lf 11476967587) (lf 139647037456438) (lf 11476967587) (lf 11476967587)) (node (lf 4094107697) (lf 8412679166894570913844) (lf 4094107697) (lf 4094107697)) (node (lf 128108474179749) (lf 1022420481317765168) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 147335631970308) (lf 3490127) (lf 999913477626265638) (lf 147335631970308)) (node (lf 3959775243) (lf 119854821228551) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 7896134307331279798330) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 140747823333388) (lf 1958091) (lf 1958091))) (node (node (lf 1253525) (lf 3506553) (lf 972880879779774524) (lf 1253525)) (node (lf 3557187619) (lf 963857187447685150) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 1144031961552978006) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 999900281875922958) (lf 2007267) (lf 2007267))) (node (node (lf 10805797013) (lf 981880385338818606) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 1135002771930923054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882121) (lf 140752723230734) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606975676) (lf 720658409925640214) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 122887) (lf 3227943) (lf 846764697050382368) (lf 122887)) (node (lf 125906229436579) (lf 102263507845178) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 9372026952319524274228) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 140754334187576) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 7969849220534656024624) (lf 6420178585566483398790)) (node (lf 12617908394) (lf 1144039658738401380) (lf 12617908394) (lf 12617908394)) (node (lf 13893197963) (lf 8855419042361449857082) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 936852081955274764) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171548823) (lf 3506559) (lf 1153040264614051902) (lf 118208171548823)) (node (lf 93091568025198314593337364) (lf 9371783745845017919518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569875) (lf 1035953266674679908) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 999917874062229518) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121423) (lf 837768495663366196) (lf 34636831121423) (lf 34636831121423)) (node (lf 4094124085) (lf 9371873826633658515502) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 140752723279892) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 999900282412793878) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 79791760605869320014184452) (lf 3408183) (lf 1153040262600785952) (lf 79791760605869320014184452)) (node (lf 783718705347707014) (lf 1080977167783411717) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630151012419) (lf 1035941170838618166) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454227497) (lf 140752723689542) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805715087) (lf 3424613) (lf 7231979461982978293816) (lf 10805715087)) (node (lf 105015240155303) (lf 1144046255673950320) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551566) (lf 1135009369001230394) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856716849) (lf 5682272792713718054926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972959257) (lf 86870478733342) (lf 1153040265822011472) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 8486529181489698734110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1144046255204139120) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 6789140490831622602772) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014166282383) (lf 1080962874132037639) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 9298194936729743179822) (lf 8523341883) (lf 8523341883)) (node (lf 122609976598687) (lf 1044959918455324698) (lf 122609976598687) (lf 122609976598687)) (node (lf 3260675) (lf 999917874599100438) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 7969849208440028119066) (lf 548875)) (node (lf 2214846489) (lf 131948911968261) (lf 2214846489) (lf 2214846489)) (node (lf 140200551768223) (lf 8855274923874838855732) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 1022420480512458788) (lf 1876195) (lf 1876195))) (node (node (lf 5033271307) (lf 3227973) (lf 999900283486535718) (lf 5033271307)) (node (lf 11879653541) (lf 1135024762768031830) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1135032458745249846) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 738668406630367244) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 3539313) (lf 1044957171689521208) (lf 14161240211)) (node (lf 11216124826914795094032) (lf 810734797969588254) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781650092016033906830) (lf 981902374564741206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 999887087736193038) (lf 958563) (lf 958563))) (node (node (lf 10671579275) (lf 1144001175697211422) (lf 10671579275) (lf 10671579275)) (node (lf 8120639541) (lf 8855247898978539700270) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068439) (lf 17181925388) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072827) (lf 1044957169273602068) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3195163) (lf 999895885037305888) (lf 1597587)) (node (lf 12013887651) (lf 981886982408585274) (lf 12013887651) (lf 12013887651)) (node (lf 1441185969646010416) (lf 981883682867068980) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 43433863667727) (lf 3342673) (lf 140748629180454) (lf 43433863667727)) (node (lf 1400971) (lf 1135026961925505114) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 8855364999165921312826) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 936836688792256524) (lf 2056395) (lf 2056395))) (node (node (lf 30238650343447) (lf 3375485) (lf 140750105575484) (lf 30238650343447)) (node (lf 12148170915) (lf 1080950779504148510) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 9298185953719744233562) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 7674692289463813898254) (lf 2023651) (lf 2023651))) (node (node (lf 103364831690900) (lf 1080959577006932014) (lf 103364831690900) (lf 103364831690900)) (node (lf 105016045559979) (lf 8043618181331607306286) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601495359512) (lf 1022405086275698708) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 6494001593950499291158) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3408175) (lf 7305766425083811184672) (lf 1171591)) (node (lf 8412526037914533249156) (lf 1135009369739460666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 927843783054671926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 140752723607612) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574514024582) (lf 3490139) (lf 1153030368069730352) (lf 7600842271574514024582)) (node (lf 26941189349415) (lf 126452897874022) (lf 26941189349415) (lf 26941189349415)) (node (lf 13960298692) (lf 8486529196882861523002) (lf 13960298692) (lf 13960298692)) (node (lf 7449731119) (lf 140750239547404) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 117656670355463) (lf 1153049060707205182) (lf 963853893275631750)) (node (lf 101716973740181) (lf 8855364983772758523934) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443449541) (lf 9298240002412830916708) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 1044957168870948878) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696838159) (lf 927840488345157684) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107381) (lf 8855401021365870575662) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331803290) (lf 1022418280549646358) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099197104318) (lf 8560136009401529499670) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1646727) (lf 3309881) (lf 1153049058693939232) (lf 1646727)) (node (lf 1035923583015338118) (lf 113257751363589) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1144027563506122806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 140754334384208) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14027071633) (lf 3424615) (lf 855785090444673080) (lf 14027071633)) (node (lf 131404458762415) (lf 139646903238776) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 963883578008715342) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 7010438366023221690382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 927828393583034398) (lf 1153049061915164752) (lf 12416393367)) (node (lf 34638441930791) (lf 8855473070163815612446) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 124804502028300) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 7231952420594004721684) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014032031895) (lf 98965107179572) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228243487) (lf 1144009971320422446) (lf 4228243487) (lf 4228243487)) (node (lf 1004422578034032798) (lf 1022408385615937568) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3383707) (lf 140752387751958) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 1153040262198132762) (lf 1138821)) (node (lf 270353) (lf 8926462006) (lf 270353) (lf 270353)) (node (lf 1144019321196232862) (lf 7896134304032744914996) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 1022418281623388198) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3211591) (lf 846767995585265702) (lf 11476787339)) (node (lf 15637815465) (lf 1026940570734198874) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1135033558256894006) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 140747017928716) (lf 909387) (lf 909387))) (node (node (lf 1243006692703223812) (lf 3506547) (lf 855787289467928636) (lf 1243006692703223812)) (node (lf 132503030849705) (lf 8043591150937750011934) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436465169) (lf 9371972927815693402198) (lf 5436465169) (lf 5436465169)) (node (lf 974931) (lf 1153011674090078222) (lf 974931) (lf 974931))) (node (node (lf 14698111123) (lf 837765192095219717) (lf 14698111123) (lf 14698111123)) (node (lf 12416614552) (lf 837765192095285294) (lf 12416614552) (lf 12416614552)) (node (lf 9076798002144061571222) (lf 1022408384407977998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 7010456384819777716246) (lf 2072701) (lf 2072701)))) (node (node (node (lf 106501) (lf 3473695) (lf 7010591498306157215776) (lf 106501)) (node (lf 55528894308389) (lf 1035930177802911802) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441184869865881632) (lf 1026919679140855860) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 65427854647335) (lf 855785090914435128) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81605370723245044590043142) (lf 3473751) (lf 7969822198936891752496) (lf 81605370723245044590043142)) (node (lf 12550758563) (lf 1035953267681312868) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 8043744288718243676218) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 855780690384781324) (lf 8389533805) (lf 8389533805))) (node (node (lf 47830836371475) (lf 3473789) (lf 999907981678657598) (lf 47830836371475)) (node (lf 837768498751226002) (lf 7600896314765679738910) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761491) (lf 9298194960918998990938) (lf 1761491) (lf 1761491)) (node (lf 2056403) (lf 855762000700489742) (lf 2056403) (lf 2056403))) (node (node (lf 12617728148) (lf 1135002771930857477) (lf 12617728148) (lf 12617728148)) (node (lf 105015911276699) (lf 837765196256067630) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1022418280415428628) (lf 1794139) (lf 1794139)) (node (lf 1720444884832075838) (lf 1153012774138593302) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 204807) (lf 3244337) (lf 999903581618815008) (lf 204807)) (node (lf 30239724199971) (lf 963883579015348302) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646789) (lf 1035930175722176566) (lf 1646789) (lf 1646789)) (node (lf 57731273498665) (lf 140752723623998) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473615) (lf 3375457) (lf 122057602596912) (lf 3288473615)) (node (lf 25841409253391) (lf 1144040758115811430) (lf 25841409253391) (lf 25841409253391)) (node (lf 1704132) (lf 9371972912422530613306) (lf 1704132) (lf 1704132)) (node (lf 16175194287) (lf 140751447654412) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 138547525812229) (lf 1153035867104346182) (lf 1677910037)) (node (lf 103916265447589) (lf 8486466131094915432478) (lf 103916265447589) (lf 103916265447589)) (node (lf 134154915823812) (lf 9372081021903331885156) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007269) (lf 6789077440436839301140) (lf 2007269) (lf 2007269))) (node (node (lf 10551816850382935736334) (lf 1026919677798285317) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548469) (lf 8412697177994545545262) (lf 1548469) (lf 1548469)) (node (lf 191323345494106) (lf 1022435872735952918) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304291885296) (lf 999903580947726358) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1646725) (lf 3473723) (lf 846766896073637924) (lf 1646725)) (node (lf 3825541159) (lf 1135020364855738446) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1080981565829988406) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404873) (lf 140751984681048) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 3260777) (lf 8560172056890246201400) (lf 1812111379)) (node (lf 131404458745999) (lf 1144052852273938439) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609573945487) (lf 8486529207877977800782) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419363537) (lf 999881590177972238) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563877013) (lf 981871589111578654) (lf 1153049062452035672) (lf 14563877013)) (node (lf 93694038668630720082395158) (lf 9298239963929923944478) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 124805575901196) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 7010609506107596963860) (lf 16577781975) (lf 16577781975))) (node (node (lf 122608365592731) (lf 1144013270325116980) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638576148511) (lf 963869282075590708) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241853521) (lf 1022421579755667488) (lf 6241853521) (lf 6241853521)) (node (lf 3260681) (lf 999887088541499418) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 6789140497428692369440) (lf 1138823)) (node (lf 1335331) (lf 138547525812278) (lf 1335331) (lf 1335331)) (node (lf 4228358177) (lf 927840487338524724) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 1022435873809694758) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 909820593553129611) (lf 3359055) (lf 999903582021468198) (lf 909820593553129611)) (node (lf 3154468899) (lf 1080983766262743130) (lf 3154468899) (lf 3154468899)) (node (lf 14564270279) (lf 1144046255204073526) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 140747420631052) (lf 614443) (lf 614443))) (node (node (lf 12147925139) (lf 3408249) (lf 999907981544439868) (lf 12147925139)) (node (lf 1080961229026295952) (lf 9297969747952281223198) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174948559) (lf 1080981566367072342) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 1153018271159943182) (lf 679987) (lf 679987))) (node (node (lf 102815008776339) (lf 927837189810274350) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 1026916379263418414) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1022435872199081998) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675216444) (lf 6789122477532624715798) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1220741) (lf 3227941) (lf 828750298540867616) (lf 1220741)) (node (lf 10773348927599102173188) (lf 1080966174076698682) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13624713411) (lf 9298194940028278063156) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 1044959920468590648) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113811198713999) (lf 3211609) (lf 1153022671488221232) (lf 113811198713999)) (node (lf 12684976293) (lf 125353386246244) (lf 12684976293) (lf 12684976293)) (node (lf 1794251) (lf 963872582892437562) (lf 1794251) (lf 1794251)) (node (lf 8523751535) (lf 936849882931986444) (lf 8523751535) (lf 8523751535))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 999913479236878398) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 8486340030305348829214) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1135026961187274842) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 999907978457432078) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 1144009971790233646) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150619963546) (lf 8043708253324154880046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388745191309338) (lf 124804502618132) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304358887647) (lf 6936804516513626652694) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 335889) (lf 3391797) (lf 1153030366995988512) (lf 335889)) (node (lf 88858040197222780681601030) (lf 981897977524863054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 1144016568389681206) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 124807858061382) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 3490145) (lf 7010609525898806263864) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 131949449314311) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 9371981919621785370682) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718415) (lf 17181687820) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797333) (lf 810734803405406238) (lf 140750776664134) (lf 2214797333)) (node (lf 103915996881045) (lf 8412697169198452523038) (lf 103915996881045) (lf 103915996881045)) (node (lf 134154513055892) (lf 1135033558257041510) (lf 134154513055892) (lf 134154513055892)) (node (lf 8523817079) (lf 1153006176934510612) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606352326811) (lf 1035926879268028468) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 8855464071760653877294) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 140754333909014) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249042672) (lf 999907978994302998) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1384601) (lf 3375425) (lf 140752387866660) (lf 1384601)) (node (lf 7046766629) (lf 1026938371710943318) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1035947767908483126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461608) (lf 17181925468) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3422773267) (lf 3457387) (lf 1153030368606601272) (lf 3422773267)) (node (lf 8781505959783715651726) (lf 6862972508620426952734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491847) (lf 9298194954321929224270) (lf 131406606491847) (lf 131406606491847)) (node (lf 132506789224625) (lf 1153006176531857422) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 1035914784640122910) (lf 140753059430504) (lf 7969822190145161576596)) (node (lf 93696104730988573316399126) (lf 9372080983420424912926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 124807320944652) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 1153024868632461332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122608365592719) (lf 113258757996598) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705567) (lf 98964100005940) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520221225040) (lf 124805307924512) (lf 193520221225040) (lf 193520221225040)) (node (lf 3195149) (lf 7010555466210603302938) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p38954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e43bb864ea4db12ec8fd526b8fa61f2a934c40b0f95499e14682870c554996308861504d123ee3f788fb0d41498e350892f127e23ea467c7eb119d49863c4925d0f36497e49787ef118e24f48e3525d89661b2c3c4870d0e221ec447e85baa4b724cc46452598996495e2648032a4ab130425e803291fb23f44644447813a111c0878032a4a748d44a152518e2e1ec2927c6130c2a00ca926c5152281492e29f85dd0ba549263b487b0a48f067c0d08032a48b1bb4921c93112662412920d193120548fe29b8598a47b1afc91dc7890f6548863ca9220a473183c8fd4855a43a24f23f6c7ed10a948de2138378a46b248c477523385420b721cbc3970d4148c6234863c916f23c448588b6a45f0c14162521b8f72486c16e522d86560e8a915c69f09cd48a6150832b07551ec63c487b0a44f1d4c3d2522582fa0e72911c2a106120b72910c1910785487e463921d927e24ba428c90b10a1486e428890b1289486613386dd04d5485e02982670dba477a90ac9010fed18fe21e847c85d7014c31f82eb04d10dae0208287044a093a1b0c3610e560daa909c53f0b99484619683baa41f15d42bd8740a41b1904250858aa417184432186b2a4131d6c1b2520780aa110c25d847aa40b014c15482ab04d1480e8fd86b30f260692900c289050e0b0a27dc4fb088611ea8fed1fd23fe120423f84f1087a133a8ffc49b093a133a8fec4fb0cfd47ee3ca82ad0d6547b615491ec8b17014c2c551f980a60a2c04251f788221b8420a51f58b921aca8f9c2a923e312fc359458b84d600c423f45858b1616143a051ef893a13c429451ed8dba0bf28f5c055094202128f4d06f0dd2418a8f3c6110f221dcc3a051e589561bec34251e3925a20f28edc05323b5477e14391dea3c305e410e51df80a6089413551dd85ce47628edc26b003602128ecc053051209b244ac92b112921ce1d581d710e624cc41a51d78f0e47542df83a5118e1c4c3f7892f0f4547563c3887110f21fbc3f5892f119e16f42df87110d1e1e8a8e9c3fb23a302bc0e951cf8e3e17028e5c7890ed610143dc51c3895602128c0c68b0f46351649787ef10e224441d1869d0e411a2e34586910e420e8c48a892310e934ce371850e99f724fc4384c3d8f120cac3b583ab23521eca47ec7e9128122a68c085d28d2b0e0c21844b989722dbc6ae8789238a356c61e892f0fde21c4463893d1a8a34cc2ea91c70d2a33ec38b88a911f935163c991c2987b47146ad8d5d0f1235148e58c3ca39b0cb41b44d458e9a0f343cf8d450baa34ca8e5d1c51ab612e45b783d7025606e40db819103be1f6c66c83c9226147163a987ad8f1e0f743d651c383261e248e285cf0b9a131429f91c2a393183c31451c1904a246c40651b18f2612fc2e848fda3821e2456588fd1a321da43d886950d761b346998be30f26131406285d30a16143c2a2849d08fd23f68e091b111fa34ca8d8d1b10d2922a60c081931a6617542de46958f121ec434b87b507be17542dd88a90d2a33628e0c789238a34cc2ea91c719f6179c68c87690a5a47028e3c7890d9612cc3d887170b7547163c485dd0bc2470e68c8cfb0ed2470a47ec79311f9470e36587b0a3831ec434b85ba897312e46ac48878fda221a8dfc183075546f609d81d0a3771e8434883a2a3731e4c29f85d9098a172a8dbc7930a7e176426285d2a36b09348d9c60f08b618c28d8c76b192535163ce86b91a8a46be22d91ad897e13528d5c789235546963c491a50fde24bc8c688730fd225048d5c7b50f6e1c34344879ca31b0e94389918ca35325048d3c93310e546963c48871127a0e9438c87b4a3430c941d144b9a34a33648d084b907aa356a8d2c4b91ab635743af878907fe1ed449e87ef10fe46841e283db187a084c1c78430a3471e3c8c751a18972356c3d4c78f0ea61f743d444b99aba1d7c3c48745097217546998793097e14e42e88181033a33641ff87b5127a25043f787e911ae24bc439918d078a0f2c61e875b0256134c2ad81b90a22467e2cf919d841a18128c6c3a70d221e7225ccd5d0ebe1e2425c892f0fde24f41f987b489731d146ae87890f3e12e41e48cd889730f143ca84b9055a34cc25f819d230d46263c4918c89731d146ae875f0f1212e42ea9189231b231c46487ef0fd224bc4a0879b0d121ec28c4c7950f1222a449e87ef125e1e6c34785bf03022b2615683be91531e543c487b123121a5c36685bf17c6060415983c2897322a425c918c915317546ad878f0ea61f743d244b99aba1d7c3c483df0f6a25043f488c910e612e466c81830b7e16f434f871f075512e61668d5d0ebe1e241ef87b5128e1fac41c89410fd2232449e87ef11ae21fc56487950566324c109838b086210d43008603078a16ac072919d078206042df81d3096612e405a851b101224ac454519d878a1cac1968c3d079a462c6ad48fd898a14fc2e94397926623f21cac39700fe0e5234ac71f0d321a548ce83c9074546761fc8c92a337168c3b191998e920e3c3c051978f16060c1d3519590fe464e49f893ca32304ac1b2518f8ea61eb28c6c1bb0831462e3c787aca313324c3b5833315961ed43d883df080a100c35d86cb16de2f8c67d82b3018a0c0c17f828904d5461e2e8873f0781461629c85d0a30717448c0c5450a8e00ca33fc443090519f633e80830cfd) (ReplayFast.packedGroup 6 0x3eee7dd8ffda10e42fc1b98fbc9f774e84374910306e63f927d8c26d0d0a3ec403c8fbb1ab62fac64e8b7727460974940816d02a6009c0638ffd204a06fc78c4fbb9f762fb46508d5f04ba421c9d0d0b30dd242a27ddc07927424e740bd8171274e325c59986591f7640c40de81c320023c749d5c095018d4ea67a981bf20393ec6136868502a23ec29d3d3a50cb22dcc68e813b1f794e9684290bd06e63eea9d1cd5b17d632745bb8d212737097409d8fb69f633ec49cd93a321ba42fc32c838b192d4e8e6ad8beb193a2ddc7d78d20a7372fb46928b7b1942357c7d7c13b04ba3eba7d8d39b2742356c5f58c9d16ee348412e838b02763ec27dac25d1f694e861848be7174e19649cfc38b22254e7686e90d50ef642fa9cdcbed061235929ccc74102224e4a9cbc6ad05720adc3a085418a82150c0195395a09a44942fe912aa7271ab4355809f249d4e4682690e5085a43129c7c6c50c754e3607584ef271702640645389809e014c17e53878f161e34665538580aa16523dcc6c90ece1ee29c1c6150d5a093c1625381a22210b4836537f8ece1da468e537d9e760b4c851537b8ed61b343c483f104ba4d64436888912921ee29bcc4c70186027a9bbc6d526eb12ec285537380da008c127504fa09e3c1c26e90509feb3fd47d381c91e194dc636a851f0e111fbe3c387eea6df182c364876f26dd4b169628930a6df097431d47b38f0e1eca9b6c74b0d724dae3c3879ca6d301cc038821c9b7300fc0208db91c1e0cfc71a536787020d828cad19508614d964168188a6c70a84963479f8f0e1e7a8d0c2a12341487615e86b28f671e7490e87b2914b242c4524871842610c23f7c7ef10e14d8649d8887085d49ce3c392730f3915de2bb8740a6bf0c941a24ea980823aa29aec04126b70c5415482c4a6b30c8c1c18378a6af1aa4384535590a221da426c93f109938861398e20a6574cac033535385ca0bb41e1535180ce4cac0534f0187a62932754c2ad26953a3e75480411d1e036c7804ea980823aa29a7c6d30f953aa606a80d31d5143e63688648a0eb41d430d90f8a69b17a4952501f8082010c80f90430c3640e2477ccfb10fd228e477892311454d2e1e982c8a693084c83648e9921623a29a3c7910f2a0bb420b53458d8a18e23fac91b0fea019a456c8ad00cd4d0e3a586b90c120d9c1b28233078a187c3ce934191ce248c49a533f8846396299ec2e704d14cee2bc8581041120864958820a6734b44466533782f24c42489c93312261c8299ac5d524c14cce2b38a56a66328ec1e589e08fef1fdc033532f85a6159c4d1532d925a205a050c06701424cae3ff87f2a653391c719842d1c0d4c9e07a813ea64b05c40a55317a62e33ac1f88bb8a62f0f9c98b532387c23292990c3250656300298fc37b128621a64918868a63b1d3c48ac923122a1c8242fc93310bd230648d88c0901324ac404531b87ce0fb462e5319a5a221da45bc76d0ada22dc31c531787c62fc298ac8ab0fff24b43ff531382f64c460768084a61f03bc042530d879a0f24605530b8ffe24b4411530995322a5c042530780ce08ec8f187f2a60b469c43347f78fee045c480881a915b1fd448d88aca6070fc44d45301809e0c0a41fc91b107d4bfe5628ac701094bf60758084a5f7465421752f982fa021297bc3150dae0bfa97ac3a725d2170a2b0c27b047115662ac87290ac14bce3c986df098a1f4439885ca8a8f4af42e886b30a8e151415792f1855600ca977c445087a155a976c0ef043a02042944ac983220f4c56452eb866a0ccc92a52698f221b8493452e990f6222446852e78f221dcc36c87caa5cb1e341fc9282a5731dc495c52278f26489a971c2a504714b863c79226a5bf03b410e52dd924622d296dc5390b95229e47088a6a5b303c404252d7911221ea96ac4a90b294b4e43592d1921623c2916c78d07f248b2967c78d06560fdc1d147b3927a21c43c487b30e320e8a966ccfb125d4b1e3c683e12459473e3c683e503064b1c1d2869f239d4b2e29685baa5931e340c185bea58f0f948cb52c592662362961c92f113f24fc44f52318c1648c2960c7670d8a1ec295fc0e901914af6355873b0ba14aee1828432a57304ec1bf52b788d218e2928c8df24a14ad639583330aae4ace2288032a5630a541ce52af8a3e142292cc4bb099d461625f9184a30f1e548c183c1230e0ccc19a9258905b24ac4165215a42a019a8c1c7950d620adc15c9182a55b02bc7a8486f91aa21ba955c52d0add4aa635f87b0a54f23fc35052a58da61f22951c6d705f54a863ba87c8a53f11a48b052578f2a1cfc199833524ae174a94ec7950b9a1cfc1e147e98fd224c23f7c7ef125e1e7294dc2b30d654a6625d9297818a142a94ac45b099d4a4e1ca910aa5231cac39f855aa51f0ab41e982c6918f24fc46352518f1616fc2de869724a11ede3c487b6a51b084c301518f87aa1e548c7528b8d961eda944c93112662202943c333066a4954359528582763f5a941c76b0f69237e3c3893d12821fbc3f4892f11924a0a3f5c7eb11bd4a0e2df85bd0d1e1c443cd5281820e054a93fc6bf24fb1dac3d8527b8a7614f401952798f2a10343e8459b92061bba2cac59b0e62165293bc6cd0f121dac20187b2a4eb131c2618032a4e72154938c7890ece1b143d9463d8c1618f2937c6110db6)) (q (ReplayFast.packedGroup 6 0x2112390c9190e411fee48b87208ff3244439040678ff6019a3f9c7f900cd1fc63f980668fcf1fc403340158fce00523f2c7e500291f8e3f1801490f721ec4448949247548361ff8183074a1c7c3c483a70d3e1c6434c923b1193250449988c90b8547963c4928a87471e341d143ab8f1a0eaa1d2c78d07490ea63c683a88f371e1c3cd47a38f0e1e8a3d0c7870f4116fe3c585be8b871e2c2e145bb8f1616ea2dec78b0b7917063c585c08c3f182430f46218c1218828c2c04f271543e60289324a0631e449a75021809e4afa800c61121f13ff628f937695931e545644fbb85524bda7dac79125493ec62ef92f29f5f1e4495042eb85120baa78ec287242d3a2e02992188c7f015431f4e8780a24a02737c6cb249132263c9924a979f1e4c9094ba18f2a484227dc05509f52e6e146920c971f0a648f2426780a6099a134c05304d109ae029826a84df014c137447f80aa11fa241c055090511f602a847c88f7015423d448180aa120233fc0550cfd1f363c887cc8f971e443e547cf8f221f3a3e4c7910f911f463c887d084db014c13645cf8f26173a2e6c7930b990f0e3ca83c28ba71e4c2e945cb8f26172a2e8c7930ba124f63c992da8463185411844498c261122065c04f0195033e02780ce8c9f1844327414d80a205320a7c051029d054e028815282a301440a840cd809e0332063c04f018d032602780c8829701440a5462b8c1e18aa317c60f0c5d1936308864c8c97184432546498c221922323c6110c8d093e020824e87771e541dd43bd8f2a0ef21dfc795077d0f063ca83c08c5b183c31646318c1e18c23d5c78f0f551e9e3c787a68f4b1e3c3d24931809e4e3247fc787270d22d63c99184907b01049b948178f264af2125c05324c9045664e81150d46324c63b876d17462cbc64d874511fe327c2039271127a24fc48e8c9519262e8c5978c9f080e49c44a388e11072250c49188b5102e092c1368be48497326c6498655191619445e7824a902f326c64986551916198432f865118ee1db450882510c6a096449882d30496021440b877b0ada15c4295852d026232045d0883c8497092c14d48ff974631dc64986df090231a45f1846900f6433c8b0826d0f8e4294168913891c7084c82c46a1a4e2251448588ff127a24fc471860b0f0e1ae43a5861d0d42112c25784ce91e310648a741159736324c63b876d17461b243058c9d0f0e28440a88c9b022a1d1403d8c890cfa183c5c788f10c763466475893f123a32562d1877c971f326c63b85b50b464352478cc9b192631dc3b68ba30d92182c0a882d105a62e3c64a8c9f0f7224f44a2893f12162474478877d0ace18e264acc9b18ee1e443ce85b50b463d22644c76d0d92182c7458e8921ba3fc43ce8f5305a642cc31d826f11d600c449f847f123a458c2b3877c97cb10648514be3974631dc6498b2f090231a406680af08d23d023f0c7e100292e6e5cd8a11193604542da8c930caa322c3078be30ef62f3c8554be38c1e424c5e7c75724cd2e863c9820d01ce074c7a08f51030213ec2e84b9b992609443288a111936045432a829b0496322a5c7cef91bba377c3ce483d907a038407290628c530384072903a822b1a147d8811504da0544042862917362e3c86e4b9b9ab2326c5ba8be91f5e347a5c7c15104da1a147fe893199261954645860f210e18d45cd90ce8c53054413686291ab2326c5ba8be92736347a314c93102a209b43148b2f17462e3c849877b0b6a42aa5c7cc930caa322c32f8c770506034431a82d304b2205c3bd8ba1107a05940988fac907b284c50780670fe624b441e8b8e9743039c2da8f48971f283c216838f04722ff41269020902f3cac87f84810a024442314c93102a209b43428ba10c5209745e78b6e8c532f8c40b86550c6a3f2c6ee8bdf1fc20e1423f8b8f087a1d643144bcf84ba346409d838b1f952e861c5909297371d5c23f843d0c5124c60a8826d0d0a24c46ac8c9b16ea2fa468f813b1f6924c6136868512622e8c88990b305a63d4c0738a0b885a41ba498c685273d205e5e7813b160d04561368115141624c403c8817250205b40a9802f004e11fc0638b9b1742421c8199003219e3c7c0df863516e12e86842900120623c740df8b0904ba2dc25cdd3a123d22e6c37491571e8a18d41698be497373d4c9d482d31611282e08a826d02a2205c498cba51662325418490dd0ca63234307826d210e38cc31a90cf090211fc1f784c321961acc1568410902f205c7dd93a4902f4e847dd911306e63fc208ac26d2746205c03c8115273a43740bd81710cb240cc7de8b2d038606f478f93ab2005045603c93a3274224c408a928102da054c8378027018e3d4c9d482d315f924c632c86e9174239bc73682d31e8a1e7606380970dcf0264359411584ea012c0aa80790d6e3a1c8b791131fe21b9c0728a0b0b3e05ec0bb906f1f2603d408a8ba1165a0b4c0de8f532756407208ac0390e8a1e1c3b0877d124a247c485893311e224c431c879d09120cf40338115265a1fca505c3091735205e13693a302a2021406893a7273a421c86e8e31217e3ef4025866f0cda1964331815b141631d45968c8900ce04dc3ab87f30c5224b42a88817022e3daa9d3d3a3274e19641848ba0a74f0c242da8b9b9736168c8bb53a3a73e3eec0a88171273a1ba4881877b22cd) (q (ReplayFast.packedGroup 6 0x9b406680af1e323cac7a986350ef63d042bc8f48a7370254810538f812a032208ac11525e614dc9708c9d271632049c6c4bf0b954e2e2ea917aa6a31b847d7529f98d2324c63b8481253d4cf637087ce822b045499e93510b6a31dc64d93878b4639e473d93838dc612ec9a95377864a0eaa9b9c19d18b14d4e15486b2a6a3045499e86e3165e324c2f285d9193e32049608c9b269f476491cc9410fd21d142ea88df0f36060c35c84bb18b248e4645533d992631a4363933d193e17cc2fa934f244f489c64e534f99364b044a188e7128a4b44474853f0ece1d149a2934d0e4615ec2ab844b08b6322c35c861ca69b14fc45a93450c721df422e859f11e216629a2c6510caa3cfa99ecc69022a324c99e8c77090211a464d85b52687168c8ad533d965e1dd42ed9269190231642598c9b266f4764993c7450baa0f24992d2c925c7487c3cf52299936324c645867d0caa45fa3dcc0eb0199045608a8ba319262cbc97187b925e648a497bc6df1f5d4bce64d8c770b6a168c8ba47b98a222e8c27b91d919362cbc9798c9f080e1ee44a387eb25ee054463b85b50b463d247f481c30c094bde4a387eb0bb232042ea88df1e9a4bd60df8602a5e7326c59785e50bbe054463b85b51902168c29685d51e923fa42ff81c911b2496c2de52e399362e8c649852918d201ec07580af04da1a147958f191ea63d443bd86351e923d043bcc5790b691a863f585fe822b045435087751746324c5978c9b257e179463480af0ef2322c33e86551ea6033c96dc4c109a51de63bc92cba502327295fcba3165e1f2436f8c69015e3d4406680cf01ce009c04a906d029646ce80d81bd1fdd1de664d87450f0e324c3b086a1022a2e8c364860b165e46cc645867d0d7219548bf85e50bb631a464080af0baa12cc7a9879b019a24dc07492d10ef224228d9c75717c61a1414991b2a56f3c4c0e28ef8a543084c300528b852e1a02941c4b30b7523c6083814a8d43324c35092b5193623c432a8c8b0eae2854508862b051e4a2a478cc9f17462cbc20388f08d431a848ecd2e119391a8664d8ba3165e327c2038c930f72251496887250d423cfe6458d198eae2f8e22d91c88d431d9c36486550d421de631d82cf21b91c9633e8685052613fe3ab91b2826f1ae43d14115822a04dc95a8c9b18ee05446498ba30d921c948898d190e221de495088a8826f045427f8c9d192631dc0a88ba30d922cbc64f84070f7225144a192d111ce326c95a87a50e861d4409b92b689ff045495a8c9b0e8a05446498ba30d9213fc68c87259926326c32a8c8b256a47645d18a15165e3cfc9418725090231a45f180af01d23d02392d2b5193631dc36f85b50b461c948ad52839936117431a90930ef616d48554f3fa3b2324c79f90b10e4618d48e4926722c1346664d8c771fe24a0c6498c770eda346431c52a198ee05447f892838ace16d48bb4be585420eaa27fc74523b2324c63b815117461b245978c9f080e1ee44a2894317ca4b444739283256e195431a8c8b2542120427f872589f6499c30791c90c5a1c9495ec2bb0d654ade3b686390efa159c7f852b5852e1a12953c6df0f913cfe63b8ba319262cbc3e486df090231a423480af1e7e4a9607480cca5432e8c5978c9f080e106489c4be5880e2f92945c08501da2e8c5978c9f080e1064471528397462cbc914cc9f080e48a2283c6a70a0d4a063a887a4a15742ac31a915aa4d744443bd9174a11b423431a90faa4cf10f423f4115942a4b8408a52658caa1df209bc655191504c6098813724971f843f352298832453290dc3352569486601b9350a42f1e1c9a145478f26151a909c78d25e948463c4921aa3fb0a441cc48738f1a21ca8c0c787230146ee3c391ba8f3b013c3ce48b78c1e4e0a454c60b116d1a363c988a88d171a34345518d8f0e46328dfc76d256d468602a91fc987b1e348df493f87f230f2499c60b271d1ee63c487b8925b1e549a9492b8f1a4682491c049264d2486305934492371e449a6491980a64cf248bc295266d244601d92e292171e2c965456180761582480c79124d523de1fa922891d71e2494143a78f1a0e9a30ec6090c3918e63058638847700ec11d423d807608f211cc03b0471113601e844c889f00f422740a5806e0292051c0370145029e01b80a6828301240a0413f809204fa0a2c0490289050e0248142827b012409e411980720462058c047016102d602380b48167011c05940b9808e02e205bc047016d0986025826084bf012c12f411d8072047211fc03b047d098e0258262823700e408d41178072045a236c04d08d911be026846e88d701342354471809a11c23dac7890f6918ee305863a91cb24cc47247f9927e1fe2470c93f11d522c649f88b090cb24fc432401592020052448c9011121212648088489083240442048039202200a44dc90111ed21664808858901f240440748999202226a3f2c91b0fc9223e48d888e908f246c42348259236209240cc91b1031222648d889890db222443648639112218a45cc8e1117120e647088389213242c95348f992162422473c9231241218649188609127248c473487d90fa224a462c87d118922be43e88ae913b21f444e48d591aa23e242dc8d510b5212e46a884a9087235442147e3925a1f8a446c92d111920be496882e8fc324ac3f048459256) (ReplayFast.packedGroup 6 0x1ae43a5879aa7bf060c62c83d523154dce6408115165e1f0c9b98c9d1936084c8d183d507b631645fe839507ca060c1c79005035240da9b9c797269b1f7c08a5239812e033a394c2ad17410ed612182c2822b48e49ef83b5022a48a464f9239269a3204394937318d213142e5534da7164f7a91cd239076a4ace25f893ca4730ed464087a527163272914c7730db21f221dac3b527be2cbc08a9229076a1b6c64d934d193e48e49598c80a69b1d0c39186db0bca177c63b8c810a5a1d8c2d185d5269a22cc48f93e4a31346242dd868f0d2e1e6c42a87b0876b0ed4959d2290a7213143c981150db6184450a8a110ba2065c0cd86b309aa0aac959528785e61aca1dac11524521b6c5978c81076a327c64d928724731d7c91c83f30f690ed61da9286a7d7168c30043b58bca31dc29692e70f221b6c30885d5076a30f625d86b2876b0f7c50a8a11053a0ed462c81830b7a234415782ab25ae49ec61e832123cd0ed61da82b7057249ec8f353e98d121ec29f3d1930b761a5c3d853e58efa15b49f1c65108ba191a9d8c8cf0b7948a663492292762327c9f193df26e71d0c36587570eb6326c6458bfd0ebe1ae43d889410fd24dac1e5937311694f8e63493b1193e326c9148793022a184459785f50a7e1ddc3a083210d961d7c3d88941234e1e4c30884bf116a06040ce8c5907fe0eac14e82a10d661b745d153e18b3e1df29eec85526d54ec69d893dd27bf1d4c64e53dda452045497393b10e860f7c3ab875b116a322c5fe81810d72067462c832507964f4a9d8d229022a4ec494353d7887a11ea9d8c5db19364b9c3a2853923ce4f5c9d893db8a72284c5f1845b095a16d40bb855ea7b31a8449c53d7864214e41ef8a15142222d40c083b7021a31649e983cb17fa066c9eac12b065e4acc2af53d3a6d64f4696683a4a79f02bc79553cb91721fea9cfc6d90ee6193c323828d0d0d4e7629b8556a59306f47ed522998d204542f985ef0f221dcc36c922900fa020404184730c8e193c25584ad273a099c964802d0e52052c2cc539d822a1dcc36c864f25ce2cbc17a821d04264e1e8319345a0be137478952c9822a18449a25229a45232743a99229250f1e9464e5229965e31a464085f30bde04549738c9b0db21dcc3c884b30baa1d149148ba30d9e02bc943934d114213ac22e92c90c8d4d363f4879b0d721d5c64552c9822a193c14687570d0d4a1e5978c69174602bc36781150c224a1c323934d0c9d4a1e2ea84b3142a284422e858509d6228492d92c918b20ed4943534d822a1844146934584ce08b429b8740a64f0a341335229a4d24c9c62c51d992721e6a649c1750725116692d85ba822b324c08a91d9190248a422c84bf0b96133c39484ab278d4766649938b23b147ae226887d00cd3cfe3a3861c992747646498c9b0ec21d1479f8c770b4647ac64f92c11286239c9cf51eba68a3cfc63b8c9b022a020c040807d14221e4436f85df273a12ac33e91eb095a183c9c384bb0f3a14229a2cc9b1e7e31dc2d1874519261d843058c690d8e4d14979d1bf0efa4ab6470891c9e7f326c08a8c93165e4ab42f285d9193e320496092391e7e1a9c27a84a7099d4ab608a85b119361d146498761010231a436392ad193e17cc960894512864b44473934d0e464f2a956cc9b022a020c040807d14221dd4979839b25594bce29b85b10106020403e867d23d6129c3ab92f2a79b19443be53cb8a72115c2ab53c9a0ce417c2b38faca78f11648e453c5922625029e1c2b306054f0646787faa77f025406352f38aba1664965c10302954afe3f4891ea44f05bc0a54115a44e045464d92cb193e4afc63b92f30b4605f48ba52bf965e4bdc3ba92bea77b05f42da52bfa6a231a45d192bf015e01e40668f50a7770a643405227822a489c64f92cb99264b044a188e70ece0e0464d93b919164b2c3a293450efd4ee63a386550efd4ede15683c0a7631ae46455227822a4ec49da93b70bbe489a9dbc115273a4ed614c8684a763045459791d90bca31a42ed8c8109661dd43c88a151422175464d8395264e1d6c9d88c590b7e0cb40c0939727670f441e053b1919e24e49d887430e9a1d2c5fe91b519154ec63cf879b078a0f241e686b918b22ff464593af855a4eb612682c8a75712cc29688ed11e6496c45388b90b8613ac0e48572a7530bfc18082b104d54e9e2b692dd11954e9615983baa7430c941d2529f812a033a108c88d0899045608a807f04224e8494f8685273a4e8e262893c92670a1413b8932a743324c1088c770eda045403f8c9b0d0a168c913939d0bbe327c960894311ce47643a2939fa68a1df29cecc9b192632048ec85d5268a45f2913cc771936324c634848108d24d148b14a138a72116c2ab4a0f8fc6202a108cb2f022a055403f8c93141e284c2b18c9b0d0a489c888917f24d60a1432f817b02ee05c48368f911fde084407a934f82824cde41087e6a44f2cbc649811500fe01e464d8685255a327c9609337244e1b8c2ec934f1901489e64f92c11286239c03c85290be6489c3b08745268a45f43be85f722dd4cde649811500fe01e464d8685255a327c960939d0bb232048ec8f3f92821fa43a285d50f361ae479f52ad965e4cdc9a892f7174603349568c68a66f1dd459785e50bb631a464084b3273a49a499b8c58a73b31a46498b2f1746)))) (q (q (ReplayFast.packedGroup 6 0x4ad4294917f0dbe12ec3e791dd2162196c03f85b522ea126413c952c8cb74d4c18f4561a4d641b410b821525aa48a4372830906164e0421593b5226245fc1ca833906ae41fc01d865b21620a2c2c5826b22c2087c026848d2982158232dc04b0442158432d95211075555e226887d100d5546aa88684aaab020ca5c517780f216d2855d0ab22ed554e041955180fe16d2a4bc07f292d553e09e801104bd553614a831ea62314e40c985cca4d749ac96a9310aa97128424053758dbe4dd2aa4c7230e62156a988c4d309ae54cc358804308b6115c3e495410e461cc42ad942102e606b416482c7051e20f498855438dc2103c3e7526ba5aa48a4077926b0dbe4a9c3e787230e621cbcaa1840f043a05ecaa3c1730ab555162549174aa8712ec8fd841103ce143c93384d4903f21f440f554182f616d2a9ac1632a0d49ae07786e50a52128c93593510f9d49ae07786e50a520204254849d09564bb4a9b92d5081e078ca9590db06120e6c8bf91751fde4584935856717a14d4635384d4a5ab1b9497b87750f9a4d44a9a92ed01de078c294849d25a954fe67d953d90fe10c2983d16d0dd245fa32dc03b0cb6194c9835351a0da4d44a9dd16d0bf645eaa9cc17d07354d4697b86e52a6e4d448365537810601ec2945351a6a2084c97b86e5061a0c24a9b8529093a12a42ca94bd270154dea9c953701123b7aa9cc0eb1ea154de058880b0ffe029c76f5351a6a24bdc37295352a56436aa9acfaf2a671a9c2695531820e43e2922c6b7248954be24687f48a33085c10a916d21621464a96c04b24323b7aa95c0f10a5254a6041831eaa4f1adc3a683cd26d5549609d94af1fd1548e2a4854f0e8154864228260aa3f2064406410d821a1d02a8ec0f5022d546e40c8856aa3308a412755178b0216d2a8ac6270d0d2016031806100ca08e4421881d100a544e08c800b014553de0318061001a0044a7b55118b02053aa87c81b1006029aa86c8010145542ea4d8116aa13088411d550781ee045aa82c4f10b1a11eaa81c9232a03208ca7fd32d022d53f6422883aa9f7210c40e54f98976134aa78c08929e153de08b949b014553d608c94a9027d53ce04480b4a9e302cca77c80b0ffe028aa76c7150e3a53ae91d94e9a3520e8aa73c2c705925396147824ea48b49143cd54e386460e0c1a254e18baa510aa6fc0ed23c153760e18159298a03e44068825027d536e473877ea9b322e449354d78ec6168c2b654d58d1248eaa69c7650ec631eaa68c7f91239533e1959180a99b4d0430e54cb8e320e8aa64c0f90279531e0ba83590739531604880b2a98705d41b454c190861fcaa5fc07b00f20e72a5ec16f0735494e3b3927124a62482a5dc2a105bd52e6040839aa4cf126c93354b78ece49c49dc94b591ce250aa59c221047107563b883eb0276075426e8572a9630c1417e54af82da0542797c0e71e5d52b607380cca9570464a54d32d1045529e366923aa94b072478354a390c20d1aa48c3eb29215286159945ca93f09fc90a549d8e8a1e7aa4dc8031035526619283c70749525e03c831ea92b0acc1e1548fa42a523aa49c75f0f69524609d8771290d523e46185aea8fb060ca3e5315a62a028aa46c1070299522e38b94898d2e16eaa43c383290b0c8c1bd5483855a0f4c1dd548183060f94a3d547f82760deaa3ec3c907ca4f7aa3dc3c9231951e63ad8740a4231b3490854778466187aa3ac6db0eee11e43235473895a1a1aa38c40511d551be1918914a8db1a7c1d5546b8d723342a34c3cb12551d563aa87a6a8cf1d8448a5441a8820ea2a32c2a9058d518e15482fea8c3036c053545f8dc2102c3e853f787a20cb49fb83bca8bb0f445d043bd87a20ef2a2dc32d272e2e82a2cc12b24111a561e68694a8af12cc36784eaa8ab0e2c3c05453a4ea1aca34dc69b0b7551463b787651ab1513e3b587651acd51361268360a897093431554498ede511e12e936f25a74b4c1bc43bd865a0ef2a22c3f719c9510e46f87b4a8831a7c2df543f8eb604ac2ae543d8ca219228dac757236950ee3a6879ea873239c3c05437815e1b3c16f54358ff224baa19c7f5101950c619592b8a85f0974851542d8d620b1aa15c13b0ee24aaaa14c4b3015e1b3c273542786560e929efd1d507494d360b88150a00f218c3904bfd897617ba597c28b04d9045608a92b319024d343a98115165e326c10993df23460f6c5fe8395071e401c0d49040a84b0f6c8d1542380fa0872a10c75b0256156aa0fc69f0b85507629b8592a83714dc2ad541982f20e6aa0bc4510aad505609581b8a8271fac4935411865a0d92a07c3f323c94ede1e993b6a81b090ca05c2ab059150267f381c31e8d50161268630a7df1a3c3cd5373833a461a508c4bf09a504569f78a1126e604543df87532809501e0ce91b0a80b1d0c3938793193a12fc3ab875b116a322c5fe81810d72067462c83cb064a4dac4978cfb07520a743594a119422500e8e28c9ca803239c43a53ff8abe05ec25285b494234dcc08a879714221f6a9fec2ad07754fee196874094231e4c50a8a110f761efc25f8539116a06740cd8197249e1d049ea8337045e1aca9fcc79f258a18029fbc3c1056610629fac7970fbd4fce24b8285115b22b428d53f18ebe1d148c45373a6e64fba965c12725954fbe3ee8114a7db25043f4879aa7cb) (q (ReplayFast.packedGroup 6 0x1a4181831eac3b0144083924f031e052ab0dc2131621586616494e5058d1eb639387acac2f0cf40b08118ac1b055c710c0f502793846b068e211c214806900826aac2b206c08b561380820b22b08c0db2c1f022c05154e58c1e1854a7254c3872a530c1cd560d84fe09e470455138fea1fc4400932d2a25582e07482ed063d0d6e1ad944aabf7127cafd56098102020c1ce560781a64852a25c60f0c2a512ab02ccfb10b9580e0ac813eac0322444134e71809a01246ea4e6b8e5e1cec30886130b32165c278847c9cd339a42fe85fb1ce139a673585f91cd157fe30786150526093aafec52d0b7957ee30886130af211faafcd1a7074557de18d82990e0957d67088dc3067e38faaf9c5eb0bd212a48bb8528abe325048d383a4abdf21143f3544b8522093a55ec74f0c360d1250ccdf31bda0cfc6d749ed9c0a39142168e3091870c54382489b8c1e1844040807f0d0119c63e98fb48c8b12ac37f862f81e214a22c8c3dd0ea2462a2c5c19b032e00ca171c6bf0ebe48ea02dc759289501660248ef91b4e36a40258f19009a3d042c586451432042402c95111e91016631786170b22012c78c93811e56369c6d4804d1e82162c3228a19021219047a9863300b601643bd86711136230caf882e3029d18be2c8804b1e324e047958da71b5201347a0858b0c8a286408486411ea60dac78b8abd1e9218bc3bd89ed067e0cec7728f330a9a0f4c3a09257845a0cda55ec04b1e32369c6d4804d1e82162c3228a190212544250cc04d1e82012c78c858b0c823d4c32285911b52369c395875727020dac7958f172bde3d24a9185531e7a495c772462f9ea63cf478b862f1579162e0258f19009a3d046d48da7143209ac016822d2be616242c5814eabe701347a0804b1e322864135802d2a223d248ef8f170b221d5c9c08f2b2bde3d4c2508682abdf1d5c55e877b1e7a27b42aa833f1dc954460b89510943301347a0808300fe28647a4858108fe00bc0a74a1980963c641458f2b051a3d4c2c8877b13da0e0c50c4591809a3d042c8858d1ea1164617195ef0eb6012c78c804d1e8236a46d3859085c705b40b88f1305c63d22af8c04d1e82015c02d85630b0216bc7a455ef825601347a0849f093602043ad855d0a6e14f40a74abd8ef6186c55e55ed9122230a92bc33f0c36276a2c8c14f005e0424322847e8b1316242c887408c873c7c2168f2a8b17020403f858a89f70a2c13542e380963c640268f411b52369c2fe8f451ea2127427895050b1a13ec240802f00621904321814f00fe01e413391ef0e0a0b8c92b54d78a5a535aaf5c333056e0eeaaf4c64f264e191aaf3c63105264722af2c4530c6155e63a39578abc703c426855e181ce4efa92bc6f90d651a36028804f04150ae60d1868d03460ae41e1468d8e7e495a15cc6b1056e0ae434655df8a5a170aa1cc3ed11d60e2ca1c8942abbb1dac91d5569aad22472aedc1f70be55766308877728f1575e4078832a8f314dca3c55d5a7d61d8c2d184290f01574e3b4852d2b9d57469ee87b0ab9b14b4ae655cf8baa46228dfc60b237d171e39f85c723060f0aae6c5d52b971e6c90f9282ab931d8c2ea85a32b8f1e6c95f877cab8b0c8c3b887f8ab87487c2dd52f58a2a12cc36086b70baa1e6c49b892f1272229446387eb09ce4bd42df55c18c721df422e859f0b2543e623c94752b66167432790f9051a00b413355bf8bb61f42adec45d0a221412979c6c10c16196497955bb82de0542adcc8e1125d56de49b88f90dd556d62cf8596a4af174c2659256ab6711e43bb8592ab631fa49b555af8cc61df2ad6c44b0c3956ae4a188e70ef956a68c992c0aaef55dc3be52ad8efa4ab431c55a7a4761a641d155a58efe568e4738906a6bf0e3c9af55a18eee191aacfc6630dd9567633a86d10e05566ea5a923aa00f538c1919006ab330c8c3fc55978baa4a0c46789390f4156560c19498ab2711a4454559191de10baac7c6511a3156361128266ab170a641cd558988a21122ac3c405237955aeab5894486bf116c318835f0abd56161af8558ab070934161558191ca2412abfd4db128555f6331861f2aee1dfa5f1c45b17c615642af84ad2af714dc2da55798cc61872abbc8e5123d51de4749476aaeb05ecab9c0ef043955c6198811f06c955be29c9420aadb04ac1b0556b91f21bb2ab4d1930f61559e3a683cb26d5490692087b0aacb067445a55638c6a45f2ab0c45b0abd557e0ce955d8a7e46c2a2dc79528b5556e92086eaaab34dbc12e88f510da0dfaaa2c1c929e1227616d825e8217053c084c10b02121d02409c89d10254c1e98387e6aa5b03d408c552186660adc1e0481f890e10ec08b881f0899530631a8260a76b1d5c122862aa70305bc1458398a60f2084422813d04be06ec16680c6a5ab036c01b804901ea1fda935c6b109a5143644e882a8a0f141c28651dd8db21f4242dc7f31077216c187456187e20f8c1f48c5e8a3349ac2b080810106146486d839b2701196e2fe91748a331584041808100fa49ac836821325aa1b9418f86e12a860e6c3e7815122220b9c7f790b106e609dc5938b310a32168caa24561a4d641b496a92290dca15848b685fd22ea55442da917f260e01fc03c817d21b60c7c88886e1050a1f3c17385188ac349ac8368217042a3a0c96a92290f221b942b090db01e2) (ReplayFast.packedGroup 6 0x1064209971f83225c7619693b6a59f4dac96692ceae3755ac3af84272e33198cabfd57f05c555ae35f86b505c6198cab5571787060f8486f571587920a849b692cd258d4b4e12e92d32e2719549b7571187924dac4978cfb07ce1dac963869927b94f1e4978699278d484e0c187b70f6a1a6434b871724255c3e250847aae1b1d3c33196fcad571b3405796ab24755696ad286eca7bb4f7491d570baace4b34a3456fd870a1d943bf4131809204c231ec60b0c7903ee29a80faaa4b06eca92521b8e7e486a9f6c6b727d95b7e35b96fc917f058c45f564d890e5932b0fc06d2c3d50e63af9438a5e71db49794be38eae2f8a9cbc795272d21ee3b5887aab230f1cac8475587ae1d52af6c48b2bd95aee24c96dead1b1adcb5d5177839245dab20c0d92d19551606c9544aab30244b2052d581a655123acc15925a90d7e3ac835eaaa312b4aa854ed8ede5562349c69329d94f6e3ab93daae0b1b64b8255dd8d7e5772b6cc1612db15b4e25696d2a61f0144987569181b25a42b21c0d92c85592624d9648ac570574b15562581d25892b84c15f022d53c606994f0a98309e4a6053b98ec24ee22aac2930aa95b8614996e0ae0f13048ac551585265452b17c7752c5d52ce13994b2aaf31ad4abc53c183ea4f028dfc6c7237d541624e9504a9e7034ca7949338ece24ca509c7571425248e0ab892292431d9c490491b8eea246a48cc28912312406369890091ef1e3447b558d850e563202cc04700b147763b991dca80b1d64a0253d789364f5a78ec2251e3918fe24d863e90f70fe443d922cae0b1dccaf45703878e0c24ac8570183863c9a9b0c3cd06124d84a9353eda7da5772b66c3312d995bfe92a92eb032a0f02b7ed3dd2bb94d7e1c5877ea5e31d249af44538c1e12fc2a384d50d66065c0cd845325e156461f195912c655bee18a9464adf30f743e987aaadef4b5c49d879eabcb086c10c8084a78f33ec1d1467b8cf64f1a3aac759049a0b24af282af055600cc198811f06d10f661ec875491fb16fc47e923aadeb1a2434894eaade7327467183f517d54be614a92f8ade30a5c34355ed82ba10ec2b3844f2bda16bab77c91310ce0de2b76c49501ca1f9ab02c3c72c095a1e24e84f10901155625396868a9b15342aa8740add71ddc32656e9809205743fa550984f2186ca8456298daa0c7a373c0e9019658a437356e781d613dcb72c1f5271d5b8e3718508adc3189c12756df850a5b760b487f4adb700f444787f500121132a7bc6a90d62143a402d4f710095b6619f811cadaf0b4cb1156d5a73e19f2032c1bf2c45018e35482c280c3018c0308064ada71bec34356d19032541a8e1c2972385027604e809b0d655b3e3ab862aad9b0cbc0194c3d8daa30f2b02c3252c6658141a3530f82da4c3a818c77520614fee3ca93faad971b8420787caad930f341c7936d257e4ee2b63c32f066249d2b62d3b723f65b0e0cc8195249d5b0625d8ffd05ca5afe074879cad7b490c37756bb86121bb2a7fc6130c221cec3978593093a11f28bbd63f01f253fa180c07d22ed0be618086a905f15ae636182dead6f25243db56b59282469ca1356b38b9e174429f85f4ad6324dc4748620ad575aac0e956af81ce4e3ab56c53f0bb6172aac3d4712b0e5aae41c8946ad531adcab35159855e027a49fc2a1127d3d1e7a3916509ba4562b53c6d10c8d5a962e881df0b955a8e234865511515a8641688149c4303d4710551d82ae5472b4fc58d02995a763ff960ead3701fc03d821cad33210411c410f901a588a086c10f02195a5e04480d301455a56110825ead2710ec243844cad230244b21568f8ffe5842b46c1cd2c855a2e24e84f308f5555eaab967aad13011c3fb551782e2545aa7fd1c1027922fe2d794ff117d5a1e3138682ad0b05f4b2a5683895a16d2b40d1c9049d18963ad8624acfb05ecb3e567f81ea055c2b19502acfb039c0f4821cacf7037c051567983b2052ab3bc0df2c1d59d63ba85e52c6959ce14c8084ace314e42e8566f82f659b6073821caa0305ec10e4e2182ae5404710566b83b25232b34c17b2ca5599e0ef821caccb022406980b2acc705ec077966183760872b2fc7c30fb159760b885b4acb705f48fc5659893e11eab2bc5390b9926464c8898f0109595614c839caca712a42da552f809a54bab28c01900420212b27c229066d0d7600b801f01090d361ae834d0e8158e60f896388c7b244c476863cac9b013421d91ea80cb0194a7b823b107e2104400881b0146002c08b564b85321a0ab24c43d24ce11ec36d8648ac8f057ca8356398afa58e2b22c2db0161590e26e80b2ac83072416980b0ac7f0724a6247f780721fdab1ec03902c612543fb563b83e64efab1cc171291958de29b859ca62b123c06c8089262a146a277c4ef09f21aca44bc487087611ac226888d112d58d636f87d0ac670f1c1f1892aac631d149b5562f8bca517a97bc5e525ed58b63b583ed07064bec91d42e585ca0bc4359562b8ace04faa8ac4a72a291896312836aa93f00ec0ae80490932527aa11c17b2846550211ec273044208f29e0c501271d03ee07c80fb27821702b14c09705ca032ab13c49b0a024f5a8e1c0f12385589617482690052032ab11c0910161389eb118e27085a38d2b11c42908563892b10c095249d537606a94dcac331ab4b0c561f809e))) (q (ReplayFast.packedGroup 6 0x1824a1a93e4a947528c49a585b87f20cac2e8818130b61ed2031c29100c657dac33c25d10ea21a41bc53e38dd64f8c271469b926a24bc48a88c70d3518f6363863c8fc31f84b76531991ee4c649b7586585f20a349d45863adce134ac30c16f029d4fb635f93ecaa63064ca98585fa3be0beac2ec2a92b0555de33195772af1616e8d483aaaa631ddc23c95b32a621672c2cc25d0c75615e1c2910c8573178c15c58558cb218e2c29c75f255161461928348a9d70ff436682a129d5613e35882feb09b56fc35396acb09719d438257a189665e82a6ad4d50f35569e8c98cfb2b4d174e0cd84cb0ba5612636587b0b08f1aa416356f787965bdac22c325286a559aa33d467126958961449624b0870fecb85584181ce0322c1fc19d276d5b5e06b96d6b07b08a43a0583583262f3ac04d8092ffe064cc1a583b87ce4692c1cd6ad0d4e5ffac1bd12b22661dec87258358d4e60b2c19c7750e816026c0491f72ffd173e26285ceb0631f4c3d245cf8bc2173a5e7c5dd179d609e81590ec86a30d443a047cd8f9a609c3e8582fa32a49c2c16c53f0bb6174ac15c041007e0da2c14c6e12b7d56d6a2a812d2b6956fe3ba95beb04f1b4c3ef414d82d60532c12c37b025a165ac11c3f1294d60860d48208b03f19d4a3a581d818a0be2349c7890d25606eb7a9710b033247cbd5c78d234e5eaac0bc0c51ff9605635f86b727b91c863c986d723e51a7643a869c8d271a4c390891525ae1a764a195a68d271a7434958138a4e47e2b7bd6f71255604636b929ab01f1b5c9a9577d8c1612ccbbe56c1ad824dc2c06c7910dc24a6ac05c4bf2d5960263ba85db0f9954a603e9528b00f1e4437091f2a54f177c95358058bd21f32c01c3d50f5560060ce9182afff176c7d757abaf56244aacac3e52b2949e63ba85e924f15ff61eb96faaff7178c98857f98086135294cc6d30bd6147c94c53a5865a0f449d257f79e6e3f540e19054a4b3147c92c57f58a3e53e2bf9c3d7065a0ab4b6282c904865bfabf7c38b07c25fbca2a57f184021f0c10157ef9252221c21857eda66e04fabf5c40f0bd658d2bf4d7e72f015cf6b9e95e8afcf5004a2a57e58302044cbf1c20d03615f7ebef9454afc35d9c26a57dfab3224729d2c40b274956663b29598afbb2194ba954d18f1a0cac3b294d128a95f6e36c8646ae7f0c24b9f57d987c60f1c1c7953f2c655f0e3ba86e12f855f5e47c88dcafab17a43e857d38bd64772be6c3092f995f464739454af9f0e3cb8157c38bd25f0abe6c6c30ddd5f2e02180410c61164e3ba8592af93084c1f58430af8f103456457c58dc25f0e20787d0a8ab1d94a2a57c187162fcabdfd70107d61f0c81b8f2303863f02bdec2a92e6e089416254678c16519abddc0151035533e1e483e1299d5ee6431893aaf6f1b5c20c57b583221062925c46724955ece0c883bcaf630f243c383e106561dc43458d4526d55ebe67d97aaaf5b5b343a057ab8d3a1c741d157a9a9c65e9e217922f846648ba85cd02d21715e9601f81b0a7670cb49d957a3892e1fd2a3fc77128fd0efe20483be90b30c3c42c8826af431b3c484578da98a0594bc6579f87060d1abcec05300aa193abcdc6b10589212612f8849104d52ee18486c32f0a52ec0df8432ae9f1af4ba754cf8eca533abccc19d2e3943261f79436a05b40b48645797844a09a231dc6bd0cb21d8431d57958a22134abc9c421085a4152bc8c6590ec21dfabc7cbab175a51d45d9578d892e50cabc5c6c10dd95e260c0820d03655e1e2629296a05b108c816578587c60a841d3578387ae49ac163578187c2509abbfc015104d5df636388faaef704ec5bf57798d2257e2bbbc5c12eeb1a7c1d357738dc6131435952f1878e4bc2825c427085a412abb8c6b50cc61baabb7d5810dd55db614e92c6ae2f0f1cb8b543d90a223e416e86ed04a250f2bb5c6591a915c8e1979722aed31b643b98648a75711a49d591beae470aacb9157678d620b22bb2d53f284d5d8e02082caaec3069408281b8aebf0944324559f8d6a567abacd759168a0f8c585575d805e0692badc10d03495d661f283ef1771528620494a0a8df1d94a375757815e3c9abaacb7706122c2ab80d70120815d4e1289358ae035c047e34729879e1ca2ba8c07b00f20e6aba7c6590dd91fee3fd8c49070632823fdc38b0ff55d366b2974b9a9e19546ad57498cc6357aba3c7310ba552562059494aafb1ad4abe57458d4e133aba1c29507355d064438928ae7f1b0c376462b8ca208cc315573bae76312c1c18ca2ae7b015423b8032a07b194c6b148e191c2240a815d03d0842108c81550b78cb2352a81ed0b7084a40f2b9dc38f0716300ab9cc051009e082294ed29d0d62173ab9bc2fb20420c0aaf3d5e70d0a47223fdc38f180118f63b8860b08d218f43fd8375117215ca94bc6e3252d5cd6159840907851166924852d08b22502b99c7472e4a5004a13556b91f6240aa3bc6630e8e1ad4ab582e3060a2514a3b82c2ae630de416e885110d50ed615583b4ae5f0c24ab540bd817a141a0a6c10302995cb633185caae571dac8c98cfb24761a649635729a6da24bc67d91930e961ae49e983a70e321a6491d57278d721d2c30f57258cc64d7ab46c75f0e8a220443f87e9232653549b545cb8d865a322a2c5450992172a9afc76526bd5c8e1218230ae43) (q (ReplayFast.packedGroup 6 0xd346b183e1071614dc57c8af50eca0cac1cf82a92fca35a436b83152ffa632c38282c5072a627429285270526105404281270b660864c5357e5af22247c49491a710be221cc688c4d078e52641a397e50861634657c8af50eb61d54c3b8d56b19f19d468c58cd86561e348d389130b725e02c3bc12b2842157c2cf9876b18f631c3ec58cb8dae0c5415482c509ae155438358c7b18e1f72c64c5f90861631e1ee96fab18b057c3fb58c38caa3542c33c3c52345511e195986726c546a602d83d70ca219d46b1944723522fc2bedc7732fb56306115826eb17f496c48558bd80ea010401f807307360d82c5dc6633155114ebb1879308a562e633a862cb16f031469958b58d6a568e33195af2b4662aac59c8d90bfd62be9669362b1571b0428a86ea914f1af43754853914e214ab89d3e52b725c4ac4fc7ed05c1623e084814ab1172dcc32c8b7693f31d94025804913f20e141be585d8fb22dfc20a98aaa9eb03d4a7a585b85420e8abb8c19303695a6636085152ee14f461e493d10f3d51de3bb988a869b0d34972544d862a1c1a8d4c31530b90d361a691a923161d4c1a653678ca214443834a8f878e0d121a6c34d0792623a2ebc12b28990d361fc832b12824d9c2eb834d23522a3c296946d030204ac0db4a8f92862a4454794770e8e1d5468a54778eb604ac473876506561e349af94550ca2167c02d8d150c122454295855aa8db469c92d946ca6cf175c1a6838b072a16dc1fc87af073e1f64888989d1c8e39142f693830825234ec4184128baf158c4a1886907f21ebc3b2832b0fb2175c095838b06f6234c87a8f852ea2547440a8821124606ec10991e120b1234e4a1886907f20cac3b2838b06f209442eb87af0a6e46a41cf841311a646c62cf942091a70e2c4a188e70eca1e0c32898830ca20aa402d97fd28ed175e3d787d9069a16dc4a1886907f21d94195839f072a627420a8413059a0e2c1bd91110bce07dc0f5900b208a085cc4f434d9286239c1fc87af0eca0e7c3ec85d7082662741a688d31a220e2c2d1936691a70fe43d787d9073e104cc4e853902561d6cab7855f094a16d40be989a869b0fe43d787d9073e175c209989d0672396472b894310d21d9419598af17ba0e2c1bd837921ea094c12e82570a6e04ac69b8f850eee54741a6881b2d3241ea2ebc7af0fb2250c47391a90eca175c8d88d110716168c46993678f021e0c3a3865100b634ba8d8d1b10f1a0cac4a187470eca182448a852b11ce46a41fc87af073e62cc9b384bf30b562ce3ec8395313a10540c9965703d60e2ca2a910d315b17e482251b18f5e1f641fc839f0a7246c49ed8193082a62b22ebc7af0fb2250c47385d70e8e62bcb92935f1a761944461c6d7118562be1fc839f0f5e1f64c1a8415229a6274c57956e8baf1ebc3ec8949110e250c473894511f246a41fc87650bae34bc1c588d330ba016c18283150ca210d469d87830bfa1afc37848d3872a30c41e390e48baf1ebc3ec83f9073e14fc25f91b1271a60d420a914b0bae618c4698f3b100662c6b4b8eceb15b62b45b658af82563e142b1857d1fb603d4a8e8157102a208409f98ad871662ae10990f520b25daeba891e0a6cf1d1c9b3574b8a2a1bbaa3bd74b28ee5daac54c7930c221b748f9577f84b65dfac2dc69130b54d9e3ad812b0c1225144a188e911ce245429594210abe167c2259366ab5b1c1c26786512b59535648f891d0fd2464ca6a58a7828e05fa9f0c7571a32116c32893e10aad4d9e310878104664d9aa29c6d528a50dfe025804906fd04a63ad85570ab6115c094546da8da170ac52c2252dc1628e2f395b2adfb1d24b7e58a1aaf256bc225859f0aad56be3a395aeb133239c34e54b1894a157a47ec18103690eae1d586990d3e23f2916cb6502763442094c129010946a61fc83c507ba623cc4c838b2e5621fcbe491a907ae2c7a8d4c3dd078a1d9419594eb311e6264c5083f907165cac43f842f060a1a74434837904a252c4c46829d25ca46a491658a187ae2e4ac46c6e3311952c61ee83c507160fe4b95887f0862085c19587650d3a21a41bd94b10f5e1f64a7592e51282469ca13989f07ae0e52c4fc0f9037643d488885ed03fe158c79596032382588aa58c3dd0f5e1f641fc839f296210541eb989d872a626e1c590f4a96362641ee87af0fb20f141fc832b0eca1a74434988f29d60f5c0c9839517260e2cb9590f50a720aa41bc887f22221744128842f03fe1a9ca585899878a0fe419587650d3a239c434886129d60e143a496fd068e0d141bd837904f2210c40e951c90870884421521389321fd2906d20d2352484ac4bc38b06f5625615486d7062a0beac49c6970b85624636b82fcaf775eeca8e588f8eca1d14c0d588d818a0bf2421c84b108609849dc823ab11711e42ce4c1d8d963072c44c6cb247562063669880b0370cac1fc981ab10f0aa417e58858d4e1c12c41c7770dba1922c40c6cb178961fe368864ab0fb19dc3bb86d108e6191a49fc6cd127d61ee22e84e2b0f32cdca3a8b3e82d705ac0a75877889655daa42c385290961d6b7a93dcb0e70a84c3755a18dba5682c38c6d10eee19d432357478bbe1314ba392a6b0df0e8c96687a2b0971b44c25586d8d4e0bf2229d84708a55b7e35f96deaebf1b643b9975eb0d71adc3cd5869aa6613542518528a86b) (ReplayFast.packedGroup 6 0x333a487c79b0baa4acc662462b8716243c443862a86bf5f0c66c83df0bd214641af87deaf771c443cd4bcf897e60b2472c5d5179e33121afccd917660c2462b8cdb06be0e2c440862bb0ce10ba1afc38b0eca239429b875323460f14217888311ce6284667835f0c563032a02d40518195e26bc48cd90d7e1b0c66f97c317655e26344978917661b343678cdf195a17a43ba96750ce2336c62b8cdd0e8a5eac8db8cc50baa1e6c49a88e728aa167cbdac5370b2e07e47fe57ab83e63ff2bc4d7c319be1b2c65685e7302d1b1636286cb195a1afc66c86cd17661ebc2b185b70d7612ec28f978924ce133abc4c5050a1203142f8554f904a211caa7577b811202c2b14c0e92d7e58a40665753894a010c02780e925f10efe1e983be8c571d2443088e729c618acb7e5733884a43d2b7fc5d5221956160c89734ab07116c26b554d8a3e133aa41d2b30c1e4f6c9078a12a8df6004c4e5411802a20cc0c443bf856606441df51a9ae6a1cf497598109eef0ab41e982c908b60914b7f84d49a2f1d6c1b44c47a9065ed49db4a9387a204ac4fcc75b2821215e28f86d50e05210e29692828faf5c9c9a093e48f5313fc22d958486ff044c2af410191f221da000c1010e8a1e5c1cf800108260cac3b283e107160f2469898d310ce220448f837f06f60de4218842f26be05640708275093205bc3eb87a907291f5e3ec90f48f530f241f083d702563dda0b7c0f50fed04061a6832b0eca0f841c5816f0e921d1c08091c5188e3132080c38b07c20e7c0008413069a04020b7c34d00020e7c20983e1071605bc0808765238a2fc49b1944710ea33ec6b188e710fe1b449af842f0ca20c142d4c7d90e0904068e2810082df16a41e383c507160f841cf800108260d341958765238a313409591a91aae210c3ec90f51f0a617403181bb073605540b794f51fb516a61e2838b07c20e7c0008413069a1ea4080cbf10fae35a487a83092ea2553486540018b521d1408086e5059a0d34195839f0eca0f841c583c931a62a4c69888671102247c1bd8379085e4d7c1288275093227e4218815901c20c3c42d8857000227d441298951a2e10542b281bb027d34c61e498d09a2f0f241f0874506561e343b2868b26d624d449797af28dd2a4e3a283c931a6167c37282cd069a55bcbc48a931a2e5ec429698a71a61345ec538d1695271d141e498d307160f841a6832b0f1a1d94304936d126a24ec43488e7122a221c1bf837b06f24d7c218842f02b2159413a849901c22a4c42d53ad8b3e47b629b942095e70aa418a83d72b0516a61a685a915e61d2457bd1c518992bce2d481010dca0b341a691ed238a34a45798af7189a5ccc29785312ea60f1c1c583e106561d949d657538b4634a2b99c3c707160f8419587652f56219c440891f06f60de4218842f28aa056413a80e10b4e216ab92c5a328a955f62d197d0a75b5154bf4891f123a469c42f8865258e0d1c9ac837b0126088cbdd4c47a352355a421c38b07c20d341958765108614ac2968d432ade167ca2a84bf123a174443281932ef60dea421c6090b4653422d4d7fd0203311c2d488430f2e0e7c3eb834d07160f241ca8e430e8a0cac3c6876507c2634c87a841503764eb435b936b27a624d449d886911ce245444389f906f64d7c0808431085e15940ae866d0cde580c1868a93266d4eb61a685a31a45210e2d487970fae311c4214e4d8a5a5ec2421c3c931a60e2c1f08745069a0cac3c6876505520f5c7268843275a1adc9b5893510d2239c48a837b0efe1594328805b1a2d4eb69d68d5090870f24c69838b07c21d141a6832b0f1a1d949b6893510d2239c48a837b2e4a159469145a9869a5d4c1c58395188e0b34abe91c50fae34a46268af315ee35a46ab8e430b5214acb9945a987c21d241e3832b0f1a1d9448994d1200e5bbc440891f0b4e16a41398843085e0c343f95733878e43943ab87491c860d348e2878d2e665f7c29691af1a855fbe28a9102ae6744342cf98830ab555f61a697530716311c195878d0eca18243a391c51a5231345798af71ad25c3448f89130a5e14c4b86891d10ca247c42f91a70eca1d1cabe823506560f841e3973307460d1c1bd80932f755d4e3ad834d06561e343b282a9238a35a49d68d570c121d1cb92891f122614acc3b4c47b18e5fbc62387970fae0e541a6838b079214dc1cf83e131a643d420a983521ca4434ba99883835a62b2ba9d10d0b3e156c3ab85d51a61311e1a683c907161d143b2936d126a21a4473877f277219443318d5d3106311c1f09752b1a71d14a2a891f31a3469c3f492c70d224daac66c12b0eb663342ad57efb18e5e2629b83d70e8a0f24095875b0ab6167cbf497892fdd63362cf9454b1974afc9b658c7869a47b43a487470fba4b846268d57314f0aa49d6520d87fe4832031c31b00c55df63c5977cb0231e54c0842b9881a0ae28f9c79323e55dce3c99772a3e31e4c8f8572f87e25cbab20c0912c81556606b9558b00b1dd4c0257878bc25e1ac4ec3d5033a0f04395918aa60f012c98353d58e564f52c25d1c50fb14eb61eb93acafcb01ec34351edb18e5f941a692e107c20e2c29b839f055262a46a198a71ad20c54bfe984b058a0e54c4e836b30ba47b40ff9110b14f0d341c5876531a231341ca83c7221a390cc66891f2e4a4f846ab57e5a5c2))))) (q (q (q (ReplayFast.packedGroup 6 0x48a2c63c6d3082256fac56c7613169629e3698702a8fb060ca3e58a187ae0b2ac4ec3c931a5626e94497c8b1071f7c97b587b837a10c28e9c71f0b852f960c184b323a620d492d91a70b861c7c5f258778ec611a436392acb0cf4154c2ed06b0f8641a264ac763192957a636895e8ab831d84ae0581bb036180a83ac38b20e95abe0ed96aeb0634afcb18582d87920e9ac12c0cd1e1d606e96293e492431954490581799960d3464252ad8caa4ab2c00c6bf0ebe24dc49a892f11f2239c8c986ed0efe10841714ccf91f2333abf4c27d2e4d5f46659834d18d94f9e46393e6af6b32741a68ce2ab5f06049fb54b58ebe614ca5a95aeaf130f2419355efabde098abc3c3ed11d55d6e1f394caae531b341f887b6ad1b21543db567387f60e9aa65c7b70f6a1a64a6555c785425e82a3ec5bd0e3e51f2a55c0f502ae52aaadcc65316e1556e1f39728a9c317845ba547b8d7e1eda9d5c76d2755229e32988a6a81f1454be6540b8ed6606aa02c3c9284d4fe625082930d0d4d9649c9480a1f30f243cf4cdd84260f249fc4cdb8db643e2667c4270dd933169b2881498af5a342184c0d8ec21adc32c95c68c771adc31d95b90f352cfe1f6989a94770604a3d4a37880a316a51ac6c10d862f1a487c6590ca6354a3d4c1c71e990c9e51b8a3b064e471466e874d0e9630343aa8cce864f0c9c62b876519b50c9e3d48cc52566501422d8ccf064e243c51a845b199e28ec3d48cc5116a28dc228858b08ae112c0cb819b249e4acc29c8793167e3034ab7812b27aa483ca05936d078a5032a05c6b9126e23a43108233277a0d9a59fc45b199e1ea466282df167e084c1e6936d12721fac66fc605197714445084a3588b6333c51d87a9198a22d451b84510b16112c29c859f2ade156c60681ab2346337435c83cd26da24dc47486210466502a193c2df167e084c3d48cc50eb61d4c6068cdb19ba0e3c1e686b9146a58c466f89350bb6239c1938cbaa80b1ea48d68cc4a4a311448d64cad89ea1aca5d9c6bf2ab64aa251cc09d2eb51ea63d485d5121d28d61f9919529251ea651c8a3505be2cfc1098c5707d6471466e87a9127224ec3f5888725421a542cf8c0d284214dc29e8cbb02a604ec7f587c31fa928e616f8b3f0426337c5d984bb18ae28e4a384bb399be28d416f8b3f042616dc65685f3281e12cc36590691282251c22c87e90fd632ec3d492a10a6e33742cf8753234606b42ad4a39928e1facbca8602946b0b7c59f917b146a337c1f98415229528d616f8b3f042641ac51a85370bca1dd451c86e118ae1f2c5d98fed0afa05b4a10821d181a01ec1c1839322192ece5d98f4d039240640d38edd1f1a4766b4b8cd9a93654725d9c0e705ea47848578373221928e665682df167e2ecc05794ad1e9928d616f8b3f197628d47f6813b18ad28d616f8b3f042652bc83547f98b4645ca3d8c8df24a253843db88cf0e1a1a248ec47a9a7ca333c68c845b2f6a1e6c35b8cd90df6135a362c4570ab118ae26e8fe48c1b12acb3944659ea2070c7f7435f871e1d243bf43278b46466216fd78925c21b1466c87a919b61f7416f8cad0a2a1b04a02835f19761d8c2d188b1113e231cbc481bb147228d43c5852d29ae12cc95584650b86139c07c8091284a5044606860d064e1d243fc42dfaf124b8436287dd19b633643d488b1109a0d7c65d84bb0dbe17ac62b92b3198a535c22e8505316e143c2888bb301521b0c18483e905be18ac34897cc8d8b1ea48c9978906be32ec3a9983119be1da473787b1304632b43628bb30a3e5e1a3d4c35f19761ea42d18cda8f535e248d18753123a0d7c65d97d119be60c466c8cdb0ec656bc8cc8ccf181a3464aa887a8afa35e2448e835f19761da466d9199284a3032bc4ccdd2f12337c1af8cbb2f563314ae997b58e9a1d2c60691b5199d5eae0c988b4af0f5e1c662578999ba315c66d874506be32ec2d1978928aa247c3f4879b19b61d141af8cbb0b46515448f925b2f121a3cbfd890b19895e262ea9405aff63312644c75f0f610d7e1af890fa38a33721afccdb06be337cbc4875f0f6225043f4894311ce1d1429b890f0bba33142ea93e52fd1243e3a2890f0d725fa21afc79706be17a43ba8cdb0f9a1d141ef8c572ff633142ea853711ca4f943cf8ccf079a116ca0248e58eca0e2c49a892f10d2239c46394552506167c38f98248b2714dcc3d859286bf32b42f391c519ba239466c835f19be336c62b876b0d6e1d14487892f23264aa2472d1c519ba315c65685e71912337cb3a8cdb0eca0e2c3a297ab11ca5f4449a88e70f02167cbda57d1a7ca553466757b5995a322466f87750bce5ed4b3a554d8976116caa64c8998ae1dac8e28cdd2f1228dc51d83ed247625043f49835198a32241e68c0d0eaa333c8cfc5d527c932262ea936d199e28dc51d879f0e9a1d54606490d861210ca2c8c17b010a127c254850686bf0d7c66c890d0d6a1adc667859119b924362f487752c6a32b428a87d10d4e5f0c5d997892fa2322466284b32f9a240c486889f0fd6139c27180a908ba14dc103919f0b255f462f497c317661dd4b1a8cad19b60604c0097d119b9600628a980b198a12ccbe68907120a224c473925b0b8614ac38887170ea66284bf4d3e1199d5f462f487752c6a32b428a8cdb2f121d14487893711f21bac32886631a32) (ReplayFast.packedGroup 6 0x2b6e1098ff494771a8451489278daa015402784bb255d21ce3508a2900d601bc2da85e510e61f74940487394961a84514806b00de16d42f28a53124e167cc0f83272582250c473919910e5249e3af876114a61f8419346a194961a843a28749149e21cea1289c88d4301ac03785b514961a842cf91c5149e3464328887314a61d7cad58a6890e7194452587e10bb617a41938a2f12da1d842ea877d28264a82350c4d900d20154029806d00de167c51988730a521a8452789270fa65b4c529987f14960c9c3a3875f14d21954ad549278d424b8452746a194661d2c02a80530b3e1a84529883714961d7c534894311ce1df432886552dd60c9a350ca3310e614443f083270e9601ac037859f149616d43b086550bb61df451789270baa1a82439ca330b3e21cc527874b149628ec49a892f11ce464c5348a530fc20c9c3b0926494d31b2c6444a3b94664f942ea8a11145d21ce4398a530b3e28cc97087e1064e1f4c52198ad149521ce519859f14961d1c435d43913f920de035806f0b691fb632983268fc31b643b9979c85c71d1435b86bf0ebe1f84171841b083a5692171c7e10e8a1adc35f875f05c655fc66789448fc31adc3a298012c611d56bdc83488ae71dac1f693588ae3014402a859c89d729b45348032896b0b943ce44b1880e5aaa1fbc5671fdd0f660bb81030afa053a1a7c42b084a446a15cc34f2bb10966367832b07c21dc412e923111da23d48d387ed10da4d8c91b923283af1ac4bfc4131826233843aa8d3915c22b74a378d650fbe326c0988ce1055a1d5469c819d27660f4cc6c4131a38a1d5469c81311ace35940eb8b7507fe63d44a091a70fd228ec45a41d783ae1d54c1a8d3883af075c8e28d6483af1d5469c853903ae25043f48259078a0f2c621875b2ade04ac2af84a531dd09663aa8d3926da4f6c6a641d783ae04c46b38d1f0eaa34e4c7a8e6f07fe538468041d78eaa4acc69c4131b1ce04c20e8c53f2a6104c63aa8d3902622fa40eb85df2e8e4cf40c081d083af0ae45ba87551a7204c45f486e12ffe347c64d832b07ee34040eb8251257221ac96892311ab24b9c12c81d083af075c054825902622fa437081d105c30aa418141d185722dd43aa8d3902622fa437097ff1a3e326c09d83f70426074441a91a7284e50141e287ab1ac9075e68082b916ea1d5469c813117d21b84bff8d1f193604ec1fb82e10d321a7c12c81d7106e2294275846931523562170c2b916ea1d5469c813117d21b84bff8d1f193604ec19583f710e609660c08755116a34e2098c2b916ea1d5469c82a107f60f6443b88510262176cbff92f724521aec6808d59015e0b8412e8c9a82630f6443a92dd10d221dc452885105722dd41fd82a10eaa34e456f8adb1a3e12c49538d010d9e02bca1b82e104a204c46ac86d90c9e117465d84e8826309d405786cf0eda11a412c813089631dcc64d8d5904ba50c21ecc2b916ea0fec15087551a7222d49708181305a3592098c4e909d6144c28b84b5096204c42b985710a6216943f042b98eaa34e42f195432452326c5f48d5928a20f6415c9633079264021ecc3f504ba1b24195887710ea4b5c42892d110d224ec919936f26b20de43288c43084e0f6402d98f31ac9475e259890b267248c23aad1c50eaa310c6b285d50fbe0f348eb98f9125e24ec4638cfb110e63dc670947d2c662dd45f497752a8563debe398f6b207084cc6d58f796ea084cc6d8c9aa3af359cc7b91d6b1ff1e2cacb871b2f41475e6b398f510aa63e23aac3d70eaa0604b8e8ce103062dd48eb8d650baa0f243ef98f9226224bc463919331ea359cbbac5e90bd6347c4218d00a3af1d540c0971d23ad1d566b2875507be1ca48ebcce107c2326a3aacadd15c2475c670832d276e06540cc924f0baa237cc7a8d672eea16fc467893927ca1d52bbac4af0966340436f91faa3af63fc2ea83c923aa5dd48eb590198860f646b258ff95c22b7435c8754b1cb1b24c7247b38d9a1ecac7ec39521e963666218395079a63623aac7551a9963e6c7c879ea8630fdca18540599360f7c205940519c118f6296863cb1f71b7c28742b995c22b7415c85e319363384aa1936317d163e63a68c430e9646d46a658f787da326ac7ac8eb193563ce9b68d4cb1e3218434e52318eda48c2bd6c75b0f261aac26597ac927b13142ef893caf5f1dbca235263898e030c287518187c6432a3f7c78d26d624dc49797af2b8d1c7630486b924c64db21d4c7ef07511c5638d870f0e2a1c748c058ef825655bcaa081b8ace70a84b3958edac660404b9f57118c22183c34154e98e965c423d9c7b331da1c4ca7458eda4761c343d955dd87f25772c75c6b726d563a6467894711a24b5cbad58e7a38a1f7ac72c3f526c609749aa82dc856f0ccc15b83c2a9870d8c14594c286d31d6c1b4836505225062c71cfd103863ccac49c5bf0b7a1a5c38b923aa493464c463852d31264922918c6c7246163863b395d0a31314b43b49188b1bf12cc2df58ddab1a5b3ac6dc3eb0d2963661c190e4a6c30fa49b058d78dca1f72c6ac71f0e2e1c441e4987587ce4f1eb7a9875278e4daac69c75b008200fc1b356a383224eca9fcc64f27f21922955d2cd30b50db62b692ab08da0db4286813c9f4b414c785cf0b039e3e923f2c6c72d45015e40c87e500ae0462c68c5e90fbe)) (q (ReplayFast.packedGroup 6 0x24dc474972704660b12137ce0f03f20b0c70c86510c2232643078c910e961f5c119826f060a1bf464f86bd24890b0e0fc872723160b0c6524e0f8c2207e464c860f1922383c70ec65519450b0e5118a270585383e0fc8e0f1c331eb46524e0f83f2183c64886b90e96383c1e2936d126e23a430e844b2765383e0fc8a23144e392c6fac3c927e2317a161c5d5255e321a137c6ad058507e613781f91ac2374618a8d5d8c1e184433e8d5c9b37184430a828904d52b5e70c80530d461ab420493011c3107e60d086a30e761ab439e86150c2609bc9c48d9b1c1e37d46e88ad7082a387417e81f3018207e40198121022138763088e1ba3be516a70cc73d2d8937d63d68df49c1f634c4fb4df58ca21f646f1c6a30e0a3572082c03f0c2a184c04a81050065374635186ad05f6310472a4db9830617549ef4d9b83420e0c7228d618f5a1f62137c26f15af0f4c56b426f84de2b5c0d084131c720e0c1eb8b949883184430a828d04d52b5e1378c411c92068471a8d611b362b5c6dc93f095af068456b8e351ac227dc9f84ad78e7a1ab41e08e351ac2184439398d306c60d940cf91df15ad366e70d8e1d1ba2068471a8d610c22185420a81bb03de078c0fc8de31c4e37d46cd80911232035470c80b1101a20fc73a94e52966383a73ac73d0e4e634c94a83649c3b068471a86ad0c2218541b992011c31386e0d083831c69358602880531c3931063078c411ac220f4b554d6198821eb46b08af5189a0f1c9f88cea9ac30f34a5a4d4b8d7a1bb2620c1a10e7a1c9c8c84ad7a5963872137c6110c2a0b341378ad70826386c12e8d61188239241e487ad1ac531063088615059a09bc56b84131c3609740d08e39070631046a583db1ac5352e3088615059a09bc56b84131c36183c12e8d4b2e2a358256bc73d276e184430a82cd04de068456b8e171c3610641d881dd1c3210a46f74ad7859a184485b825d15ae5b0a70ecdd106e638626b0c32704ba2eea563ce011b8236243ac8dd883431eb40d045a99c3a37e20d0c1a129722b1c57c8e751ac2010c25285a89ceb35a43ed903d1d1116a635585a909a52b1ea5c86a3158e39d43ec87029ceb52e4a6d4ac7834239d42528ac7008652e42d494db8fb635766ae8e888b531a8c29392f90b5139d6a5c87d91d1235746b0d4db2b520e6a6aecd610c1e184409898c31ab9399e246848b1ce938766f786351c052b1e27d94b90e5e1a8c39d86ad0c1e18440368051009e01545638ad90d721d2c73395390fb616644938a9514f211a4ae68e1d1cc22ac485b85f5116a07dc1814e679cce3a22b58c2912a71396e35c874b2d624f920d0ce5b034113ee308861509f506860d094b90d465b4cb6487052b525d0aa5ac9f7079252d2b69c17d034252e435196c92e861c12733ce230c6a399ab64c72723161f62b62c19f2e6942de5138ad904ba27020d0c1a10522512c39d9539287d40f63078611207906860d087db2346396e39d87270abe0d661ac8394834352e43078e891cb6384c30d90b71aa1067e0cf81a1249d5aae35682c8a7e31ab439e93f0ac4307dc1e055ab83ce4782586cba907d62c32923c6ad0e7a185430989bf175227041f08bbb248e0f0aad4c73b0e4e05d42ad54b98c220a6430794b90d05359e14c8d66ab4b0e3cac85531878e33aaa70c3cd07923052a6dc6a3052a16a2a5ac6a30d561cf460a89fb2d89528e1ab82c6a91360c43bf547d8ec25b22a37c28d04d1516e35682c4a8a30a241255437835a0d9aa18c27d0502382aa09c6b92e15366e6ca8d990852366aa02c6110c26160423f53f1ad860f029e6c1a7272540f681e8d56a7671aac26a52af8c2a184c957533d864a0f2c1a2533983c6087297ece131c8a0cfc6e352b9851a092a6b0c6111ac14abe2c58816a54f06ac09093929ac342dc33186531ac142de3078611216e3552718c6e91c614a5608193929c4f389c6fa8df3084e37c2940c15f01b61fd490a880110364996051800b2e1148de0839620a38f1954744515d86460de27fac4a90a51359e25597109acb1aa43824d598eb660aca2d4d4d89524bf269cd4db1269347e35b92609a0341ac8b985fd22d5338686c8ccfa29610948354c9b8bf617e48b347a3a9461e8a621c3c90f41303629693f097d345a47a584dd22b92dd63a28c0c90d745b48b084dd1ea11a863508b7514a51a862cf86a1149e509452589c90e9221aa439c53f27191a863508873256628ba5bac6a114752b863ba853f0ae12b7626298fa91af1b7c25d850e90e717543508055009e167c4398a290a0e12ec288850f0bfe1b7c36d88d715ba294a439c5d50d4201542cf84b310e617fc28a8a431476294c365845924c2497451686b9146661c419392c10ece250c4738d19279a292a51dc06b00de1fb42da48738966015402888d911ae496c8c992831216471c2958a2d14a61dd42ce47ed8eea14dc2b846a18b3e1a845148873149e28ec3f68a2e95bf4b0419347ed8baa015402784bb124e290c35b8adf0a1214442ff88dd11b223e492d87e90f361c44a4487ec95bf12ec2ea86df0db613d45298327258225043f493e5252a28ca51dc6a1145201ac0378a3a8fdb249c521805500a6013c28485110dd6194468c864b0fda28ca56ed5a9064d28ee2ec85b490e720dc51d8a4310e628cc3508a290b3e179452994b51495) (q (ReplayFast.packedGroup 6 0x10c39786a31c2608740dd88b7036e07740ef81911bb237043e88e530d4238841fc811e916f01b43078615116e0f5c12748b78e761c9c2ad80ef02f601b426c852907361cf4393836701de05ec10e81bb00da22dc38096690ac637746e392fd1c2b055ca7a4e138e761c9c2ad817b0152010c397873d0e6a4e6405bc0b7043937fe25180ef02f637fc0ec821c9bff01440bd80a900864e4caa081490439360e0d68e1286b7184426c863f1bf213746fd8e011aea5a5c40088190e761c9c1ad8daf0ab606c4a8e96391b950d6e6ba80d3006e128c021860f0c2a15440958dfd09160d6c6e596e904e2093c6f6971104fe380a1adc121024e02a4028961d272502d69d98611016a0d6c6fc863f1c5e13c47004d7f8bee37fa1add3b31c5e0d6c6c094f1037603bc6bf8dd502da08726bfd6971002206496a951d1bca069c6dd435b894603bc054804306b61e9602a872f0e761cf439a8727272604842ad940527310d6e02a8e39016f06343d240b5a766389c1ad80b7016a38ba6bec73b0e4e156a408c1e3244d02d639d872701de02d4a7881bb102254042ad4811816a53c40dd85a981de02e60b9821c816b011c6c5848d017235ec06b8283016a16a40b681d92ae516a66b881a71ade05be0ab816e816b035c25180431ae602d46b881c92c7e203440c88251c2902d66b980910506035c24680ef008e02a4028930f02da4e4c07981031ade1fdc0b08d7d23f20a446bc8d7705a6088405a94c11096204205ccd8b094602a402185a91ae602446c180b900ba02cc4068819104a38546b880512726245c0818d7d02c235ba05cc0ef008602e416694511af218d416d8d7f144235cc6c180a90e5e1cec39e87350c221c9c6c481eb13024b7c0b993988b5316a40ef8d88817302a40218d731b06024405c880d1032209470a8d7100a24e4c0798103022e35ba6c1c0ef039a07246bf8a211ae116a60778e38816f129c05b80d301ae360c2388d7a816f129c2d48801101a5a5c6c180ef08e235ec70b80b5016e02440dd8d731c731cec393821d034e387e0bd855a9c2f0b3416992b91af116a602385a9037653c46c18e1f0df6363270ad51d01f235bcb158e168b531ab470a85a9011202446b981a9058d16a62d4860f094e184405a880b0ffe028c6c180ef043a01fc3414e1f9032183c25386110d024eec13882931afa35dc01d96d9111235bc70bc5511b09385625386ab08e2134a2d4ce2f059a4ae425384710b5200dc6bc82d31af511c6307861108e116a62d480ef059a4ae40238e151136385c14088892a02387a44dc0ef23c116a6077804705a616a437f889b23c2389244dc27711125404714488989165b722d4c0ef113608721adc60f0c2237ec2518d75006e022406980a329e220043fe81bb101202d4166835b257237bc1698df108e31bfc945435b903222240238e03091a0d6c6fe85511b5e54746e584711be6058414287f488e313ec701848d08ba16a423885632b750d6e24680470e761c9c2cf96bb0ab637cc1ad8ded04fe5ba49658dca9c6b09ac70841a182420682717c6ab09a5389e35597949c471f0c2f94e1d86e6280a70dc16d2cd5166602880550b31386607c813e9c2704acb0c4e0f953a175456a4df586ea26526f1c1772ca5374637d867c820b013c082424b85120ba41254dcf8e0254aa6b0c2832a5d3576176963a9a970374b074ca3a65a591a64cc0890145263e07b898e8027530431a801308dd31060f0821c9643037c3f84b0d809609e43f84a2581da28860b6933893db1cf439382c106ca53924c7c15f02311f5e13b837304bd1e960c7924e83f30fb45cb41a1807e4f320cfc6550ca604c208fc11f03f20f7c3eb87a5161a27b40cf8d9b28b5067e0fc83df0d461ab43eb87a5161a0c0c510811f033e068439e83eb04de263c59083c3070648dc6e783751c2d288635186ad009e014c18149ed8d461ab430891df29ca0bea3d2c1f9033e27b43eb83df248e047c3d686a30d5a18441f08c1519d60f343d28e1b05f527b60fc83df0d5a1cf491047d7833e0fa40fc411f833e07e41f4811f03f20f7c9238b0c823f1eb40fc83df0d461ab4308811f23be0bec18a87db1ab91e963078cd70f5a33ac3a586b90c220c9c182831519ca194c35e86ed248663aa08fc1a10e7a1c9c1b398d3033e07e41ef86a30d5a1e940298d9b05fe04141e1811e8f4b068439e872706ce634c0cf81f907be1a8c35682fb0606013c082892d023f047c92780c104df0fac1f08b46833f3584137819f1ba22ea2137c6111932183c64881f9034209bc70e8e3f084238ba137c1f907be1a8c3568c4105f62ea40cfca23144e07e41ef86ad0e7a15841f783c3033e2cd20fcc72704de1e940d081f904de28843eb8e4f13da183c648873d0e4e32946f186511c8a4db449b88e92e4e08cca1b973a944309bc0fc8a23144e1c9c1e287a71bea32923ebc26f1c9e07e470c826f03f2184464c860f19221f5c8e38ca28faf09bc6ae86ff0ca2183c0fc8c910e961ae41608d9b060a288451281a11cae39147098e2326da39b413e8221126e24ec47488870c3a10cc247816501c61fcc425825f059a0b0e1e9841284df18440fc8c990c1e3244707865104de0f143d68ca50d724db449b88f905860c1437e8d4b193d0b0e356860f03f232443d68ca51c1e194413783c526da) (ReplayFast.packedGroup 6 0x93c0948e1109f657d239ac283050a09fc39a8e248ef71aac269824b1af60a0c45b4471841e02dc05a847112323624afd8d8088e302d49d9877b10461aac269820f0c2211c456380f52a3a070c40d96031006158cb4b92671b012b1e9d980b7094a2b1c73094051bb12b1eafd8dd52c7237921adc0b5016e1dec35584d3041e057c01c804d08ba1fc424688b7123227b440088192a3a28640948de71d0258e41ad4a199d063774b1c8de893db02d435584d328c222de30786111b1a37446c5477b841e02d499696470ef6547405b8d731ae258e46c4477b8ffe4cb4932420fa76602dc10785512bf63702107d3b3016e154405a8dbf1b761dec05a824b276602dc2a88db5041e370c6b3842d1b6d20f637d8528841f4ecc05b85511ade00dc05a804d049636d40708283091a22dc6db84fb107a36cc0758d912d2e0b4c40087fd0fea2024107977a916f092c9d980b70aa236d421680b4907b123412593b3016e15446da82831ade02d402680e1041a010c41e8d91009e48640d88159246e36aa41ed3b3016e1544252817d008647e46d986351ade092c6da86a30d5a1844054969705a60bf440089ad108e0214a608291044236c23d6c1c329e111c605b93b30c221eb46c184711bc91eb66ce95fb1b4511c63088d832dce3982125d3b3016e12942a886ab09a611c405a820d008618443d6804f1b06092cba989ed1c2222dcb7392371d0239842468ac68f5b1eb441e88b69233036cb2388c1a936583a45bd3b3016e1544bf180b48f5b1eb49d980b70d56134c07884a50d46368c7418d890e025a5c29488010a1e2064a02951d1bb120f63d693b3016e129435584d308e203c405a80432bf658e441e8d6d1b4a36746c9848d0eb20a1413c8d992cb6365a41ec7ad276602dc25286ab09a611c407880b501aa20f445b969729e2200426c88190a5254743808ddc916f39c46c58d811ae212340b782791b3635e241ec0b501aa057c01c93b3016e129435584d308e2184430a81c3038e35c41ad8ddb1ba65a5c48c87ff161a37323d6d3b3016e154435584d301e2129405a8d6f1b82371c380852909b213dc6c894f1038606fc6d596391b591dee2fd8dbc8e77123490a47358d5a382ca51944a8e5f4704b06472781d23572309d69d0fe1047e07496e4820b03dc3fb40b7816e4ecc25380b50d56134c23881051c5217e47154105a7661aac269873b0e4e156c09081270086047c9d98043016e129c39d87270ab6049ca1095ff0d56134c39a8105016a11c440b86111cd61cbc93386130ef610b471d477b8c222e3c73c473588e2183c3088271286209ec13a86811c1a604c70446139ce2486424585f91cbd04163bd80b4816f4ecc021873b0e4e04142ad8127024202dc08fc6130c2a0144019961d0296053c9c980c303f653fa05bd3b3020a1cec393855b2842183c02186ad0c2a047c05480b7107a4a9ca7340b7816a18449d984a31cd6499c39a872f1ce21dec05b80b501aa184430a969710021fd41388e34823f041439d87270ab6048409380b52766128c3088e6b24ce1cd43bd811f016a036c01b86112766128c73592671ce2184c0218615009e03ac0198085010e09c43d6481781c2036c6bd47ad8e5e1fc43ff80a30ef736142fc8d868e6b399c72e84991cc51cbe0b381591bad047e6cf85f91b41041673480b4816f00ec01b8d76816b4ecc08f81050ef602d405b87350e5d1e9638087de8e6b06b439d94212c311cbe6be80b781ce05ec05b821c86b7376c2468dd4816f05ec027804301ce129404282710aa21aac35686110c2a184c0f081db03d222dc26980331b064de473885290e0239846ec8e811b823624716848d01ba05ba05ac77b020a02d405b93b283430dc471040b783421cbc40b8da700860d6c02a849b016e1e92397c73b0e4e387a1adc72f0f5a0d6a397cda7043a010c397873b0e7a1cd439380b7273207946d148179b4e010c355873b0c2a184c40b96a50b1601ac10e41a180861c9c71781ad034e205c251918b03421e941ad477b9c5e047c094c60f0c223742082c11f016a4ecc39d87271b2a04140948e2f1432156a094c6ab09a6183c08285511bfa129c30886fb1b062e3c2388d750d0237e46f98df104e2013424581690ef5041608281290e02128c075852909ee3802082c1050aa237f46bf8dfa820b380c6fd84971b5e35d406f8129020a05840b18df32ea637f2082c1051bda092c6f782210096380c13f803b00861fc499688c12a0e3782460c24b1bde03a402786150c26025491b80331b9603cc98383751aba37da094d45b020b380c717804f00861cec25180eb020a0a44a25808502fa04a2082cdf3050a18446c18df9091a01346ba81050aa236bc4f681611be21dee06e9218820b35d439d86110e4e37f42ad849902d21dec0828de1116a022c0528801118216bc2b18e0124ce13dc6fc85ef0ace07ec6e5411f816a047c7024a19894611c46ba8df101ba15446b38daf1be6058405388011032047419c95ff143137fe7188e889b4f1aac07784d2823f4ecc08f8e2f01de05ecb34821d1b4e1cbc39d861103d207842ce8d8389e618fa45bc73b0e7a07840ed811086b7184402780531b3a36946d08d970c6a383a08fcda701ce1cec3939547043a07a474140b5a76602d41ad8e2f2766360c39d87270ab637fc25180ef02f6)))) (q (q (ReplayFast.packedGroup 6 0x407c16f90731d8643dc7b98f290f0a08dc023849125010b7e1c7803f006a010c335866905be3dbc75e8f2502be036c023808901410b7e334866b071e00fc020861b157a3d9c78a8e8f0652057cb44401d833e274c4d596332f8e0b7a00cc0410086279431689e5071e0f34369819f00e6006c00e807500ee287400c89d304d22ad43b0897b08fe16d453f85a3211a441a4bdc19f135249e45188a0707c6511a00cc19f135201cc0388019002e031c10e897b07de084c81b87c302965c0250ec19f135201c400b8a3f25ee246c50e4a3f80e601dc2da89cd14fd28760658a61279e25ea4f2c19f13ca25a44d449e580e601dc4f285b5007e010c2ac49e5871e194436989e524f225a45188a072c665004b7e49e58dca067c0398071002e010c063821d13ca2a144bd8213207241147568f050df602bc98a903a93cb01d403b89690d0526e64bf89b912d22b024dcc97f15d60e3c3a4819f13723aa4526963310ea239c4bf93b915a6274c328935f1439274e3b9819f003601d41339000939b168c88449af854263924d2c25d246126763ad91cc92c70c94a75487b933a258c43d91c515d65d8c1829613317a0ab44f895a5149921ee4ce86cd12c60f141ee89a5054221ec50e49a592c63c024cec19f12c647144dc496f8082010c31647b387fa1eca4b1c07100ee25bc372804309ae14a426c804109fe00fc2ac87970f5e01cc03a87d50b6a1a1c2b1896322fe454c8f7889722c5260e3b495d092df22dc4d2804324b225bc4b489af0d72260c1f8819f133926be0cf930292df25bc34486b9154a067c4b489a90f6e25048d38a971d5228c24b7c04324b225bc4e693351306274a4b7c0410e9a25bc54f89410fd24dac1e297672ff125be3af896e934b22dc02089e509fe2ae435c89af134a1d7c09849af833e0fc44d749a58e9a067c4d786cd2e164f7451f83c5055a584a4cec99d266a26923d9c2a10f6525be021925912dd2a964b489d8953f067c02194a724761b2c92c899c952f0ff4a344a858082010cc5c4a7186461d4242ad2a910aa61aa52dccfb23260ffca65498ba5f61eda4c3c6bf0dd905be024816e9307010c8d64671870a0c8c1a2439980924d3a0cfc6710f5e25fc3ec867112fe010427f8073008601d41cc819f13062b0450e839b20e9260e338839912c64d74038804300ee14a426b4963833e194402084ff0f5e010c92c896313061754606898714fe2ae4a3a86591569261e32886630caa2a14a3a84b893072a7c3318a96833f194402084ff00e600fc0218077157625bc92c819f159a51d46bb496f92fe2bac02084ff15761ae40218a71266a46b45524399a6ba01d403b804109fe1a1c4bf807300e200fc021839915d6156426b917d0b6a14a42ea91b915490e66020807500ee13fc3439081007e3e4c4bf86710ebe0e645718ab90d72260c4f288b78eb625ba1ccc97f130e25bc3ad88b70731261e1718670873301cc03a83992225260e3a28341067e5222338c03f008201d403b867115de4d74573898309fe2b143438747130e25fc57a896f0eb627dc3ea8f9321020d0419f8d3926d925fe039803f008601dc3a9897e930f19c457787651445260e03980710082010c03a80770ca2198c31692fe92ff1564abd855e92df01cc01f804300ee296c4b749698082010c3ab863092c701cc01f804300ee15648dc85b492032b1c26a47518c124c72338cd6d12023574bf58987007e010c2ac89011aba5fac6b68073003201dc2cf85b50a6e58bc2f289690296258cc4e94770b3a1d944c5897f08ba1d44338897b13061d1c35e92ac9abb01cc01f804300ee3572480c073007e010c03b890114b714dc6bb49738b461d8c3c04901920225be01f80430abd24064b989011af635b4039803f008601dc3ab8d7912dd25de35c95cc92df261c4bb896f12f6175435c93e5126e23e4c5d935d130525ce4808d7b1ada00fc021855900e601dc2cf85b52f8660a44c3840b12c662744b44901807e010c3a989010a72157a480c7530ea235b4039803f008601dc4b98977154a296c54b97c3081e16d453d855d0b461d8c39898b512022a7a4b9c7530ea235b401f80431afa261c4bd8d6f0c121d1c4b489731aff14dc2af497392e6168c29694d112c535f6039803f008601dc6bc4d7b9ada01cc01f804300ee262c6bcd7c31aef16d42ac4d758a5a565a6b9c6b70f4135c60e48fa8942f35cc4f58383142d35b63708073007e010c03b85591ada35c43e485b50a6e157c3a9935d0fbd35ce1c5838f138535c60dd803f008615649b48d6f00e601dc2da81bb0032005c2ed81a52f4935be370807300e200fc00b804300ea01dc159840b0ab235b4934945f0b6a179429b857901925cdc2af82ff0ea61f7c37e864723b535b601f80431acf1c8c398855e9abb1c8c39887750b6a15725c7cff3294a3e82586c21307ca413a563c4bb0a51286639a882693db3efc86f81c5206924663a295c8916f28744f8838515d5212604480d329de5dea40bc47d0b391d463a897ca8ef7014c02786b10d4e0c0a39ac037008e581a27dc1cd2c4511c61f983e517750d6e2a585530e81092e2f295b2841f51d41934129887611aa05bc849027902d605a824b102e02d49d980b70aa21aac269820f02be092c307861508e20d6c138877b12321cd44f6880110320474a8e83391432) (q (ReplayFast.packedGroup 6 0x24bc49d885111f2242467d88872d720b74be6973f2f0a2bac219842f01b2136c13c978c95a35d9c26949dd8e9a2772559cea51db2159c76a4a9b8d22559a4eec03b00720f2cc28495392a647145684953806e00f44a989dd079a3704559845b235e2a6c768495392a600dc01c83d702560dfcbc48e9a9b831ae49b69341007600f43a586209537175454d4d4d81f2072c0c44017802e353256bc01715ad36fe00b97ac9b7b005caf24dbb802e46a22c8c0170b2136de00b8f769b6b005ca294db3802e5cf26d8c0172fe536be00b96c69b5b005cb664dab802e4be26d3c01726e5162e00b858a9b4b005c8e145c7802e171a2a0c0170a81368e00b93d49b43005c9cb4447802e111a6cfc0172625245e00b89169b3b005c8c14547802e151a6cdc0172435366600b91869b2f005c93a4d95802e49526c9c01724f5364600b91f88067005c0194085802e02126c6c6d32f6d04de3a581369b175bf46c4caa5123924b63c8983290af005c39c833506660ab4a2942fb85661e54b9b830305f6025404c8317125a1cf442b499d8c121d3c191891286ff0f3c3ad812b06fe2a4c4ce96b10ab5361eb4698ea9b0b005c25492d89b074adc0e781c71f5936060ad813c80af00e402b49a982f226a201fc325007d222602688889ab30cb46ac471d8f0e1c725f2c3fb17c935f63a398769af71d5ca414d798eca625a6bbc78b2b8d2b4e3a58ad28b3b179c2ce4d6f8d7253a26b6c74d267909be1f6826e9abb039cad541d18bb2074269cc6c7275518ee3a2863a87eb0fd4bd74a7b8e8e29ea66dc1572a5925be075896e8253121c0944075893e01d2139c2732d29019606a806495bb177c56e4a358d7e28d2606c0d32ef52fc63ad93fa95eb1d6cab843638eb60d8a577c1db2bc12b862ed8ae095d70feca5d4ae78e925f7a571c0292f792b4e3c39434959b1a9cc34469b8f161a6a563c76f25a503ee3c580fa958b158ca924ac18eee336a55ec75b242d2a3e1928a8e95771d1cabb4ab98e9a5bda55ac78b2f412a963a49598953f1d14a674a97af2640b2542c7472e3529fe3af957e94f71d7cb8c4a6187da5caa52ac4ab0ef1294601e964c852f014cb0f4071802e12b414b9312801f5b6c40080a30006003c0384a4da0da45340e38f50948f413421190e4947f1fa48d383252ace1a441d1437f802e5c741e7875b025606648e6824324f50d263ab845b09fe08cc122834906fe28c600b845b0a7a495426a4a238ed261d23a9c753234606ac2ad4a1d9fda3d340e1906a942f1ddcbce4a07a5c2249c3ee49bfaa66013c02a89bf097614224fbc5f5256527c652789eb95da0d3450f49e5838e073c7d149bf942226fa4efc16702ca1e024dfc5f3137d27667ef84dd1fc5271e0358069043926fe0358069238a08744df897114be29dc10985d520d126fe4df89c713a6013c02885fb1e86070c7f149d392f217544c649c780aa013c8308f0f09ba41724e1c5f720c126fe02a804f17d1129e253845b0d05215e17296288a0b215c9b882970a3e1b5425d85052d821284b8849b98daa26ce05a926c86cf1d6c1b349ab8afa4d324d4d4bf043925fe26a84d3094603ac29440c9926203340648529012e1b5c359460d802e18324bdc0e9277e032425d82e48c2700dc3094899837a04fa235c80f113202cc007846a889f10ec243844e92df13cc06449698f2a0cb4aec494f88d2535a451c6391146138a45bc0c50dc610249e1459d802e1b8c3bb84790c9e62dc931826524ea15040a4859c8c4f49aca9984d7058a189c383487b807200dc74c462d8d6a1d8c2d195a28c53239c4348765070a5bf41bc86512ebd187625185588c3747143ed4617a38a2fc22e0c0170e724bac94d44d189a24164210904489a310b4b99436589221132194c16d05bf041cb3c422782ba04fa0ebc87925ae233c49d85c1033f1a3c3d040c785960b1c113824e80ef231c67d91ce80eb1604a88802f08fd01ce00b812b0eb60d94ab8873f27a901c601e848f23d5005e45b8016808713748b140419ea6453c16d90b2807f1d341e59872806b1ac4268401d8e9a61aa00dc6b73085005e00b83050082075c16240199e460b4c844401780ea01cc1ce819f00e2005c18f897f142e1f7c85f4017802e27ac00b897f13e2007400b8ea9138e25fc4f883c90e8a006400d9630803b1ae4552401b926a239c9af89c28033005c4f580170ca225bc4ec887b13ee067c00d80750caa277c1339768802f25fc43d819f00e601c403a8077002e26fc57a83cd003219444b792ff26da24bc67d96331d52294200cc87b15de00644b48ac4803325fc43d8af5079a1d349b6893511ce4d7c511401780ea01cc1ce89b9002e25a455d819f002e26cc1e6936d125e33ecb198ea9148d005e1e6874d0dca01d403b838f0032185c35c936d126e24d449d88e910c2239c443801d0ca21a0c3bf97270c3a1e1438b87190ec608dc248834702c600fc37d8043086210dc1ef91dd002e5f4c2f485e314aa565c53d4017833e01cc0388035002e031c10e8f050c52011c16a885a808700d402185fd1d7d010e06d928100060014051949b2e1100fe9b6893b110e00d4762922925ce0f7c218875925023f2c026894f0b1a43fa00ec38f00320f349b6893511ce4ee44978cfb10c21d340cf807300e200fc01a80170082010c00e80c7043a) (ReplayFast.packedGroup 6 0xbd6a0a801187b61f7a006c3d7001a0044821842b21c50046825800d82560ce400682f51ee600440d48ec320120e4606e8f96802304ac7b9805328b20d843998f1d23be00443238fc91d86037466c80870112022c6d68f29201211d4b5742f5872204ac37282f507b606a420e84632a3a206c40184731a961f7c80e447387b61f7c77044638dca3e4c7c787c30fb50bd61c8800d00a604aca2c8af506c21ccc39f832f1e3a477cac6864708c60bd4239951d1036200c18684271d9232647984473884e3df2231c3050256118c20ec4732a3a206c4018421083911ce2108f8288c704ac3ad8e610abe10f4019441d9d9a352c8084391801a2a4c182812b0eb60ce43728391083a058408e881b1006118c1ed81a908e637fc7518d4b1f3111ce20a81e30fb63fc2231c12b0022109c7e7441d9b8637147d08f588723003419c86e50722058408e881510120c241868421084e3f6472a9119229e05b462081a91eee3ce480881bb2c450e460958f5907ae00460b6805315ea0d840a5814f050e477cac6821b2b4211cc042400d95260c140958eef083a00447b990912a3a2054404800d21e60e4420a91130f86443a1c8c1dd03ce4024aac8f28802310741828eef0672056c008951d01ea205440e8821108a21bc184830d084e05bc3eb837302820e44131876d08c6169c35e863911e64b4445c89250efa1c442b647d7a13206a475a8ffb01163362008c41d152604ac7b4830d0842109c7c18f7d1f2606a474e8f5d0116028c4008825108e00443e18f8e80230dcc0ad8415082606ec166813d00221f5a006d51d102a21141ba82d104be003476180dd19b1107609586e5083a370c7b98f5902da10847c18f9303c63dda20eca930672390420e8e3e9c830c3419c86e508420584213811d102a206c40488031c823e8c7e781a91d46583c7cc4fa3860a3e8c7ef4c4182da039c6204fdf82da1e448508e551fbe06ec0f081d91e725b5c8084fdf82a2052c3ba833128f13e8e0f1816d1bfe052c1ed8af49bff1e443ad86e502da078c0a8814b0eea620c97687df021237fc8b74e419526390420a81e30fba3fc2720c7dd229d38fe3ad8e3f1c8243cc7e48fa182da078c20a815102961dd4084441d883a0c3487181a91d8640247cbd60f01ee200440c811a9eef1d6c0a58151066214f449687dc9edf3b444004f67acfe16d27a1c92329525472792c49f2a2d3c5601e91ea9e1f0dcc506448f891e10ecaab416b820605aa409c4dd2d22204c0944f01a08240bc21390489dfb1d6c1aa87409ddf3bbc77e828304ea424277eceef210609e485e4eef84ee0a1414090849da30a14bd14ebf8b4650aa75ecf971fe6070c77e4ea99d5207340e081cb1dd13aa65c781bf037a3bba005c2d3001535c67fb8d711e1d336666c80a29d3705843fb47c98f9207ac3e54e8f9e3e13748674e899d2e137476a400f891e003a741c78d05421b0cab597cc9c070a847014e81a4520c9a73cc451006539d628a86c10966175427192c330d539c648398aa9cdb1b1cac94e6b8a5a4e9c4214e698306231c67d941f232d399e32c95c095cf168c5734e63a66e04f2274c469237e4d9c274460d82f203bc306460f8c1e1aca2e0c73d0b810d463ad8350802f013c00b446d89ba5904409846c9cc3025404d82fe907b00e4a894013908a225400946e7895620f2174c2e90dcd0bae11282eb00a6365495e48bf8ace03d445f4e5f8f0e6112511c325078e1d3451148ef87c60f1c4774de59bca18026b8c1bf1ae139263718e489cbb08b41354e579fde0dc48884c03864a0cac6014e5381ea58f2727c0e90109307635f8c1c9c97014c14680849c9303149d44e4583ee17c25e0c6c30d821af45e0465b8cb645b271dd003202a1ba480e4e39934e28141fa8a9c9c6b317c1918c149c630bcc49886b28f331a3c38887990b7538be3a683cb281538b63af835e9c5719441af47b187fe060c3d84e298992132c0194e279b46345a712c74521f1387ea9f94989c2f52bc7ed43a785420ff41d34e13864a0f1c1d14dbf899236fa708c603258a1e82707c6e527e93836b5a95dc9c170fac191878b0a5a04ec4898867290d38268cc9401293138161c287650f01380e36188fa9c030fb43b583c906562984b7a8c43925e310a6fec3d728b137ee103820b0432053a6fcc3250ea137de33a91c880af015c6f98d93031e06da6f9d4b10ab5015e6de81b8801313c42f64007852a001614882ca8007002400380050006015ca864df181ea585a6f7c0d32c1d37b601b80dd242937a607393c09b6b0fb48ca978687830f04a90873d066a36d26f3c1cd109128fe1e58a3e83a307448db4de581c61e043be89df27e5378607c81c9031537769d888ea816f23ac3da87b7119e522a058c2852fd1002e13a954f101a02c4005800d016d37660f2814c9baf0a3c1b148eb91d6251ca498dd91bae32826ecc947292624e42ea8dd891d7468c4a388eb292621e41e294cb07aa316a6edc71f074937663da87b711d61c34344879b1941375e4a388ea8fdf0f8c3f74dd5998234945e997cf1855374e15083c90d860c2435b943d10ee24dcc2d8dd18e2663aa3f7c3c90fdd373609583669b970a1cbcb4dc787924754bc2492ba3825992477c43311de24aa6e0c73128410f3e1e793ae8e2b1c5415087870d6e1b0c18487a1126e))) (q (ReplayFast.packedGroup 6 0x6927aec6e105f93d666ca84d291df0c244774f57ac1216d27aac0331b26112267bc6630cb2145467b4f39afae1bba798c6b72b6e3cba487c90f2e923522082c15f02093cbe3a698ea805b00a40164615ad02546430a4f1184263b8a5afc28b1cb92aee5af8aba9df707140e18f349d5f15e418091ee8ccf199c7aa815b1ec13a8625686872daa01fc3bc4e938bd2176c0d2487b9d4221ea086c10d01292d7e0708e9295773a4c07280dd1d5d0d5e5af86b515760d5c5bd4ef180565d72777c42d22013bae1db87409dd312a448044c38a0e127c2614ee39dc62dac32c8b668ef3127c3bc4b8f971e43ac7e9837321392e3e5c78fc306de3eca5c7c37106ea422a5afcb6d16d62d7c5b385d516e90aee15d8b8e9dc7198cadc402d805a0692758d1a30fbd3a760248e9c93cb3bc44f28fd289871b7c2858507098611fa754c6e127512e3e5c78ea91df6073c7ca4e6182be3982756c09d0065185630a87408887110c23d4e9d8096011c7754e9980a60a24042487b9d5a21ec7718f551d323d8474e8f629d5b03640718ee29d4314447468ea12a3a206c4018eb11dde3ab4b4b8f049d633c44b4b8eb09d4314447468ea11dd13bb679181c51dd93b9e78f900303923ef275ecd831e7641640e18fda9d73363c4248da89d5717f48a34e4f81be034c7a24e419eea108c7c24d71aa3e019204ac09503e606926a3c2db109119be0718e408ccf05840af81571f3d197633786670cba351a008cf131d6602240084475809e393a231c05301090aee7548ebd038e0714773429786ea388202bc2131ae1000e1eb84750006118c0039418800711d41eb812b0dca000ca10873f1c4e345ca2c81792f06090c09583d7036e1d6c96f82bb03ba015a001c47502f6000c6ff8f2f052e3aec755839b08ea087407383d715ea052c75c4eab800637fc14b8ebb02560f5c0db8f6b08ea076c0ec8eaa852f3cbc23a817b07ae04ac3ad86e501da0c7c96f82a9036e0774798824300af015ca9982969e630f5c5684f2f87ae09245684f29a066431421490be9e1317dc86a4f03a3ee4a1c2084ec79d8e45bc24691569d8f125c24491629d573aac40088192a3a3ef275cc12b00063dac19c8eb91d8d3bbe24b828502dd3b3678f94f11d753b26147829506c13b1ea8e811d02c23ee275cc81b10063aaeb4b8f1e9d273a4c06d80e31d713a4e75580df205138fe7818eab1f3a38fc8134dc39b863c0c0698eaa9d1b3a4c7468ec69d473a8c7844e8d81be03647464ec79d5e034c7844e9381b6038c06a8e929d87364c2af81111cf1004e24680129d6b3fe478981c91f593a8602380391d423eac7cf969702c23dba751c9e520a13a76b4b84970092056c142932a9d233d140e18fe49cc305940ac8f569cab17ec8684e4181aa3d1271fc1cf29e1389e0958e2728b1370e06d80d51d2124fe7b58fbd1d7633640448f1e908317e486c483daa7641b2379c9bd143e24fc57c46f18de61a243784805a17e40cc21190ca8ccb4364030c5fb21a500467598f6519b23eb2001c06100061b941eb80108baf0a64a0c40618006018420ec17d2b150f6e035839a87231abc2694357a6da1d2ca66406187ae018216fcf751f963b1439d8f2a82370c1408d40618dca000c030812b06c20a4c25685d70d0d08fe7e5900b03923caa08dd39101e710ac213904480c3018439f8dfc80c31b94001812b287e54541eb8360802304aca1085590e7e545468b4003860a04ac19c83db000637fc71d80110dd23e1c07b811b1036200c20e401186723b841c88f92801b015424d808480070034001817907b604ac6ff80110dd20a0c7c38ed701ba0b7c7f2816f19b2121424686650112455c0308f4500aa41f407382910109004619c8ee11f26037405388011032336c08d8ff101e659e2001c3db1bfe47a4070800d02560ce400886e905063e1c76b815f023a206c420941506ae41f411f80031b8500468f4833900220d5c0708ee11f26057c1858003107a20148404011802247a2713c2911a2d37fe37298e69b8b03740b7401180221ba4215912487b70f5c1ed4dc38cca20f2479c0d701ba3a3245cc0f5028121be7c485f91f1911169eb847b088a157a40ec2d510911f5e7f881c31ea51cee0448cd887b70034182812b0dca50540bc80ef036e0f6c8f0818f031a59a429b839b00da0a4471345a79f263d9c7f843db825606dc07781792ade5084aa485590e7e14f429b84a31a2e364429482912c920d74042804f251e0b1c0d281df29ed0046837842b2265003600883db001a1ba437298e722050bd6026873a80230f6c095833905ea00447ba846303523b141c8900a8023004417ac3db02560ce417a90451eea057c08e881b1006518476242f58dca0bd220ec6e9060a20721edc475083a058419c811d1036200c00686e9060a04ac37287d70b4e05ec1868421084e21bc1ed81a90fbe38ecb078ed690df06dc88a8ec703ba028c10e80891e5d169e3eb8475083a058419c811d1036200c00686e9060a1b94a1085a70e7e51640d4881d9dae352c71d47d788ea0f5c23140118dca004423146398e7e51622d3d4210e7e1f7c1ed945888eb0f5ca0a4473820e053a20ec3d7083a0034374812b08c6109c7bc4463a8b21cfca10817b0eb604ac6f9873301de08740db81df031e01cc2b885b4883b1b94095842d1eca) (q (ReplayFast.packedGroup 6 0x1d343d1450b8eee36ca263c3270ca63352238d0251f6e070c78c43b39a8e432a1adc5070aee142c02a8dae86ab0fa41f18b2286670fbc238422fa0be225c82d40c38186000c1ca41ed9dde3952061c1ed204e030a0f6c0c30aa21b940f68e610d4507b60f680c303421b942a893510fbe06b412090a12766134419980030242160c2be835b075a08bc1d94333818607b40d085370aa615449d986e526a21f7c0d681210006134425493290406179c2bd8579241e54dc1d692570c9e4264af3867d06a9090635784d4834337fc970414989fa38ec7b38fe481871aac6ff85b10b6606ec37280c30292079c0f08f87048206820a4c5b30b6237fc35580c303da131c00184d7072249ac05a8e5d1d9a1a3410585830b0205247bb83331ff63d52766c0c324d637fc29b9073000654cc85082c305fa3b0e1b586e9af36134a263c1bb0dca15e42be81eb03d23b347c382418dd240ba061cdff0d5602d40f686e51d5e179c25d8241009e030c27c84f303c258dc391872d0e663de47fb8ec2848314dc83986e51d5e000c85992f70bce03bc2d885b307a6131c209868d041602142c0814929ee3d5412082c4a1670aa4162836b311942862f48faea13b1dd4bea503581de14a2355c1ed03611346100857d040d07b60d586ab03da076c6ff81f3037613440d0502f8626169a355c1ab035237fc817903503de1aaa81acdff05bd40be6ff81ab03be58e416f492b9dba3e347a68fed1256248a766d0d31d1e3b327fac1f7100b134440246ab89a240bc81a90ca8d4703ac7fa45778a0e15dc35586a30a154266bcd84d49bc302446f050919f2254747f741a1a17e3dac86581a11f79423678994f11d6538ee27e8e3b1f8640ec460d50701be2302845cf5129e23b7a19bc3371e993e1e7c39141220606847f250898be217d4842c4c52ce1420e371984f2dc542064358fef1dbe406c7a8954522d941f6bb7861ea0eb01540198d93087a157a839c7572ac1418679388491d8141762a881b08627135c935951505890c46189831101090ece209820686671144a918333066a0ecc72e8032a097064481ec19d0be138a67149670898f131c8ac422d80a608b47aa4fb3a4821bba7d0d1b320d93b867718ee129e23d4a7c9d527257e46627b9c12b07293abe0778ff49d4312b495a4e9b81b2039478f4dc384823fda505d1131416437249fc2a91eb923ce06e80df21a505be0b78e9b1f95043608687d79bfe146216fc65d05bd1f2681e90a48f8f33fc2598d368e4b1adcb5e98ea8cbb23cc6e1462382be05647ad4615873e0622086d02d0219184625484d686af1e443e3835686ab0d5430a43b7b1c641321abc741076e28e2086c7c91bfe1b94308810d0e4a4b9c39284ad2dce07d426b893f0a92589c1db939f0c46479a086c7c90c225b9c26b84a52a8206e405a81f50f220c042a7938f0bbe0d5c3e283b102190d5e6ff87c90c2207d4180938f0bbe5b9ca9984d71a321294aa081b9078a589cbed844b2c721f2c3ae8dff25c202d43c8859f0dca3dcc1ab8fa11e223ecc0e2914e8c231f246ff87910dca19743eb84ad0e4a550430892e70db21dcc0dc83b11d424f6c825493f8e4a1dcc36c86110f223a8426b8623142228e23ebc65d0f9258e46ff87910b3e1b9468c87d72cd23abc18081b92fb602d47fa86df0bbe24fc3e283b11cc23a362a78a38927f0f1497087cb0eba359c2258ebd06af3b8c1ab47d78cba2ff426947598fae41ba32ec7c92c7237fc37281bb0bd607dc0ef95f325ce554caa88f7d1a32000c9128e8d1f2619743ac893f0bf621ea7c9d14f1fe23e4c0d09112a0971d5c51c47599dba41ac7f68f8d1d8e1d62775c7c51dd5410e06a80db1d2d40f61b98fe0852f432c7de9087052e3daa748ce9120c51c9625687248087010c8b74ea9a5ce3aa25fec4bf17f940ee0ab81611f9540e625d96e2a013402486e5035884642fa80fd04d0bf644ba3e4c8b5203e17bc36f8dff205a1f240d8502d9bc6409a7b9d3831ee523ce07088f2a03f1b94af9901f03d640a681381b0a03f1b94af98dff203e409e2a884d6a03f407c25295410361407eba28d670f9540467f88fbd0dd23f92804d0870c6a433a7fdd64f1fef0aac1624ff381de54ca005c0d700153f7e1ba837321e93f66417818a9fa73b8c7888eb49f9f0e0cac84337a9e23b72117d257066e08bc17e4fc99e8a40540e48fe49e530bb4952411b82363ca27e1cebb1dc21ba476b4fb99f72404c0e28f9a9f7307049644fb39e223fc227ecfb31ed512d627e84b48f93550418084a51ace1f24a804fb39f261ba47c34fab837e3cea7d1ceb51f463bfc0e18f9a9f4f0c24b5c4fa3837e06f477c493f9fca3e1c763816e85bf24fc008842d05bd3e868f490329eef02d47bb4f9d8d7a0c9a786cfa7039e3c3272ec4c1013d0d9e8ef8e5d06cd3e663279705045a479a7aacd951cf23d527cbc7630eca1d8463a42e785ce0c7a7cac17b2ccd3e3e19783669f0742e454b842521dd3ba677484d686a30d4430a4f5782fa3d5a730c4bb09a910fea91843f2a3213046d646ad8d5a0b1a333ce610ccd3df624f84809ef30afc3594f77aa46135a7b9d4972a5216d27b7d1dd0dc2617a7b4c38318d51e16154923888871e44bb497db0886482a3c1c7830e1a1e127b1c26f16460f9c59a4019803242d27b0d65106ba) (ReplayFast.packedGroup 6 0x17e48264be38d4e1c22566cb45069a2cca1adc7750eb61b7c1ad4abb871636d2526cc8700023332505c13119ca000464f49af8192135a495c3f1232a608a491c7772bd1240654b8f83207d225e26986f70d6521ee3af83e7064a62648cc40c981d6032240bc17d25611f067f08ff10c6a3eda3d6d16122fe18d48584107805a3bc40838eac83db17ec0f64759a5b61aba33cc6d730ca1c12323c6d10cf2191a396c72d038a070c79b472d9faa071c77a465d9a7e605c6a1464d895a12a43854611894a18422d3d151112e457a2bfc3e5147e2204c6d457187160e3c5fa450f9ad633ac0008ca488fb4b5cb5b4475809e01542834451a21a108c8a54319a2be558c8574317862e0c6404243dd87c62ae218dc31b063a02120cfc5d5033d0c466638bd926c63202176c3e707e22bfa16fc7a10f321e7a116c5d504590b0e3c48767278a4b0205dc6d70176518a0cfd8d507ce02dcc7489410b761fa40cf4231aa661c1a117c3e330b504de09b86b91aee24da116d25d24be1e7a105c3831b6905264a080b6818702d4061411fa30a0b92061c3dd018504467a68fed2032537483540c381860524a7c40c38dca1f7c0a480c3022215ec08f820b009e3ca4810939b05e21f2c01480271c5217ca105c0c30292044408f86e50fbe082c0d580c309e615e42bd857d0b66000c95885b102921b94a998be305be08b43238e910eb23c4443d420b89e640a208fc0c30416047c0f49028841717a4c1a81bb0af215f42d980c300064ac437287df0ac6082c0d581a92bb608bc17685fb1f0d082ec1a85790af615f42d980c30b62158c0dd800325621b943ef902901da06b40f58e9917c60b7c2d382ed1f0e19344878cf70a2a1754679411182221b943ef80c309e6052441e41118dca1f7c28c85b30b62030c08881a9031e082c02780e90622032a105c6e50fbe0524105857f10d6248a105c14903761b943ef85b30a6e16c4061857104160c44161933a822306ec2d985370b62052406186e50a1e03b40d68e99159a135c9358be308a25bc423e804f08ea0784147865d0e6604441188f588cbb192440b447d8dca16cc5f187df029211f42bf8583210111f60a486e50b62030cb7884d708a21f7c324847d0415143e37287df10790bc617892a489e705ec96f446586e23dd21aec5b10b660d72176cf4d22be45ac26e892a85cf07048a6422fa0c64d14846420b90d6422a0a4c3dd041655d437280c3095218bc11796750fb61f0426c80f105ce052475e85b31d3249bc23242e78dca030c254862f041655d411787c109760b9cb3a86e50fb612ec26c80c31d7a0bb4232cea11a323b82176c4790db6143a105c6e5018612a4317822f0f8212ec2f3820b05cf13cc27c82e68417608410542e7ac6e1cb490e422f8f821b9406184a90c5e13646ff822f00fe05eca4b960b2706377c7038d8f0f5a36a2120d0691fd6070c7a5422f8dca030c254862f237203c4173926f0f8213642b1865d2aea14dc7508d1905da24042bd85791dc21d647888e0708ca08bc1d8824085db0bb49a384f92d7d24061898ee08cbb1b9406184a90c5e4bdc07882e724de0f7c2888305078a06ec480820d035a14dc839865d0b4e243c35b8433110a220447c87e90dde58c49b686bf1aa9240637280c3095218bc2f380f109b2248c393905d1201248e0dd908a8f830f744d795750dca030c254862f0afa1f04b3a87db00a203c426c82bd124613bc526908a935f1b9406184a90c5e15f43e096750fb613640dd89af03c2422a4d7c0c30dca12a4317857d057a06ec3e096750fb6014407884d9124613bc84549239b56381c99f8e468f8316042be86e5018612a431784bb12461e4497b87c12439248e4d783d31246105a4d7c2ed1a65248ec5b82c291334f643d04857a6fa0b4416a8f1888db122423646a38d46215c0e581cd1df1215e77f81cf1f351a8e79d8fdb0392404a237c43b090e11ba2a7c809181913f6c458b7a88d7248c235882688cb3e840a48eb4872303e444c4357867238521a8c309135d030e05a80c28627119483642dfaa662f8c343867d051a193a120c54f1d1a0d5c27a85f2845b15e42bd85b30b6234646d194750c9a5f6c32385f30d4a4d440cd8197045a548a0a4c4f70d45030e0a48241018605c42c184d70722153cc474241829205c406188f12aea4b2c0d84149848237fc06186e505be59bc0bd9501035a06a42d8800300f652fc5f19473029238ec7e442df84821b9418982411bfe404455d84d71f86154427e950f2a390906061957509521b9416f85370aa204842a9824106a2215c27f8ee909aa579c0348d950eee60f21a8c2df0aa2398425482df1a32154c2a8812b0a6e06ac6ff80c30dca14a4a9b86a3297e282c7e982410eee0d4484c42df8dca0b7c32ec8570a6e41ca16fc1b11bfe030c29b85b320e60b7c25494751b461974b73801709e6361c138905f1f5a41bc75990331eca12346e2465d8cba1d6478880109b473b8c2d342df800612a46ff86e50a521a8ca5f82de9b0f3c448bf48578cfa51cca9b828d24dd1cf639e8856801f037c0074d7b8d7e361a053c0df014d0b9e14482e687b701b41ed4c03980638d23d8c5d50f6122660ac88989a8f1adcc5548b98f2635ea451c3c92ab51e8e0ab88b886db1c7c1b646af8e7e368a355c6c71145184e06d86128aef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56347c79326a173364c2ad50b78f2647d271ace35038e070477f50b58be655742fa50b39d2a2c3c1c58b1c97fb2ff43b2876b16f92ff6598875f166914265fe85089fbf428c7ef8fdaa14344bc89585f72249427e27a9034a11b030c086508b826204545bc834d168142263af959b0f01420613c82f4a08707f440243bbac420eea759cd7710ed3a368218e8d1d65204e40990d290af215c865908705b63c7a409d0cf1e3e43344099002a0fb1b54384506f8c8251ba829c38f18b53c761548f1d05892e965c0838f17493da616684128ae3414c2b88f689e3b518c78e82f8a0c70fb43b5931f24f907e61f381f89d170a2c745505d8556150282dc5390ab53f3689485671f9941565fb838b1851414e2b88c1ea0a3128c81a4bd797b62efc5ec8bc90c5a2f5a825c7df2a8541261c1838f18f1411e209914ca05f1d7c1c7832507ce569ca9e4f399e72180a738d2350d1e39c2815c3e107065d92814c65930d6490c6a34919992a246448f868f317d4096328845d2fb60c9a1fec3fd08fa616a7f8cf7d1fe111ce3288472a04314b434d4e058e92381242ac75f0e8a2152808c45b1cc13fee35a907c9ff300c423f4fd39fa62fe41c58c2e9fef1d143a68c2894e31dc45384ff1a5de120a239cd1908e53f5e1ca90f51fa70e3c617838319050b0e30582c29f4312cc7d0410182025f3217ec2b105f93f2698d9322921f525c6d24473921e5d32103c20908e6081a7d3c2a107c63e9a2b2c3e10ac93f0e3a2877c83f30fc40fc45658e8a15927d0d8e923a63b8a0ebd8d507ce075c8c6921f1e193e1e27f93e1048a28c27c1cc01069a31227bbd7d11a093dbe43b822e9eb324bc1f08cfb284d3ca68ff84808acb0cac2b2989c9e231b74132864e826f182409b4565af6234c42b288671af1374e1f18dd28c530c8c3144f0d9bb65dda6ddc38326c1238647086ea8e2b0f8c38a4ad795ae1024c08877b1b753c2e29d94168b831b5c9c485c08d5711a43554f0188c2492a72fc74d1cbd3bf635f8f309deb18243a394d09de70c541548f6f05893bc676684ce9ddf05dc3bc49158ee20cac48a4ee98dae0c543844ee387ce57c43db403f87c600fa215c42b1e013b868788fd706e6427a766c6a70e0519363269540885710ac870842d21853ad60df94f09d5b419c750d14708464422746d04301a63c4a1aac3551d193a561c7838316613a3657f83e115f9153e710951d07d2153c40a4e7987de0f941f58b968b8f171c2e846ad8d5a3bf41654e5db00e54aa03cc08100f214a2680cd0107920f34588465b8cb641b2173c2e720d9395604580911d2d391e15a8e5c9c8b4f5c90384d486670ccc7b14e3bb04e40ac829842d218d07160e28f0a92df25bc015968a885710ac21490ba9c6b3fe478981cd20b10d3e1a790c5083e432a714c7010fb537e66f095d72c7d0dc61b88d809bbf036c06a8e948e5b1cb478697f69b8b1d3419283a89b6b45cc7f6856722bd155e39885569b6750b416384d5055e0aac73c4da9894613526d1cda31b5101f603e97e49b530454a228b789b4704541fc8db2811f36a46d185f70bf24142046c08f011a24226d9c405168107160e281c71de536a66d1913b0bf6414a17ec26505f9368e8a1913d0bfa4152666c75f2ad21dfa566cacd16f5002605a800881e703cc6664d998a5a37726c3c1a31b31360ebc38c58990f1e346fc48c9832617421e0c3e518bd00268d180091b4e0024bb883c10fb614742fa8c8700121e4c6c383c9079a232483594152c352326643851d0b8613dc26c9383082e06e447e88c9029a360c8464d878fb6321c6c3906b04262ddc0018d009b0f1f6c28e85f50f264e0c20b975911f934065a283c7163d321e643912e8b87170c680451d8a3a45ea666cccd20d1326e293852501090f060048da70782368c0049771193533de1558032999b45a42fe917099370f043ec917b0012270c3c985c9301e105c835841f2295270e29c89b9a112173247ed1470bf24162464c5f9083e451a2e1cc9b20ce17dc83143c18782170cbfa85f48b875dc400443c18fb21472079c0f313864192079c5f90bf64592004c5c301e61f6c004912e81e7170c07988c9078244b2464c5c301e623241e0c5f1078217b2464c8c922f50f063ca82ad0e7a0f040fb93fc919345c483485fd085645a438090d68ddf12cc46498888b87170c07987db0a3a412c0da45c381e61f6428e89b90bd9147683685f922e903ce079851d224e411c896912f0bfa17b43ed851f22451476666851d199633042968ceb01e600243ed88fd1b0d147666680f31b4614741e38db48a3b0f1c6d983c71b5214b41f388fd1bb903ce6668cf7199633040798dc5190e17b4bfa87da81e733ac3b4852d037206d409381812492240c6c387db19c61afc954894124b6170c34784af0966134c65985110a4214743778085000e03ca6c3d6fb2fea2ee465983f1096623ac46785c299ef361c67b4dc5a09217e48944db5a82a30c26c3cccd1b0e0f1c6d9d4151855361e3ec83c71b0e36a6a0a8c4c9b0f0f9ca0a83c71892168c8ba91471c8a06d2666cccd1b0e368e3ec912e9b0f33343ec800882230fb46294009a0d645cc20f85fd229645ac8bd80090be217b48af81f703fa07fc26c8fed0ace0442666c5d5199a33dc1e69415181133de3ec8c86999b1f641e48c87a256) (ReplayFast.packedGroup 6 0x3e2c6208f1f219605b447895732006434c0e68ebb21b6054485ace8f29e13ea69658f8b83ca436a77bc4ab1c953b6e14282f49d3b2004b074e53810609c423d84391e29373e0d38f6a9b6f542cb4b4d858aa254747b549d989e24f5a2a7c2132dce07dc78f90cb0a9e3aea4d9c8f1200525ee0ac815f1f7a4b2c7b5454d844e10fe98596968453276477b4029a38a0f4c6db95eb087e00a4b7d840b0fb500a61e98da71b6e57aca908191241626cc21f8e23251e373c014879512f60ab416482250452486c74e91c5051e361426b854d01e6069ca6f80ed063e1bf47d48edb22f23e2c8b890ad22d2037c13c8e529f53488488085f7220915368e28795227a1ef490c443f87a6369c6db95212bd60644014928f0f2a25ec90589b3238a0ab416482292436373c7d48d8509ae06548948225048a0a3c90f921d0f8a153421f8395214242d491091030bee4422910cfd30baa1fea85ac395221a3d348578f8d21660dcc19e90b4a43f17cc90ec83d22f645b42798fe78bee45d27d4c191059a102c2f98edf1ea20224069884919b20c4c0d38f909b9f0f4c6d3928f1b6e57aca908191241626cc90d91c51b9e5bec20585f30fb63fba6e7c3d31b4e4a3c6db95eb2a42064490589b3243648747118feb1f52373c7f14fa98bf617dc7d484f31fcd48761e9928f055a0b246db95eb2a420644905921b005206548948245051e1e546c284d708ae48742a8921ea43b0a3c2e181a72a9248726c2d20b13660f4c15682c9251e0a3c3ca8e0b1b0a15640938c9b2a5536163088d8502ee487e6cf81b8a43b135c21f8fe51fda17dc7f4521b87a6289496581b8a4330f4c3ed96fb188d393e7279218a42f115c26b520b8d4e0f4c6db95eb2416134a907c2ef0da60c7a905d28f05de0f4c15682c9051e03c437c831e832b0cd40ca93b69b6f0ab41e98db729cd2386361865911c26162901c003026148064c48a8d1a722aa256dcadb0e5a0ee47b0490d87de24328ffc6e10f950e861d08d4ca3f703e41ba813c8e5f073c1ba872f2c89429e7f1910106e6429a8fccf1906e63be28fbc5a3026147d625191aca16b2e040578bf49edf118432f92529cd350041af415380a24e12084c10902a50c3e13d80e1061e546cb234ddba16a595a3f7ccfb03060f946ed8e688e1f0f2415087ef0e1e1c4c55a8f6ea3e7116c9ce4e0d81aa038c2734a61864a0f1c1f386bf07062984706906310fe61ea8f8c7dd22d947ae3a2875f302908ee202876b0e9a0c8c1e6838323d247ac9b6936b0d1248ec8318943129204d44308869110e538c1a385730d2a09ec110823b29f65c228f5c92f232651c28f4c383079a1d34b16842f0d1256c44404a5b87fe0f2c52d8a3f125e25048d551df8baa473a8edc5d511bd37468d387e91ba208ba8e9c3c905424b1c67d887f25ae24ec1f1989d1c4a0e2cc6451cda47242dc06751c98baa0f2497185baa38314b4a6845618ac247023aac74d07965aa4192875491f71b0447d5049a09204528e3c749071e42228e1c8b5032e494467b51c183f2470267bc2af19ed382e26686b2840b057407a95028197080c102840f01950b9e173901a93171b341f8898a962b2c545894a378c121d3c70543f987f20ffc51b8b42a3832ea41f08bba82230f9c08851bd9dd246de8ac89311f751cf639e8c469f4f1c540238fa6a36749fc6294dc5830237128d4c3c9079a303a88fc765290942de04c86b2841f194432c820e9f9b3f3488f47b98eda1aaa17bc7b905ee38c205ac0b5216d397605a8e5c995b02d465649af816a26ba083c0b5020d225e05a8896896b02d425a443f816a10fa085c0b502153de605a8f789e0702d47814e31816a38c2174c0b505d10bae05a82ea92f702d44bd5197816a4af2064c0b5019124b605a892c947302d451c5195816a6042390c0b50e41027605a809ca32302d4c06518d816a47ca8c5c0b5300d461e05a96bea30702d49c1517f816a5dca8b2c0b523e1456605a980e8a9b02d42a64c3d816a30f25f8c0b517e113be05a84ee85cb02d41724589816a16228a9c0b528f1042605a8108a28702d49a9513d816a548a3cec0b50f39161605a8584a27702d4907512d816a47ea894c0b524051ace05a86b28e8302d43a051238152139a58ccb2506462c4a58acb1516322c3c4d28afa8c631d6c12386309a83448c0984077879201da386c70d30d529365268d40a24f1b5ca2641c7838e3f02775c0b50f223baa203c3ff080e2eda891cd3d19020d34663511999ca49846575115861210d2887c13b1d0e3ea2621c76120c901de03b8c429ccf399c193411fa54a02d4074811ea20f0fac8de50658d7a615282ad40920c941261c5813097df2fbc1fd8ce887f32d0c1fc8b309c6b0f7c71a502fa0924152815c3c7205d3ca61e3902a9b8b0f2c6e243fd8d9a0ff22e0c2b30b81075e1e481d69c8b19fc794490fafea39122e3c5c725391bfe37f890ea1f30f24c1d40bb862a02ea0cfc3c9033d21ee1e3887a8e331b0c87c42fd8dba0bf21b6c71906d913a636384e885f71b5c17d4e0b8ee2382a38ac3c90e291abe19886ae917f122c45f50f987c6488a41bc563106d43de07884a91b55438e14c94c6a1a30a54a6341518b1a0542863c1fd2b75430e24c96e8a17b1b4c38450bb8a724ffc82d4eab9d564502814c74520512b365668b7e9f1f)) (q (ReplayFast.packedGroup 6 0x324c85f822b008e1b3c07c83df012206ec0c4816f2616012c397903282df017c1958175085248cc9aa985a808f012c81980b304ae3ef407c815907be01d411582cd0122035402381bb29ba53148bb8df90a5a20344058771104a20bc0c4816f1f9e0cac85f817508520e1c843822508d5080e02590330166095c7de81810152080c13080f904560b3404880d5037608e42f684d9298a202c209882f0c2908e6025903304ae3ef403a822b059a001c0dd85b71bc220c4412883f00be05bc85f817507060e1c84382672b1a087c11c907084c30604054804b04ae080c2f48fbd01f202440dd90330ac60e44411882f03120e7c0598f690455095e13080b380ea08ac16681810152012c0038e332196080416d908701662012129c3530e8102ce081986104da0ae49c04075845602440dd8f6b01ee02cc7de8075102a20b486d818903fa4602059cf6b01ee012c819809101aa06ec03d880d106202cc0c482531946208a129c22b05421b3c0c080a9009604b410083df01ee40cc0af80390122035402381bb0722017c3b8832b1f9e263c40d825324665cc442784292bf1094e2b184d904a6095c90a8015090a117c21c847b219d08ae025903300ca26cc4054225907e00ec48887f50746168443a90d525ba15442b68487219905d61b9805e82df05d4003839280f7206403ac04b1b0a40ca02fc1592991012e0dd81511f7a436c0ef81e903d6400c78f90cb012201d48438375009620344058825105e58347b583a1035a4312025c1bb02a23ef486d81e903be400c0f590cb009601d4843805f21aa05ec78f82db0ac6588c74d965321a5017e1ba8f1f05b6158c0ae856723f6433c41488271096203cb11805f1d36098c86986332d0d01d6025856302a23ef486d81df200603e40f581e91e3e012400381bb00a601d403d8031043e0bf4115822505fe392483884830076433c2b390d502f611b47f9808480f7014c0038dbd00ea0b3402581511f7a436c0ef900303d23c7c0f58049037601ec86a8567219e1274250849b21a643748668e9b007a588c40696bb217e3a2ca31407ba1b607ac0f4800700ea3aa4025856303be400c78f809102a23ef407c81bb0952127c86990cf21065a442f6880b0b6e3f6203ac05321b607ac86581e91e3e077c801800700f643540b782690c6601d425484a5093e0a1a0b7d0db03be07ac15b816e88db024425484a521a64334b48843b141d05be86d81eb2196001c0b7826c850f433c86990cd087611b203dd0db03be400c0a88fbd01f207ac8658007037601ec4138371217e099c59782b702dd01ee025856302a23ef42b390cf00f6437486d81eb219607a40038287093a434c74d949f08d75634838428783d6077c1438266852f3c7c26c84f1298a3a6c869428780620adc23f816fa5ce158203dc4a120de19047fc4075800e36f2025d0db037605447de81df200603e403a90d5044e012c411407582a23ef486d81df03d6432c0f48f1f000e06ec0bd816f00ea03bc03d40758376436c0ef81e902de001c03a80551b7901d686d81e921a63a6c0a88fbd03be3c7c0dd90cf102601d4244846b108d05be25484a5093e204a03dc463010a421c17c82db1be9001e00382972005001e0b780830376001c03d903302a23ef41438497240e154426a44978af2436a03dc007030205bc03f807b041a43640d880610aa2436c9a891ef14aa1c12143c07f01063d9c7b54007800e0e041438fbd02a2125a143c00721aa184c81989b3000e184c81980f9009205a413881bb10460dc46c090db21960dcc0ff90871e3e0a3414380d521ba41c424c803b0fe1184e07c81bb0096208c309404b8ffe3aecb4b804a9b0b591c7b5404b80963c7a309c371219607ac86d42978c260a5c8194613a1b607dc1068007070220120b7c16f02a2001c1c08497a086436a0b7d0cf092e436c0dd800707023ef40ad90330c26400c0b78f1f03fe20120b7cfbd01aa05bc1c8882313671ffc397416f9f7a03e402682710ace435452890cd1b0a154440a8f6b101205bc22f94c48c27001c1c08ff521b5125e24b82972005125e0258f1f1f7a001c0dd80f921b607ac865837110461ffcb4b8eba852f077c86d40759d1e012e0f490da800f42fc003903300f6020c03f8d91210e012c14c90dd1d7601d414b90db03ee400c30984970932124c24690d321aa4334867857913b1184e1388612852f40cc0ac8fbd04c307f486d4075800e40cc75d829120e200ec03d808300fe36448438221053209c40dd90cb00ea3c7c14b82611f790a5e0dd827100f6020c03f8d9105320a448389087044200ec00390331d76432c03a8f1f01b643740ac829721aa527c41391fb113b400c0fa90da852f05640968ebb01b60a6486e807b010601fc6c89087052209c414b90710076012c2a890cd09261fc48f19508908f15447b5472fac223aea1d9cf1f04c307ec86d407581b6421c02590dd01120b6cb22880d108e227413083750c6640247de807521aa059c909400780f6020c03f8d91210e06ec00381db03ba3c7c1d98eba800f01ec041807f1b22421c8018007035a3dac75d808b21b605447de81e903d63c7c86580d30e5d032627b80c891e305447de80f901ea373c801415182da05440f189b318823c7c75d88f1100237ba478cfa91ed605440f1969b297a42fc0b096d082a3) (q (ReplayFast.packedGroup 6 0x146205ac20308da0f141e389f307661b4c49e846b256627cc05a447f8da6459223dc3c718890ece101846d078e0eca236c203078a304c2368d0108f632cc109847f08a61b2c1f987b7128e20e46598a4f1bb6031c390818123a22ee223fd80b04063304609846d1a0232ec109847f0c0a168c673447f91b621a4a488c5c88f7080c23d893d19d511ee842846d1a02080c0c0821323723304ac38c5c88db064c2e78203182632cc23697fb19d511b6c1a8cc11cde250c473919b19cd11ae25f8a11018e0e642a3445f8e8a02ea101c3c9079a27241e2820305ea031a229d4e12a6110e6a708c4c876731347c18c1284070d4c1e28a1104060e6637c984686a727cc1e489c885eb13149d187931422470c65642c198262e4c6008c2b1842096461f40bb81760a1c9708c48850f0b0460883c905ea30bc05d8353030243e4625828725ae24ec9b68c3730724f6a1a9c2f5116a30ba063ca11235a128ca9b862f08a6031a17ac2f518960b0460880bb06a62c741cc8c2925ee246cbe18c1f02622e4435b870e87330e642ea852d058230441e48bff07c20cac96391bb0d3e570a1ccc5d5058230441e4887925ae233c49d884326da35cc60f8c372a9a04c2143c2c1050e30421a9c2c118220cfe1e482fd83061fbc49794810baa475217ac2c1033e304205dc0bb18220b064f7802885730f543ef42978d7a1454bbe859a84db21dc4a294ca817702ec8e28c4881770f241368c2f0baa02ec58e818323aa0a5a05dc0bb172209b461785d517fe4d8c43c92d7119e24ec16f40bb8f2e1f7c15c826d185e103cbe18c290a5a4a6460f95970d7230dc18a80bb1a321b9c31342b98f2e1f6214bd1cf119e4d92143d78117fd09b695991c513de09b43ea88b50f7e02d68e180b484db47144f787d90da6080a133cea31df62792131c0ed0a4641f2130c2132fb1095e1098aba804f13040138cf7112d08e614082850dd908ae7559058844b41647d5901280fb49bca3a807d1c9508461f583e116810826955936a8407470c8b2418b8b722a920bac7230aad05060dd89c680eb01d41ed8f2a81733d342fc8f4880eb014c0288ef923f202e40a0817500ea3b920bac12b0282014c02891f913890546213800682830ce401181511e2e02e4029805123f23c6413b8ef902b601547a080591d2e00dc0a08ee50f460cf44138f330582001c06e8ded05ea121c7a996e11e7905060358e970172014c02891f91df2056c0ba8f13035a069c7998eff1caa03e47a8814110461ffc41780a707423d1479d81eb2ae505d60ba84291e6505d60a88f1707020b0432141518172014477c833f06763b9479981ad03563c4c74b8eff07225a3c41140b980a23be402a8f410ace20dc7a440b383d6271a03dc31f000d01d6a5587a280c3460c18f404b84ee0dcc1cc400f8ace280a003c061000e012c819807502a2003c77380e7017101d675d8f6b009640cc0a8800f00c2400c86d8ee701ce001c7199501043a4354a9a808110360324401967721a5018686d804b206605447de81a71ed63aec03091d91e3d01860259033000e4364b3796e721aa17dc869400f809640cc0a88fbd001e43540ae88f100c23dac86d80750ace433c05990031bd201ec75d40b3809640cc0a88fbd001e43540ae88f100c23dac08b8815105a202403a8567219e158c86d8007016617bc2db818b1bc2021cc208f1e82df062cb5081168167140414b407580c23dac0259033001e43540a882051f7901860259033000e05cc03090d91e12003e86c804b206605ec00395731d76434c86d800f0af201d485a8f1e80eb012c81980072cdd003e0259033001e001c18091e0801f42fc05990c5009640cc0bd81511f7a003c7b58df11036200c03a90d3014e3aea03ac04b2066001cab9400f809640cc47890bf001e02cc0a88fbd02b6001c71981a71d76400c045816f21b601d42b1813f10461ffcb4b80a31e3e032447940758b6e17c43d5810d00e905be003804b20663aec0d39003011623c40bd818b1066200cb3d8060801f012c81981511f7a056c25484a5095a434c86690dd050a003c75d40b3809640cc0a88fbd217e056c0259033000e06b4b378f6b1d7623c403dcdb71e3d0186ab990d28097199442090d509523aec06d80472006001c71990db2c7203247de8f1f0112012c66c8f6a80973aec02390031082435400382130356431442482cd069e154c3d385530a9604ac6808eeb0831011e42090d5008e4364030804b1bc501d62db85d50bde4dc45bb404ba1b6210486a80470aa24334003897b0426158c2be85791f7a433c07c813f0876121c1088822808f3dac07b9647102a202441690d91082435410980071c66018425490db01923c7c048806503120b341f1839f0822432a003c0471e3e227402590331d765a3c003405f88720d92003c007009602ca003c04b20663aec41180751f7a011c78f80070376436c0fa81ff2006432c1a7805f01160f84a638d4d00f620c2059c805008e3c7c0ff90da80eb0ecc023c047200601d40fb90da80eb011c80180751f7a07c486d4075808e400c0259033015204b4104834f03563dac2a78664808f011c0958074808f08ac02386cf009640cc05982571f7a0f7c03a80070376080c2068c93217e05d4418882500be0e0c1c5816f182105d60038075009640cc05982571f7a) (ReplayFast.packedGroup 6 0x1f2413b8a09129a1ae416b436380aa014c02891571fca42a42b38e1c81631b2c3c4805500a60144763987f12a62adc30486b901620b5c7f28f0f21510b5e027807500aa014c022805101b2137426d8fe1214a1f241cb815b05ae57ba19dd2d1001e013c03a805500a60114028806d00de18cc34187c102b60d8c4a8833b0c7a455c06c8ed11002003c027807500aa455c06c8c991da918f626e863521510cee19d925286c71954490833b89ba45ba139c00f05f60f6c1ef91e512821fa44a288e915da2afc9b6833b04e62b3a19dc3c507020154029987f0da2193c32887332e4e08cc19d836301750bee00782fb0a0f2bb428383db80aa013c1ed80748a0f0e2c50f42fb801e567417d8acf0e8a141c1c58a0c8a0f1b2c027807500d6015466685a50ca21c2c02d92b085f7003c027807500aa0bec13983db87b61692139c00f04e63ba44da4273801e013c02a886b00ea02bc4c481eb270e07dc3b386cb07be10a413993dd0f661d34525971d017509ce216876707be1a44908825d143508f611e94fd04e50bee1ef91e51286239c4a2800f009e01d4035805500da0bec328805b073a141c2d2d10309ba43fa17dc00f1ede1d143b392d1009e01d43bf92531f8624cc0b484dd001e013c0228e4f1dad099e3d783df14ea29dca4989451286250447492d111ce1fa41338a632b3a299417d8ee9133e4dbc4ff42fbab3a299402a80530ca20c6402a80530ca21eb453b89bf0baa07dc45a8a5e84cf1d7c02a805326da099c328865530fe2992133c3c50e8a1dfcb938381067608ccab689ce8453013c03a805500a2457c7f6916b203241ac26e94dc801f1b1c3cb800f0fb1071687c92c123b628ba007c6c70f2e003c11487df00d601a42f1821d0bb601540278add0f86014403783db0b6a0bec396808f009e014413385f70389142602a804f0a1217ba289d5270e9a0c8c2434229801e1f0c3f086c70f2e014c02280510fbe1b9441683db106e17a41148955159e2aa45468a1b14ea17543b68469171e475c4218e6b0a2e144c12a88cd119e16943f992d1127223548df93e50ce508a600786c7105a20dc2f487c307b61f8456488411f2e08a41958327145e28b431e8a2890833e5c50189ff141a281431ec4690b46175473542298e8a1e1c029805107162e3c1148a2914be393452b422984520f841938a2f0c7a28b241bc7c307b61e5c3ef883705f726244b8805300a2259c1c58b8f04520f841f4896d05f6256241bc06b00d20874010801f009e014415d81a5055a007c010806b00d20874027805105760694a2e883700da01ac1ce804f00a23f4cbdf8a04906f01ac034821d009e01442ea872c905b1b1c3cb89270fbd1fb6036806b0736013c0288a1b0f465efa3f2c5370b311b1e00787ed238a1f643ef86c700d601a4027805100de1f0c3f2821d131a084c41685e50b6a2a442d18fa4905b263402a8053009e29dc17d904f07de26f23f2c7e115aa01ac02a806d00de17a42f597b30b6a2a4453b89f3073a168c234838f21f51b1e52787d90fc21f0c56a882d155e20bc2f485eb152229dc2d1852d0d8e11a43f288a92b1e2b0a417c06b00d2013c028806d00de08744c68f61057520b6035806900aa013c2f18add043a26345868a769027014c02786d70605099e0358069009e01440dd821d04cd1fb68e28aec8a0f0e3c1c589c48453015402790e909ba3c8a02bca870cb22a32007d84b238a013c02a850700a2003c53b822912e2271c02b87ed1452067452f85d504811fb6028804f00aa141c4b8805700d6008400f806f073e06945708a5713fe04ec8878fe30bfa16d482a4229809e0154283800f238a29dcc2587ed14ae204c51482290a5a17544ff8a9f14e9204e010804f081a06446fd4229aff6297a007c04f00aa0144114984b00d6014c0368a3b0b2a3d1c1cd881322aa429c0074813809e01542fb8be88fab0d3405d47bf8be649bc2f847ab809e014415d8fa32cbe015a03dc6e500d201b4166830900f514860ce9656851b1b04ba540bf89661c4c38f91c8817b51d4256926f051a1ddc36d979d0a6e51dc0b880850a42141c05e80bf1581148629b947702e251d43bb86db2f3a12b4937828d0a4202123d3c6752ed11e8e1c5838301751cbe2d1852d1c0a38f46c44705aafa24d2376c7731f311b9ebfa8665a38a11ea321ce692c65189e94c847a8c2b28fc48f919a8c2751d412586510b3e1e0a2d0d7f508f5166e23d87730ec6168c64a87810ca20e04800958d1b99154ec57879e88f717ac825854b2f8e154c6718c9d06565bcc5f585eb02621f7c1c592291ab62b1c1fa94491a9e11ec328805a8aa75fec2a997c70a96331c25d85570bd65f1c2a5855318b22ed42ea8cd102621f7cb898e808aa7152c1e485530b365c549b192d712765fec25d85a10b9f527409845a18baa155c695459b8a9617ac2cd92b31901166e2f587df2715154e2a5893d17b21e4436f83c917460f8425d85d50aa6155e22d84d48aa70cac5ef874b0d7261bc2a7c29d0976134c7058e608a971f7c2f585188a471d243a38003187112863ad8dad0e81127e027805511ad126e35982af20b9125e3b884878baa4082236d567257e3812235d5532a71040608096328767386c0d48fcc818f0ecc2368203078e27cc05a83c508d6177c063446b816a080c236847b0fbe)))) (q (q (ReplayFast.packedGroup 6 0x2c42ee8272816301548ab83db00d601bc54a85670b6a459a03dc00f0096010402a804f0086011c53c886b004a145403d80750be606ec4248ed6808f0104007804b004a01ec02189c1009e015481c4043801e012c020802500aa013c5088047207202c40218a5f0baa215453a4043801e012c02080251422013c02a8047207201ec02180748163013c02a804720722844007804b0082009403d807525c229dc021c86b008617cc0dd8848808f2844007804b0082009403d806900da0c7c4d3928f1336067c339404380aa013c7448ed6804b00949708ae4804b2ba4010801f0046009402184eb008e02c4bd58aa08163067c1168a43079a0644b8e89e8808f01ac03482291309010e23a80430bce26fa021c47515d2014c54389bf0bc22a840cf95d314861d340c888b713d25c841de40418096003c0238041008602c4536866f130902c628c80b301620cea059c5e50bd225c2058c06b00d208742f4810d00d601a410e805500a202cc2f58fdb22724ccc8a34043808601ac0348021003e013c02881bb043a02c41898fa31d260cee08685c2816301ac03481bb043a010c010801f009e014453684750bbe06947d14047801e012c020804700aa013c03a833b10d602cc1cb4047801e012c021804100aa013c03a839700aa013c43587e1008e2b2c52189850bd2103c1b78a86808f013c02a886b01664e1c1ed80b10fc20114010801f0a2a455c023894b130225b4234846712ea2b847498979202a259c0c381852efe0e42023c05522ae013c03a806900da07dc2f4840f202a043418f8047265e459a26dc05500a601448b190ab0ace1f021b7c9b104b22852021c50706de01043158ac90086136c926899e808718ac28380410fc2013c02189810a12299405785151e69142623a86df0bbe179428440438a0e010c0208053285d18ae283836f008601043f08053159650bc4d8450780d201b4205831f251d010e50a8043081601ec4ca4043942a1f84036806f06de265434280428083010428383e91429141e02083df0fc201b4037868507d2010e3f08053009e286c3158a0c80830f7c020836f136a0f7c020836f1362136c4cf87e1008626b226dc4750dbe177c2f285eb0a110dbe3bd919080831f8402a8053009e0144036806f06de136c3cb85070d0a01044d889ad0cb201d43e0916322de073c26e895908f6267a020c06d0fc201bc283868506de013c31e804100ea0b6c058463d87c6290a283c36f136a0f8c52544db86de136c28385a489b7136c1b787e10042007c011802500da01bc3428673008213ac52184750bd60fec4c2404187be1f8431e83fb00821964532866f130119ce97089bc80830f7c029804f008119be2f584748c7b1f84029804f13360c9c315c6590081136e1b784db0b4b266c03d8a4289b70dbc26d850787c626d226dc36f09b61f84283804380da01bc34280428a0f471456a44db87c626c2021c055009e1964021807486df0f7c3c8877b04cf1b848a1404b86de099c02584db124e29e41f8899f0ef646541f38a2889b7249c025800f20620dbc133806b00aa013c028806f14ae01d426d94f10b6a2aca26dc3eb13fd0dbe025800f2282015489c8489009e01d413386e501b2146c45587ff3161099e007836f04cd0f6e027807500aa01441ed436f8096003c02a804f00a201d41cb836f039e0f6e3158fe086df136c058804f00ea01541cb82db06de3ba44ac436f80aa013c03a8397016221ac26c806b00da0f6c3f085e3073616941b782fa87b702c4027807500aa0e5c16d886b09b217b41ed81930ef659c226dd0310162013c03a8055072e0b6c77483db93820fb44ca4397a282137489c404b801e249c025839725c229da1cbc04b001e099e133850686c72b544de825d143d0b5e9708af884e72644114c21d067503ee19389fd04ba266a058c04f00ea015402990a509ba42a2025c0b1124e012c53c800f009e01d4035806900da01bc07d8991015e3ba44e040fb80aa003c02780b1124e012c53c886b03d607dc07d85630bba2ac42ea822881f7003c035806f0b6a170a025c927001e012cbfd8ae1217a03ec52b836314e903ee57087e100d60154027806f10d6178c96f85b5067626244ba898108d24d0a025c00f0fc242f43cb892700d60154029804f00a209cc48d92df05ae4e1c337833b12f226044e9839722ae3f948548461042a262430584b31296158c3a2876101f6012c1ed4397809e01d402a84dd22bd0cee0278055270e01d40288e91038613747f042d780d64b7c007804f00a2297c4b885d5143909ce007892705ae09cc53a8a5f0e8a0cec1b1c97113fe01ac028806d071604ec1cd8fca867710344ff8e4d145109ce007892700da01bc3f082d7314e013c03a806b00aa21ac13981eb0b6a4e1c1cd85a508524e541eb87a305f7210450d42738ca21f841399201159d09ce3f0865104e6259c5028d39141909ce027807500d60154036839b04e50b5e027807500d601540368a8d14ae0e6c501827387161692058c927001e4b840584267801e4b82058c00f009e01d41ef805300a2099c8f289451286250447382fb07b609cc05882d709ba3f948548373143d0b5e02a805300a21f2450f40b18ebe23a43658789001e013c03a83df00aa014c028806d00de0cec05886510d063f0c3688a1706c6137424a8e65214a) (q (ReplayFast.packedGroup 6 0x11c7b089790f7e260496088df231e2632023c181003206744b683e721f2263402392d71292524c4c44047a93250944af402580d601a40dd821d037600643d7804f00a200940ce84150e5900960dd800b00d601a4036806f1ec201b403481bb00a201ac027806f15b61e5400c87af001e17cc27a84ed0d65002e005802500a2013c12040258282002e0358069001600948a481dd0439009600c804703220fb41f389fc801700640058025008f0fb44b34025801600643d7802512f2067420a9148804b002c0c0806b00d201b403785b71ec200941d89148804b00646ee87172886468c4c6400b8302006402a80512e72064c0c883df00161a8451785951b3228b2005c19303025ce41ef802500150116c6f8044804b4b5c4a48019001e011c9388a9d28f645ec0128aa0808f4b5c4a48879119e624a005d73907be0064007806900a6013c028806d00de011c025878f01664b848568feb1e9641a40ac800b21ae1c04030c0610a5102ce00c876b06560eaa025c1d713d5011e00c805329322754a1283d7155e0f244518e01074e425c54c823d049a41da022c1d714ed009602a80530df661fa00cc0193096009200cc12f004a0064007806b00d20154010801f009e0144036806f0a52127c26c8add0dbe1f0c2f581a500f6087415d8959063e26144b6830907c63ffc71f8eb71d6a3c6a00cc7e1001e1c043e980b3008a5fec02381350032081c207804b0fc2287c37382fa8097015c3d1815301f6012c56783f5149503ee52783f515a9012e036806b073a014c3a2804b01f6423a025c04b0baa154a103c05700d60154029804f05f2081c34683b3152228b45018a8d23a6268a00cc045001e011c09a97fb00da01ac059839d0fa61c043f087c30bd6006417d8a1e8033013c02982f90f46054c1f4801882a726f44cd89b50aca268a09ac5e902a5011e03582b8808b1f4c00786fb0e0201ac03480530042007c027821d008a594c51d8ae10f863a4c17c882f0f563464114404580d601a410e806d01660e743e9800f0e02014c027804504aa4acc3e182f9008e04d43f6825b1346280c8e98a2c84b7168c71d425580d601a410e80570fc2008400f81a50f5626344c0896d12be26244bc897513a61d14a4e8761064a121a059c00f0e0201ac1eb80b304aa1cfc12d82730573594c2f48a3a84e71d6c2ad425b8e7e1ccc1eb87910d590956036806b07365162059c06b00d20874007870101661bec02d87d300da01bc09a82290f563d8457085b52add08a64b3895912da5c544be412f825e009209ac06b00d208743f0805300da1f4c50f836315da26341cd838b0426408a097c12f001e1c04947412f85723ac2059c053009e24fa02bc35300ae0f1c52740b194860c244cd40ad80a601447e880aba1360dcc872407b80a6013c1704057879a0d4a025cfd31c71011e4c6898912ce25d42b2896c808301540298040808b1dd43f24043af5627da012c0250fc201b40378043008a4bdc02592e115aa2b94548810d2022011c561404b924e011602187e1009e01d4007806b00d20154029804500a201bc294804b14ee255c56a8057131a02ac056821d143e084c2388fad20be096c12a812f026a3c0202bc7e115aa015402980511236287c5488469214a3f841b18375081e44e2025c00f00d201bcb7c8528808f1a0432984da80871f840278075001e1444034805500a60144037804325ee2b843ba85370a52166448d859f008e42bc7f6915f0bfe236c46c88e724b61fa49f2804b00ae299453a86370c6a3f0a02bc4df250616fc3888717039226044c486350ef9012e035806900da01bc54e8aa9261218dc3a293e0808f1e5c027807500d601a4028806d00de17544e98a5f015e269c93495751ec23e8a021c0430fc2003c035806900de2a0c2da8a8d0e8a011c2948a570da6012c2ea8a7d2aca284c45a91652ade28b45408181053a274419286b907960ea2025c04f00ea0154029804500a201b48578fed22be0c648b9846708c21914253815d000e454406b82751e29011e3f08a8300aa013c036806f15ba249c53e868500ae17548be4043801e01ac2b180472ca6010a023c563001e01acb2985d5001e01ac02a8051008e3f847f485f907ee3eb402587e1001e01ac05897fb2ae5011e2ea87e1009e01d4007806900de011c2b4856b0ace45d473b807b0a521b4c0589565142655bc8b2829d016611a426f84e126621c7455b40b39452298c4e786b91cbd02c654e846914bd01ee3f0805500a601b403785df153a249c85590110d01011e02a805122b617e42d19161008e4f22025c5eb2ae5011e0a089890bc62aa2021c05500a236d2012c02515624b8457c85d5001e1444035804700962a5429b804315e201ec2cf9421144e27ecb2a985680f72a5457887450baa010c32880550bfe236c46c845b11ce496c2d3877d0e2e4a0a025c00f004a2ac49708af9008e17542b1917b202217b2023c5d500d601bc5788047152a16d43fc404780da01bc02186870d061bd450b404380aa014cb75831915b1010633a987e804b003c012851f004a010400784f5098a1e4c57482d70a9e1adc00195652ce227ec6e28a5280834e8c012d7ab1bb60674035806d00d201bc4c8804f00a2087420a8ebc801f01ac0348055009e01b4037800f009601040128043008e29e4435851500f6) (ReplayFast.packedGroup 6 0x8dc217835f01c219a442d437f84260f942188a3f11010dd611992f086df1adc1e483e30e2a0c241b78881120a10cc2fd97cc86df0f246e842b9a6ae0ae46b2436d8e5263f21b1c3cd3196466a1a9c32507ce0f1cc788a8e86930e2c69883c911025f2205ec479017903ae35480eb0f390cee19283c707f90c7ea0885be863701a48a143198baa1d1448c4317a30e4dd2189c167291d002e00584a08607002c24d42f580160bd2013c00b004d0bee0058f868053002c01442f98016470a170c00b19ed0b5e005873c859f002c87b42b980161832159c00b217109ce00586fe84bf002c2e3425b8016361a004c00b001109560058c9a849b002c6d941078016041a120c00b062d08f600587588473002c18d422980163d52111c00b1461081e005837e83f3002c1a44073801601ca0ebc00b0b3901c60058070838b002c6df41a5801636f20d0c00b1b4d0626005859082a7002c6d84141801636ba09ac00b1b5904be0058daa81ff002c2c540fb80163692059c00b0a8102c600586ae815b002c6d040858016111a03dc00b1b3d01d6005891680df002c6ce406d8016151a035c00b1b3501a60058d9480c3002c6c94033801600ca02bc00b010901567a1911e80a7002c1e88d5880a345142fe913e809f1dd46e095532a722a4a025c00b0da636c2023c7710a25010602081a1166501064b089650dbe1e1c598804b164e1dd42f2804700822cb423c80bd2839012e023800b16621d1435b878712c2259436f87910f3624dc47c804f0082012c5968afd23ba1044b9685cb055a065459586510c1e4ed46cb404f96621d1435b879b12721fac49788c7126a239c96e876309b2177c5948c950b46121c48595fd0cb219b4300878101fe12dc4ef836c80972cc43c3896112ca1b7c0208b2d23ba0f7c2058b230c2a012a023c5d5008e177c594404b80062c3a023c5d525662ca2020c7450d6e1e6c49a88e7126e23e4968860b0d7a196431d8b750ec25d3cbc8804104721bac0b484af2dda242442282cf0446097a020c6bd0cb24194ade86ea804b14547084023ab6e58c2010c6d30d65007e35f8fb280331ad4453400fa2ea0fdc8b0400ba38a007c01189f30032002c3d7800f00d60154027805100da0e4c50f838307da1f64576802100ea00948058fcb21fe1d241a6898d01f202445278189081220c44de88250d9a58ac8444023801e002c00c87af0fb20094036806b003e0e74020802312be25b44c489670e9a0f341f68b3f015a5b7c8f48419075e2614182804a80830f9c1e480411c5e1f52020c9c514361d34192875f278d008e0058019001e013c028804107be0fb41f882010d1a27f44ca82b300450106005801f0082011c00c87af0fb2175445a804f00ea01b4035839d00a628bc5028fd31fae47a4849840905a6269a023c5d5116a2752020c06d00d6007c1ce80190f5e1f6402a8053008202ec4e2875f0e8a1e8c9f694d5212643fc3bf89e90ca218d4c3f89e0808300643d7874d079a1e7c49791932926292c50d802124ee10244da402580d6013c02881bb2ae63e8a011c053009e01bc1818813213d007e00f8023004a0064007806900a6013c03783df03f20c0c40986e30a5100960118025001e0f5c16386a500d201b403786f900c10096011801f00321ebc0078053009e00949c483031c5210540dd804f00ea0b34007806900de0c5442485291b1e460a012c023003e002c00c87af0826009401089fc804b00943b5832b008226f40cf88b5134d0106a7583c913e1009650f819f22ca2812011c01f00321ebc0078053009e0f5c15481f9082627c401189fd132a0f2488d90951e5a38a416990c08047006400f82a90f5e104c0fc802180d6014c028806d0fb20e6c7ef401fae3a002e00580250046509400f928f149e1a842ea956f145d007e00f802500460604007806b00d20f5c01084cd025606e42ac821d03221a82010c00f0a3e1914029805530fe1be400c9425225a293c35083272ade071200fc0250046509400c87af001e01a402a8021003e013c036806f0a521f6c25d8041063e0aa43718d3300f607dc894404187ae4a3ca3285a4804700940058023139206744ea85d5231e27ca011c023008200643d78a068083008c01280190f5e003c035806900da01bc294839d008206740c883d5300655cc2f987010855010600c86a11452292c534894311ce466c51685370ea5008e01280190082249c0598023149e28a402b899b045a5ca45178941235e1fa49b68a328047003c01182ad07a64a3ca7386451a31010600c87af0fb6003c034806f0a5200940368041008e1b8c18f928f0162001a023c4bb225a293c5218057064e1d3435f86b731c1010625d8019001e144402a80530db644b43258a4f1486015c3288efc804b002c0c08019001e01a402a805300de0f9c01291c501f6526496b894924e2011c02085290db6193c3ae87b480831ebc02a80230166010437989231146288c54040fb8302006487c89f281670aa418a804b8dae4e22023c01915aa278452d85d5153a064c4c04025804a0064022c18121f100961eb9425030200643d7800315ca5bec379400b804a06440c9800b030200648e28045145e43e45574045808a293c46f978713f901161f381d711d636644678a910bce0112012c0250016060400c87af00d601a4029806d00de))) (q (ReplayFast.packedGroup 6 0x22c14c828185d6028a006c55122623b2c895856302d20a0485082770946037c7e88e5101f2022c1138823104e1ffc407800d01925a5c799400d82d205cc0f481eb1e66446c0698c0d2c8a0b5484d90c501da0a24231800d09464484b219124850305a40df8277834e40320dfc1bb02d205cc06f8fd102db0724b368f3282b7056c8904169a09a44bc0b485f9225505a689881770aa24474826912f0bf6449476581b52dce3cccb4b8801111e5a4c3bc912082b7037c7e8855102564474249913317365a14055411988d6439206fd131023207944d5811903ca056c76580df06a644920adcecb05a243948958169037e403408c816d03ca056c890858d2d3e37640178f7f2a0a2304892415b85a2056c0df83292019056e0df900d01160b44872811902da0a041428277218a44cc0ad80fb22490ca6895803721ca222474e42d182320794b4d94bc837f0ca408c415b891e447208cd04d02b604640fd89aa823358e4806817105a2413479981bf1e4a44841ec8f7f02be03dc1ab90c72236109486282cf224a5a44406881902320ce49584357948e446c0fe89aa84fb10b40034277a1ca09f413b907885d72004447969285a341342be815ba25617e4897415581b63b2a09fc0f9009206f40718e62825305742b3911d2266123401b804902b6431409f844f2bda222c43e889508de04a431986350cc2136484d82d100cd04fe0249133223a159c0ae815b218a167c21d848d006e0bac44a88bd0b5e60dc33587e701b6413409f815485d7056c862848d006e11bc09486330c6a195432b84d92136523c168d62501a63cca0adc48d006e037414187f10fce523c4468895089e1954237413f82ba4474a6f81bb034e403407c844d2c0204fa0aac1550ace3dfc0ad94df052a0e4c0dd835682b7167cc1b88be82ab167c0bc8173306e22fc7bf407f82aa056c0ab805721ca3dfc148807e82cb4134872816500721fc499687e7104205c47e880f519b63f4482690e502ca046c5238383223604f439383b684ef4394728827705020a1484d90c505d644ca14cce5101be034c8928f33029707a4064407fa0f20a2c84d82992266020c03a8007007609c403f81a7201a3b2c06e8d4b100220fca84911d02963f442a890c32255052e081881122360b440a58de703c23cca139c27323061912175d8a515ea0baa276c1630072125459044eb8b06454a270c6e52a6d137eb15850d0ace11ba03dc28900f5136e259852d2391131635f86c11a0d12de49b89450e1a4aa2250d39d0c7e48fa24fc6530d550e361c682150861126e9f7890a890f1c7c117447b8e920f9c1c78a7e88f302bc18486c10a2a0a34481884d113e48ac8644477b12a0dac9ad445383222b5a21cc453087111d63c584b311f508261f1820888e30f84233c3832f51005600a9614821304249a692cb2a91111e411960286f714543b38bb285d314fc2e9800a850f158c2d1821320ce4d347d6422ba38a339a0e0c1bb030208340df8fb903823cec9a684f7045507463a6874524060a1a04dc09b116902d605a8bad176e168c1748bbb06f62e0c3a481d086f702d45d682e917762edc2d1942517721d140e842e981aa5fec57f91c517722edc3a280b5175a2edc2d18763088e1e045cb8e79123a04ec43288b106f61c7c2b740d5976e02d45d68baf05d22e0c8cd891f24b61fa406a8461879a0b7e2ea82de85d302d45d68baf0a5a2edc2d18763284a2ee43a285d50632573c3288bbb1a322ec48cf86b915a6195449a89392b960c8419388e70fd62eac2cd92a115fd0746a1c8b96816b02d406ad1c5177102d605a8bb50d6e2edc3a287970a6e03545d785d50f3624dc49a892f25a223e4473919330a62eec1748bab08f617940e88ac11f390ba62ea87451cea40a48128d4683a31dd423d85e51582399a06ac537176e02d45da8745301646e45dd8bab0ebe614c4a2894311f2239cb4c93e1176102d629b8461175e07448cf893b110e24e43f5892f118e24d44738937114a175405a8bbb0da61dd43c88bb70e8a035422393b9064e184c5d584b325061c5c2df86030efe060428886512fb65da423b8707060a0ba421b83cd17065c1c00540d5888e2edc4cc899727720c9c3098bab09664a0c38b85bf0f021dfc4ef85ab0bfa194433597db08ba139403280d52865118605a980b1775111e5db838b172d07465d881d1126a239c5db87450a6e633c193876127c107462ea8bb7293a46d41e68b82816b2edc3a2875f016a2ebcae7852b03a22ec4223894311ce4f820e8c1d117062edc3af80b5175e158c35c919f266a24d449788e723264b04715978e888f2edc53492c11756607c19341d1816a2ebc09581d1236a2ec20e8cbb70ebe1d142b186b9233e4cd449a892f1756239c8c992c1064e5e3c93786510efe0e047c740b5976e1d7c3a287930a7e07444a1894111ce1fa495988b527c22ec49b6819b016a1d6cab780b1227502d63cb80b483a32edc5348bab03a22b7a215c6b7079a565a161c52d05851026bb081b487ef0f9421843db836a16a40db43bd87be18a21d9c30528c90ec60b692de875f537c44d8706875748146e582c887533d0c6bc43a781260a8414f941086a705b4ab9434982763f2a11bc745069102b63ad832d015a5a8a070c7470ebe0f9c1e38325071e40ac43d89632b4e0d4c0b3887f123a) (q (ReplayFast.packedGroup 6 0x323c1b98b2b191a1d1414a835b1922176c2f2836486e70a541ad8c910bd231cc3738c650bc631f4296842b06fd0a561b9829486ff000c5fd437386b63244707851886cb319497a8c7c86b7011414ad1c5191d06be3ee800c829f0fcca3d412587e635ea022c04518aa04940a78c7d033a42120a7c5d5008a31540a781af07be02dc4758941119e1fa4230820717f506be0228ac918a9053e2ea804518aa1ebc595814f07e602da0a7c8df03024fdc0144125808a3154632812518fa17541168d1f078a322c156802901e22e84b8f8d8c824b011462a87af033a5eac6ed4045808a5eac0cf8c7c808b1ebc59587b118fa04940228dda824b2cac3d882f518f902162068c5507be02145fd8ab90c2a31ccc1a8124810b1d143738c65081a31541e483d7001a1f0c042822f25ae24ec3cf97fb024b175463e4085817e4c4463e4009810a0024c238708810b04ac1969209052a00243ad81250da65c74aaa83cf010a1c0c8f38682824b06bc394875b024a506c196814e824b0cb4092814f852a0cb4a9c9208824b0ee419680090cb60eec81e4009824a012c1ad814f0011035e06b8c98824b5c7c077957323c204921adc32d0eb60ba41ad4085865a1d6c89680850486530cb91435b855a5a8cb7d84191741049609289f8829f0cb4095814e852b0a546eb414fa4125ac468b40b38066053c2c480b286af38547ed43299f0a0d0483d42259c6a0892189c12b08b6346483986310df64b6c0304303a1660e5488642ed8d6e12cc3608d470a2a0a3442184e709c617fc301828301ae123418942e98a6e24b2168c6e500f10a660bc91fc84ef06440da4269894a12b477840218f220082028c05120ad08f61cb8f3a843f15848234203a3aa24bc46391de837f1da429693e7125e1e84344868f08b1048e3ad8f0b0eb60ed416382af05c2048c15941bd8c9e5c3c324416d86560a84364825d26de4c64a7688f50392627a0b4c3c706fd05963c6891482b71e4c17441578f1a380a0aad7fd08ed054e36c86ec82970e7c7e440eb8f2203aa09fc331047903a628180e8827b1d2433840418dce0102094c7970405046e39b830282330fcc17640fb897a562207ac6e50a9503c60a98028817b02f4ad940eb8bca0d6a074c0e90969038e83a8228816702cc22440df80d236a426940d99cae4532068c4651eb503260648fda8197101c5f740c986e6428a055c8c7074e16fa043c159027d01fe2d080ca80bf13e471880eb09dd003602f8f3301be3f440068f7f01ea055c08b881b10065a5c765405fa26200f402f9121214200f489580df1fa2159c72896e7201a01fc0f480c91d96128c255812880ff00347bf80df1fa2021c826405f807a00347bf80df1fa2017c03f904d272a5b9c8068087837a3d0a03fce5103d201fc24e80c880ff00f4850405f8a0200f489580df1fa200347bf80f502ae158cb13911d022e206c401889100be44949ca81e930823b2c043967a80bf017cb45403d807a44c2024cd712c8d00f603f803d2cfa3ccc0068f7f01be3f4439d8eca807b00f4826800d1efe037c7e882131e8638842b18387023100f603f803d224a037c7e8800d1efe03d40ab80490fee121424491210af2550480f407f807a4494071904d007a449406880d92a0207a4799403d807a00340d9957502f612a406f8fd1001a3dfc0dd8f66807b01fc01e856301be3f440068f7f2cc63d0a03fc03d0ac600347bf80df1fa23d0c06f83b72dce44c201ed131007a03bc7ca403d88d600347bf96e701be0edc7e88e2109523944872811b00fe0dcc0789133213600f474c407f84e6046a01ed0e5209a05540068f7f01be3f440248285007a059488e848d015500f6872800d1efe037c7e8804909260a140b2400d82d209dc0b4816d224a03bc0b9966101be3f4407c803d001a01fc88e400d82da449400680df1fa21544895962b226202ae4ec912080ff05a4765808b006e00f406f8fd101f205b489280ef001a05cc02480ab100244c407d912b0952015c14c807f04e2294409e815b0fe903ee0b6912502d23b2c077800d02e6037c7e8804902ba58ac2489121093a13c402b82991ca502ae0b69125001a05a406f8fd101465a5c02e80dd1e6604f486280ab225644c4b1581e912de4482055c16d224a05a406f8fd109520b3c03d80aa807b05b4892816910461ffc01e912b09523b2c04581bf014500f641180df1fa2057407d8f3302964474248882b118a223407c816d224a00f4255849d226644842b384df089e19542d7403d81be3f440ae80fb1e66052c88e8491007a209c0b4816d224a03bc0b9804900ae087c1389214843f05a476581bf853244c20a5c16d224a05a472884a3029644c207dc0fb01a63b2a07dc09101be3f440ae8827101e208c07c816902da449407781730092588c16681bf218a03ec899949f20f20a3c02b84a3093a4474890803d0876137c84087e30c66426c10f8268837f037c7e8815d101e05a40b6912501de05ccaac909b1dee44cc24c82830e6a3b2a0b6c16d0a22409a0b6c511214100360b481a72262037c7e8900d01f20b442b1816902e600348908ecb011606fc0dd816c837f44ac06f8fd1044e208c85087ff093a0a64051400da01a037c168800d223a10ec7e880f92256158c0df82272c020d92168c00d223a05a42d891310af244840d3900d1d96) (ReplayFast.packedGroup 6 0x30540f086510cc6346466b41e18b3a0ce4b7e891f0fd210e479741d99fda051e8b9814703b2078c0f0901922963d3404884931f1a058c0dd82f707ce12420a3c1470a3a07f41fc914a8b8b16046578cbd198e1d2c4bb44198b020caca0142b5882a465420c409f856a027a0e2c5c5038912768e2849c8ef347146ea43a7a38a0e9a226d1c5089913168e284c480ff471403f4627a38a189a291d1c50a4510e68e2843881eb471407a42c1a38a0b02063d1c5018d1d9e8e28f768eb34714bda450fa38a143a32ed1c50cb911ce8e28472829747140a54753a38a3e0a39fd1c5262d1cf68e28d0089fb471427e44c7a38a131a39bd1c50f8d1cd68e2965e8e5b4714c414727a38a634238ed1c524591c368e298808dff47143e646f9a38a5d5237ad1c50ff51bce8e294d28ddb47149bf46e3a38a23fa36dd1c526411b468e2931a8d9b47144db46c9a38a2ab2363d1c515551af68e28d568d6747144dd46afa38a325a356d1c518b91aae8e28c848d53471463d46a5a38a2f72350d1c517cd1a368e28b928d0f47145ae4685a38a2f4a341d1c519651a068e28cf08cf347145a94673a38a3082338d1c5161519be8e28b328cd347146a9465ba38a341232bd1c51a49192e8e28b7a8c9347146604645a38a304a31ed1c51a7d18de8e28b648c6747146654631a38a3442315d1c51a6d184e8e28c448c1f47145bf460da38a2e9a2fed1c518d917868e28ca48bbb47145a245d3a38a2dca2e8d1c51abd172e8e28ca08b8f47145f645c1a38a35aa2d7d1c519fd16a68e28b768b4f47145e245a5a38a34722d0d1c51a5116768e28cea8b3747146b14599a38a34822cad1c51a9d16468e28d028b1747145f54589a38a341a2c1d1c51ad116068e28ce28ad7471467a4569a38a350a2b3d1c51a75153e8e28d5a8a9747146004547a38a2c7a2a2d1c5185515068e28c308a5347146974513a38a2db2265d1c517c113268e28cf88787471461c4335a38a345215bd1c519a9097e8e28d4881430374050406f80de0adc12f83c30992132c19a80328a1b07ac8f0450982e64b7c16345078eb604ac85d81b28a0747145664501a95a3c8a27cc2cd0376084c1f79867295a3cdc7118f4c89eb1e8c5d244f18eb604ac030855e89df06649db44e3861a021226fceb3045d12d61f68c78895b1e8c02244ab8b465154a6c8ebe821f34f40018c32810b145427384e3010a043a17bc0f7198a045a02fc05f05ed129628886b502010f060d390ba8423084408a426f84de3d8c1f983c0821705c4085449d8fb21dd43e64493825606b4006839503ca106c888449183ca0f7cc0284911ee604ac2494491893a12441ca449d87be60140f2849109275cec88844918a6e07840a383df300a1d6ca1097b3000637cc2c185810ac2282c0d282410c8e19e21fcc3df20d6338421197432219032eaaf80cb306a1e4c45a92b3301606040cd83f90eb602c424943f9925e33ec8c980bb07f22d0c674947118b50fe61e593a107f212445be40cb819635fc22d849c82b7176c0ad40cb8e5660fc3ad8757306a1e5c06584a519a5032e3ad80bb0eae559c1e596a90d7204c45b58721116a602c0658181234a355224ed8350f2614dc25f92b32d5a1744249819b033a127405880bb09562dac52d8cd289571e5c252c0c726d912766748d5501621ae4ab380ba892744ec82d444f8426113a248c3f307ca33a21ffc1932ce10e9619283ff0749123e29687630c164f2c4a7448d87de44521fbc3c707ed070e0e18f9f1e0a073c81b4489878e060c23dc3e51c3d0386070866308f503561f383f101a911de22585112af25604378401f8ed2007a237c38b07da29ea231c38b296d03060c780c11c8d0536a46814d03610c0e8e28b7b06062df423786b70dca0744231879a88df17545b188b52aca060487c8b428607000c8e28b7b01761b943ef83cd001a4234859839522120c0c2ea85f916c64114232c1a91169118e497919324fe2cc2230c8f725d2577a22cc0030175113e19583eb0a5a060ca368835220d1136bda8d68889304ac2ac443b8cfa1dcc9fc442b8d963e82203d1b500890f661e487450f1a1a2c6a2963080b71944331805b00890f560a694af1d0e06c21ddc00317e50ee687087c321bd056e3ba854502b50ede8da8b68876b0744c7543a798622f7469f97cf1995008e35b8022838f2c9c1c58b5a83873bb40e181c686e71254b744371a38a1e92129c75b04a50d6e07c8370852b1d6c1a58740810b0a346b098aa808b0a546458045191e0d6c1b94045810a01121b2d71f005102161cb836518e60a5464586d30eea17a4be187d1191a02145cf4397808a0e5c14a8c8b06ca31cc1d38c7d0e42631a1d3c39718aa0cfc59543979656559463e80450f2a0d946398775072e0f345fd832d22a50e5e14a8c8b06ca31cc3ba82130baa3234a4e892f1276231c443853717e22fec1c78431086e0f7c1f783052cea2e7c63298df03021704a4a436586ca323c1cb8045808a32421cbc365191e32343a285a3072e0e9c63e97fb16563374ab28c54874f0d946478295191632343a286d32fea03c463284db18a90e5e14a8c8b0da60d9464785d518fa0dfe17c916486cb0a54645836506e75be46484365991a168c646942523462fec1ea887b18a90a56646829518e61d8c8e28c8f0b463e4c1bf4295a38a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc65f865707920f8c55c8137017604f68da8d1280db02dc65f8657079201b417e8d0e80db045cc7386d3097e01b208bc0b7197e195c1e4800d07ae045c45a8d0e822f02dc65f865707923fdc05d8a8b151204f45ad86e719de045c2ea88a111b224143cf892f118e33ec176963302622f44369840f2a86004e0098c78827b02dc65f83250cae0f240c183e50fde4f4c42e86b903f2344a05bc65703162f4405b8b5b07de0f4c09e81992e3a02ec1ca902f079a0ee40064199827a0664c7382218da603c20ccc1990cae0f4c09e804f001a0f3405d8bf1281a018209ec13d016f5594687865703225f1cb8e80b683175594687865703162d6ca5097c7016d062e32b81bb027a4e9405d83cd022e2204c818c78827b04f45ad4035858e628401a82330896396a09ecc79040e349c32b823b0175045e3f4925b0cae4db416f8d1327b6343a05bcff70176175405b892f0f3e0f2c0148cbe816f349c2ea9193096a02da059ce1308620a9410a8014802717ac84e86e5037601443d18395002602cc65f40139fee1e8c0098c0701fb03f4c4e40138eca175419183cd293a24dc49a892f0d362294430886911ce231c29a85330dd204f4a2a877f00723d0c13f85ab0b5a03f46bc837d022e28ac65383e9044220543fb84b3002a004c28b85bf012213920b1c3a90dd10146be3909d0cae0e2c32483e1065601441ca81630c4e5f4c34285a5158e46d419a4163a13a19241f0805108d60e54195878d0cae0e2c09587652a9250842ac852b0a76116c19a86090e8e5bbc4898251123e06f49dc85a480a35f1c84e818b0a8a195c1c586492ff60f1c31882fb02c6014426b90eb08b617ec0aa97d90d090bee31397d30d0a0fd42d2418b8cae0e2c87a83d700e5058e1c58339072a43ba028c78b071e17540b190f500a2639c37d85251a3243c419a818b21e619542dc85a5200a18a4221819110ea0a749bb8648831738dc19187650e925bbc6c58251031640048d090e88317117431a96a70b49058e1f083e90c921a1402796cb08a6639a064c339213a1bcc35485fd2ff6466c2d186ab123a14b4458856d129e1174357877325ce5a9cc67864f0dfa1bec7614051871e013c3dd80510f161cbc324405187c243c2017c0510f220324316802f0f7600c4adf8163072a19bc32585470e9256fc31b878b07160bec08980f10bba1cf4b8b83e10dd206ac71b90ef10ba062c80242fb8a6e192c2b1907301e2151c191838b0bba1cf41f08f6d02aa3d0c3388d79260a08ba0b1c75b00a6454c09591ed0b6604fc51c95730361014631680c9005e00c4adf87bb0f2203c4028816316622c945918b0f16521d1425983c90eb617548e4879f0a5624e43a087eb236217542ff8511027d058e372879102c60e04859838b0eb62d8c8f685d5227616cc09f87012ae624020b1c56302c64eb458880fd017509e63b28d7906f210c413c82172fd903f63b2874507920f841958d3107b2219c4408d7906f210c421780fd044e085c2fc82751052154c41d41638ac6058c17d8b4316c60f842ea8537025650847c089ab1e863f5217dc745313a515459d891f0fd2467c135d1b51679058e588989d0175014619c83cd0e9a3a541ca808102c61d940288781313a247c59d81c7a4b61fa416f416396862d8c059c3e10baa43ba028c5ad0eca1d340288b3b23a634c4582891f05f60552040ce950e9a0f344b2896116622c945918b2909660c942ea91c90f3e1c5c29a8533126a24bc43088e7118e0d141a3878106be16fc11981630ca2061cb678015046a0e5a028c3230eca1d341e685630baa1e7c87789350d360fa4430886911ce14d4374935f022e3d0c40a837d1f8a004c2c690fc806300bc1bf85ee805f032431687910fa2127439187330e62013c0178687164e2d6c0e38b3923a60f84c4e8b0321e2167cbb591b700a100be017866f0c9617741c583e10b46451423590f0805f08a48ee8791005e2d0c375938d167500be21e8b3116e20f84234913709064f5c240867f005600bc018808101065554059826b1dc110f62b2874509b64e34594422996a219e45928b490aca2cda09ac331065e04d421e82288c5b639c064446d8e8222d40cd80b081934b9c3e787cb0e661d743ba804f0bde032431d846d0b521a1c33c862d1172144a31dc303026111b62368b5716b22c9c31d918d160511b62d1878f166e2d3c59286b708da1e760018b128f1f168c3a2878f16de62d48d78b668f1f4bcc6be91af16d103263e587310eea013c064464d89e61932064d2e70f221e3c06487972d365064a1090b321e91e5e47e914a8193554c235934d21ea3f6c859812b1f0a0d9c0648e208f1f46f41aa43fb87f6060c79d929f20251dee83587a922950d261ca811520920d22004c3d1001119666f9965c8c77196435b985911c20974968863b124a17dc7e1404f809e00a2094c12918111ce63af893512864fa4b18449b8baa4a8446c925b0fd2126a375c5d50a5a4a0c46592dd0632535c4a790248ad3563c15b410f949a15a4619810f065a311a087c56918660f44b7d8569021d0bbe07882ef251d15a652683d30ad20f3424946e986465e7a0e4d01b1fde07247a84493b09600320d0c1a1018d01ce095945900e61ce409f86f7092302740db43f98d8223a447c861f0dd65e2c1198511060a1ba20f0cc5f0006) (q (ReplayFast.packedGroup 6 0x2d3c5a482ef00aa19e401a8249009e2d443b182df16961754296879f0d36012c58c42df96a219e45a480550a722fc416f42498cf22d241778b552ba609245a542ef8cf21d145a842298dc200ba02ac05504510b7e589836327b62d32164c3e30c29015659b805507c22c9202ac2c916aa2cdc02a82df162501562b18679006a1d341928a3f10ce2d441c7980b169605cc4318b2500aa0d1a059c38301661ba216fc679164a000c07e8b5085932cdc33c819f169643e40c088b484931ebc4fb4243806a071c0cf894115bd052601a81c70291065636c802e8233046421881951102192c5a18a3f017506563af8c57125619c20b9c8d112760b7a094c035025250ea082c0350f4224ec443893511ce0e3c1af9199086215dc24c866b042e0412094d289320500d601a83c502520cb41568729032a03c416484ef058e1a9c1248243006603fc027920f17e21104af1415baa72156a094c029006903fe196872905de311a071c31d058d00d61e483c50252000c09591b501fe00d43c9956f0a72167c25f9671119206040719159016a5ca44a2894711d21fac179815b02e62c8a179cb3d02e7084c66f415b82561d6c29c855f089655bc2cf86b90e961884a1c8233019611ac1b040e399a22d0462c874b042650e4ac380cb1979018e095875b1be6555431c4035806a0f240948003198e03fc095875b078a5fd4b7d81b9281a06dc65480b5041a0604629876b09622cec0c7818d01c500d601a984b0baa0f2407f8063025200d400191b502b645ecbfa85ec80c70f240948035000646d407f815b02561d6c1e28537283637cc2d9984b0472001c21385d5221a018ca9c415b99a2467c49791931b0503fe1e48035025246d466b800319ca0f140ad93e512721fac07f415b8baa043c50882f90732459207fc3c9006a04a48da8cd70e961ae40018ce502560f149f2893711d206e407f8123a5221124091945908ae01d207fc20d0b3e18440bd860704721444a1698472b5902ae8d88600806b00d436980ab0f2204a41e280fe82372ce4b928b2281ff04ac1d49421037213ccaba9782806b02ac0b9812907920f145a0803502b6046c6638a11281a0f6c92880fe82b714448da8a1119a253e42e2403582e60f240558b4102520f140ad85111976331c2ea91b519a21ae43a5919f006a24e43f592a10b3e0bcc65795cb0a565082179c7910dbe460c2f2831682b72d0408d815b198d046e10985d530360bca055c17302520f24055811a85e746d4668411b8cca5fec8da8cc719a217542e285e931ce45ea055c11b07925fecbfa81bb02525ff48da80b50f0e33245248a451962334c2ea84b30d9e182435c874b233e572c49b892f0a6614d40558908823704a41e282f3281a1d6c369811b05fa24b208dc54300d2046a17ec33100d2008415780b085e70bccbfd97f50da61e4409483c5072e0bf4492891f25a21fa4369879102520f241e297fd236a50341d483b50dd6467c65c43b582520f2405a875b196e314c4d283272e0a04ac6f9844487535034095849100c10e5e2cf812b284214f4a0681232522345c034919685fb0bcc3a283c928aa3144bfd86eb18a50bce3a283c92ff65fd40948ca90baa46d4655919f126a24e447387eb05e6575465342f3989e4eb4a2a42a59142164a0b9c00302530bcca70879102e646a435b83c9079a04a42ea82a5180a19948c1961b016a1b0c1848f390a2253e2179c2f302e646a43d786b707920f34094861b0baa4cd46028e7f23050bce1e480b502e646a435b83cd0252175499a84b7180a23e425d97952f9905ce1e483cd02520f1417984390baa5bec05a97291282237c3f48181233e06d40db930d024205cc3ab867b04720932179c3c9079a0bccbfa8c0485e70f241e681290baa02ec3758c0705e617a45f983950f46442a179c3cd07920a9435c930d02520f14588961b05e61444ac142a587920f3409484b30baa0f14930837d29c2236417e8c0f08be57343cd95cb180e24bc2958775118e16fc1cb81812c360a94301851130ba49ac28481b6872f1dd4369909d0bd20f7c5f988e501750df62ea925b0fd25eec94142fd87920f3409485d5078a1adc17e828d120a496c3f492830e2261aa17ec3050612519405a42a587920f3409484d90baa031c1e28b11054a303c36987d12df602d417dc0af09f10bce2ea860311ba2294a1496fb01690a961e483cd2c362c4409485d5078a1b0435b84790a2a3ce41d980b484ff000c014423b8eda127a0ccc3c926c61c3c2a98879119e1e620c5c881121903f61c5856501f904f62b1813b1c2d02de2f296750f22147c61e82f326e901b651f89410796532c96691aa8027004c69380b7197e195c03680bb1c5e31e2036c0131a4e062c05b8cbf0cae0f5c00698e700da2f443d986b9027901b605b8cbf0026349c32b8af31a2635bc63c401398f2004c0c0818b016e32fc32b806d17a25e0443a92d719f6218449d887f26da344c15491b501763fdc238418b816e32fc1e4865680db02dc65f86570026060447b92d712764db468982cd00da062c68d867531ba1e9a0c5c0b7197e0fd48da902e80db02dc65f865707923d6403641178baa452a036c0b7197e195c1e483b50261004e0368b5b00265fec6874013822e639c0368b5b0cae175405b86e719de062c5e8840f0da65ff40098ef28317) (ReplayFast.packedGroup 6 0x8960ce81dbaaba03b20bcc0ed0a7e17340af8583033a05863ac813082bf602c0764103b06a03b6a01810301da0d942d44103820604762268130820703b42d48599020604720a8c883119663242dd411d8c260e0c2c0813123ee639c1ca87492ff6390c8e085668207160407685a90b3204c48fb97fb0ace14b477a91b50b2903b60dd859923ee04c42d481150276639c14394231589039ea9584d281bf23f43bd40dd95ee035e3a98644814f14543dc8e71237d02860a0858b0b0216442b380af07f501e60188502806700b40958033078a06e2019c079078a028401681a701da47842799291241100b605381a701ae00cc06380790059029e3cb80a120b210a440b90f480f3077c8a640339f0a0f140538079067a43d414c83c50142035c053807920b23e1419e90f5051e093c10987570e7a063c0c6806100661154912855c814f00d47c28ecf014e41640af80db0426151c08e881b1006028c0448f3b03ea4532053c0a721ea028403a817925be063406f40a781423964214816120b2047440d88032d2e029c79d914103b62bbc49882e481af00d439480d70dea43d206bc38106d9028605080071d9e037401b8151078a0d3c82c8005228e05e48f0889b01ce450402c8f3b01ae20043fe88070ffe2024457914d044a136411e826309da0dcc7c28fdb02065a7a131ce5904f60a0c13a907b229e428c31286412a962d7c2c24225892a001c06e94f30612146a050c151078a0d3c82c821b229a06ec7678037000a451c0bc800703be07a40f2901300b23cec72a8fdb109205741838857014212146c8415182a243d2110c3c7016908760279634834700d4a4e41898ae200d4116417b8bda444208fc3650b32000c3bc40e981d2047a097d36d1e5e30ea083cebd2c720892077cc6718ea35d463f40eb82d61962056c0130b96320c6ba8c6a8107406c0e58fee80e3068c037403da29a3d440e78fee800b020c03884a9007a550400298e730961bdc84e4005810601c42549541007a601400280eb015a0e52075c08302f601c407784a91b2200f416780051d5e60740759540800b020c03884a92a8203bc0bd8d91059e00f415c92a3000a03ae0d68395300a158c0dd83392f660d2c2b08e591f0a13ac1ab4005800a015a041d57500e305ec0389751043901c61ca821b00e211ac01e9805083a0f5c05680830e1502b6249803d2f66000c09880350899020e2d8812e80e300f40bd98e730965d443698107043900f62358071007a5d441ca850d14421d6c09582212c6e1ccc1eb836880e3175c0bd87772ea20e54aaa821d1b2202b4bb488d2807b00f403885d728e900f60418d5d07be0e04106803d0f5e612c2498071018603ac13186d50a1a57dc0c440eb8f5e60bc25c40719aba0c04aa9850d031100f604183df0702167c106807131ce00f414880eb0186000c7ab40eb826212e42c187450ec210c4ba0878080e31b5428f80eb0516612c038870885170a2c075cd5d05220e5439a80eb09850a4697b86e728450a2e36a984b075e1c1c76681eb252e03b4148812e810735740bd83950eb6020c20e975131ce612c39a8a2107361ef414595532ed204acb1b8ffd044318fc6bf408384424ef4041941885231c0ca944221872a5d442868a210ac605ec10e81bb28320a440958f911fde41fc1a08e1482c7639c00341418062183a083d09d08d503c6c25803507a60032071c6b130d9027e01a800c80f30ca40064031813e00c437c807911f216a433886c30c96038cacf851281c700c404f86f931ce01e442885a90ce21b0c071865109fa5da4973825107be1c6416e85dd053a56349a540e38c96038c03c88f9013e00c437c85a90de2639c00395290c964b4436f86d905e201542e992b5188613747a940e3806219c404f85a901e246d42ee97cf0a8d01e603c85dd013e09fc2d4407990ee00c4338809f0b52000cb198546806300c434386e1059a027c2d487910e5a015431680030a2a639c37a83952206017c76288491e5500c6018918b0c6d00c604f85a9020e151c2db8563021a1b8416687910cde0e0c07180550bde00c428a807901e626a4880407980f254dc02f839320c1041e04f80030b51038e3c89182813f038c04f86870c96168c110866f0bba0bcc31b852d0bde3bd4aa68512813f192c07185e50eea08842ee82f30da61e44337802f0eca0f843e18411013e151c154831511863ba4328805f2dfa3d74bee891c813f1d6c8a98331065e04fc05880691472017c04f40e38cde192c07185a30d0e1dd437f83df0b3e14dc2cb812d0442177417986d30f220cac96584111af221b4494810702824d7c328912706a606c20a0c7432835038e32582210bba0bcc31b866f05fa144c304874701c6470434340e38c960bf428987470cde1d9411085dd0656058c36987910eea454c37f83df08220e2ca2a891d10ca0de412883d722b20aa418a988701c605048c242fda36a058e32585470e9208842ee832505e618dc3378e05123e247442f886505fa158c3ba86ff0e7a0f7c0b142fd8a8e192c3378e05123a0e143a4878b0d0e14b439795c51eae39ca179c6d306fd0b7ebf392c684931b948f8405585de092416f879d05be1b9402a8679164a36ec580840b0dc218b216fc2df05df19e401a853700aa0bbc589875b065a0f44496849285df015419c802885bf))) (q (ReplayFast.packedGroup 6 0xca112c3150065088e29380328423147c019420b8dca19f20edc52500650756384803283971c1c01941bf8e9a117a0ccc7490e8a1a32078d7c701e20526564860d0b8e0e2c206861707be0ab40a4819105ae5a8c9db83d30e1a1a3439583210e66096c8e3927d0e92418c352859f128604b44348ccd0ae6194412890010d421284161868482db17e488640258d6e00920b2c28d00a900962ea802482c308a457e415f8a2a139a0a4c27f006504c601a86f481fb08dc07e40ff81fe00a2094c0351315047601a8724822b00d493941038eae47ca07dc0350e7103962548268817b10040b6409f8e8a148a03ec1cb06b501be0dd8f4280cf00d4b1840398a7603ea015c3c708e100467468010802b00e400a40278056009a019c0bd0206290451e811d00fa06ec0378033022a08442ea81c70426027c44088d9086210cc3008603125e0e1c1c58389092a03944638067291e22bc421851a8207040c08e83d131ce0032081c07d0376040c1f581148207047403e81bb00de00cc08189e313ce04542ea81c7042620d444088b311b210c421986010c060e1c1c5838901ca1254a47852d03aa22b2081c03300fa06ec08181290229040e01985d500dd02f6037807d073e04740dd8033022a08441958db8813f173c019407d82ca040c03e97c30066027cbe38ba3029202d204fc10300fa027c1e2866500de00ccbe380bd18b231a405fc0bf045e4b5c0b940bd820601f404f83c50cca00cc05e8a41147a32bc09886b903b504c6019806f09661754acb87a10a6a14cc49b892f31fe231c14f82a3063d02f6019971507d201bc2ea8ab907ae058204fc03331ce027a03ec165020604c403e8225017a066450540bd806614dc037815f017a17540d140bd926a24bc4739193309200cc3a28c8925821a2425c80bd18d238142cf81be82bf057c497919319124b0460e84b9017b179c05e415f80de00cc8cf816080fb01bc01985d5044601f45058033048601ba03ec1650416088c2d985b1236a01f40af806f0066067c505422582621d7ca278c9e8417082c111c3d10066085e01a849284170594081820b1415057e019946b02bd082e29b806f006600d4121819f045a628c65741bf80de00cc2ea93350f3624bc8c992c10972628cbc38c68833300cc1e9861b013d057e03791190065040e08a803302062d040a4c0fd0261040e0b2803300de175408e810307be05245bc87750a6e2fc40144103806601bc0e3894102e621b42ea853702060bbc1168b790eea04540af81950dc22dbc583825d0ede06641f48b4126b22fc458d4103acea040c5bc416582ca2d640df8b41006601bc29680a116d21d2cbd88114837f05945ac81bf00661ae41db8028837f0454019806f0baa14b43c380350f4224d40508b6914e2081c58d4165837e5f1c0b241bf82ca06fc09841db814233420dfc665037e076c2d1806f00661d8c29687450baa00d426d91c9038e29ac533868f11b2247c6f2889883b700cc07e8c76837f01bc0198cbd0dd632ba0b2c06f006617540b28d2302920fb463b416580de00cc2ea81650e96076c01a81be83b702846a8416580de00cc2ea918902ca0d946724165806601bc8c480350f3e24d430d8e7d0a5a059464f406f806604c403781db044a088c10582371979082e10b822303b601bc10588b5044a06ec74392b30a721e4c09d98e704220d247ed875b0f8a11b210bc22303b601bc11281bb0c36085c6d18415027908961058539280e089410597ab16810896019813101fa076a111d565041701bc686813100661d140ed811d0e0a082a10bc13100de076c65e834d1a4507060ce89c2827b04ec09e8fdb229a416474385f50382404a037c13103b601bc10b8b61006600d41c5989b0415085e03782231a7a076c0198035042e2f6493b89410fd2082a10bc3bf042d088ebe38217806600d40378217198e076c019820b125e33ec18897c316c208dc09842179a8201be0ed806f0bb6148403798e7301101bec1a806f006600d40988a0b04ae422a037c61b006600d4006819d00de0eb4c1f41db83b63202105c03326da028469541dbaf5604520b0c0a11869057eb3a862c823b00d40194103af0e0452076d0351d5e1872073c4d320a21352050c0a109fe091411190728143048427f824500d2155a019c0a10066057c0738583082203b43ba87910dc202842d482132806040c2b3815f0b02060c08e8f290c250476076915306620cbc18d40e782be0582050c15f023a057c2c080a1078e184c1e280ed0f221dd433297c322a60cc4197824d00d2039a050c1bb00660f7c0af858101da158c05085e92f86162ca01841926c621d4434820b0c26076c0958f7b1c2a35e4098420b8142057c2c0940301da5f0c2c5838307ea1c9c2a741db87ae184a050c5830c36003401983df02be1604076856328061064972876b07fa1a744a08869234e0f5cbc092c70c261a641058573290e58b410b839104ea2162019c0330262057c07698e7300a1132019c15f0b0216a41f298e702be040c07680330b061dd4b3a91ff014100ce081856702be16042d48183241a00cc8094179806600320afc02901da056e3ad83d1065a14dca2c812b1c4e056a081c17903b606040af858301da17642c886cb020616a408a8405239625048d382250b02509c2c185a9022a101420a861b0065) (q (ReplayFast.packedGroup 6 0x1d8494183270496015203cc00101f62d1c0188b4302362c4401a8119126a21840df838f11ce466c59c8079167a51f419397db08ba61e435c8609125e231c49b88a5016a25ac094980b16764a0c2598ab528ae1c5c38f85bf05b20412094c0310baa602c59d4119800200c401a936d1a322cf207dc11b00022c445a1803101f6239c71686510ebe46643d7838f02c200d4c2582ad016a046420b8129041a17e4667416184fe00c435b811b000200d4588874d2a4e24bc8c98161168e1afc4c18b3916860b8c534820f00a905860008b23023600c401a879100022c44a93893510c224dc47c874d0d6e36eca7180b504660aa41629183060a059208dc16100022d0c0b7803100ce24d4473811b00621d140b080010a6e6334591411b82de00c4033893511ce1d140008161023505be0b0800100621ae4135416181020f4410b80308283462c05a408184fe012a036c3d70751010601a83e723d500be1f3806c800300c401a829905d201041f0832b000200bc3cf855327a224d44978861010216dc0a0918b15f5050601a8cfb258e0a9c698888107c20e3437480f702dd0206018803500820a64017879f125e33ec963829d06560f849e88553000234c448f890511b22284440886705d2020472681850282065457d895b12ba00c401a879f125e231c3c882790716058213ccafb12b6257401880350f3e24bc463879104f20586176816084f310c410a935f0cda09e20cac0fd01750506020803105320f846988881005e00d43cf892f19f64b1c14e893510c2119a040c031006a1e7c49a886108ce2c5a017c03105320104698888105d20e7c01a802f08220aa404085d5162e00ac42e886119f624d454d92c681030e7c017841123160002017c00100620a640208d3111da0ba42ea802f162e24f4c26918b032a2c52017c0310002175414c80411a62247c44083e10d2a17e4a2a8303045200bc7d88b62800300c414c8041006a502c0008b7c80830ba414c839f006200d45878325008209bc59a98d517fa1a4a020c2e9161e0c941cf8031006a0b245938041045205041ef84110552089459880810d220e8c43a82c510c20dd2040c39f05922c9c0208229028210443c8808102c3460c02a408189b200c401a829905922c9c020822902820f7c1748b0f064a4f4c0c0839f179e0202020c2e9161e0c944b08965053200c401a86b72a4e01041b78937125e24ec02a8161114a23e467d88870d820f7c14693d30643384c186869f071a0212164c2e9161e00c41649527126a239c19042c985d22c3c0188229059200bc1ef8a3f123e0c868cd8b3085931e441748b0f00622cc4164918315f90ba68da8031006a0ba4190804506aa24f400183d70452003401787c325650d56018803526da24bc67d91932eb62cd2190c32100610ba601882e90643000c07e8b6b2e2a0a3c58442e996520e7c018803507ae175417483550822445a174c003051d0a6601881bf00621d143a591b516d50506b3a802e80f35b3c3ab823305d20c841a2403186da144c03c866f006200a40a083ed12d2174c231864a806319bc03c837f06da144c0a083ed0ed600c43438387256618dc29683730a8e0a6402a95af0ddd0a663ca984b05310e1eab285f086e705043b58789133a25041b9437f86da144c337814108de192a1b9d78702810db603c83cf00510d9632482b70c8a28dc35641898a820e0c3554131827a1bd40df81c121665fec7e985d52f8e04c40c4879f125e231c67d836509ea1b9c2b8848725050d9637a813d038242ccbfd8fd30baa06fc098879f125e231cbe18627205e210c2b841c183821bd409e893d1fa60cfc0148188838304f437a81c10342602c9ed9565116a12b40c4818126da24bc67d9673231613d20e0c5711fa612cc01486f50baa06fc098932503130d94be080ba827b0624859973b0dea06fc09e836d006a04920d0c3c5034104f6b9d81892166612c37a81bf205e574c7e98539137207040c080c707e610548d2813d06ca2fca1b6c2910ae25cec0c490b330961bd41b48fd30f26557c439955d097e0fcc20a986305163cec05784f486d316dc2ea85f322f50626b9d97ab1fa61bd40df984b0baa574c817917b0bce06221b2c7a320a500cec48803281db1b9407640e78dca039a0b1c6e502c5047e372811e8193032401940b7816e00ca1b0c64d00650ad615a803280e701cc0194009801200ca028c05100650d6e893803286af1b9421d4313862600ca1a7c47f00650086010803281cb0394019434d8dca4fe20d7c6e5035d074637281d082ab0554019434ba6b600ca025c04b0065009e013803286931e9c0194341a37a00ca19ed35700650cc63728bd6865f1b94239432dad4e00ca194cecd00650c7ec678032863b243c019431b8dca3972118c23100650c5e5f1803284ab09540194241848200ca18ac647006508e611c803286231b94317430789d200ca17ec6e52da90bce6fb803285e3621401942ef8dca25fa172d87d00650b76372872c85af1b9439342b9b14e00ca156c8c300650a8ec4a8032853f1c8401942998a0a00ca148d7f500650a3ebfe8032851745640194287a06200ca141c6e52a2909ee372952a84eb1b94a4b4269923600ca131cffd0065096e7dd803284af3ed401942458cea00ca121c677006508f637d8032845b1b5c01942298da6) (ReplayFast.packedGroup 6 0x2aa033c0010426004402780670d5602ae09884890a95019e0008011009e0cfc098816917f1014e1c784888023013c02980010426026c09a839f018e003428c85db097e22d450882ef035206ac168814d0021014e001809a809f013c04d827f02820c240b1831b1421013e000815f0426013c1ef8053025200d40988c530862221c0b940538252057c000821318b6014c62980350baa071c46c93eb18a1013e033804f18b600040af8067009e014c6298c4f0dd63142029c213006a14dc62985d5038e2364055404f809e1bfc02985ee80cf057c00080670206062c000821304521e4409480b5239a0fbc0d08c0919520e3c057818513523c1a0d0c00107de084c01a85d502e6221c218838f22920bec60241038206062e0948c5a8207057c0008213006a019c1148395026204a46298c4f0baa05cc0e386eb110e236462884370c02180c81f83050b3e1444b4d8ae3020649ac12782c482bf04a435640cd800202bc1f782cd06720e3c0af8185135252fc0668f06830b140481b415f800202bc1668e2302be5d5ca56904082bf26a4a5f982480cf09fc356801b1bfe09fc1dd86b700ce24ec443893511ce00d43a2827f071e5e4419392e707be21c208cc4790d1e1a243488309015e4324429815e815b084c79440878a2a1b0445288f927c501e604385fe80ef0214a20401b80ee02b4000800b04fe006c664807905ba32c203cc1d125e9006e05680010016006c2ea8183034201e200dc0770eea02b4000800b0d6e061467986c10a2a000c05d95670796006c798893717b6194447c86e11a320a346968305003234d415481190589061616e8077801602b40d181850baa000435b827f006a01dc10981c7031602d20d1c00b04fe33245518aa703460dbc5ed41a3815a06163c891830bde1f5a056c0f5017a02b469a8cf3030a004c05386510ca634646964185817a02b469a827f1992002cbe18bdb006a0d4464140ad817a03d4005827f015a5f0c0c285d5034506160c2859f03871adc2ea837d0a2a62ca0c2c4b301ea5f0c5e085e90d6e0df428a82a4815b002c13f801301ea1adc0c28cb1006a02b40e88e4c830b1adc01a8184834729bc6588a730e2a2f0a0d0c3cb08b106166ba8012817b000c00582d7017a1754009852d01ea1adc13f81bf01760614ae58cb107960c940b7c497015902f616b86d90ee603d4005827f199205bc0508dd30661002e31e800b017a03d432d84b304fe08ac28a816f0b8e028433486090d6a3a0a0b7c77302af37fcb6540bd8c7a09fc11580010306000c0d080ba801718f413f822b0f22055c0008183017a1b848c191430cb612f4260816f0eea14dc005804103430f1c10981c108f502f60ab80010b8e09fc11585d1065e02f42e5419791f200620abc1570d6a0656050866882df1454259816f0ba1055e31e80f50cb6145425985d104fe08ac0ab85c72f8605be009832f0f71055e25985d10c16055c481832f315504d6c258dff0135046e3a48747078504260df879e807308a47d786e724523df412b95530f2206c46b3818d0072129c1708e0b0571015e14d80568137026c08487c525650426084809b0eea1ccc3918539025655bc6f993bd1bf9042604d87750e4604241e088b48213046c04d97fb00021dd43918791021206841ca813113d9046e04d97fb00021dd43918791021224f495987bb08ca046c0d5954906023d5cb72813482370004b3880e90575026e11492b3023622d42e485e3032e066c89485df0f0a1e44145819d0002176c04d83d508220e5409ac1310385046e95985e30002177c2ed809b0452046c3e581a1135222d4b5781a91c3604c41dc8fbf039e3c8208dc8b503524acc04d87c3023503a6074816e813704ac04d85390eb6157a04dc7910a721d6c3a0813501360d3a077c0ef0d5d06160df879a8107612c0008083229905be4988316820f612c0834165881e3c72071c28b044a038c498835a82c342c48a682db1ea104a6103802882370684006409f858e093415582af24d6048415981b703720634aba4041814200a404f8c0b078602ec0208c3b1bfe276c4eb836f1716462c09883952dfe30b204fc0a10176027c01486630d6a058408d81290466187c449890702ca02ec6ff800d034210e406a8a8482cb00a4a328dff060a00344c3843882c31ad405d86630142027c1e281651e7e187c225823309ae426428883050de2241c48288e70fd205820b2c3c50d6a198c44988e9126a24940b0d36b26be152a094c6b50176198c050809f023608cc1b5861f1126241c094851109a6135ca7c942d05060c14bb4974f2f16306a094c0bb0cc61ad4119861f1126241c1b58ffb00321bc435d86c3060a0d5ca3297691719046e33182cb2fc22b44182847682330dac1a641058e8a1d2432240fb8c6251fc35540b7a29a07347a84079840635ca02acca9177e296452e836e8063088c1ae40018002046c0144001800202dc59c80fb168e01e41668791168600c40a0918316761bac02a40b7800203ec5a38079059a058408d8b1116860e3c01881bf006a02dc02a8129034624d44978861118e050459d92830e3e0d14119834a80f300045a1811b162200c403c8651020a2ce41b18319167a4f6c59d4105800203ec5a3811b16222d0c1c780310a6e04a4c0581a3167624d449788e7118e1e0c1af859f0e2e)))) (q (q (ReplayFast.packedGroup 6 0x50400d8025021a006c00196cb0e4605d419786f5072a3fc422b845b05fa444a012c5a70d0a1a8428a80a70476194468c84ca803f00940a0801f06120b34001801b31ae001c13a827b00520134322838f04550136c6b802925625fbc341401f8006006c00f97cf078e0c941fe85c0803f0f8c57b8673003e4792024c003003609fc356864526f60c9a017c0a1056d00ae166873f06121b0c150802b003e1eda015c5890b36043c05082970d6a1af2012c02b004a0b34001801b04fe5fec01782c12f9e002a017c6830c920c9c28a876d093e15a43dc4025804a00ac13f97fb0dc6006c16680031bfe047c05e8131072a0e9c721852d15ce0102015c02507d20b340018dff027a0e5487a80290825009600d80030a960c2413f86ad0dea564200fc3e3054225048d38e130081007619283c70a2a1b043b48e6f1dc60ff41f3894512822524b7a88a511f2469c4438321003d006e00186b7003a006c99a803503a263ac497919300360104bd5827f005e46ca00dc1d1003a006cbd5810f006a63ac49a8861126e23e435b828d1a8e565c0e180251cea0c34185871f0a6a1264216804d318a0d1c020401d83a2006c01a97ab003a043c01580471af500aebd5801b003a043c024802b00365eac00e810f077e0442015c03531d624bc8c9927f247a1da401581d718e10126bd5801b003a043c01a804931d624bc8c9927f18c501263a680031831011e05580d4805700d435b96df022a31fa00ec01d077e00d435b85d50f4224bc8c9802b008e1afc644927f18b5011e00d98d7005606ec65a80c5007500fe07880b480770b34024402b800600ac1cf801b006a1adc2ea819f0f4224bc67d8c03045e00fc02a8ba90076011c5ea4055806a1adc2ea87a1125e33ec00d819f073e300c11798d703760314024ceb9230500fe00d98d70bce00fc06281bb066d00fe1cf821e807700d435b87a1126e21444fa8fa7172900ae001801b0056067c611402b803600d47978325125e33ec117802b033e2f1a015c32500360aa4015803b0706067c637403b806a3cbc49d8887126a21843a697a7068900ae1f383e118dd006e00180350d6e06ec01586c10a2a015449b8935125e229447c8861118e0a34be68305061a006c2ea9283004a12cc2df871f042a10b427380850152012401d81650686264a00dd7ab00060154015803f00350156a938040807f5f0c28a827f006a1adc49b8935125e24ec47c886119f6221cbe68b89014a2e7200dc01b00561454360800304fe5eac01a86b7184a32dc3a68f2f0202047449b8bc9060a22940278165095e448a00dc0032f5600d40208f2f126a239c8cd801a8057000c13f80f52f561adc01f82a900aa32a460c874d2ace24d449d8861110e00ac6314055807e000c13f804f095e0aa402a80f5006a1adc2ea81730f42218c4438041125e1d34463890b194e00ac630403f84fe03d4bd5803e80ab09fc07a97ab2f8600fe00e80548047310405b401d806a057c09480030082175400e893510c224bc67d893b110e00d4052893711f21adc01f8163004500fe09480030082175400e893510c224bc67d893b110e00d405288c7126e23e445286b7067e0c944ee803f01da01dc0c2808c80ef1adc2ea86990d3e2e6401281c31c1a059c03b40ed806a058a046c5d50006010400e892f19f6384c1ef833f00021adc01f88c7011a03b4a9984d3213a12bc2dd890b0e3611d45de40ed8006010400e893510c21d3413d82c504661d54547811301da2a5a0c2c00300820a74358926b057a384c07382d109c20f7c1ce8900814b1d346dd80b52eda00aa046c92f118e24dc35b85d50f1616dcc6b8a351dba39f404680a5100220948bd85ed018645cc1b48563037607640ae82271c3214d42de41638baa13640b194f9037603d4c6b833709ee45ea0b1c5d51ae624e43f5800129f21444946415f9bfe00320a6c0112d9618320a0c5e90fad04d610c823882070fac75f84ab071622ec389886d28fd02be1f9800081570fc407840819d3e01bc752406783d207ac17f404f8f22099a011cc4f281e02d2008c023009e004202dc3630089013e6ff82908047008c01a801100024bdc02d83950262019c006804f208a52bc0d4823f221a17dc88884f72205019e109800080b7000c0118035001a004449e86df0002019c02d8c83067e012c62d4067804600d40068011127a4bdc0008c71067e0f44628405b8e8a00042d1849b07a202bc6294023802200042e5821300464bdc35485a3009e000c148404f872a04c48849045021a0d82011c011127a1aac00080230156057a011cdff002224f4011804f00961e4425d8f0304c5013e00080110426172c10e96750d5a1aa41f285a320ae508c8a240238eb637fc00086ab0b961b7c3c885e50f861eec35485a30976020410884cf0d5a04fc51c913d07ca060c80740118022019c000821300461aac02785fd00062f94147860c8047019c008804f000200d419f8c8318c6040c360851500b6008a081c0110002013c19f8067190608a4057859f0b4647b463840af806a000410983e50206220446c84310c0a0e0428892bb015d040e01a87e926da101a057c12b03aa04fc0e583130ca22af4022405380a6150435282610c79014e10980530d1a2f9433940538306084c1f2959510f220e40e980530cb602bc2e340ab8426) (q (ReplayFast.packedGroup 6 0x384c035854a80ef0e2c001809b078e58cc1fa88750c5218aa029c0030136006c035805280bf0e143b2825d22b9006e0358775000600ec05087912f860554112834b05520a2c1b584c101c600cc14989af00be6104a8c913d0035012602481b680d71d6c09583d700623b2404f40318a6e1dd4001879122a6508409f80310161015e12282f327ae0cb202ac5a30ec622cc48f94d70efa1174328832c809f1b9c2fe404d881202740da4049824e04840018041807600fe11c824c8077076c90b4039a7ae0c740ed84d6804305ac00181ad0356006c11180390042147201cc1ad0e6a04ac014c131072a41140b69108803f002c00f4021afe201fc04c80970041007e373800304521e44362855927ae007c0f5821903ba06940158028805f196c2e5822b04b21742014c003047206dc1eb8131072a00a2015c773062900a601598c1005100ae70582c50aaa072a014d26b057e0a6c11e9110803f1b9c2ac93d70d8a000c11487910036088c2668e0b037206c40fb81ef0a3a0f5c11e8371072a5f6c0bf8f793182015a00dc0f30e6a170a005d553001618440d2400b8016000c235801b07ae01ca00dc7c3003640b40d8401b826211ac0f781f3205a41047608fc71ee23c9c6ef873a8017000c07295410b6a05dc0d881f70071000e001801f006a006c000800b024a1d34020401f8016006c0008003029e250c4a08869234e00a43c9827f018e007c01791b9230600ac34693630c8900be00d800b000600a413f87af082a28448d684a3097e635c27082d10622039c1c98804803f00040a78949110e25048d3894510a20fcc3d7854b0d5a2bac1d28e130c1a060414e801e8057524453086488053006c000800b00061ebc01486ab0a82298407f8632805304a4005801b0002053c4a488871282469c00183f301ae56543568383042610c42468435078a0ecc012c2210d19006605d83c70455002e001801b0002009400883eb0016006435b803500521d34a938a3f07064b3c49a8881053a2184217922f151d00a600d8011000208dc05d4019804a002c00d8011000201041c1802b0032084c244401980360044000832b00820e0cb8183c707d61e4401486a52f921dd437088852306028402788f90ad614a425785150d6a021c00c862a8057006c0088001116a06040564029803600040c4854101f6084c434888307ed002e01281290052006c3c8800100161a0c49e90110c660d94b3a91830821002e00d8001005200443228119016a1b848c586330966028415b83650e9e1dd401589252e1a002a015c2b70d6a0fe404384c68053006c0088041006a00041f5874d2a4e36ec1c18935127602d4430888705525ea2012c129004a2bdc2ce801b0002084c477861731ae00a40c08f290bc100a600088b5021e060c80d8deb230617ca012c029025210e401281ae805304a400d841504de635c08b810e804b0bd40508041142222d417c804323ea0c4409781ab058a24d4065823310c24bc40f0401fa2fe376a00ec2650379006e00d8003005e007401586730b5e007c13f80250d061a3c25785570992194cc76804f0b4d007e017801b0056162402a801f0b4e00a41df8682805300ac00d802f0b12015400f85a7003a16bc0018673064a0f1c0d780290d025eac050856b09921d3c161402b80d6006c015827f0b3a00ac00e803b009200fa01dc02b003a000c00d804d077e0c9c05092c1056e131c4a286b50e9e0fe2015c003008201ac1e381af073e145400e802f0006006cbd580a1005600ec014873f0c2e1a84265819704d900eec6b85ed1c8a00ec8b0833508d2097a01dc3c7064a1e3428a86c1010a01dc01d86ed22f60f9c771869d0b721d42014c02f018600a203bc6b500ee18aa042c6b50e6e12cc03bc65306f6043a035c02f0006006c13f97fb004a1a3c25784b30a8218cc28a8101009e1a9200ec02f003a12bc00d868f000601ac33980550b1209fc341804f09a6169c288810080ab006c01780030ce6015413f868280d700bc00e84af07fe12cc03b806b021d01de00d802f003a12bc1ff84b30a2a000c2a0868f04fe1dcc319810102ae1a92035c003003612bc1ff854100aa09fc31940558d2e1a7c19283c707ce11f41d1403b8b36168411d86bc805f03d4001801b005e00ec57b86170976404413f84d30d7a12942ce403b803600bc00184bb2022010413f84d3007600fc35986cd099603842e3403b80761ad419d82b680771444080822b2e5e0ada017c0c501ea06ecc6b803a8053006c02a84af07fe00bc027802880ab000c00d801d0dea0e546ff801b065e444c050820a805f030403595848053143c32e84b30ecd007600e802531ae5eac2f6917b005e092402a80292aa63f9a02ac219107900a6c6b8003005100bec6b800309c20b44014c39d027a05ea00ec01b004a00740148589077e1d9a014c01d004a000c00d83bf0eee1b74014859d0da247944a280870d6a00ba026c3bf0c8900a61cf86db00520f1c06e402982960e7c3bb86dd0a1e479413689412ef2021a00ec01b004a131400f80030376185c2d3868d029200fc36683c7064a1cfc00e8685306a1a948f2842b128a25044a488a511f2469c44383a30d220a341c684e2803b00fc36681bb0039009600f800300365fec0a0810d1bfe00943b996cb029a1a143d180bd072a2732012cdff003e) (ReplayFast.packedGroup 6 0x175419f84db0a5a0424000869b0dce1db467e402f864a00d4001809b17b600bcb19887510c207e2024c325003200d400180fd0092466c48f885f03f100ce00180190136004c07e80110dce00cc6768b990baa0f72019c0030026006404d80331a1651f40508d088067004c00c8035096647240e381730e2e247c43192d706be4bc4b19865104662f34b67947d1795009600e8019000600d404d80bb01fa00443738025184a17540508050804b000c00c80bb01fa0044373801d002a00d404d87630b4600945c289cb1832306c2ea81c70a5a0c646e388b311b215bc32f866100f24faa012c003003202ec07e809b037e136c5fc401d8032000c0df809b003a02ec07e80110dce2fd45fc84db17ed00760278019037e00540128325006a1e3400e85d51c9a136c296810918ce519c635401d809e00cc00c8015004a014c2b2801c80a70064001813102d200042078395009e0054012809b0f2234d46798c8308d20f84874867f0515013e00c8627026205a40004033803200d49b6893725a222940018015004a0d8c114809b009e34d46799231044a0aa41288307015200ca027c019006a4db435c8003037e00540128363064a026c0b740258006006401a809b002603f400886e7004a1ae4a3e80ee804b000c00c801301fa00760508044802b007400886e7005601140298019006a00740088773009e5f1401285d51c4a24bc463817325ae071c00181bf00aa2fdc1929441030e218c1c7834701ee044c978840f0dce08a411a839518c2280494182250552096c299806703f6199c00a4053804a0074001809b17f20044373802b0032016c001809b18e1013e00e80110dce00ac00c80030136013c0298bc9184a34241f1941280a7013c012801d00221b9c0158019037e00d42ea8e25126a24bc43088e7118e33ec028838f064a4bc4b19834728822e644d08bcb01ee061c94182350e2e14cc8cc85ad0029014660b8b87026e309a027c0250ee6006400181bf006a013c0e38054809f007400886e700560094024800301362fe2024c05b0031009600e80110dce00ac00c8003037e00d404d80bb00260c94012802f02e6136c96b9633178500be01a8d2d17b61ae4104402b8ee6000c3ab8056804b0044207800302a9007600c8003037e026c07e832b07c21e8c69880bb0026219c0b48e4d0ee20de40008251069234b4b8a8bdb081e0a8a00cc01900060a4200cc0190b9600640088025000608a43c8802b0ee600bc306840f019203042a580b10eb61d0429d801d00c100be001802b0ee60094017832d000600e2017c2cd005e1d8c001802b0032009411487910ca2090c321854b0eb604ac222806d02a500ae00c80250056168c354402b804a0064015402f804a0064354402b8d5217f401586af0a5a35f473686511a320112015c00301361aaa00cc003004a026c00c80010056004c227863c805700640008213004a0e7c1ea8003013617bc1f0838b005600bc3189285051e1042017c213089e1a045f2828f0d0900ae00083951f8e04ec38e84890a8900661f080250006026c01580190eca00bc3a3804f0b465c940248ef5123e24a436486c70a8214c429791a710be221c1e38e09258e024c059404f80061bd4114854500a2103c00f868502265812024c52d0b463bd2017c025003200bc001809b014214a2017c0a10786046c19a83c70eca0f84195852d3032466a00cc003073e026c009863d0032196c05d81950a5a1dc41f0832b0f1a18243a7868b200e137c119834b0b8d00ae0018025073e08a40958049009e0b3400f80510056196c01784b325ce11840c083d700e606cc2358122805701240018229004a04ac02782cd003e0144296875b07c20e2c2d1805308b6115c9eb8ef50992096412f92e702a600acbed8549034a08f4047404f809e000c14785c6809f012409583e1004a0e2c027801f0d0a14b42d1805308b63bd4265404f871604ac3ad800304521e4420780c100a202c42d1804f00a64f5c02f942123ce1d04235955301d60d9c87a87bb1dc1017e22b800304521e4439880610a920ac478890ed1c16592c04780750461014e095875b0f22359c2af85590a7611acb2c810b21d23f047b690e7026604e440f404f89fe116c12384f08093000c012809b0ad6012414786a48093000c04d86310c7a168c09582cd04b20a8400f862b063e4b9c29486090e8e534416f852b078a50842358072804b000c114809b00a60004be1909d07be009431e86ab0d4a01dc0358540804b000c1148053000242741ef97c30bd214dc3ba804f065601242e385a70eca12cc012887500fe21a4473819927c20212012c5c70eca0e2c1cf806b01420e540cc868d004a132c71e910b274216e4643815129a101260298001009e0cac1cf82a100be4b1c47b83c50302012202fc003045242741ef85e90a6e1dd42b1887710ea33ec452886110d2239c43f807f0dea0e5402f84b30d9e442c0508085003202ec3348431085e1d3c2fd834709ce01bc1698376810b35e408d95b480bf21a432d86730c52017c2d7407f90f21fac29b87750f2204ac8a99421027e02c42cf8511031e46740d8404f800608a484e83df2f8617a4306804f054201fc43b887510c2239c042806b0b961bd41ca86db0a9638f41e387492fb24bc46bb81f90bf2011430c8782810b01ac37a929280ff))) (q (ReplayFast.packedGroup 6 0x6ecc258003003200241ca813d0052402c762902d01f2006c2b184468033002c0088001000a005409680a90402612c00c85630bda16dc816801f203217e480b401f801637842098833059a203c03240198016612c00a8011003e0004002812d015208040dd8018803f3b7475385f907223b644118eef0aa2223476a96931da500660058f69109100460058015000a00040dd984b0322064c0fb81f5035617b42498e8d0ac6107c0088ecf025602240058159087221240518801104a050c201802c802b002c00280013096005400c81f1003e3eb47ad8ea51fda0224010401980160054c2580191eb63e6c0028fad1d4a022c7f6802181b617e47f48eef0aa23f841408fdc8033002c00280013096000c0fd81fd0032008c0d881b5004217b40128ea1004f17e42284025836a06c400190e321a20bc4b384021828e00842fc8e7a8047002cc2580051eca002cc258003000200140fd81fd0032381c0da8021008617b2010c58f0b0e094c014401f83e207d477c401580160014000984b002a07dc0f88fad1fb610940038fed0016612c0028fad0bf617e47f28fe9059e108c7e540198016080426881710bda5a0cb29832907fd005608980050361004e00085ed0ac601ba002c00b000207940f481eb0376612c00985ed0ac6005400c80051fb63d0c7c240199df201bc77240058016000cc25821903be07942b180190376024400f8f5b00423fa40028fcb207610842d8800705ee09041cf85608043002cc2595351036200cb4b8ea4803f002cc2581df03ca158c00c81bb01f2007c010822710461ffc10296971d3d00867a18f88803f158c0f2800501f206ec7a1808101a23dd421f8d8080333e6c0378f5e802b002c00985ed0ac6612c00081e903ca077c0f5821b043206ec0d68493002a006400f8021202e001420d900a8043002c0d68493309602440108fe91d4a154400d80d3103a135c4059645000e12a403d8fb6804302441d080f9106220cc412880f1c32051402e83e909f5007e77f8ef91e9239541d0800510623cac412807c8033002c24985633096016400081bb003e3bfc77c8e550031007e0058493000206ecc25801f20323a9c7cd8deb0bee00dc069881d02ba40540038273203a126400d87f104e20a141cd900a803f158c0dd80030122006475280d3103a001c00d880b2c8a13ec7db82cd1d320a2417283aa80371ffcb4b40198742057441888251c3100560058563309600448098fdb1d9e03e400a854d228d0056005984b1d9e15e42a8969722720bac89a4013801600040f580713096000c009813d072a0a7c2b090f480270004c1a81df07ae141a000c00b3096004c00a80192f321054137801b003e00040d481788003002c2fa80012d661a8c2c781c4803f002cbcc84150f26000c1a094ac8037002c00980192f3209bc20a80013096238a00cc00b002600542fa87930002612c00180190036007c0748fa30afa00a200fc0132ce2006e0058019002a004c3c980013096000c0ce819b0b920a2c20b8333019e041c06f40198016004c00c819d0352031c24940198016376c0094015a566004e00a800b0be60004c2580030032006c009803d03520d4c1d8833d058d006e005984b0be6006476f8f512d360004b4b88011032006c353801f03923fbc0d481a709263e44a0c8df12221007e0018353144a075200dc00b00060ad200cc00b309617cc7428003295a610404b822d216d0056005984b0be64d24000401380160004c25808305ce008c80d40118016612c79d400d808e02ba005c1290016004400980010426003400a8003013608ac319864502061924148801b0d06104405a80cd050d004e00580110002003400180150452026c3c8875b0256012c1158633020619243ba803114725a6c0d8400b800608a4005909d0dce00340128129002a000c04d86e3045618cc35686830c921914082852d0646123c57383270c1200ac15b400b804a002c2f4800304d2158c00a800d081a08ac356838b081e02d41ef87910c8a0e54191910b0142009c15b8ac7064e18a444180131ee201bc7e381e303de06c2009c003007608a409081270a1600fc11c8dc3078a09540f684308017103c001801f001604840938021008100360068129004a00d400a80030452026c0098cc918120284661836328fa4db465b8327126a42741de8c528027009401a85d5021224bc46389350dce005400180a10076006418e802f0026210c658402f8262239c43081bf006a00540018973180e314465c8323068e3814b7e947d0226167c32883272a920cb200cc131072a17a4885400d806a000c00c804b00190066000801107d6084c01a80150006026c0df81c1086222043f4936d0f3e175409480a1198500561cf8019006a0054017800d800608a404d879107ae0134006976b00e500be00a802582561d6c00183d7013e018c09a81b8803b03040584015803200d4001809b002a007405d80fd00221b9cbe18bf5170202fc5fc401d802a006401a80030452026c192874d003a0094be1909d005e0f7c07e8b9d2c665c2c43a86b910c207e402240258032000400882130afd007600c874d064a005401a80030452175419f879f000224d4497893b213a21844638cfb110e04c41ef8d6d068e3c34b198431061e10ba00ac019006a06fc00a801d004a0c940198049005e) (q (ReplayFast.packedGroup 4 0x3f9a003c00b30964584001803b262206ec111801122ea147410c81a504e2004c0038c411fde003c1028f91024206b401f4007a29a3d4442482d502c23a640034013a2c245d424581bb03c607740f38fef001e406c7a8815d14323862008c00b30963a1401b81bb205a59a4b2e85b51f2206c48368fef2122188c0be8191031a036c710881b222203644018edb04fa0254b4b82731e9d002600580050002612c2b181bb001204ac7c88f431fde14dc742815b284213ac00e800b043d00260058008801b002c002984b1dbd00261ca813d222100160058015000a00040dd984b0012003400885ed002615ec2ba85b10b663d9c6e48017036206e40fb82951c81005e005800103763d9cc258131072a3dd2009c00b002217b42b1800d0012005400081bb30963d0c4374011af560002006c00b00120014000984b1eca5eac0058013002900260028001001204ac005984b001a0d6409e9044801b002cc258003092606d413b819303ee07d421c825b001a4162004c00b00220014000984b036a00241ac80170ac640b400c40178016612c0008011000a06d41ac8009002e006605c81ff004e3ab200bc00b0012004400a984b000615440bb84d70952048411c8007002e3bfc74b83912616352a00bc01709aa370c03440098016004400a80050002) (ReplayFast.packedGroup 0 0xc148800b001a0014000984b0006002401d803922f6001c41e916d2a82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38954 : (runProg 6 (evenMask 217) (s38954,get4 s38954 0) p38954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h102 h106 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38954 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7341,(R u1 Z5 1)⟩,⟨Z752,(R Z4335 u91 91),Z752,Z752⟩,⟨Z1570,(R Z5325 u91 91),Z1570,Z1570⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6338 u47 47),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3615,(R Z7566 u64 64),(R u68 Z172 68)⟩,⟨(R u4 Z987 4),Z4600,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R Z5484 u91 91),Z1816,Z1816⟩,⟨Z2715,(R Z6702 u47 47),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z405 1),Z3823,(R Z7720 u47 47),(R u1 Z405 1)⟩,⟨Z1180,Z4926,Z1180,Z1180⟩,⟨Z2021,(R Z5747 u124 124),Z2021,Z2021⟩,⟨Z2905,Z6932,Z2905,Z2905⟩⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,⟨Z1394,(R Z5193 u91 91),Z1394,Z1394⟩,⟨Z2224,(R Z6002 u70 70),Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R Z7141 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3422,(R Z7410 u64 64),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4365 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),Z5371,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,Z6442,Z2585,Z2585⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3682,Z7603,(R (R Z249 u14 14) u22 22)⟩,⟨(R u53 Z1038 53),Z4636,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R (R Z5506 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z6749 u70 70),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3860,(R Z7753 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1235,Z4951,Z1235,Z1235⟩,⟨(R u102 Z2060 102),Z5812,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 Z2929 57),Z6982,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,Z4219,Z639,Z639⟩,⟨Z1450,(R Z5217 u91 91),Z1450,Z1450⟩,⟨(R u48 Z2247 48),(R Z6086 u110 110),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3182 u64 64),Z7193,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,(R Z7441 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z891 86),Z4407,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u65 Z1694 65),Z5411,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6528,Z2649,Z2649⟩⟩,⟨⟨Z321,Z3727,Z7643,Z321⟩,⟨(R u86 Z1113 86),Z4686,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5557,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2809 53),(R (R Z6836 u47 47) u70 70),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,Z3882,(R Z7786 u64 64),Z517⟩,⟨Z1305,Z4975,Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z5836 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),(R Z7021 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,Z4252,Z708,Z708⟩,⟨Z1498,Z5263,Z1498,Z1498⟩,⟨Z2320,(R Z6158 u47 47),Z2320,Z2320⟩,⟨Z3246,Z7239,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,(R Z7476 u47 47),(R u4 Z154 4)⟩,⟨Z940,Z4530,Z940,Z940⟩,⟨Z1771,(R Z5455 u91 91),Z1771,Z1771⟩,⟨Z2675,(R Z6642 u47 47),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z351 4),Z3763,(R Z7694 u47 47),(R u4 Z351 4)⟩,⟨Z1155,(R Z4712 u124 124),Z1155,Z1155⟩,⟨Z1996,(R Z5581 u124 124),Z1996,Z1996⟩,⟨(R u117 Z2847 117),(R (R Z6883 u64 64) u70 70),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4061 u91 91),(R (R Z7831 u47 47) u64 64),(R u4 Z560 4)⟩,⟨Z1335,Z5032,Z1335,Z1335⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5867 u124 124),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z3001 57),Z7071,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z736,Z4296,Z736,Z736⟩,⟨(R u32 Z1554 32),Z5301,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2442,Z6234,Z2442,Z2442⟩,⟨Z3317,(R Z7277 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,Z7351,(R u1 Z11 1)⟩,⟨Z756,(R Z4348 u91 91),Z756,Z756⟩,⟨Z1593,Z5332,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3620,Z7579,(R u1 Z176 1)⟩,⟨(R u68 Z1002 68),(R Z4609 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5494 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z6710 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3829,(R Z7726 u64 64),(R u65 Z427 65)⟩,⟨(R u32 Z1191 32),(R Z4934 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2026,Z5790,Z2026,Z2026⟩,⟨(R Z2909 u118 118),Z6940,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4112 u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1400 32),Z5200,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2230,(R (R Z6018 u47 47) u70 70),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3428,Z7428,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z4380,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),(R Z5387 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2607 u118 118),Z6474,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z281,Z3689,(R Z7622 u64 64),Z281⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4640 u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1862 68),Z5534,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R Z6779 u70 70),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u106 Z482 106),Z3864,(R Z7760 u47 47),(R u106 Z482 106)⟩,⟨(R u57 Z1245 57),(R Z4958 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2081 u112 112),Z5816,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2933 121),Z6990,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4230,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1472,(R Z5221 u91 91),Z1472,Z1472⟩,⟨Z2252,(R Z6100 u64 64),Z2252,Z2252⟩,⟨(R Z3207 u110 110),(R Z7199 u47 47),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3503,(R Z7450 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z901 86),(R Z4411 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1706,(R Z5415 u124 124),Z1706,Z1706⟩,⟨Z2661,Z6534,Z2661,Z2661⟩⟩,⟨⟨Z329,Z3735,(R Z7656 u110 110),Z329⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u118 118),Z4695,(R (R u86 (R Z1127 u70 70) 86) u118 118),(R (R u86 (R Z1127 u70 70) 86) u118 118)⟩,⟨(R u117 Z1914 117),(R Z5563 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z6846 u70 70),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z532,Z3886,(R (R Z7791 u47 47) u110 110),Z532⟩,⟨Z1313,Z5003,Z1313,Z1313⟩,⟨(R u106 Z2164 106),Z5855,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2950 57),(R Z7030 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z716,Z4260,Z716,Z716⟩,⟨(R u32 Z1504 32),Z5277,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2336,(R Z6168 u64 64),Z2336,Z2336⟩,⟨Z3258,Z7246,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3575,(R (R Z7483 u47 47) u110 110),(R u68 Z160 68)⟩,⟨Z966,Z4538,Z966,Z966⟩,⟨Z1782,(R Z5460 u91 91),Z1782,Z1782⟩,⟨Z2680,Z6654,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z366 68),Z3780,Z7698,(R u68 Z366 68)⟩,⟨Z1161,Z4720,Z1161,Z1161⟩,⟨(R Z2002 u47 47),(R Z5585 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2878,Z6902,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),Z4066,(R (R Z7837 u47 47) u110 110),(R u4 Z566 4)⟩,⟨Z1339,Z5043,Z1339,Z1339⟩,⟨Z2204,Z5871,Z2204,Z2204⟩,⟨(R u57 Z3011 57),Z7105,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z740,Z4300,Z740,Z740⟩,⟨(R u32 Z1558 32),(R Z5307 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2446,(R Z6290 u64 64),Z2446,Z2446⟩,⟨Z3331,(R Z7286 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,Z7368,(R u1 Z15 1)⟩,⟨(R u48 Z767 48),(R Z4354 u91 91),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5337 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3637,Z7586,(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),Z4616,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5498 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z6719 u70 70),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,Z3833,(R (R Z7731 u47 47) u64 64),Z436⟩,⟨(R u86 Z1209 86),Z4938,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z6944,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4120,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1418,(R Z5205 u124 124),Z1418,Z1418⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7171 u47 47) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,Z7432,(R u65 Z33 65)⟩,⟨Z859,Z4398,Z859,Z859⟩,⟨(R (R u32 Z1629 32) u64 64),Z5395,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2611 u118 118),(R Z6490 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z302,Z3716,(R (R Z7631 u47 47) u64 64),Z302⟩,⟨(R u117 Z1062 117),Z4648,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1883 53),(R Z5539 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2751 117),(R Z6791 u70 70),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z500,Z3874,(R (R Z7767 u47 47) u64 64),Z500⟩,⟨(R u121 Z1271 121),(R (R Z4963 u91 91) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z5827,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2937 121),Z6999,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u70 70) 78) u110 110),Z4240,(R (R u78 (R Z700 u70 70) 78) u110 110),(R (R u78 (R Z700 u70 70) 78) u110 110)⟩,⟨Z1476,Z5229,Z1476,Z1476⟩,⟨(R u106 Z2270 106),Z6114,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7216,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3540,Z7455,(R u68 (R u65 Z116 65) 68)⟩,⟨Z917,Z4418,Z917,Z917⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5422 u91 91),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2666,(R Z6568 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z334,Z3741,(R Z7675 u47 47),Z334⟩,⟨Z1134,Z4701,Z1134,Z1134⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5573,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u117 Z2833 117),(R (R Z6859 u70 70) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3950,(R (R Z7814 u64 64) u110 110),(R Z544 u91 91)⟩,⟨Z1319,(R Z5009 u124 124),Z1319,Z1319⟩,⟨(R u106 Z2177 106),Z5859,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2977 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z728 u47 47),Z4280,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u78 Z1532 78),(R Z5282 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2346 u110 110),Z6194,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3263,(R Z7256 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3589,(R Z7511 u64 64),(R u68 Z164 68)⟩,⟨Z970,(R Z4542 u124 124),Z970,Z970⟩,⟨Z1790,(R Z5473 u91 91),Z1790,Z1790⟩,⟨Z2690,(R Z6674 u110 110),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z379 68),Z3789,(R Z7702 u47 47),(R u68 Z379 68)⟩,⟨Z1165,(R Z4728 u124 124),Z1165,Z1165⟩,⟨Z2008,Z5723,Z2008,Z2008⟩,⟨(R Z2884 u64 64),Z6911,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4080,(R (R Z7843 u47 47) u110 110),(R u68 Z581 68)⟩,⟨Z1347,(R Z5048 u124 124),Z1347,Z1347⟩,⟨(R Z2214 u47 47),(R Z5962 u70 70),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3015 57),(R Z7125 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z744,Z4306,Z744,Z744⟩,⟨(R u32 Z1562 32),Z5312,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2450 u112 112),Z6302,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3351,(R Z7292 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R (R Z7394 u64 64) u110 110),(R u65 Z21 65)⟩,⟨(R u78 Z785 78),(R (R Z4359 u91 91) u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5365,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2573,Z6410,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z214 65),Z3645,Z7595,(R u65 Z214 65)⟩,⟨(R u68 Z1016 68),Z4628,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5502 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z6733 u70 70),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3841,Z7739,(R Z464 u42 42)⟩,⟨Z1218,Z4947,Z1218,Z1218⟩,⟨(R u48 Z2047 48),Z5807,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2922 57),(R Z6970 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4199,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5211 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2239,Z6058,Z2239,Z2239⟩,⟨Z3175,Z7186,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3465,Z7436,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z885 u22 22),Z4403,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1659,Z5406,Z1659,Z1659⟩,⟨Z2634,Z6498,Z2634,Z2634⟩⟩,⟨⟨Z307,Z3722,(R Z7639 u110 110),Z307⟩,⟨(R u117 Z1069 117),Z4678,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z5553,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R Z6823 u70 70),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z509,Z3878,(R Z7781 u64 64),Z509⟩,⟨Z1288,Z4970,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5832 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2941 121),Z7007,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u70 70) 78) u110 110),Z4246,(R (R u78 (R Z704 u70 70) 78) u110 110),(R (R u78 (R Z704 u70 70) 78) u110 110)⟩,⟨Z1487,Z5233,Z1487,Z1487⟩,⟨Z2302,Z6130,Z2302,Z2302⟩,⟨(R Z3237 u47 47),Z7227,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3548,(R Z7460 u64 64),(R u4 Z146 4)⟩,⟨Z930,Z4521,Z930,Z930⟩,⟨(R u102 Z1750 102),(R Z5427 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2671,(R Z6600 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z341 4),Z3759,(R (R Z7684 u64 64) u110 110),(R u4 Z341 4)⟩,⟨Z1143,Z4708,Z1143,Z1143⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R u117 Z2843 117),(R (R Z6877 u64 64) u70 70),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4056,(R Z7824 u47 47),(R u4 Z551 4)⟩,⟨Z1326,Z5025,Z1326,Z1326⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5863 u124 124),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2981 121),Z7051,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z732,Z4290,Z732,Z732⟩,⟨(R u86 Z1544 86),Z5288,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2438,(R Z6222 u47 47),Z2438,Z2438⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7263,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3595,(R Z7530 u64 64),(R u68 Z168 68)⟩,⟨(R u4 Z980 4),Z4552,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R (R Z5478 u91 91) u124 124),Z1808,Z1808⟩,⟨Z2699,(R Z6686 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z398 1),Z3799,(R Z7711 u64 64),(R u1 Z398 1)⟩,⟨Z1176,Z4732,Z1176,Z1176⟩,⟨Z2013,Z5741,Z2013,Z2013⟩,⟨Z2895,(R Z6916 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z589 68),Z4092,(R (R Z7849 u47 47) u110 110),(R u68 Z589 68)⟩,⟨Z1363,Z5053,Z1363,Z1363⟩,⟨Z2220,(R Z5978 u70 70),Z2220,Z2220⟩,⟨Z3068,Z7131,Z3068,Z3068⟩⟩,⟨⟨Z748,Z4311,Z748,Z748⟩,⟨Z1566,(R Z5319 u91 91),Z1566,Z1566⟩,⟨(R u48 Z2467 48),Z6322,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3357,(R Z7306 u64 64),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3376,(R Z7342 u64 64),(R u1 Z8 1)⟩,⟨Z753,(R Z4336 u91 91),Z753,Z753⟩,⟨Z1571,(R Z5326 u91 91),Z1571,Z1571⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6342,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3616,Z7567,(R u68 Z173 68)⟩,⟨(R u4 Z989 4),Z4604,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R (R Z5485 u91 91) u124 124),Z1817,Z1817⟩,⟨(R Z2716 u124 124),(R (R Z6706 u47 47) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3826,(R Z7722 u64 64),(R u65 Z415 65)⟩,⟨Z1181,Z4928,Z1181,Z1181⟩,⟨Z2023,Z5748,Z2023,Z2023⟩,⟨(R Z2906 u118 118),Z6934,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z615,Z4106,Z615,Z615⟩,⟨(R u32 Z1395 32),Z5194,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2225,(R Z6006 u70 70),Z2225,Z2225⟩,⟨(R Z3077 u64 64),Z7143,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,Z7412,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4366 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1612 32),Z5372,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2600,(R Z6446 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3683,(R Z7604 u64 64),(R (R Z250 u14 14) u38 38)⟩,⟨(R u53 Z1039 53),(R Z4637 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1857 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z6762 u70 70),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3861,(R Z7755 u110 110),(R u106 Z476 106)⟩,⟨(R u57 Z1239 57),(R Z4952 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2066,Z5813,Z2066,Z2066⟩,⟨(R u121 Z2930 121),Z6983,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z641,Z4220,Z641,Z641⟩,⟨Z1469,(R Z5218 u91 91),Z1469,Z1469⟩,⟨(R u48 Z2248 48),(R Z6090 u47 47),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3183,Z7196,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,Z7442,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z895 86),Z4408,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u65 Z1698 65),(R Z5412 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z6529 u64 64),Z2658,Z2658⟩⟩,⟨⟨Z322,Z3729,(R Z7649 u47 47),Z322⟩,⟨(R (R u86 Z1124 86) u118 118),Z4688,(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨(R u117 Z1909 117),Z5560,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2810 53),(R Z6837 u70 70),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z518,Z3883,(R Z7787 u110 110),Z518⟩,⟨Z1309,(R Z4976 u124 124),Z1309,Z1309⟩,⟨(R u121 Z2125 121),Z5837,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z7024 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z710,(R Z4254 u91 91),Z710,Z710⟩,⟨Z1499,(R Z5265 u124 124),Z1499,Z1499⟩,⟨(R Z2321 u47 47),Z6162,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3247,Z7242,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3570,(R Z7478 u64 64),(R u4 Z156 4)⟩,⟨Z942,Z4532,Z942,Z942⟩,⟨Z1773,(R Z5456 u91 91),Z1773,Z1773⟩,⟨Z2677,Z6646,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z352 4),Z3775,Z7695,(R u4 Z352 4)⟩,⟨Z1156,Z4714,Z1156,Z1156⟩,⟨(R Z1998 u47 47),Z5582,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2848 117),Z6886,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4062 u91 91),(R Z7832 u64 64),(R u4 Z561 4)⟩,⟨Z1336,(R Z5033 u124 124),Z1336,Z1336⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z7080,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z737,Z4297,Z737,Z737⟩,⟨(R u32 Z1555 32),Z5303,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2443,Z6254,Z2443,Z2443⟩,⟨Z3319,(R Z7280 u47 47),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R Z7352 u64 64),(R u1 Z12 1)⟩,⟨Z757,(R Z4349 u91 91),Z757,Z757⟩,⟨Z1594,Z5334,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6354,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3632,Z7582,(R u1 Z180 1)⟩,⟨(R u68 Z1004 68),(R Z4611 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z5495 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z6712 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R (R Z7727 u47 47) u110 110),(R u65 Z428 65)⟩,⟨(R u32 Z1200 32),Z4935,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2027,Z5791,Z2027,Z2027⟩,⟨(R Z2911 u118 118),Z6941,(R Z2911 u118 118),(R Z2911 u118 118)⟩⟩,⟨⟨(R Z621 u14 14),Z4114,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1401 32),Z5202,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2232,(R Z6022 u70 70),Z2232,Z2232⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7167 u47 47) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,Z7429,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4387,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1620 32),Z5388,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2608 u118 118),(R Z6478 u110 110),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z290,Z3690,(R Z7626 u64 64),Z290⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4641,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1863 68),Z5536,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R Z6781 u70 70),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3866,(R Z7762 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u57 Z1248 57),(R Z4960 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5824,Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z6991 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4234,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1473,Z5224,Z1473,Z1473⟩,⟨(R u48 Z2259 48),Z6102,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7200,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3505,Z7451,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z903 86),(R Z4412 u124 124),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1712,(R Z5416 u124 124),Z1712,Z1712⟩,⟨Z2662,Z6562,Z2662,Z2662⟩⟩,⟨⟨Z330,Z3737,(R Z7659 u64 64),Z330⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u118 118),Z4696,(R (R u86 (R Z1128 u70 70) 86) u118 118),(R (R u86 (R Z1128 u70 70) 86) u118 118)⟩,⟨(R u117 Z1917 117),Z5564,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),(R (R Z6847 u64 64) u70 70),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3898,(R (R Z7793 u64 64) u110 110),(R Z540 u91 91)⟩,⟨Z1315,Z5004,Z1315,Z1315⟩,⟨(R u106 Z2166 106),Z5856,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2951 57),(R (R Z7031 u47 47) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,Z4269,Z717,Z717⟩,⟨Z1507,Z5279,Z1507,Z1507⟩,⟨(R Z2342 u110 110),Z6174,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3259,(R Z7247 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3577,(R (R Z7485 u64 64) u110 110),(R u68 Z161 68)⟩,⟨(R Z967 u91 91),Z4539,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R (R Z5461 u91 91) u124 124),Z1787,Z1787⟩,⟨Z2681,(R Z6658 u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z367 68),Z3784,Z7699,(R u68 Z367 68)⟩,⟨Z1162,(R Z4722 u124 124),Z1162,Z1162⟩,⟨(R Z2003 u47 47),Z5586,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2880 u64 64),Z6904,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4067,(R (R Z7839 u64 64) u110 110),(R u68 Z574 68)⟩,⟨Z1340,(R Z5044 u124 124),Z1340,Z1340⟩,⟨Z2209,(R Z5872 u124 124),Z2209,Z2209⟩,⟨(R u57 Z3012 57),(R Z7117 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z741,(R Z4302 u124 124),Z741,Z741⟩,⟨(R u32 Z1559 32),Z5308,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2447,(R Z6292 u64 64),Z2447,Z2447⟩,⟨Z3337,(R (R Z7287 u47 47) u110 110),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R Z7369 u64 64),(R u1 Z17 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z4355 u91 91),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5338,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3641,(R Z7587 u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1012 68),Z4617,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5499 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z6725 u70 70),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z440,Z3835,(R Z7732 u64 64),Z440⟩,⟨(R u86 Z1211 86),Z4941,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u48 Z2035 48),(R Z5804 u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2918 57),(R Z6945 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4189,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5206,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3446,(R Z7433 u64 64),(R u65 Z34 65)⟩,⟨Z864,Z4400,Z864,Z864⟩,⟨(R (R u32 Z1630 32) u64 64),Z5396,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2613,(R Z6492 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z303,Z3718,(R Z7632 u64 64),Z303⟩,⟨(R u117 Z1064 117),Z4673,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z5540,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u117 Z2752 117) u118 118),(R (R Z6792 u64 64) u70 70),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z503,Z3875,(R Z7768 u64 64),Z503⟩,⟨(R u121 Z1279 121),(R Z4964 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5828,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2938 121),(R Z7000 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4242 u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1478,Z5230,Z1478,Z1478⟩,⟨(R u106 Z2272 106),Z6118,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3233 u64 64),Z7221,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3542,Z7456,(R u68 (R u65 Z117 65) 68)⟩,⟨Z922,Z4420,Z922,Z922⟩,⟨(R u102 Z1744 102),(R Z5423 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2667,(R Z6590 u47 47),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3746,(R Z7677 u64 64),(R u4 Z335 4)⟩,⟨Z1135,Z4702,Z1135,Z1135⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118),(R Z5574 u124 124),(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u110 110) u118 118)⟩,⟨(R u117 Z2834 117),(R (R Z6862 u64 64) u70 70),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3954,(R Z7817 u64 64),(R Z545 u91 91)⟩,⟨Z1320,Z5010,Z1320,Z1320⟩,⟨(R u106 Z2178 106),(R Z5860 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4282,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5283,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2347,Z6198,Z2347,Z2347⟩,⟨Z3292,Z7259,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3591,Z7520,(R u68 Z165 68)⟩,⟨(R u4 Z973 4),(R Z4543 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5475 u91 91),Z1799,Z1799⟩,⟨Z2692,(R Z6677 u47 47),Z2692,Z2692⟩⟩,⟨⟨Z387,Z3791,Z7703,Z387⟩,⟨Z1169,Z4729,Z1169,Z1169⟩,⟨Z2010,(R Z5729 u124 124),Z2010,Z2010⟩,⟨(R Z2885 u64 64),Z6912,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4086,(R (R Z7845 u64 64) u110 110),(R u68 Z583 68)⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨(R Z2215 u47 47),(R Z5966 u70 70),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3036 121),Z7126,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z745,Z4308,Z745,Z745⟩,⟨(R u32 Z1563 32),(R Z5313 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2451 u112 112),Z6306,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3352,Z7298,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z7396 u47 47) u64 64),(R u65 Z22 65)⟩,⟨(R u78 Z786 78),(R (R Z4360 u91 91) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1607 32),Z5368,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2576,Z6414,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R Z7596 u64 64),(R u65 Z218 65)⟩,⟨Z1018,Z4629,Z1018,Z1018⟩,⟨(R u68 Z1848 68),(R (R Z5503 u91 91) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R Z6738 u70 70),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3854,(R Z7740 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R u86 Z1221 86),Z4948,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2053 u38 38),(R Z5808 u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2926 57),Z6973,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4200,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5213 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2240,Z6062,Z2240,Z2240⟩,⟨(R Z3179 u64 64),(R Z7187 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3488,Z7438,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z887 u22 22),Z4404,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u1 Z1663 1),Z5407,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6514,Z2635,Z2635⟩⟩,⟨⟨Z315,Z3724,(R Z7640 u47 47),Z315⟩,⟨(R u86 Z1103 86),(R Z4682 u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5554,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2806,(R (R Z6828 u64 64) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z512,Z3879,Z7782,Z512⟩,⟨Z1299,Z4971,Z1299,Z1299⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5833,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z705,Z4247,Z705,Z705⟩,⟨Z1495,Z5234,Z1495,Z1495⟩,⟨(R Z2316 u47 47),Z6142,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3243,Z7236,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3550,(R Z7467 u64 64),(R u4 Z147 4)⟩,⟨Z932,Z4522,Z932,Z932⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5428 u91 91) u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2672,(R Z6626 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z345 4),Z3760,(R (R Z7686 u47 47) u64 64),(R u4 Z345 4)⟩,⟨Z1146,(R Z4709 u124 124),Z1146,Z1146⟩,⟨Z1981,(R Z5578 u124 124),Z1981,Z1981⟩,⟨(R u117 Z2844 117),(R (R (R Z6878 u47 47) u70 70) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4057,(R Z7826 u64 64),(R u4 Z554 4)⟩,⟨Z1328,(R Z5026 u124 124),Z1328,Z1328⟩,⟨(R (R u106 Z2185 106) u110 110),Z5864,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7052 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z733,Z4291,Z733,Z733⟩,⟨(R u78 Z1545 78),(R Z5289 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2439,Z6226,Z2439,Z2439⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7264 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,(R Z7538 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z982 4),Z4590,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5479 u91 91),Z1813,Z1813⟩,⟨Z2704,(R Z6688 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z401 1),Z3801,Z7713,(R u1 Z401 1)⟩,⟨Z1177,Z4921,Z1177,Z1177⟩,⟨Z2014,Z5743,Z2014,Z2014⟩,⟨Z2902,Z6917,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z590 68),Z4098,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u68 Z590 68)⟩,⟨Z1364,(R Z5054 u124 124),Z1364,Z1364⟩,⟨Z2221,(R Z5982 u70 70),Z2221,Z2221⟩,⟨Z3072,(R Z7134 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z749,Z4312,Z749,Z749⟩,⟨Z1567,(R Z5321 u91 91),Z1567,Z1567⟩,⟨(R u48 Z2469 48),Z6326,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3359,Z7330,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,Z7344,(R u1 Z9 1)⟩,⟨Z754,(R Z4340 u91 91),Z754,Z754⟩,⟨Z1572,Z5329,Z1572,Z1572⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6346 u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3617,Z7576,(R u68 Z174 68)⟩,⟨(R u4 Z990 4),Z4606,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z5486 u91 91),Z1818,Z1818⟩,⟨(R Z2717 u124 124),(R (R Z6708 u47 47) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3827,(R Z7724 u47 47),(R u65 Z418 65)⟩,⟨Z1182,Z4929,Z1182,Z1182⟩,⟨Z2024,(R Z5750 u124 124),Z2024,Z2024⟩,⟨(R Z2907 u118 118),Z6935,(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,⟨Z1398,Z5197,Z1398,Z1398⟩,⟨Z2226,(R Z6010 u70 70),Z2226,Z2226⟩,⟨(R Z3078 u64 64),(R Z7144 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3425,(R Z7422 u64 64),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4367 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),Z5382,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2601,Z6450,Z2601,Z2601⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z3684,(R Z7617 u64 64),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u53 Z1041 53),(R Z4638 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R Z5508 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R (R Z6763 u64 64) u70 70),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3862,(R Z7758 u64 64),(R u78 Z478 78)⟩,⟨(R u57 Z1242 57),(R Z4955 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2068 102),(R Z5814 u124 124),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2931 121),Z6984,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z651,Z4222,Z651,Z651⟩,⟨Z1470,(R (R Z5219 u91 91) u124 124),Z1470,Z1470⟩,⟨(R u48 Z2249 48),Z6094,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7197,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R Z7443 u64 64),Z88⟩,⟨(R u86 Z897 86),(R Z4409 u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u65 Z1700 65),Z5413,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6530 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z327,Z3732,(R Z7651 u64 64),Z327⟩,⟨(R (R u86 (R Z1125 u70 70) 86) u118 118),Z4690,(R (R u86 (R Z1125 u70 70) 86) u118 118),(R (R u86 (R Z1125 u70 70) 86) u118 118)⟩,⟨(R u117 Z1911 117),Z5561,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2817 53),(R (R Z6838 u64 64) u70 70),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z519,Z3884,(R Z7788 u47 47),Z519⟩,⟨Z1310,Z4977,Z1310,Z1310⟩,⟨(R u121 Z2126 121),Z5853,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7026 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R Z4256 u91 91),Z711,Z711⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,⟨Z2332,Z6164,Z2332,Z2332⟩,⟨Z3256,(R Z7244 u110 110),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3572,(R Z7480 u47 47),(R u4 Z157 4)⟩,⟨Z956,Z4536,Z956,Z956⟩,⟨Z1776,(R Z5458 u91 91),Z1776,Z1776⟩,⟨Z2678,(R Z6649 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z353 4),Z3776,(R Z7696 u64 64),(R u4 Z353 4)⟩,⟨Z1158,Z4716,Z1158,Z1158⟩,⟨(R Z1999 u47 47),Z5583,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2859,(R Z6900 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z563 4),(R Z4063 u91 91),(R Z7834 u47 47),(R u4 Z563 4)⟩,⟨Z1337,Z5034,Z1337,Z1337⟩,⟨Z2193,(R Z5869 u124 124),Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R Z7081 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z738,Z4298,Z738,Z738⟩,⟨(R u32 Z1556 32),(R Z5304 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2444,Z6266,Z2444,Z2444⟩,⟨Z3321,(R Z7282 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,(R Z7361 u64 64),(R u1 Z13 1)⟩,⟨Z758,(R Z4352 u91 91),Z758,Z758⟩,⟨Z1595,Z5335,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6358,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3633,Z7583,(R u1 Z181 1)⟩,⟨(R u68 Z1006 68),(R Z4612 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),(R Z6716 u70 70),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3831,(R (R Z7729 u64 64) u110 110),(R u65 Z430 65)⟩,⟨(R u32 Z1202 32),Z4936,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2028,Z5792,Z2028,Z2028⟩,⟨(R u57 Z2914 57),(R Z6942 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4116,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1406 32),Z5203,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2233,(R (R Z6026 u64 64) u70 70),Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7169 u64 64) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R Z7430 u110 110),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4388,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1623 32),Z5391,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2609 u118 118),(R Z6482 u47 47),(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨Z296,Z3691,(R (R Z7627 u47 47) u110 110),Z296⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4643,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1864 68),Z5537,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R Z6782 u70 70),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,Z3868,(R (R Z7763 u47 47) u110 110),Z493⟩,⟨(R u121 Z1268 121),(R Z4961 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R Z5825 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z6992,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4236,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1474,Z5226,Z1474,Z1474⟩,⟨(R u48 Z2261 48),Z6106,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7201 u64 64),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3536,(R Z7452 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z908 86),Z4414,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5417,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2663,(R Z6565 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z332,Z3738,(R Z7666 u64 64),Z332⟩,⟨Z1129,(R Z4698 u124 124),Z1129,Z1129⟩,⟨(R u102 Z1951 102),Z5565,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2821 53),(R Z6854 u70 70),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z541,(R Z3914 u91 91),(R (R Z7795 u47 47) u64 64),Z541⟩,⟨Z1316,Z5006,Z1316,Z1316⟩,⟨(R u106 Z2171 106),(R Z5857 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2953 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z719,Z4270,Z719,Z719⟩,⟨(R u32 Z1513 32),Z5280,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2344 u110 110),Z6182,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3260,(R Z7254 u47 47),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3579,(R (R Z7487 u47 47) u64 64),(R u68 Z162 68)⟩,⟨(R Z968 u91 91),Z4540,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,(R Z5462 u91 91),Z1788,Z1788⟩,⟨Z2683,(R Z6670 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z377 68),Z3786,Z7700,(R u68 Z377 68)⟩,⟨Z1163,(R Z4724 u124 124),Z1163,Z1163⟩,⟨Z2005,Z5717,Z2005,Z2005⟩,⟨(R Z2881 u64 64),Z6906,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4068,(R (R Z7841 u47 47) u64 64),(R u68 Z577 68)⟩,⟨Z1344,Z5045,Z1344,Z1344⟩,⟨(R Z2210 u47 47),(R Z5954 u70 70),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),Z7119,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z742,(R Z4303 u124 124),Z742,Z742⟩,⟨(R u32 Z1560 32),(R Z5310 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2448 u112 112),Z6294,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3339,(R (R Z7289 u64 64) u110 110),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4356 u91 91),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5339,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6402,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3642,Z7588,(R u65 Z212 65)⟩,⟨(R u68 Z1013 68),Z4620,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2727 53),(R (R Z6728 u47 47) u70 70),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3837,Z7735,(R Z461 u14 14)⟩,⟨(R u86 Z1212 86),Z4943,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u48 Z2038 48),Z5805,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2920 57),Z6948,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4196 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5207,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7173,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7434,Z35⟩,⟨Z873,Z4401,Z873,Z873⟩,⟨(R (R u32 Z1631 32) u64 64),Z5404,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,Z6494,Z2623,Z2623⟩⟩,⟨⟨Z304,Z3719,Z7634,Z304⟩,⟨(R u117 Z1065 117),Z4674,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1887 53),Z5541,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2754 53),(R Z6816 u70 70),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z505,Z3876,(R Z7775 u64 64),Z505⟩,⟨(R u121 Z1280 121),(R Z4965 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z5829 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2939 121),Z7003,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 (R Z702 u70 70) 78) u110 110),(R Z4244 u124 124),(R (R u78 (R Z702 u70 70) 78) u110 110),(R (R u78 (R Z702 u70 70) 78) u110 110)⟩,⟨Z1484,Z5231,Z1484,Z1484⟩,⟨(R (R Z2293 u112 112) u124 124),Z6122,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7225,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3543,(R Z7457 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z926,Z4518,Z926,Z926⟩,⟨(R u106 Z1746 106),(R Z5425 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2668,Z6594,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),Z3756,(R Z7681 u64 64),(R u4 Z339 4)⟩,⟨Z1137,Z4704,Z1137,Z1137⟩,⟨(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118),Z5575,(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1975 u70 70) 102) u110 110) u118 118)⟩,⟨(R u117 Z2835 117),(R (R Z6868 u64 64) u70 70),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,(R Z3962 u124 124),(R Z7820 u47 47),Z546⟩,⟨Z1322,Z5011,Z1322,Z1322⟩,⟨(R u106 Z2182 106),(R Z5861 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2979 121),Z7038,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z730 u47 47),Z4284,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u78 Z1536 78),Z5284,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2351 48),Z6206,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7261 u110 110),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3593,(R Z7521 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z976 4),(R Z4544 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5476 u91 91),Z1803,Z1803⟩,⟨Z2693,Z6682,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z389 1),Z3792,(R Z7704 u64 64),(R u1 Z389 1)⟩,⟨Z1172,Z4730,Z1172,Z1172⟩,⟨Z2011,Z5730,Z2011,Z2011⟩,⟨Z2891,(R Z6913 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z586 68),Z4088,(R (R Z7847 u47 47) u64 64),(R u68 Z586 68)⟩,⟨Z1358,(R Z5051 u124 124),Z1358,Z1358⟩,⟨Z2216,(R Z5970 u70 70),Z2216,Z2216⟩,⟨(R u121 Z3037 121),(R Z7127 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z746,Z4309,Z746,Z746⟩,⟨Z1564,(R Z5316 u91 91),Z1564,Z1564⟩,⟨(R Z2452 u112 112),Z6310,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3353,(R Z7303 u110 110),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R Z7397 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4362 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1608 32),Z5369,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2581,Z6422,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z219 65),Z3651,Z7599,(R u65 Z219 65)⟩,⟨Z1023,Z4632,Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R Z5504 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z6746 u70 70),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3858,(R Z7747 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨(R u86 Z1224 86),(R Z4949 u124 124),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u102 Z2057 102),Z5809,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2927 57),Z6980,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4210,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5214 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2241,Z6074,Z2241,Z2241⟩,⟨(R Z3180 u64 64),Z7190,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3489,Z7439,(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,Z4405,Z888,Z888⟩,⟨(R u65 Z1689 65),Z5408,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,(R Z6521 u47 47),Z2639,Z2639⟩⟩,⟨⟨Z316,Z3725,Z7641,Z316⟩,⟨(R u86 Z1104 86),(R Z4683 u124 124),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5555,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2807 53),(R Z6831 u70 70),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z514,Z3880,(R Z7783 u110 110),Z514⟩,⟨Z1300,Z4973,Z1300,Z1300⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5834,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2943 121),(R Z7015 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z706,Z4248,Z706,Z706⟩,⟨Z1496,Z5259,Z1496,Z1496⟩,⟨(R Z2318 u47 47),Z6146,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3244,(R Z7237 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,(R Z7471 u47 47),(R u4 Z152 4)⟩,⟨Z935,Z4523,Z935,Z935⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨Z2673,Z6634,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z346 4),Z3761,(R Z7687 u64 64),(R u4 Z346 4)⟩,⟨Z1151,(R Z4710 u124 124),Z1151,Z1151⟩,⟨Z1984,Z5579,Z1984,Z1984⟩,⟨(R u117 Z2845 117),(R (R (R Z6880 u64 64) u70 70) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4059,(R (R Z7827 u47 47) u110 110),(R u4 Z555 4)⟩,⟨Z1329,Z5027,Z1329,Z1329⟩,⟨(R u106 Z2186 106),Z5865,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2999,Z7066,Z2999,Z2999⟩⟩,⟨⟨Z734,Z4293,Z734,Z734⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5290,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2440,(R Z6230 u64 64),Z2440,Z2440⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7271 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,(R Z7556 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z984 4),Z4592,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5482 u91 91),Z1814,Z1814⟩,⟨(R Z2713 u124 124),(R (R Z6697 u64 64) u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z402 1),Z3803,(R Z7714 u110 110),(R u1 Z402 1)⟩,⟨Z1178,(R Z4922 u91 91),Z1178,Z1178⟩,⟨Z2018,(R Z5744 u124 124),Z2018,Z2018⟩,⟨Z2903,Z6923,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z592 68),Z4100,(R (R Z7851 u64 64) u110 110),(R u68 Z592 68)⟩,⟨Z1365,(R Z5055 u124 124),Z1365,Z1365⟩,⟨Z2222,(R Z5986 u70 70),Z2222,Z2222⟩,⟨(R Z3073 u64 64),Z7135,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z750,(R Z4316 u91 91),Z750,Z750⟩,⟨Z1568,(R Z5323 u91 91),Z1568,Z1568⟩,⟨(R u48 Z2472 48),Z6330,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3372,(R Z7331 u64 64),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R Z7350 u47 47),(R u1 Z10 1)⟩,⟨Z755,(R Z4346 u91 91),Z755,Z755⟩,⟨Z1573,Z5331,Z1573,Z1573⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6348 u64 64),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩⟩,⟨⟨Z175,Z3619,(R Z7577 u64 64),Z175⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z5487 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2718 u124 124),(R Z6709 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3828,Z7725,(R u65 Z424 65)⟩,⟨(R u32 Z1187 32),Z4933,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2025,Z5752,Z2025,Z2025⟩,⟨(R Z2908 u118 118),Z6937,(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨Z619,(R Z4110 u124 124),Z619,Z619⟩,⟨(R u32 Z1399 32),Z5199,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2228,(R (R Z6014 u70 70) u110 110),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,Z7425,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z4368 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1617 32),Z5384,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2602,Z6454,Z2602,Z2602⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z3686,(R Z7620 u47 47),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨(R u53 Z1043 53),(R Z4639 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),Z5533,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R Z6778 u64 64) u70 70),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3863,(R Z7759 u110 110),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u57 Z1244 57),(R Z4957 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u102 Z2072 102),(R Z5815 u124 124),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2932 121),(R Z6989 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4224,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1471,(R Z5220 u91 91),Z1471,Z1471⟩,⟨Z2250,(R Z6098 u64 64),Z2250,Z2250⟩,⟨(R Z3206 u118 118),(R Z7198 u110 110),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3501,(R Z7449 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,(R Z4410 u124 124),Z899,Z899⟩,⟨(R u65 Z1703 65),Z5414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z6532 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z328,Z3733,Z7655,Z328⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u118 118),Z4692,(R (R u86 (R Z1126 u70 70) 86) u118 118),(R (R u86 (R Z1126 u70 70) 86) u118 118)⟩,⟨(R u117 Z1913 117),Z5562,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),(R Z6842 u70 70),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z526,Z3885,(R Z7790 u64 64),Z526⟩,⟨Z1311,Z4978,Z1311,Z1311⟩,⟨(R u121 Z2128 121),(R Z5854 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z7028 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z713,Z4258,Z713,Z713⟩,⟨(R u32 Z1501 32),Z5267,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2334,(R Z6166 u64 64),Z2334,Z2334⟩,⟨Z3257,(R Z7245 u47 47),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3574,(R Z7482 u64 64),(R u4 Z158 4)⟩,⟨(R Z964 u91 91),Z4537,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1777,(R Z5459 u91 91),Z1777,Z1777⟩,⟨Z2679,(R Z6650 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z365 68),Z3778,Z7697,(R u68 Z365 68)⟩,⟨Z1160,Z4718,Z1160,Z1160⟩,⟨(R Z2001 u47 47),(R Z5584 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2869,Z6901,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z564 4),(R Z4064 u91 91),(R Z7836 u64 64),(R u4 Z564 4)⟩,⟨Z1338,Z5042,Z1338,Z1338⟩,⟨Z2198,(R Z5870 u124 124),Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z7084,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z739,Z4299,Z739,Z739⟩,⟨(R u32 Z1557 32),Z5305,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2445,Z6286,Z2445,Z2445⟩,⟨Z3323,(R Z7284 u47 47),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,Z7365,(R u1 Z14 1)⟩,⟨(R u48 Z765 48),(R Z4353 u91 91),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1599,Z5336,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6362,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3635,(R Z7585 u47 47),(R u1 Z182 1)⟩,⟨(R u68 Z1008 68),Z4614,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5497 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R Z6717 u70 70),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3832,(R Z7730 u47 47),(R u65 Z431 65)⟩,⟨(R Z1205 u22 22),(R Z4937 u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2029,(R Z5793 u124 124),Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R Z6943 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4118,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1407 32),Z5204,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2234,(R (R Z6028 u64 64) u70 70),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7170 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,(R Z7431 u47 47),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4392,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5394 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2610,Z6486,Z2610,Z2610⟩⟩,⟨⟨Z301,Z3696,(R (R Z7629 u64 64) u110 110),Z301⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4644,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R Z6787 u70 70),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z499,Z3873,(R (R Z7765 u64 64) u110 110),Z499⟩,⟨(R u121 Z1270 121),(R Z4962 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z5826,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2936 121),Z6995,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4238,(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨Z1475,Z5227,Z1475,Z1475⟩,⟨(R Z2266 u42 42),Z6110,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3211,Z7215,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3538,Z7454,(R u68 (R u65 Z115 65) 68)⟩,⟨Z914,Z4416,Z914,Z914⟩,⟨(R Z1736 u42 42),(R Z5420 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,(R Z6566 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z333,Z3739,(R Z7672 u64 64),Z333⟩,⟨Z1130,(R Z4700 u124 124),Z1130,Z1130⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5572,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u53 Z2822 53),(R (R Z6855 u64 64) u70 70),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3939,(R Z7796 u64 64),(R Z543 u91 91)⟩,⟨Z1317,Z5008,Z1317,Z1317⟩,⟨(R u106 Z2176 106),Z5858,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2955 57),(R Z7034 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z722,Z4272,Z722,Z722⟩,⟨(R u86 Z1531 86),Z5281,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2345 u110 110),Z6190,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3261,Z7255,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3586,(R Z7488 u64 64),(R u68 Z163 68)⟩,⟨(R Z969 u91 91),(R Z4541 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,(R Z5463 u91 91),Z1789,Z1789⟩,⟨Z2684,(R Z6672 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z378 68),Z3787,(R Z7701 u110 110),(R u68 Z378 68)⟩,⟨Z1164,(R Z4726 u124 124),Z1164,Z1164⟩,⟨Z2007,(R Z5722 u124 124),Z2007,Z2007⟩,⟨(R Z2883 u64 64),Z6908,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4078,(R Z7842 u64 64),(R u68 Z580 68)⟩,⟨Z1346,Z5047,Z1346,Z1346⟩,⟨(R Z2212 u47 47),(R Z5958 u70 70),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3014 57),Z7120,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z743,(R Z4304 u124 124),Z743,Z743⟩,⟨(R u32 Z1561 32),(R Z5311 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2449 u112 112),Z6298,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3341,(R (R Z7291 u47 47) u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R Z7391 u64 64),(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R (R Z4358 u91 91) u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R Z1603 u96 96),Z5364,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z6406,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z213 65),Z3644,(R Z7593 u110 110),(R u65 Z213 65)⟩,⟨(R u68 Z1015 68),Z4626,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5501 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R (R Z6730 u64 64) u70 70),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3840,(R Z7737 u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨Z1215,Z4944,Z1215,Z1215⟩,⟨(R u48 Z2039 48),Z5806,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2921 57),(R Z6958 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4197,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5208 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨Z3158,Z7179,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3464,Z7435,(R u4 (R u1 Z36 1) 4)⟩,⟨Z879,Z4402,Z879,Z879⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5405 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2633,Z6497,Z2633,Z2633⟩⟩,⟨⟨Z306,Z3721,Z7638,Z306⟩,⟨(R u117 Z1067 117),Z4676,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z5551,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),(R Z6820 u70 70),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z506,Z3877,(R Z7779 u47 47),Z506⟩,⟨(R Z1282 u91 91),Z4968,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5830,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2940 121),(R Z7005 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u70 70) 78) u110 110),Z4245,(R (R u78 (R Z703 u70 70) 78) u110 110),(R (R u78 (R Z703 u70 70) 78) u110 110)⟩,⟨Z1485,(R Z5232 u124 124),Z1485,Z1485⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7226 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3547,(R Z7458 u47 47),(R u4 Z145 4)⟩,⟨Z928,Z4520,Z928,Z928⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5426 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2670,(R Z6598 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z340 4),Z3758,(R (R Z7682 u47 47) u110 110),(R u4 Z340 4)⟩,⟨Z1141,Z4706,Z1141,Z1141⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118),Z5576,(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u110 110) u118 118)⟩,⟨(R u117 Z2836 117),(R (R Z6873 u64 64) u70 70),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3966,(R Z7822 u64 64),(R u4 Z548 4)⟩,⟨Z1325,Z5024,Z1325,Z1325⟩,⟨(R (R u106 Z2183 106) u110 110),Z5862,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7042,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4289,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5286,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R (R (R Z2373 u14 14) u38 38) u42 42),Z6214,(R (R (R Z2373 u14 14) u38 38) u42 42),(R (R (R Z2373 u14 14) u38 38) u42 42)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7262 u47 47),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3594,(R Z7527 u110 110),(R u68 Z167 68)⟩,⟨(R u4 Z978 4),Z4548,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R Z5477 u91 91),Z1805,Z1805⟩,⟨Z2698,(R Z6685 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z392 1),Z3797,Z7710,(R u1 Z392 1)⟩,⟨Z1175,Z4731,Z1175,Z1175⟩,⟨Z2012,Z5738,Z2012,Z2012⟩,⟨Z2893,(R Z6914 u47 47),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z587 68),Z4090,(R Z7848 u64 64),(R u68 Z587 68)⟩,⟨Z1362,Z5052,Z1362,Z1362⟩,⟨Z2217,(R Z5974 u70 70),Z2217,Z2217⟩,⟨(R u121 Z3039 121),Z7128,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z747,Z4310,Z747,Z747⟩,⟨Z1565,(R Z5318 u91 91),Z1565,Z1565⟩,⟨(R u48 Z2465 48),Z6314,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3355,(R Z7304 u47 47),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7400,(R u65 Z24 65)⟩,⟨Z811,(R Z4364 u91 91),Z811,Z811⟩,⟨(R u32 Z1609 32),(R Z5370 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,Z6430,Z2582,Z2582⟩⟩,⟨⟨(R Z225 u70 70),Z3680,(R Z7602 u47 47),(R Z225 u70 70)⟩,⟨(R u53 Z1036 53),Z4634,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1853 68),(R Z5505 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R (R Z6747 u64 64) u70 70),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3859,(R Z7751 u47 47),(R u78 Z472 78)⟩,⟨(R Z1233 u96 96),Z4950,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u102 Z2059 102),(R Z5811 u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2928 57),(R Z6981 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z637,Z4212,Z637,Z637⟩,⟨Z1447,(R Z5216 u91 91),Z1447,Z1447⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨(R Z3181 u64 64),Z7191,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,(R Z7440 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z890 u22 22),Z4406,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u65 Z1692 65),Z5410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6526,Z2646,Z2646⟩⟩,⟨⟨Z317,Z3726,(R Z7642 u64 64),Z317⟩,⟨(R u86 Z1107 86),(R Z4684 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5556 u124 124),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2808 53),(R Z6833 u70 70),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z515,Z3881,(R Z7784 u47 47),Z515⟩,⟨Z1302,Z4974,Z1302,Z1302⟩,⟨(R u121 Z2121 121),(R Z5835 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R Z7019 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z707,Z4250,Z707,Z707⟩,⟨Z1497,Z5260,Z1497,Z1497⟩,⟨(R Z2319 u47 47),(R Z6154 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3245,Z7238,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3564,(R Z7473 u64 64),(R u4 Z153 4)⟩,⟨Z938,Z4524,Z938,Z938⟩,⟨Z1770,(R Z5430 u91 91),Z1770,Z1770⟩,⟨Z2674,(R Z6638 u110 110),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z347 4),Z3762,Z7688,(R u4 Z347 4)⟩,⟨Z1153,(R Z4711 u124 124),Z1153,Z1153⟩,⟨Z1990,Z5580,Z1990,Z1990⟩,⟨(R u117 Z2846 117),(R (R (R Z6882 u47 47) u64 64) u70 70),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4060,(R (R Z7829 u64 64) u110 110),(R u4 Z557 4)⟩,⟨Z1331,Z5030,Z1331,Z1331⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5866 u124 124),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3000 57),(R Z7067 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z735,Z4294,Z735,Z735⟩,⟨Z1553,Z5299,Z1553,Z1553⟩,⟨Z2441,(R Z6232 u64 64),Z2441,Z2441⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7275 u47 47),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3614,(R (R Z7565 u47 47) u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z986 4),Z4598,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R Z5483 u91 91),Z1815,Z1815⟩,⟨(R Z2714 u124 124),(R (R Z6700 u64 64) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z404 1),Z3806,(R Z7717 u64 64),(R u1 Z404 1)⟩,⟨Z1179,Z4923,Z1179,Z1179⟩,⟨Z2020,Z5745,Z2020,Z2020⟩,⟨Z2904,(R Z6931 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z595,Z4102,(R (R Z7852 u47 47) u64 64),Z595⟩,⟨Z1367,Z5056,Z1367,Z1367⟩,⟨Z2223,(R Z5994 u70 70),Z2223,Z2223⟩,⟨(R Z3074 u64 64),(R Z7136 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z751,(R Z4328 u91 91),Z751,Z751⟩,⟨Z1569,(R (R Z5324 u91 91) u124 124),Z1569,Z1569⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6334 u110 110),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3373,Z7334,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38954 ok38954)
