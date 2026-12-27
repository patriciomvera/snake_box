import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s33533 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8121147495) (lf 7231862355198526914592) (lf 286725)) (node (lf 88521357615247) (lf 1144008872412823596) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550600218) (lf 9371909858729212428340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1130507971886301232) (lf 1777753) (lf 1777753))) (node (node (lf 1812045835) (lf 3547567) (lf 8191210156016643063868) (lf 1812045835)) (node (lf 10847144907794593103878) (lf 1144027563976278094) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 104466222612656) (lf 1135020364117213262) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825364451359) (lf 6493893502061884063756) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 9297969747952281223198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712329) (lf 1022401787203895308) (lf 1712329) (lf 1712329)) (node (lf 16577781959) (lf 7969786151448175050766) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671579283) (lf 3408231) (lf 10671579283) (lf 10671579283)) (node (lf 33538661834789) (lf 9298140892434703007788) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439662223) (lf 1022438071759241238) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 7674539171474529533974) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1597579) (lf 8120901689) (lf 7969840204539308245024) (lf 1597579)) (node (lf 122608365592719) (lf 1116991672560844852) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548475) (lf 8486430117691059191866) (lf 1548475) (lf 1548475)) (node (lf 52233044189211) (lf 1022431476971077688) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 9887797105876965343236) (lf 3260687) (lf 8191327250706466537534) (lf 9887797105876965343236)) (node (lf 12416524455) (lf 1026938371710943318) (lf 12416524455) (lf 12416524455)) (node (lf 55530505183301) (lf 1117010363385823316) (lf 55530505183301) (lf 55530505183301)) (node (lf 1004422578034032798) (lf 8191093036038052151308) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10182836929063844724740) (lf 3195205) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015240155303) (lf 9371873817837565493278) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921869) (lf 1022439170599796748) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039977) (lf 8117450176030667472910) (lf 2039977) (lf 2039977))) (node (node (lf 14832378011) (lf 3539315) (lf 14832378011) (lf 14832378011)) (node (lf 103915996881045) (lf 837765193840148526) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448465) (lf 1130494776672829472) (lf 14027448465) (lf 14027448465)) (node (lf 1941681) (lf 8191147084731138834454) (lf 1941681) (lf 1941681)))) (node (node (node (lf 581639) (lf 2072701) (lf 6936723459416915230756) (lf 581639)) (node (lf 1319057) (lf 1026922978548154426) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 9371927876426256826426) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 999902478013808700) (lf 1810525) (lf 1810525))) (node (node (lf 113810124972175) (lf 3277083) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611234443) (lf 1117018060839911524) (lf 11611234443) (lf 11611234443)) (node (lf 98530627489893313900199942) (lf 9298140915524447191126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6241787937) (lf 7010438366023221690382) (lf 6241787937) (lf 6241787937))) (node (node (lf 14429659287) (lf 3440975) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 9371981904228622581790) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510062301381) (lf 1022425976594284558) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 6789122476433113088020) (lf 1941707) (lf 1941707))) (node (node (lf 14832607373) (lf 3441023) (lf 14832607373) (lf 14832607373)) (node (lf 12013854871) (lf 9371909855430677545006) (lf 12013854871) (lf 12013854871)) (node (lf 51133264076821) (lf 1022438072430329888) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 6789122479731647971354) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1253511) (lf 1148555360443678910) (lf 8191327236412815376420) (lf 1253511)) (node (lf 99517145063587) (lf 1117004866834595916) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325087) (lf 1135019264605585484) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1130524466037358662) (lf 1826911) (lf 1826911))) (node (node (lf 5435957261) (lf 3260711) (lf 5435957261) (lf 5435957261)) (node (lf 90673421238057828838834188) (lf 1144052852273938437) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489704943750) (lf 9372081016405773746266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 6051252710184853962766) (lf 1876069) (lf 1876069))) (node (node (lf 5973155865) (lf 3440987) (lf 5973155865) (lf 5973155865)) (node (lf 11879686289) (lf 9297996777246626889772) (lf 11879686289) (lf 11879686289)) (node (lf 52232238784527) (lf 1022424877485293588) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 7969840197942238478356) (lf 8389501005) (lf 8389501005))) (node (node (lf 52229017165839) (lf 1144001175697211422) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622745) (lf 9371783757939645825076) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 1022439172210409508) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 8191201130125690634266) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 286739) (lf 7986798679) (lf 8191102054232423186464) (lf 286739)) (node (lf 122606352326807) (lf 1144009971790233646) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224227824150620029082) (lf 9150611980239078457396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901719) (lf 1130512369932877872) (lf 8120901719) (lf 8120901719))) (node (node (lf 11476770955) (lf 3227913) (lf 8191291220809935880252) (lf 11476770955)) (node (lf 15503515811) (lf 119855693643860) (lf 15503515811) (lf 15503515811)) (node (lf 103366442483872) (lf 9150566958536455831630) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364353055) (lf 8191020978444014092300) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10134659219) (lf 3277113) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 9297996769550045495326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107537483) (lf 1022413881831981068) (lf 6107537483) (lf 6107537483)) (node (lf 16711999717) (lf 8191183109130111352846) (lf 16711999717) (lf 16711999717))) (node (node (lf 12550627475) (lf 3391851) (lf 12550627475) (lf 12550627475)) (node (lf 33538930286613) (lf 9371972904725949218860) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191291231262545068174) (lf 1022407285701640218) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958095) (lf 6125039690877872898070) (lf 1958095) (lf 1958095)))) (node (node (node (lf 7158066364012550996100) (lf 136905641107641) (lf 7305766425083811184672) (lf 7158066364012550996100)) (node (lf 8191210140627843104910) (lf 1144013269854748677) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107373) (lf 1026922976333430842) (lf 12685107373) (lf 12685107373)) (node (lf 104576584816600607743361050) (lf 1130525564609478712) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 13758472331) (lf 3195157) (lf 8117540278809540624454) (lf 13758472331)) (node (lf 1384613) (lf 1135024762768031830) (lf 1384613) (lf 1384613)) (node (lf 97926681115941660810297348) (lf 1117012562409111636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376104025) (lf 7969876222341210996748) (lf 6376104025) (lf 6376104025))) (node (node (lf 10268876947) (lf 3162439) (lf 10268876947) (lf 10268876947)) (node (lf 131403519221903) (lf 1134993975838146590) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 1022401787338113038) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 8117540248023215046670) (lf 892971) (lf 892971))) (node (node (lf 12684845197) (lf 3506553) (lf 12684845197) (lf 12684845197)) (node (lf 9002839869819446395028) (lf 9150422825756193669166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1130504672277626912) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 8117414151631694954518) (lf 958547) (lf 958547)))) (node (node (node (lf 1630343) (lf 1139548161054703836) (lf 7010609514903689986084) (lf 1630343)) (node (lf 11476967587) (lf 1135009369605242938) (lf 11476967587) (lf 11476967587)) (node (lf 69823216607263) (lf 9371972912422530613306) (lf 69823216607263) (lf 69823216607263)) (node (lf 51133398294605) (lf 1130517868430622782) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 6420178585566483398790) (lf 3178785) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550758563) (lf 1144039658604183652) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768159698950) (lf 9298194958719975735382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 729121) (lf 8117243010447808053262) (lf 729121) (lf 729121))) (node (node (lf 14429708439) (lf 3375445) (lf 14429708439) (lf 14429708439)) (node (lf 1369121227842846736) (lf 9150368781461153497132) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121509793800333) (lf 1022435872199081998) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 7969714097152671875092) (lf 1958091) (lf 1958091))) (node (node (lf 990895282853200012) (lf 3309953) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1107989974287270054) (lf 9150611976940543574062) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 102762089264516544363790356) (lf 1022413883442593828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023603) (lf 7305631313796454940698) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1253509) (lf 8523849849) (lf 8117540261217354580006) (lf 1253509)) (node (lf 125905692598437) (lf 1144026464598868044) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 9371909871923351961676) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 1130522267685158992) (lf 6376087583) (lf 6376087583))) (node (node (lf 9731956877) (lf 3440941) (lf 9731956877) (lf 9731956877)) (node (lf 103915460059301) (lf 9150359766565317345310) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973286983) (lf 9298276031209849946212) (lf 5973286983) (lf 5973286983)) (node (lf 16443547845) (lf 7010483402019495477262) (lf 16443547845) (lf 16443547845))) (node (node (lf 14563877015) (lf 3318163) (lf 14563877015) (lf 14563877015)) (node (lf 3959857203) (lf 9298077842039919706156) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 1022435872601735188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072813) (lf 7969849205141493235732) (lf 2072813) (lf 2072813))) (node (node (lf 52228882915351) (lf 810742499986800684) (lf 52228882915351) (lf 52228882915351)) (node (lf 2039993) (lf 927840484922605620) (lf 2039993) (lf 2039993)) (node (lf 122610110881943) (lf 1130507971215212582) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564565) (lf 8191210137324945391642) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1335429) (lf 17114783975) (lf 8191147090228696973344) (lf 1335429)) (node (lf 105014032031895) (lf 918833289090400308) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548349) (lf 9298194940028278063156) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 1022438073504071728) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 13624270987) (lf 3178765) (lf 7969876249829001691198) (lf 13624270987)) (node (lf 2751782949) (lf 136348368306260) (lf 2751782949) (lf 2751782949)) (node (lf 14161584323) (lf 9298185947122674466894) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 5903651734897633214476) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 34637904994319) (lf 9150503881753393463326) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698520779) (lf 1022421578413490188) (lf 14698520779) (lf 14698520779)) (node (lf 16711999689) (lf 8117414147233648443406) (lf 16711999689) (lf 16711999689))) (node (node (lf 14698373275) (lf 3539307) (lf 14698373275) (lf 14698373275)) (node (lf 93091568025198314593337364) (lf 9298276000423524368428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092016033906830) (lf 1022424877887946778) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 7010483406417541988374) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 565253) (lf 1024123) (lf 8191210140623480274976) (lf 565253)) (node (lf 2214846489) (lf 918836587491065914) (lf 2214846489) (lf 2214846489)) (node (lf 16980091061) (lf 1144016568389894202) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 891816086956720188) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 7527046280383705464964) (lf 3162391) (lf 8191327260602071187536) (lf 7527046280383705464964)) (node (lf 1400875) (lf 1026940570734198874) (lf 1400875) (lf 1400875)) (node (lf 918844288368394372) (lf 1135032458745249876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778329) (lf 6936642382528994508814) (lf 778329) (lf 778329))) (node (node (lf 1237015) (lf 3293511) (lf 1237015) (lf 1237015)) (node (lf 131404458745999) (lf 9371909846634584522782) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 1130494775464869902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909355) (lf 5903633724897170210836) (lf 909355) (lf 909355))) (node (node (lf 12684894357) (lf 3416479) (lf 12684894357) (lf 12684894357)) (node (lf 12416606359) (lf 9298077843139431333934) (lf 12416606359) (lf 12416606359)) (node (lf 6107619411) (lf 1022421579755667488) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 7969849206241004863510) (lf 974899) (lf 974899)))) (node (node (node (lf 335889) (lf 9335178535360133824700) (lf 7231979450987862016036) (lf 335889)) (node (lf 1351717) (lf 927853682484691020) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9298276008120105762874) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1022431477776384068) (lf 8389369941) (lf 8389369941))) (node (node (lf 7600842271574514024582) (lf 3293473) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941055131661) (lf 1144040758115811430) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211393151171) (lf 9372081014206750490710) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 6789095451536813932558) (lf 827491) (lf 827491))) (node (node (lf 2214797335) (lf 3490133) (lf 2214797335) (lf 2214797335)) (node (lf 11879702701) (lf 7600869300864496861228) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 1022405086275698708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 7010501419716539875348) (lf 2056395) (lf 2056395))) (node (node (lf 18144022454295) (lf 963857190602063902) (lf 18144022454295) (lf 18144022454295)) (node (lf 1107989973884518550) (lf 9298194936729743179822) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1761367) (lf 1130506871569350692) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8191075029336124031002) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1384593) (lf 211114689265784) (lf 7010609525898806263864) (lf 1384593)) (node (lf 8412526037914533249156) (lf 981897977390645326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819308721) (lf 9150611993433217990732) (lf 12819308721) (lf 12819308721)) (node (lf 8523604047) (lf 1130525566220091472) (lf 8523604047) (lf 8523604047))) (node (node (lf 10805715085) (lf 3457327) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 9371729702649489375262) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 9372063008604333998182) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 8117288046444081840142) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12416458905) (lf 3490145) (lf 12416458905) (lf 12416458905)) (node (lf 12148170899) (lf 9371873825534146887724) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945547) (lf 1022405086409916438) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676941) (lf 8117504222524730900500) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636696838159) (lf 94566926155820) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416622745) (lf 963869282075836468) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 1022438072832983078) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 8191291202118238208026) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1335431) (lf 2023655) (lf 7969822190140798730272) (lf 1335431)) (node (lf 122608365592731) (lf 98965106884660) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 8486421110491804434490) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117012018962432152) (lf 846777891659677752) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1155085) (lf 3293453) (lf 8191246185913173721150) (lf 1155085)) (node (lf 3825541157) (lf 139646903238740) (lf 3825541157) (lf 3825541157)) (node (lf 8338874188302428700867) (lf 9298276019115222040654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122609976598687) (lf 7010483400919983849484) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 14161240211) (lf 3244349) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943850287122169894) (lf 7896134291938117009438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197963) (lf 1022425976460066828) (lf 13893197963) (lf 13893197963)) (node (lf 1876137) (lf 7969849201842958352398) (lf 1876137) (lf 1876137))) (node (node (lf 8043618172539877081226) (lf 3391859) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 99517816152213) (lf 9297969756748374245422) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 1130525562596212762) (lf 5436465225) (lf 5436465225)) (node (lf 1958097) (lf 8117288050842128351254) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1613957) (lf 2072827) (lf 8191291205416773091360) (lf 1613957)) (node (lf 1319071) (lf 102263641767994) (lf 1319071) (lf 1319071)) (node (lf 12685058221) (lf 9371909862027747311674) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 972880880249536572) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 81604190059559036492267526) (lf 3293463) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959775267) (lf 1135026961925505114) (lf 3959775267) (lf 3959775267)) (node (lf 1630279) (lf 1144040757645852756) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 5903633721598635327502) (lf 778273) (lf 778273))) (node (node (lf 10256777031044749778950) (lf 3457357) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8781505959783715651726) (lf 9150611968144450551838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 1022420479036063758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133264657432618) (lf 8191048004439824875540) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832607393) (lf 3539325) (lf 14832607393) (lf 14832607393)) (node (lf 12416508055) (lf 1135002771931168814) (lf 12416508055) (lf 12416508055)) (node (lf 14698569923) (lf 1022431475360464928) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 7969930271034297679894) (lf 2023669) (lf 2023669)))) (node (node (node (lf 598057) (lf 8523800639) (lf 8117450188125295378468) (lf 598057)) (node (lf 88253503491431971867082756) (lf 981896877879017548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 9371873843126332932172) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1022439174357893188) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288473615) (lf 3260709) (lf 3288473615) (lf 3288473615)) (node (lf 33538124849165) (lf 1144050653250650117) (lf 33538124849165) (lf 33538124849165)) (node (lf 7896134315035445444742) (lf 9298194960918998990938) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876195) (lf 7674539167076483022862) (lf 1876195) (lf 1876195))) (node (node (lf 3825410069) (lf 3490135) (lf 3825410069) (lf 3825410069)) (node (lf 11879702673) (lf 9371756731943835041836) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 1022418280415428628) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 7010591491709087449108) (lf 1941613) (lf 1941613))) (node (node (lf 18144022421519) (lf 1026907585385365534) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511308765289616048152) (lf 9372080992216517935150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038939215151174) (lf 1022431475628900388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7969786158045244817434) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1646761) (lf 3260675) (lf 8191291218610912624696) (lf 1646761)) (node (lf 10846892702916925472774) (lf 1117005966212005966) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12685090977) (lf 9298276018015710412876) (lf 12685090977) (lf 12685090977)) (node (lf 69825364451415) (lf 1130525566756962392) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14027071633) (lf 3260721) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 810734799982854174) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 1022395190134030348) (lf 14027399365) (lf 14027399365)) (node (lf 13208400238163494748198) (lf 7969732108252646506510) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1269787) (lf 3457381) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 1135001672419541036) (lf 12550824099) (lf 12550824099)) (node (lf 122609573945487) (lf 1130507970141470742) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 6789095455934860443670) (lf 8523735143) (lf 8523735143))) (node (node (lf 86441664369572614550798358) (lf 1116987274514333740) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 1135006070466052148) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1130504673351368752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 6493992592248802672672) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155655) (lf 8121147479) (lf 8191093047033168429088) (lf 155655)) (node (lf 122606352326811) (lf 918829990421299246) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178115550791936065562) (lf 9150566944242804670516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401685) (lf 1022424879364341808) (lf 5973401685) (lf 5973401685))) (node (node (lf 1812062219) (lf 3383707) (lf 7969876248729490063420) (lf 1812062219)) (node (lf 11342766243) (lf 1144027564110495822) (lf 11342766243) (lf 11342766243)) (node (lf 104466222612640) (lf 8043744299713359953998) (lf 104466222612640) (lf 104466222612640)) (node (lf 69825364418639) (lf 6936615359831718608908) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1812111379) (lf 3178809) (lf 1812111379) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 9371756724247253647390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777865) (lf 1022405085738827788) (lf 1777865) (lf 1777865)) (node (lf 15503777959) (lf 8191147080333092323342) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671579275) (lf 3424615) (lf 10671579275) (lf 10671579275)) (node (lf 33538661834773) (lf 9371927868729675431980) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532684431) (lf 1130524462816133142) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 7969687076654419230742) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1335443) (lf 13872496543863466033208) (lf 8117414157129253093408) (lf 1335443)) (node (lf 7010483411371519295630) (lf 1116991672695062580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091067) (lf 9150512904345811009594) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961290) (lf 1130517868027969592) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 81000834017446539126980612) (lf 3293455) (lf 8191345265104976052286) (lf 81000834017446539126980612)) (node (lf 1384615) (lf 1035945570965700694) (lf 1384615) (lf 1384615)) (node (lf 55531042086981) (lf 1135024762163740756) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915530088606) (lf 7674638245168773726220) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10182981044251920580612) (lf 3227973) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97318524477583) (lf 963857187447930910) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688581) (lf 1130525561656688652) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117019166727536808) (lf 7969885230639977381902) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10403094669) (lf 3252619) (lf 10403094669) (lf 10403094669)) (node (lf 6936804533563976614036) (lf 7896044228741662457902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 1022413883174158368) (lf 14027432137) (lf 14027432137)) (node (lf 15906513073) (lf 6936804516513626652694) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 1171591) (lf 8389500989) (lf 6936768495413189017636) (lf 1171591)) (node (lf 1335331) (lf 1026922978682372154) (lf 1335331) (lf 1335331)) (node (lf 34638576082975) (lf 8486529196882861523002) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241869909) (lf 1130525564877914172) (lf 6241869909) (lf 6241869909))) (node (node (lf 96217938911371) (lf 3408159) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452195) (lf 1117018060974129252) (lf 11745452195) (lf 11745452195)) (node (lf 98531217785703672605851654) (lf 9371927891819419615318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 761889) (lf 7231799294908138962958) (lf 761889) (lf 761889))) (node (node (lf 10671546515) (lf 3457359) (lf 10671546515) (lf 10671546515)) (node (lf 11215841098488869093392) (lf 9298275992726942973982) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306155323589) (lf 1130512367651176462) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 6936696429023057936404) (lf 1941675) (lf 1941675))) (node (node (lf 846764701211852940) (lf 3473791) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819161239) (lf 9150566940944269787182) (lf 12819161239) (lf 12819161239)) (node (lf 48933972254741) (lf 1130524463487221792) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 6936696432321592819738) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1384583) (lf 1148555360443547838) (lf 8191147093527231856678) (lf 1384583)) (node (lf 99517413499043) (lf 1135019265209892940) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 1144026463994544204) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1022439174492110918) (lf 6376087639) (lf 6376087639))) (node (node (lf 3288604689) (lf 3309863) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 1144052852743716988) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426180) (lf 6493974567954688507918) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 10268893333) (lf 3473755) (lf 10268893333) (lf 10268893333)) (node (lf 1450153) (lf 9371783753541599313964) (lf 1450153) (lf 1450153)) (node (lf 52232104501263) (lf 1130511268542185492) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 8117414150532183326740) (lf 8389500973) (lf 8389500973))) (node (node (lf 52231030448159) (lf 1144001175831429150) (lf 52231030448159) (lf 52231030448159)) (node (lf 16711622837) (lf 9150503893848021368884) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 1130500274633703462) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7231979445490303877146) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114800375) (lf 6789194540624220913696) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 1144009971924451374) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 9298185932829023305780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 1022431476434206768) (lf 8120901717) (lf 8120901717))) (node (node (lf 13624254603) (lf 3260681) (lf 8117540273311982485564) (lf 13624254603)) (node (lf 15503581351) (lf 119855827861588) (lf 15503581351) (lf 15503581351)) (node (lf 4765294659) (lf 9298140911126400680014) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 5682272791614206427148) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10403094675) (lf 3309881) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 2040039) (lf 7010609502809062080526) (lf 2040039) (lf 2040039))) (node (node (lf 14698111123) (lf 3441003) (lf 14698111123) (lf 14698111123)) (node (lf 31339638464533) (lf 9150620983040286703660) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781587041621250719886) (lf 1022413882771505178) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958063) (lf 6493974572352735019030) (lf 1958063) (lf 1958063)))) (node (node (node (lf 106501) (lf 16711884985) (lf 7674701306558673305632) (lf 106501)) (node (lf 8191210140627843072142) (lf 1144013270325116980) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091067) (lf 1035930175722389562) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825607806998102042) (lf 855787289937690684) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 11611021453) (lf 3277077) (lf 8191327255104513048646) (lf 11611021453)) (node (lf 12416589993) (lf 1135024762902249558) (lf 12416589993) (lf 12416589993)) (node (lf 125907571876035) (lf 1135026961187029076) (lf 125907571876035) (lf 125907571876035)) (node (lf 778333) (lf 5534689832924518449166) (lf 778333) (lf 778333))) (node (node (lf 12147925139) (lf 3211591) (lf 12147925139) (lf 12147925139)) (node (lf 96218744414351) (lf 1144001175227105310) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132727140365) (lf 1022405085873045518) (lf 51132727140365) (lf 51132727140365)) (node (lf 909411) (lf 8191327224318187470862) (lf 909411) (lf 909411))) (node (node (lf 14832328845) (lf 3187075) (lf 14832328845) (lf 14832328845)) (node (lf 9002857884217955877012) (lf 9297996778346138517550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 846764697520144416) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 8191201127926667378710) (lf 958515) (lf 958515)))) (node (node (node (lf 204807) (lf 1139548161054703804) (lf 7231970443788607258660) (lf 204807)) (node (lf 12013838499) (lf 1135009369739460666) (lf 12013838499) (lf 12013838499)) (node (lf 1564859) (lf 9150620990736868098106) (lf 1564859) (lf 1564859)) (node (lf 68725718605909) (lf 1130524465500487742) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7600770206283894702214) (lf 3211553) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550758539) (lf 1144039658738401380) (lf 12550758539) (lf 12550758539)) (node (lf 113812943986883) (lf 9371981935014948159574) (lf 113812943986883) (lf 113812943986883)) (node (lf 663585) (lf 8191029986742780477454) (lf 663585) (lf 663585))) (node (node (lf 7895918115861830975622) (lf 3391829) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1369121227708629008) (lf 9297942734051098345516) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 130305886822541) (lf 1022438071222370318) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 8117288049742616723476) (lf 1958059) (lf 1958059))) (node (node (lf 990895282450497676) (lf 927828393583034398) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1107989974287270038) (lf 9298185929530488422446) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 102762974726248130400632852) (lf 1022418281489170468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 7674566195271317061658) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1384581) (lf 1040509) (lf 8191210149419573297200) (lf 1384581)) (node (lf 125906229502117) (lf 113258758045774) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819341497) (lf 9150566957436944203852) (lf 12819341497) (lf 12819341497)) (node (lf 6376054863) (lf 1022438075651555408) (lf 6376054863) (lf 6376054863))) (node (node (lf 10805715087) (lf 3457325) (lf 10805715087) (lf 10805715087)) (node (lf 95119232770189) (lf 9371720695450234617886) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416069) (lf 9372063007504822370404) (lf 5436416069) (lf 5436416069)) (node (lf 16443547813) (lf 7231844330904412749838) (lf 16443547813) (lf 16443547813))) (node (node (lf 10805780629) (lf 3375457) (lf 10805780629) (lf 10805780629)) (node (lf 1482931) (lf 9371864818334892130348) (lf 1482931) (lf 1482931)) (node (lf 100949364644900102929432590) (lf 1022438071625023508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941709) (lf 8117423157731438084116) (lf 1941709) (lf 1941709))) (node (node (lf 34636696870927) (lf 837764097616855084) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622825) (lf 9150512901047276126260) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 1022424878693253158) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 7969876230037792391194) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597573) (lf 17114783959) (lf 6936804522011184791584) (lf 1597573)) (node (lf 122606218076311) (lf 927840488210939956) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064504365) (lf 9298276004821570879540) (lf 33539064504365) (lf 33539064504365)) (node (lf 136354006221000) (lf 1130524464560963632) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 11476885643) (lf 3195149) (lf 8117450202418946539582) (lf 11476885643)) (node (lf 3288670247) (lf 136348502523988) (lf 3288670247) (lf 3288670247)) (node (lf 13624729795) (lf 9371972923417646891086) (lf 13624729795) (lf 13624729795)) (node (lf 122610245034143) (lf 7010456379322219577356) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 12013723795) (lf 3473723) (lf 12013723795) (lf 12013723795)) (node (lf 61027123601455) (lf 9298077834343338311710) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758980235) (lf 1130507969470382092) (lf 13758980235) (lf 13758980235)) (node (lf 16711999657) (lf 8191201123528620867598) (lf 16711999657) (lf 16711999657))) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025196665124454420) (lf 9372062976718496792620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 1022431474957811738) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 7231844335302459260950) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1155205) (lf 1040507) (lf 8117450185926272122912) (lf 1155205)) (node (lf 1297054836638023696) (lf 918836587625283642) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1548461) (lf 8043744288718243676218) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 936852083230507068) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1171471) (lf 3211543) (lf 8191345275000580702288) (lf 1171471)) (node (lf 3154485291) (lf 1117012563281772634) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 1144039658134208596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376071201) (lf 7010429358823966933006) (lf 6376071201) (lf 6376071201))) (node (node (lf 10256524826167014998022) (lf 3342663) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7010555477762724118670) (lf 9150566932148176764958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 1022413881966198798) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811083) (lf 6936651393026784149524) (lf 811083) (lf 811083))) (node (node (lf 14832378005) (lf 3441021) (lf 14832378005) (lf 14832378005)) (node (lf 12819308711) (lf 9298086850338686091310) (lf 12819308711) (lf 12819308711)) (node (lf 14698602707) (lf 1130507970812559392) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 8117423158830949711894) (lf 811091) (lf 811091)))) (node (node (node (lf 598033) (lf 2089087) (lf 8117423166527531106340) (lf 598033)) (node (lf 29140078338083) (lf 112159112200268) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564847) (lf 9372062984415078187066) (lf 1564847) (lf 1564847)) (node (lf 8389369933) (lf 1022435875822960708) (lf 8389369933) (lf 8389369933))) (node (node (lf 1187857) (lf 3178789) (lf 1187857) (lf 1187857)) (node (lf 33538393350181) (lf 1144040758250029158) (lf 33538393350181) (lf 33538393350181)) (node (lf 127007486173379) (lf 9150612001129799385178) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 7010456380421731205134) (lf 843875) (lf 843875))) (node (node (lf 3825410071) (lf 3408215) (lf 3825410071) (lf 3825410071)) (node (lf 11879702697) (lf 810742496564248620) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 1130491477332590612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 8117306064141126238228) (lf 2056363) (lf 2056363))) (node (node (lf 18144022454287) (lf 963857190736281630) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515577) (lf 9371981913024715604014) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 1130507971080994852) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 8191093043734633545754) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1646737) (lf 3162371) (lf 8191210153817619808312) (lf 1646737)) (node (lf 8412526040113556504708) (lf 981897977524863054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819308705) (lf 9298185946023162839116) (lf 12819308705) (lf 12819308705)) (node (lf 6375989279) (lf 1022438076188426328) (lf 6375989279) (lf 6375989279))) (node (node (lf 11879456909) (lf 3522863) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577765) (lf 6862999530218191224862) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 9372081023002843512934) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 8191075022739054264334) (lf 1892455) (lf 1892455))) (node (node (lf 14563942553) (lf 3514795) (lf 14563942553) (lf 14563942553)) (node (lf 1532083) (lf 963864884029325356) (lf 1532083) (lf 1532083)) (node (lf 114912858300559) (lf 1130491477466808342) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 8191291198819703324692) (lf 16980484301) (lf 16980484301))) (node (node (lf 52228882882575) (lf 963864887183458348) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622837) (lf 981883680853753908) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 1130524463889874982) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 8117540254620284813338) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 1597575) (lf 2023639) (lf 8191183119025716002848) (lf 1597575)) (node (lf 105014031999119) (lf 963869285229969460) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656064065580) (lf 9150503897146556252218) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1117012018962432152) (lf 1022420481854636088) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 42334217674763) (lf 3162383) (lf 7969930293024530235454) (lf 42334217674763)) (node (lf 3825606697) (lf 139646433132551) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 9372062995410194464846) (lf 1613893) (lf 1613893)) (node (lf 140202699579551) (lf 7674566187574735667212) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122169870) (lf 8043708244528061857822) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698504387) (lf 1022431474018287628) (lf 14698504387) (lf 14698504387)) (node (lf 16711983305) (lf 8117423154432903200782) (lf 16711983305) (lf 16711983305))) (node (node (lf 10805797013) (lf 3424627) (lf 10805797013) (lf 10805797013)) (node (lf 101716973625493) (lf 9371756733043346669614) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448525) (lf 1022407286104293408) (lf 14027448525) (lf 14027448525)) (node (lf 1958065) (lf 8191075027137100775446) (lf 1958065) (lf 1958065)))) (node (node (node (lf 122887) (lf 2089211) (lf 8117540257918819696672) (lf 122887)) (node (lf 10805829785) (lf 963872583764852794) (lf 10805829785) (lf 10805829785)) (node (lf 139100905971885) (lf 8486484160886587736122) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956933029609626) (lf 1022435875286089788) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 81605370651179753903570950) (lf 3326231) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11745468587) (lf 1144034161046044762) (lf 11745468587) (lf 11745468587)) (node (lf 56630151028807) (lf 1135043453861691476) (lf 56630151028807) (lf 56630151028807)) (node (lf 761945) (lf 6493929531958414721038) (lf 761945) (lf 761945))) (node (node (lf 10256777031044682629126) (lf 3490125) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8781505959783715618958) (lf 9298185920734395400222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 1130507969604599822) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 6051252713483388846100) (lf 1958125) (lf 1958125))) (node (node (lf 12684796045) (lf 3359103) (lf 12684796045) (lf 12684796045)) (node (lf 16577405079) (lf 1144009971320127534) (lf 16577405079) (lf 16577405079)) (node (lf 14698569875) (lf 1130517866417356832) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 8117540252421261557782) (lf 2056437) (lf 2056437)))) (node (node (node (lf 79791760605869320014184452) (lf 8523604031) (lf 8117504231320823922724) (lf 79791760605869320014184452)) (node (lf 88255274378863047984037892) (lf 981896878013235276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 963882476215369804) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1130525565414785092) (lf 16980353243) (lf 16980353243))) (node (node (lf 5435957263) (lf 3309861) (lf 5435957263) (lf 5435957263)) (node (lf 90673421238059478307651620) (lf 1144050653720461432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486430125394151096454) (lf 9371981937213971415130) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892579) (lf 7969687072256372719630) (lf 1892579) (lf 1892579))) (node (node (lf 5972893717) (lf 3211609) (lf 5972893717) (lf 5972893717)) (node (lf 11879686313) (lf 837764094328520748) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139655) (lf 846758100450377748) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389501029) (lf 7969822183543728963604) (lf 8389501029) (lf 8389501029))) (node (node (lf 34636831121431) (lf 1116979578067157022) (lf 34636831121431) (lf 34636831121431)) (node (lf 1405189058262794264) (lf 837768492375031860) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103367511432038939215151126) (lf 1130517866685792292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389599349) (lf 8191147086930162090010) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 7379454317793767374980) (lf 3293443) (lf 7674701321951836094524) (lf 7379454317793767374980)) (node (lf 88859811084653856798556166) (lf 1117005966346223694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685025441) (lf 9372062994310682837068) (lf 12685025441) (lf 12685025441)) (node (lf 52232909938719) (lf 1022439175968505948) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 14027202705) (lf 3309873) (lf 14027202705) (lf 14027202705)) (node (lf 103915460010125) (lf 7896017198347805163550) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270277) (lf 1130481581190922252) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 8191102044336818536462) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 32437673615379) (lf 3506533) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824083) (lf 1144008871808499756) (lf 12550824083) (lf 12550824083)) (node (lf 122609439695047) (lf 1022424877619511318) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927759) (lf 7010456384819777716246) (lf 7449927759) (lf 7449927759))) (node (node (lf 86441664369572614550798350) (lf 1135001673023848492) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638710399003) (lf 1144013269855010868) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 846773493613166640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135043461982748852) (lf 6789140497428692369440) (lf 1135043461982748852) (lf 1135043461982748852)))))) (node (node (node (node (node (lf 155659) (lf 8523800679) (lf 6789149504627947126816) (lf 155659)) (node (lf 88521357582479) (lf 1135002772535476270) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 9298140896832749518900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882133) (lf 1130511270421233712) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 9597722763) (lf 3178761) (lf 8117450201319434911804) (lf 9597722763)) (node (lf 11745435815) (lf 117656670355540) (lf 11745435815) (lf 11745435815)) (node (lf 104466222547104) (lf 9298122896727891165262) (lf 104466222547104) (lf 104466222547104)) (node (lf 52232641437727) (lf 7305550241306580729868) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 3422724115) (lf 3211577) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486540) (lf 8486340030305348829214) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 1022407284762116108) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 6936804512115580141582) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12550660251) (lf 3457383) (lf 12550660251) (lf 12550660251)) (node (lf 29140480991253) (lf 9150611975841031946284) (lf 29140480991253) (lf 29140480991253)) (node (lf 131406606491791) (lf 1130525562327777302) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958119) (lf 8117261029244364079126) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1597587) (lf 16712130777) (lf 8191201133424225517600) (lf 1597587)) (node (lf 8191075032088930599054) (lf 1135006071070359604) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685107381) (lf 9298086856935755857978) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961242) (lf 1022438074040942648) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 9887797121270329483268) (lf 3326223) (lf 8117504248913009967172) (lf 9887797121270329483268)) (node (lf 11879653541) (lf 1117010364258517078) (lf 11879653541) (lf 11879653541)) (node (lf 97926090784102505085681668) (lf 1144031961552699476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915530023070) (lf 8191183108030599725068) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 83418980840614172431630340) (lf 3293509) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403519221927) (lf 981871586225848350) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132458688525) (lf 1022398488803180558) (lf 51132458688525) (lf 51132458688525)) (node (lf 893027) (lf 8117459183229922230286) (lf 893027) (lf 893027))) (node (node (lf 12684845205) (lf 3449251) (lf 12684845205) (lf 12684845205)) (node (lf 9002857885867424759972) (lf 8043618181331607306286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 1130500274231050272) (lf 14027432081) (lf 14027432081)) (node (lf 1712305) (lf 8191183113528157863958) (lf 1712305) (lf 1712305)))) (node (node (node (lf 1237127) (lf 8389369917) (lf 7231916400593078714404) (lf 1237127)) (node (lf 2617548835) (lf 1116994971095728186) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9150611983537613340730) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241869901) (lf 1022424880303865918) (lf 6241869901) (lf 6241869901))) (node (node (lf 113810124955787) (lf 3473695) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550791339) (lf 1135032459349426276) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821732469624815622) (lf 9298185951520720978006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 729169) (lf 7305586271203111387150) (lf 729169) (lf 729169))) (node (node (lf 118208171532435) (lf 3490127) (lf 118208171532435) (lf 118208171532435)) (node (lf 11215841098488869093392) (lf 9372062969021915398174) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724033677) (lf 1022431474152505358) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 7010483405318030360596) (lf 1958115) (lf 1958115))) (node (node (lf 990879889287708812) (lf 3506559) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16577257623) (lf 9298140893534214635566) (lf 16577257623) (lf 16577257623)) (node (lf 51132995510293) (lf 1022439171941974048) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023651) (lf 7010483408616565243930) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1646727) (lf 1148555359906676926) (lf 8191210143922015158310) (lf 1646727)) (node (lf 125906229436579) (lf 1135019265344110668) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 9150548943038434689100) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 1130525565549002822) (lf 6376087631) (lf 6376087631))) (node (node (lf 5436088337) (lf 3326247) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511147) (lf 1144052852273938439) (lf 103915728511147) (lf 103915728511147)) (node (lf 4899528773) (lf 9298194966416557129828) (lf 4899528773) (lf 4899528773)) (node (lf 13134604257418382426148) (lf 6789122473134578204686) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10805780631) (lf 3490139) (lf 10805780631) (lf 10805780631)) (node (lf 1450129) (lf 918828887621337132) (lf 1450129) (lf 1450129)) (node (lf 100949364644900102929465414) (lf 1022431474555158548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 8191201126827155750932) (lf 7315497005) (lf 7315497005))) (node (node (lf 17044242358287) (lf 810742499852582956) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515689) (lf 9298077846437966217268) (lf 1515689) (lf 1515689)) (node (lf 122610110881991) (lf 1130504672680280102) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 7674701303260138422298) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1138821) (lf 16712130775) (lf 7010555469509138186272) (lf 1138821)) (node (lf 122606352326799) (lf 837768495663366196) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224218816401005428890) (lf 9371972909123995729972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048106303450790821912) (lf 1130517867491098672) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 10403045515) (lf 3293449) (lf 8191327249606954909756) (lf 10403045515)) (node (lf 8486285992611741450374) (lf 125353251864660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 9371927887421373104206) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 5903633720499123699724) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 34637904994343) (lf 7600977379558972555294) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893214411) (lf 846753702403866636) (lf 13893214411) (lf 13893214411)) (node (lf 1892553) (lf 7305757407988951777294) (lf 1892553) (lf 1892553))) (node (node (lf 12550627467) (lf 3457387) (lf 12550627467) (lf 12550627467)) (node (lf 33538661720085) (lf 9298194935630231552044) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297806) (lf 846761398985261082) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 6789122477532624715798) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 172037) (lf 1121531563521802424) (lf 7969849211738563002400) (lf 172037)) (node (lf 8191210140077751713934) (lf 1144013269854748679) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 1116994970223018042) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350227) (lf 882808887701962812) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 13758505101) (lf 3293461) (lf 8191345269503022563398) (lf 13758505101)) (node (lf 1450153) (lf 1144031962022789206) (lf 1450153) (lf 1450153)) (node (lf 125907840311491) (lf 1144034160575987796) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376103969) (lf 5682263785514463297550) (lf 6376103969) (lf 6376103969))) (node (node (lf 12147957909) (lf 3227975) (lf 12147957909) (lf 12147957909)) (node (lf 105015105904783) (lf 8043744273325080887326) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132458639373) (lf 1130491476929937422) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007727) (lf 8191345238716696985614) (lf 1007727) (lf 1007727))) (node (node (lf 14832607387) (lf 3219847) (lf 14832607387) (lf 14832607387)) (node (lf 9002857885867424645268) (lf 9371783754641110941742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107603027) (lf 1022420480244023328) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7231979443291280621590) (lf 974947) (lf 974947)))) (node (node (node (lf 204805) (lf 1139548161054572732) (lf 7969840206738331500580) (lf 204805)) (node (lf 11476983971) (lf 1144016568860000314) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 9298194943326812946490) (lf 12819325103) (lf 12819325103)) (node (lf 68725718605901) (lf 1130525565012131902) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 7600842263877932630150) (lf 3244321) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6862972516324592599178) (lf 1135033558861054054) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211393167559) (lf 9298276023513268551766) (lf 118211393167559) (lf 118211393167559)) (node (lf 12986931216839938277408) (lf 5903651735997144842254) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 1253401) (lf 3424597) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 9371729710346070769708) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 1022439170734014478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 8191075026037589147668) (lf 1859787) (lf 1859787))) (node (node (lf 990895282853150860) (lf 927828393717252126) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1107986675349635222) (lf 9371972905825460846638) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 102762974726246480931749908) (lf 846766896543399972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 7969714100451206758426) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1646725) (lf 1040505) (lf 8117450194722365145136) (lf 1646725)) (node (lf 6641602578041397330052) (lf 963883578881130574) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819341489) (lf 9298140910026889052236) (lf 12819341489) (lf 12819341489)) (node (lf 8523604055) (lf 1130524466708447312) (lf 8523604055) (lf 8523604055))) (node (node (lf 11879456911) (lf 3522861) (lf 11879456911) (lf 11879456911)) (node (lf 103915460059277) (lf 9150368773764572102686) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286981) (lf 9372081021903331885156) (lf 5973286981) (lf 5973286981)) (node (lf 15369543845) (lf 7674566188674247294990) (lf 15369543845) (lf 15369543845))) (node (node (lf 12416393365) (lf 3408225) (lf 12416393365) (lf 12416393365)) (node (lf 12550840499) (lf 9150512896649229615148) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644899552838074382) (lf 1022439171136667668) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941677) (lf 8191210134026410508308) (lf 1941677) (lf 1941677))) (node (node (lf 52228882915343) (lf 918828890909671468) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622809) (lf 9298086853637220974644) (lf 16711622809) (lf 16711622809)) (node (lf 119311441649815) (lf 1022425978204897318) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 8117450182627737239578) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1138823) (lf 2089207) (lf 7010591498306157215776) (lf 1138823)) (node (lf 105014032031887) (lf 98964972666932) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 9372062981116543303732) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311374549144) (lf 1022439173015715888) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 13624369291) (lf 3244301) (lf 8191237178713918963774) (lf 13624369291)) (node (lf 3825541159) (lf 138547391594580) (lf 3825541159) (lf 3825541159)) (node (lf 14161600707) (lf 9298194954321929224270) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 8191048000041778364428) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14161207443) (lf 3506491) (lf 14161207443) (lf 14161207443)) (node (lf 61026184060943) (lf 9371864810638310735902) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893198019) (lf 1022424876948422668) (lf 13893198019) (lf 13893198019)) (node (lf 2040037) (lf 7305766415188206534670) (lf 2040037) (lf 2040037))) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 9372080991117006307372) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 1130517866014703642) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718383) (lf 7674566193072293806102) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1220741) (lf 1007707) (lf 7969930276531855818784) (lf 1220741)) (node (lf 10805829785) (lf 927843786880041018) (lf 10805829785) (lf 10805829785)) (node (lf 16980091053) (lf 8486466146488078221370) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 1022431477239513148) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 25840603766799) (lf 3227927) (lf 8191345279398627213400) (lf 25840603766799)) (node (lf 3959791659) (lf 1117012563415990362) (lf 3959791659) (lf 3959791659)) (node (lf 1026930679425286276) (lf 1117019159478976596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 778321) (lf 8191020979543525720078) (lf 778321) (lf 778321))) (node (node (lf 84023517438318590189256710) (lf 3375437) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 9298140884738121613342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 1130504671069667342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 7010438369321756573716) (lf 811051) (lf 811051))) (node (node (lf 12684894349) (lf 3473789) (lf 12684894349) (lf 12684894349)) (node (lf 12819308695) (lf 9371873826633658515502) (lf 12819308695) (lf 12819308695)) (node (lf 14430134467) (lf 1022424878290599968) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8191210135125922136086) (lf 679987) (lf 679987)))) (node (node (node (lf 335897) (lf 8523800687) (lf 7674728330355460833316) (lf 335897)) (node (lf 29140078370853) (lf 112159246417996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564831) (lf 9372080998813587701818) (lf 1564831) (lf 1564831)) (node (lf 68725718556749) (lf 1022438074846249028) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1140973581) (lf 3195173) (lf 1140973581) (lf 1140973581)) (node (lf 26941055082509) (lf 1135043454465704056) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044291) (lf 9298185953719744233562) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 7231817309306648477710) (lf 811075) (lf 811075))) (node (node (lf 5972893719) (lf 3424599) (lf 5972893719) (lf 5972893719)) (node (lf 11879702697) (lf 8043591158634331406380) (lf 11879702697) (lf 11879702697)) (node (lf 8707854107422429315212) (lf 1022407285298987028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 8191093040436098662420) (lf 1663147) (lf 1663147))) (node (node (lf 34636831121435) (lf 981871589111578654) (lf 34636831121435) (lf 34636831121435)) (node (lf 1405154423310975000) (lf 9298276001523035996206) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48934106488855) (lf 1022424878559035428) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7969741122048971030554) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1384601) (lf 3195139) (lf 7969930289725995352120) (lf 1384601)) (node (lf 8412526040113757855876) (lf 1026933973664432206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819243169) (lf 9371972922318135263308) (lf 12819243169) (lf 12819243169)) (node (lf 8523603999) (lf 999917871176597592) (lf 8523603999) (lf 8523603999))) (node (node (lf 14026940557) (lf 3211569) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511117) (lf 7527082316872943042590) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 9372081032898448162936) (lf 14564270279) (lf 14564270279)) (node (lf 13208400242012121219142) (lf 6936714440123032567822) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14564139161) (lf 3375461) (lf 14564139161) (lf 14564139161)) (node (lf 1466531) (lf 981879282807242796) (lf 1466531) (lf 1466531)) (node (lf 122609573945543) (lf 1022413882503069718) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484269) (lf 5903651740395191353366) (lf 16980484269) (lf 16980484269))) (node (node (lf 52231030431767) (lf 981879285692973100) (lf 52231030431767) (lf 52231030431767)) (node (lf 16711622825) (lf 1026919677798547508) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 1130525563401519142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 8191327230915257237530) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1204363) (lf 2039929) (lf 7010609512704666730528) (lf 1204363)) (node (lf 122606218043535) (lf 981883683739484212) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107381) (lf 9298077849736501100602) (lf 12685107381) (lf 12685107381)) (node (lf 136354006106264) (lf 1130506872911527992) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 42334217707533) (lf 3211535) (lf 8191291221909447508030) (lf 42334217707533)) (node (lf 11342766245) (lf 139647037456468) (lf 11342766245) (lf 11342766245)) (node (lf 46734412128323) (lf 9372081009808703979598) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699514015) (lf 8117288045344570212364) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 8412643126002923978782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 1022435872064864268) (lf 14698504331) (lf 14698504331)) (node (lf 16711983273) (lf 8191210130727875624974) (lf 16711983273) (lf 16711983273))) (node (node (lf 10805797005) (lf 3473779) (lf 10805797005) (lf 10805797005)) (node (lf 134702591025317) (lf 7527109347266800336942) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912858316945) (lf 1130493677161185312) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040730801) (lf 6789140491931134230550) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 188423) (lf 2056411) (lf 8191327234213792120864) (lf 188423)) (node (lf 10805829777) (lf 981886982274367546) (lf 10805829777) (lf 10805829777)) (node (lf 16980091061) (lf 9150566947541339553850) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 990895278759051324) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 81605370723245044590043142) (lf 3162395) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11611234467) (lf 1144034161180262490) (lf 11611234467) (lf 11611234467)) (node (lf 56630687899719) (lf 1144050653250650196) (lf 56630687899719) (lf 56630687899719)) (node (lf 6241853473) (lf 6789077437138304417806) (lf 6241853473) (lf 6241853473))) (node (node (lf 10671562903) (lf 3359055) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959233624260750) (lf 9371972897029367824414) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301387) (lf 1022424877082640398) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 6125039689778361270292) (lf 1941731) (lf 1941731))) (node (node (lf 14832279693) (lf 3383707) (lf 14832279693) (lf 14832279693)) (node (lf 12819259559) (lf 8043744282121173909550) (lf 12819259559) (lf 12819259559)) (node (lf 981902380672499858) (lf 1022435873407041568) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 8191345243114743496726) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 8191291207615796346916) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1035940073407561804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 981896874993287244) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 1022435875957178438) (lf 16980353229) (lf 16980353229))) (node (node (lf 2214731789) (lf 3162407) (lf 2214731789) (lf 2214731789)) (node (lf 90673421184014633310388236) (lf 1144050653250650119) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 9298276025712291807322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 8117261024846317568014) (lf 1859779) (lf 1859779))) (node (node (lf 3825475609) (lf 3359067) (lf 3825475609) (lf 3825475609)) (node (lf 11879686289) (lf 8412553061706957799468) (lf 11879686289) (lf 11879686289)) (node (lf 52232238784583) (lf 1022420479438716948) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693645) (lf 7010609506107596963860) (lf 7315693645) (lf 7315693645))) (node (node (lf 52229017165847) (lf 1134993976442454046) (lf 52229017165847) (lf 52229017165847)) (node (lf 11511308765289616048152) (lf 9150422829054728552500) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038389123694614) (lf 1022435873675477028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 8191183115727181119514) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1138699) (lf 3416479) (lf 7969849227131725791292) (lf 1138699)) (node (lf 10847144904496058220550) (lf 1135020364721520718) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12416589985) (lf 9372081008709192351820) (lf 12416589985) (lf 12416589985)) (node (lf 69825364451407) (lf 1130525567025397852) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 7674638256168252850316) (lf 3375413) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 130304812884109) (lf 8412526032412612132894) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646789) (lf 1022398488668962828) (lf 1646789) (lf 1646789)) (node (lf 16040911047) (lf 7305703364793423233038) (lf 16040911047) (lf 16040911047))) (node (node (lf 50031738740763) (lf 3539301) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 9371909854331165917228) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 1022431474689376278) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 7231817313704694988822) (lf 7449927727) (lf 7449927727))) (node (node (lf 86441664369572064459407374) (lf 1135001673158066220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665770) (lf 8043744285419708792884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061472918) (lf 1022420481317765168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 6936714450018637217824) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 286731) (lf 8523800663) (lf 7010510433512864399392) (lf 286731)) (node (lf 105014166282391) (lf 1135002772669693998) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029098) (lf 9371927873127721943092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973401673) (lf 1022425978875985968) (lf 5973401673) (lf 5973401673))) (node (node (lf 10403029131) (lf 3211529) (lf 7969930291925018607676) (lf 10403029131)) (node (lf 11745419427) (lf 117656804573268) (lf 11745419427) (lf 11745419427)) (node (lf 104465954111648) (lf 9371909873022863589454) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364418591) (lf 7969633027961332547596) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1812127763) (lf 3227961) (lf 1812127763) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 9150422816960100646942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1130494775330652172) (lf 5302231115) (lf 5302231115)) (node (lf 1892581) (lf 7969822180245194080270) (lf 1892581) (lf 1892581))) (node (node (lf 14698143899) (lf 3359083) (lf 14698143899) (lf 14698143899)) (node (lf 33538930286629) (lf 9298185928430976794668) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297862) (lf 1022405086678351898) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2089199) (lf 8191048005539336503318) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1597603) (lf 16712114393) (lf 7231979448788838760480) (lf 1597603)) (node (lf 8191210140627843104918) (lf 1135006071204577332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 9371873833230728282170) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584825608357357895706) (lf 1130524465097834552) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 11610988683) (lf 3178773) (lf 8117504250012521594950) (lf 11610988683)) (node (lf 12416524453) (lf 1117010364392734806) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 1035947767908483156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144036915261587614) (lf 8191210129628363997196) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10182981059645284720644) (lf 3342661) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015240155279) (lf 1116979577060229150) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140421) (lf 1022399588314824718) (lf 51132727140421) (lf 51132727140421)) (node (lf 893003) (lf 8117504219226196017166) (lf 893003) (lf 893003))) (node (node (lf 14832328853) (lf 3473785) (lf 14832328853) (lf 14832328853)) (node (lf 9002857885867424759956) (lf 8412553062806469427246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 941365585509941392) (lf 1022418281220735008) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 130857723101360) (lf 7010609507207108591638) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 1368199) (lf 114852565098911132447113276) (lf 7010591500505180471332) (lf 1368199)) (node (lf 11208532131) (lf 1116994971229945914) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705567) (lf 9298185936127558189114) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369947) (lf 1022431477373730878) (lf 8389369947) (lf 8389369947))) (node (node (lf 113811198828687) (lf 3490079) (lf 113811198828687) (lf 113811198828687)) (node (lf 11745452171) (lf 1135032459483644004) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768226848774) (lf 9371972927815693402198) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 5973352481) (lf 7674521152677973508110) (lf 5973352481) (lf 5973352481))) (node (node (lf 14429642899) (lf 3539279) (lf 14429642899) (lf 14429642899)) (node (lf 1369121227842879504) (lf 9372080983420424912926) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301325) (lf 1130517865209397262) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 7674566191972782178324) (lf 2056431) (lf 2056431))) (node (node (lf 990895282853200020) (lf 3539327) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 855785096216887446) (lf 9371927869829187059758) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 102762974726248130400632900) (lf 1130525562998865952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 7231844337501482516506) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1187973) (lf 9408965512754617893054) (lf 8117450189224807006246) (lf 1187973)) (node (lf 99517413531813) (lf 1144026464464650316) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 9298122895628379537484) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 1022435876628267088) (lf 8523604059) (lf 8523604059))) (node (node (lf 5436219409) (lf 3375405) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 1144052852877934716) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416071) (lf 9371981942711529554020) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 6936696425724523053070) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12416393367) (lf 3539291) (lf 12416393367) (lf 12416393367)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 1130517865612050452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941733) (lf 7231979442191768993812) (lf 1941733) (lf 1941733))) (node (node (lf 34636696870935) (lf 810742494416699399) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515673) (lf 9371864822732938641460) (lf 1515673) (lf 1515673)) (node (lf 135804653084887) (lf 846767996055027750) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 7969849208440028119066) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1204357) (lf 2040055) (lf 7674638256163890004000) (lf 1204357)) (node (lf 87421577519247) (lf 918833288956182580) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227823600260169882) (lf 9150620987438333214772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043081) (lf 1022435874480783408) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 11476787339) (lf 3326217) (lf 8191345264005464424508) (lf 11476787339)) (node (lf 1384489) (lf 126452763508820) (lf 1384489) (lf 1384489)) (node (lf 13624713411) (lf 9150611994532729618510) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 7010438364923710062604) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 26941189316623) (lf 918821191039942686) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980291) (lf 1022420478901846028) (lf 13758980291) (lf 13758980291)) (node (lf 1892521) (lf 7674692289463813898254) (lf 1892521) (lf 1892521))) (node (node (lf 14698111115) (lf 3506539) (lf 14698111115) (lf 14698111115)) (node (lf 93091568025198314593337380) (lf 9371981911925203976236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125265038) (lf 1130507970409906202) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 6936696430122569564182) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 303109) (lf 2056315) (lf 8117423164328507850784) (lf 303109)) (node (lf 1318945) (lf 1144013270459334708) (lf 1318945) (lf 1318945)) (node (lf 1548469) (lf 1135009369000935482) (lf 1548469) (lf 1548469)) (node (lf 122610379350171) (lf 1022424880169648188) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 13758734477) (lf 3326229) (lf 8117540284307098763344) (lf 13758734477)) (node (lf 1515689) (lf 1144031962157006934) (lf 1515689) (lf 1515689)) (node (lf 125907840344261) (lf 1117018059967332436) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376071249) (lf 5903624714399380570126) (lf 6376071249) (lf 6376071249))) (node (node (lf 810731505810817156) (lf 3260743) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015105872015) (lf 9298122870339612098590) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 1022407284896333838) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 5682272796012252938260) (lf 909387) (lf 909387))) (node (node (lf 10805747853) (lf 3375485) (lf 10805747853) (lf 10805747853)) (node (lf 12819308723) (lf 9150503890549486485550) (lf 12819308723) (lf 12819308723)) (node (lf 5704933395) (lf 1130506871300915232) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 7674701301061115166742) (lf 974931) (lf 974931)))) (node (node (node (lf 204817) (lf 1139548160517701820) (lf 8191201135623248773156) (lf 204817)) (node (lf 12013887651) (lf 1144016568994218042) (lf 12013887651) (lf 12013887651)) (node (lf 12819325087) (lf 9371981919621785370682) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1022425980218163268) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600842271574581174406) (lf 3277089) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1417261) (lf 1135033558995271782) (lf 1417261) (lf 1417261)) (node (lf 127007486189767) (lf 9372062999808240975958) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859683) (lf 6493947546356924235790) (lf 1859683) (lf 1859683))) (node (node (lf 1677910037) (lf 3473749) (lf 1677910037) (lf 1677910037)) (node (lf 97318524526737) (lf 7527082324569524437036) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117504253868195217548) (lf 1130525561790906382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 6936714443421567451156) (lf 1859755) (lf 1859755))) (node (node (lf 1302559) (lf 86870344761374) (lf 1302559) (lf 1302559)) (node (lf 1107989974287171734) (lf 9150620984139798331438) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 102762974726248130400518164) (lf 1022420480512458788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 8117288053041151606810) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1253521) (lf 1024121) (lf 8117540266714912718896) (lf 1253521)) (node (lf 8412490009117514285188) (lf 963883579015348302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819341473) (lf 9371927886321861476428) (lf 12819341473) (lf 12819341473)) (node (lf 6376054815) (lf 1022439175163199568) (lf 6376054815) (lf 6376054815))) (node (node (lf 14026940559) (lf 3408175) (lf 14026940559) (lf 14026940559)) (node (lf 103915728511141) (lf 9297942726354516951070) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 9298276032309361573990) (lf 5973352521) (lf 5973352521)) (node (lf 134705543946405) (lf 7969714093854136991758) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14563877013) (lf 3473761) (lf 14563877013) (lf 14563877013)) (node (lf 12148170915) (lf 9298086849239174463532) (lf 12148170915) (lf 12148170915)) (node (lf 114912858300615) (lf 1130525562193559572) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 7969930269934786052116) (lf 16980484325) (lf 16980484325))) (node (node (lf 52231030431771) (lf 927836090164428844) (lf 52231030431771) (lf 52231030431771)) (node (lf 12416622761) (lf 9371873829932193398836) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 1022431475763118118) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 7969930273233320935450) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 1204359) (lf 16577781975) (lf 7674674284960909033504) (lf 1204359)) (node (lf 122606218076303) (lf 98961684070407) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 9372080995515052818484) (lf 68723570860077) (lf 68723570860077)) (node (lf 136354006220952) (lf 1130525564072607792) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 7453250302387237781643) (lf 3260685) (lf 7674737351848366751806) (lf 7453250302387237781643)) (node (lf 3288670245) (lf 138547525812308) (lf 3288670245) (lf 3288670245)) (node (lf 14161633475) (lf 9371981930616901648462) (lf 14161633475) (lf 14161633475)) (node (lf 140202699579599) (lf 6493974566855176880140) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 12013756563) (lf 3522875) (lf 12013756563) (lf 12013756563)) (node (lf 34637770711055) (lf 927828390294700062) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698537163) (lf 1130511268005314572) (lf 14698537163) (lf 14698537163)) (node (lf 1876169) (lf 7674701296663068655630) (lf 1876169) (lf 1876169))) (node (node (lf 120409073868939) (lf 3359091) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716973740181) (lf 9150395804158429397038) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 1022438072027676698) (lf 5436465229) (lf 5436465229)) (node (lf 16040714415) (lf 7969714098252183502870) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1351813) (lf 1007675) (lf 8117504229121800667168) (lf 1351813)) (node (lf 10805829777) (lf 102263507550266) (lf 10805829777) (lf 10805829777)) (node (lf 2072765) (lf 9150548933142830039098) (lf 2072765) (lf 2072765)) (node (lf 9224371956933029675210) (lf 1130517868296405052) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 43433863667727) (lf 3277079) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959808043) (lf 1135026961791287386) (lf 3959808043) (lf 3959808043)) (node (lf 1026932878649892996) (lf 1135033558256894036) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376005665) (lf 5682272792713718054926) (lf 6376005665) (lf 6376005665))) (node (node (lf 10256777027746147745798) (lf 3391821) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8781442908838841073806) (lf 9371927861033094037534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 846754801915494414) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 5903651739295679725588) (lf 614443) (lf 614443))) (node (node (lf 14832377997) (lf 3506557) (lf 14832377997) (lf 14832377997)) (node (lf 16577454265) (lf 1116988373153251374) (lf 16577454265) (lf 16577454265)) (node (lf 14430134419) (lf 1022425977802244128) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 7969876227838769135638) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 598041) (lf 8523800671) (lf 7969876235535350530084) (lf 598041)) (node (lf 55528894341157) (lf 963882479369502796) (lf 55528894341157) (lf 55528894341157)) (node (lf 2089151) (lf 9150512914241415659596) (lf 2089151) (lf 2089151)) (node (lf 139103053766861) (lf 1130524465903140932) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 2214731791) (lf 3227941) (lf 2214731791) (lf 2214731791)) (node (lf 33538393350157) (lf 1135043454599921784) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023109831) (lf 9371972930014716657754) (lf 127008023109831) (lf 127008023109831)) (node (lf 811043) (lf 7305604285601620901902) (lf 811043) (lf 811043))) (node (node (lf 2214797333) (lf 3473751) (lf 2214797333) (lf 2214797333)) (node (lf 1450159) (lf 9297969755648862617644) (lf 1450159) (lf 1450159)) (node (lf 8707854109071898083468) (lf 1022413882368851988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 7969786154746709934100) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 52229017165851) (lf 981871589245796382) (lf 52229017165851) (lf 52229017165851)) (node (lf 1405189058262892568) (lf 9372062977818008420398) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 52232641372183) (lf 1130511269615927332) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 8191102050933888303130) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1646745) (lf 3227907) (lf 8117504242315940200504) (lf 1646745)) (node (lf 1368103) (lf 1035941173053407310) (lf 1368103) (lf 1368103)) (node (lf 12685090993) (lf 9298194953222417596492) (lf 12685090993) (lf 12685090993)) (node (lf 52232909938767) (lf 1022439175700070488) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11879587985) (lf 3244337) (lf 11879587985) (lf 11879587985)) (node (lf 130304812916909) (lf 7600869293167915466782) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646791) (lf 138001326563388) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219110) (lf 7305649321597894688782) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7969822190145161576596) (lf 3424613) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466515) (lf 1116987273641623596) (lf 1466515) (lf 1466515)) (node (lf 114912858267791) (lf 846759199962005526) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906480301) (lf 6493947550754970746902) (lf 15906480301) (lf 15906480301))) (node (node (lf 52231030431759) (lf 1026915281966759980) (lf 52231030431759) (lf 52231030431759)) (node (lf 16711622809) (lf 1116991671688134708) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 1022418282294476848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 8191345245313766752282) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1335435) (lf 8121147481) (lf 7674692299359418548256) (lf 1335435)) (node (lf 122608365592727) (lf 1026919680013271092) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685107373) (lf 9371864826031473524794) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1022424879901212728) (lf 1794139) (lf 1794139))) (node (node (lf 9887652990688889487364) (lf 3244303) (lf 8117540274411494113342) (lf 9887652990688889487364)) (node (lf 11879653543) (lf 981902375437156438) (lf 11879653543) (lf 11879653543)) (node (lf 46734412161093) (lf 981902372551442516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144036915530088654) (lf 7231862344203410636812) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524510351) (lf 9298086841542593069086) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 1022438071088152588) (lf 1679437) (lf 1679437)) (node (lf 2040009) (lf 7969876223440722624526) (lf 2040009) (lf 2040009))) (node (node (lf 12684894363) (lf 3506547) (lf 12684894363) (lf 12684894363)) (node (lf 134702591025301) (lf 7600896323561772761134) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 1022408385615937568) (lf 14027448521) (lf 14027448521)) (node (lf 1941713) (lf 6936714444521079078934) (lf 1941713) (lf 1941713)))) (node (node (node (lf 319495) (lf 2056379) (lf 8191345248612301635616) (lf 319495)) (node (lf 1319065) (lf 981886982408585274) (lf 1319065) (lf 1319065)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 1022438074309378108) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 96217938927759) (lf 3244315) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550774955) (lf 1035953267681312868) (lf 12550774955) (lf 12550774955)) (node (lf 56630687948871) (lf 1144052852273938516) (lf 56630687948871) (lf 56630687948871)) (node (lf 761937) (lf 6936651389728249266190) (lf 761937) (lf 761937))) (node (node (lf 118208171548823) (lf 3408207) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 9298194927933650157598) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 1130511268139532302) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 6493974571253223391252) (lf 2056429) (lf 2056429))) (node (node (lf 14832607381) (lf 3408255) (lf 14832607381) (lf 14832607381)) (node (lf 12819259543) (lf 9150548926545760272430) (lf 12819259543) (lf 12819259543)) (node (lf 51133264076869) (lf 990879885596262432) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007251) (lf 6493974574551758274586) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1187975) (lf 1148555360443678942) (lf 8117540260117842952228) (lf 1187975)) (node (lf 88255274414894044227608580) (lf 1117004866700378188) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 1117004865827668044) (lf 12819325103) (lf 12819325103)) (node (lf 138553297944780) (lf 1022438074980466758) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 3288473613) (lf 3211559) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307651596) (lf 1144050653854679160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466157489772093574) (lf 9372063002007264231514) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 8191048001141289992206) (lf 1859747) (lf 1859747))) (node (node (lf 5972959257) (lf 3391835) (lf 5972959257) (lf 5972959257)) (node (lf 1450157) (lf 9150422824656682041388) (lf 1450157) (lf 1450157)) (node (lf 44535523106831) (lf 1130506870495608852) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 7231970434992514236436) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636831121423) (lf 1134993976576671774) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515701) (lf 9297996781644673400884) (lf 1515701) (lf 1515701)) (node (lf 122610110882003) (lf 1022438072698765348) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131093) (lf 7010609509406131847194) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 8117423179721670639676) (lf 1006739467)) (node (lf 10847144907794660253702) (lf 1135020364855738446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 855787295642878112) (lf 1117005965339295822) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 52232909873183) (lf 5903597691702104670220) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 6936768500368374268044) (lf 9150395795362336374814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564335817) (lf 1022399588180606988) (lf 14564335817) (lf 14564335817)) (node (lf 16040911015) (lf 7674638246268285353998) (lf 16040911015) (lf 16040911015))) (node (node (lf 10404368998033136959498) (lf 3359079) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 31339638579221) (lf 9150566939844758159404) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609439694991) (lf 1130517865746268182) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735119) (lf 7305604289999667413014) (lf 8523735119) (lf 8523735119))) (node (node (lf 88521357615255) (lf 1144008872278605868) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 9150548929844295155764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 1022421580829409328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 7010501426313609642016) (lf 8523817079) (lf 8523817079)))))))
set_option maxRecDepth 524288 in
private def p33533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x331c65985ab10121f943928369181a10b41d491250799474e41d8acb15921f3c3e187470f4e11b48e8d1cb1ba705a41e54d139292172a662c36100f52616435890e91af268c46b490f95922b2c03d446b882220f441d882f0f861d4441f87bb19da335462391d123a62cec340817d198a06a40d6846b105a1c8438f870b19ca1de4402898510ba154c4df8c73136214244af890f0c561ed41ff446b998a06a441d8ced107e311c8e88ac5085e10cc235847707ea09d45c38d131c020b546e951d781de01ea662c83f188e20f466a91d3167605f441d8ced23a2363c235883b19da20fc62391d1107a33548e98b3b02fa363c41787c30e8e1eec66251d3a3a61d1c417883b19da20f466a883f188e47443e187bb23ae331641687210e3e1c2c672898508da1e9a4c2c8050ef22b1c56289851922166c2d08c7300f6199c32285090c22217466289bf22ce46ba4c2c8050ef21b4c5638ac50cfa142c42e89c3137e26544d8898512be469c662861100f632c42d2915b18e5475e23591d2a3ab05d403d51d3907633b441f8c4723a22b1c5628747085e10cc11c8b8723a611dc1fa8e010f4e09d42808dd321fe0b5407a8d12a3a736cc24387a50d9639228e8c441088e111459d8bcb07d208e48e7c357090d473633e8c84a3970d948e4c36300f5471e15a8417080147161a891c38f160ce28e0c401237618aa8dfd1a90c7a1d5c2dd85b905820af401451bd86f60de428751bb922e24744b350f1907620443c6886092bb43c44ae5191a32221824aac9a512a946e64b98944a36f03ec03d497192e21da460951b5923a245a8d9c9951309453639c914d122525c64b8873f0e76205422b8860a36343dc4d751af8b62198c31151ad906e05f43348626a34b20fc8d2493d937a24f28a9c6d322a546ae07680caa3531d343e8863ca34f12fc37a51a5880e1f0442551a38ed2212a8d0c59b0b15467e286854ca33b13f403d519b907e112c1b984088f67257c4c487b2a2cb20fc85e840d217e0de41bd9164a1d320fc426884f0f8243a245ec9ab1179233e467888b9116016a85ec83f0eaa0b2416590bca3332334483c9a3120d465e2109180a32b26244d8893e921725a448551938e061c8a8c8c7c9080d463e3c587a6a31b263439c518b8f0e217a8c4c76d22eb145c8ba5163907e1f541bc837b22c618fa8c3c83f058a11342055185858a1d5a8c1c0c70b1946060c28616a2e745cc4aa517f8eee02bc182517d937a25728bdc4d7217145e6215883f0ee6197442748658f0e21924b8c86b182921fe43f8970a2ef180c2ed4617907e0dcc23084088c27184c03b86168bfb206c0a483d08bef17f43e385f6a2eb1e243ab5173934a27028b8c5190a2a00a237dc6d30df545be36d878f09ae205c382516d9026217a4c3c6db0dbe0a323d9c6230f661ce2441c883130e1ce28b5c8470e7226bc4de8986a2d30d5c242496590fe25928b3c9b112bd459628e91638a3600a2287c5130a1e00a243ec87d12bd458636e86df0051457e2d9868f0c7d45764da8939932a24e28adc5ad0c92188a8acc81b02920f2a8abc421080d23ce3ea85fe910322044795155934a260a18cc2b70631454e25f86faa2a326144ca8956a29f1ce44b1914d932a26328a5c35f060145262d585d8a28f16cc40d868f029217fa8a2c95d137a24d28a1c4fb0c3945062d985fea27f25744de89ae91e32654478513d90660adc222831d10ba23c44ca89c2a2770424097513987b6016c484888b9326222a37fc48d09b50c9602386ff064a0a321d6c037053a091c13843a387461f041d65137915244d64d688caa26716cc31c513181ba08ca086c10f021a1f5a897c36d080d44b640d814aa2570dac1e550b9903242e22f3c5df0bce1f5a894c03502da01ea893c24704de09b43fc83a6a24b091c137512385521c8a890c29f053a0c0288fc83f057e1d5a88ec1750a06446e02382a100f5446614d83d4a22f0aec3bb91158a221d5a889c9ad11e9444602484f700f5443e0d781b50755443647a88d5935a2352494c9ab1251442e41d880b2205442648789b11185441e41891050c4e0ffc4ae87ab110626bc42351059062243448a888310fe26bc4b286250c4e1ea43938846a2071e5422d886083f7110c05b81faa20320e43b787f5109543fe1fa83f700f51cd6280807a8e4b1c9442389af110624344cb83fd0e6a1eda392c7250e521edc1fe899b134a244287ec06f0c2943ee49d873910fe263a87cc7970b2143262d9883d219218fc28d84daa1ef26f4486428386ea0f9414183c8a1eb0a141a9833aa1e708ec09e822aa1e326f44b5487d90fa26fa877c149045914d62cb85070a6942ee85d863ea1db134401450eb8eea10d418250cd8da21fac3af90cca1d31d0c20350e792ba16b425188831292171a872c8390eea10fc3f7884aa1c722d44d1889ea1c3206c3eb50df907a144431e50dd87e60e9a86dc17d0809436611f826700f5435e41e85b30d16145c31b50d5907a16cc34585170c7d434e4df90d19362243a867c36907f9433612b86e6a19705f415b86250f6a1012864c5170b6618fa863c8350b5a192c31147f1891a13c43f884b4a18b20d40be8400a18726f44dd50c190fe271285fc63d0faa103285ec63d217716e42dd8028a1731b6c3c8828b0e0942de40a88668acb19ac28384bf0ac9) (ReplayFast.packedGroup 6 0x34d46968d070d72370a69ac5e91a6a17946838e609a6b341c0208e571b06384c713803109ca054c698c29b227134b673e8d078c8e34c267dc0d300be20f441d869f09be2cbc6918e291c2e39946e38d4f005601fc14d804102ba33ec6c281d91a5a0c2c1878d071be934b61a480b911f625a44514d0780820a3401391390966139472d4cfb99f60c441878e4d078637d267dc29b01a621c218ac82b0f4a1c2c390831499cf21ac5694315907a0c5432f86e1096e2074673807b029a18440b981691a0e34c472b8d831c26389c6e18d2d007a038c67d4d31907a20ec329886b18dd34b63e187cf0799341e3e787c30c8e395c6c18e131c4e370c01e80e3079a33ee14d8cfb061621c267dc031051a009c89c84dd09ca3982673c7cf0f86339a18ac7cf0f86166c6738314990721ac5054bb9820204d218ac83d1076207403d814d0c2205cc0b4816f0d3e137c18a8b2f90762cbc5d8c6630cca199c6434b2f907a20ec468c8d1198619ac64648d18cda19c464143159c52385c6e38d851ade399414d80e3007a00b43618e7d0a82234472d421f8e161c841fb871f0e8e087c3d383e9062927264e486430c8a31824e4cc6d0c9e32aa18acde908a60c52438c34907b619de48388f6862b1f0c3dd882d0f9e20bc41d883d1ba6339c438831501de01ec0a6861102e605bc4e486770b36197c35c86ab1b85272641e89c90b3615e432f8dc70d8639f24e4c0ef107a20ec06680cf0b4e1a7c03e8085039e147c70b8dc71ade348c071802d014208cc4ddd135112521c63008bd9178a2f443338779100a21744dd89bf137a26c44a4895f1772190c3f485ad0b8e188c251850b1762166c5d943158f861eec4168de90f9e20ec41e8ce710e21b8440e8315165e341c03d80d301ea03e42d085a519f60c3c70b869f0bca12dc4e44cfb807e20f441d881d1a5a34d46a78cfb02ba0a5434f802b0bca12dc6a188d11a7d341e3e787c31b5d2cbe3e187bb105a341c33b85a100f605cc5974d078c2201ec07c8b2f965e0c3c35c8da4965f1ae469649c9807e37e46d28e051c120a540ae803111a3139489c4871907a20ec3e687c30ea21d1c41f83c3051a1154013801f0046066446886a509b621c42ff867691a3168403d86110d4613742c84871907a20ec3e687c30d4a136c6a78d851b3217fc73281e5165e2cfc25f8b1e862b1f0c3dd882d0f9e20ec6e98ce7103a37946f18d31062a380443889c912d223446f98df523ce01ec07a80f90b42341c6d08c9d02ba02dc8984df3907620f467086650d5637cc64e4e018da220f44178e0119b2201437b8983134a270442e86710d56322c6f9d1d91be5380641e86671bea479c03d80f90b4a38046d051e7907a20ec30881730d3e36842cd8e018d86197c6f94de98f861eec4168dd30ea61d1c700848702e603e403d8043008e0ce469d8de9061e281a6e9c7cf0f8611048f391e91ba601ea8f4c44101f2121a8f3c4410f9e1f0c8f2c045008e0f428f1c7eb133726944cd87b6913726ac44d51cd9346233233bc83d107647346708c9d0cee33428e6d1e3239a33028f1c6790d06322a10fc21f0f861eec8f0c3e9105947468d98912843f1c843d2821f0e3e20ec57391db23a219843858cf3107a3384415860107ee1b443e787c30ea21d1c65f85ad06ca01ec308816919a21a7c351835717b21df48ee84b90b1608841e551dd901217648a886f4a3a320ec41e8ce10ea21d1c8ee86650cc6327466885870b1a184407691109ba326b4449421f8f4a1c8438f883d0ea21d1c6e88ab9043e1984338866d191633042c6861101da01ea6e8c82b0e3e1f3c3e18ce72396199c3e187cf0f4a20ac673871f0e42476c8ee883d107618440b486a31ba211546af4dd18f9e1f0c22083ca843f1c7c41587cf0f86474438f87a50e42476c8ee821f0e1620f441d87510e8e0c84146802723c21a7c35184dd0442162a10fc72123b620ac3d2883d10761f3c3e18dd11abe4784351821f0799478630891caa3bb39c43658dc6a3b705cc70ec0f700f537463e787c308820f226d7c1690799357e72486cb1b65339e02280470799261620b841513c90fde38a83e907ed11ae07c807a87ef0fdc390871f08d626145628ac72395261641d898488d711ac1fb87210e3e1d1c3d38ce723b608bc2444ce7958a2b1c03d80f909112d76055830487ef1c54235874719ce1e9c6af83f70f861eec416817302de0d7c41d87cf0f760e9c6e8883f1b5e105420c8b5c9ba321ac6064daf9b5e1b2c71b4d5f8e8e11ac67387a700d201d43e787c3107e1eec62383f7105a05bc1d38c0b06be2e1c13a84131ba238741c58d5e99cf339c0ba8173220f1e942444ce78f861eec1fb882c88d71c5423583e90e421c2c88391dd0f4a21ac67351d98b36197a673c7c30f7620b40b9883d1076335c673864723b2477e2208486a3bb1f0c3dd882d02d21f3c3a387a708da0f2a883d1070e3e1c8438a846b10761d1c8ed87a7130b0d944c251db8e3e1c8441e883b23b603e42d2886b19ae191c32f8dc2a3b720ec4c251d3807a22cc09a5107845e1eec3e183e90e161c7c390882d0e2a11ac208883d107620fc4358cd71892339c32386b923a61e94243844123b2243c2d085a5192631d42858761220e05f422a8b3ca3b320fc41d8c491592104441787cf0f861eec308816902de)) (q (ReplayFast.packedGroup 6 0x28263c4850d0b19280e8018f4d0716406a4f5c063003209c24c4cf1d213a157c84c49859dd63e4c0f28fc68e4b3f3c7cc81e51de10fde3c4859b0f4d01763c485a10f4d004610f8037006a0fdc008805d0e4a10444c283f307451c9601a80371ac6280c10f801106ae017488583f70e2a0fa4229848704721c944c48a411592111c4ec498990d61f8c3688763106228ac12b86e512ee26944d988470ca22a62392c9eb0ec620c43f18a0d13120ad412b83690e4a376a501c011221633ec50183f680bb0b14226837322ad004601a80371ac6087c1fb805d1bc6262410f805d1bc60fdc38a801113d721ac5644011843e0fdc008805d13d6378c504825707ee1d8c10f8de3130a0acc52c8a0d06d2111422189e107d236a416d833f0472121a6d4c6d10fce20c447488ed134a24744bb88ff137236a252cc25707ee1d8c3f3821f1bc626144188a0d1ba6243648689bd1bb528264358a08941b21ac52649eb9bc6296202ec3f7002201744c2c033006e104447e8985141a10644f548fd86be0c2202ec01100ba23f422b898895a3056489c48fd8e2a110422b886b1592095c47e405d802201744298a59806600dc52c8a02951f1efc2f1882c80bb017422b8a2a80bb110422b871515921c2c5478ad0802301740358011101e0dcc454870b0519378e405882e9bb71b444ba86e491d726544754dd78a16431a6e9c2b7219d0b9617287569b5f118c41748fd8eb61b443f388311412293415b836907fa24344de897511fa26bc6d4c6e70726211c2e28a989acf16c433c8624928726544a14a8f8eb61b443f38831006600e45268a8f14120adc1b483fd0a0a24344de8975135e1b8c42386410a4615545334d178bc21f5a547ca4d14120adc1b483fd0efa45321fbc70b159a1c545628035006e0fdc547878b19f627ec1ab910b15c6345c6b38779100a20cc3af86d10fd61b944ba89bd121a25fc22986f704ee0cd415882c514920da420983fd1b4b111c6d74d17806a00dc12b8d66951f0fdc68b83e9101e2814035805d0e1600441468da50e2a2b1436887eb1b520f241b38373149220dc15b8a8f13f61d7c20986e512ea26f448683fd088636be11c89dc9b5328140338033001a017401b8475089611bc22a8a49061203244fd84132082410c1878ef49b4b1c545628033006e203c1f48da507920dac512825713f629661af8a589b4b00d4019803708ea11bc18483a313f6095c51243f787ee36761ab84531ae70fa42434979871e24064bc8995120133ee019803706a20aec18143f7806a00dc5028cfb07ee359e5128d6387e6297621783a287ef1c5456287eb0da20fa46b18a5d0912121c4fd84110882115c225875f05662b8c52486e510660da41fb897c9ac71fac368833f06be27ec3af82b30dca25dc4d288e905b610442098483089629226a9c2db1a8725dc4d288e899f733ec68bca2511df1fcc4774cfb8e2a2b1412b89fb151f0d7c52ec03700662966219830894a71d2c3d34a31856e0da48a683fc931b40ac362902c93073b941c58eae91df00d401b836b11dd260602d8cfb014922a61f4844b079110a615f8429060d20be3c388608f670fa422a84868e4b26f448683fc87ef46d41fe43158d36462a10fc21f006a00cc01b80390e160fdc41e883b105e1f3c3a987510e8e20fc3dd83150b261e9418187250b36155432087b30eb621ac4ff88ef14611ece3688ab715c6292456689fb14fa0ad440287790ebe199c28587b3136224fc4c089bf0ad21bdc42e80b3062e09dc19b8a048e4b1c2c368883d107620bc41f87250eba22a455b8ae314922b344fd8509056a1de439c898d132a258c284866722b62a52454c75d0da220f441d882f107e1f8c454898294631f8c368883b105e262420c8257108e36843724a0f932a25e2392ca6710d6298a18ac21f006600e438583f70da220f441d882f0ea21d1c41f87a70aa20c543ad87e306be0d5c3928982940721ac4ff498990d628aa4c1ca3713e2294c54c8a8f1512105c15a87790a1219348b547258fc600d401b883d107620bc3e7883f0f7622a45338a5d146227b452c8a03100a105c32585ad088a1c941b48a0f11df0fa41d448a98fc61d6c01a8033006e00e4368882f0f9e1eec25186550dc6345c6b18dd712ee26944d9884708220b641c683ab13c90c5619f86d1156e2b8c5248acd14c620143bc835f06ae1d7428489fb140a0ad42228739131626344c489a5132a26c44c189c311de36bc42e831b097219f4059858b14f9087e39083f70e3e1f0c3a387bb103a087c3d383151a86359c1af8365239643fc0a6882d1b5205a40b78d731aa636940168101115236726e1c4451c9136be3bc86f49113268c444805a9acf0fdc10f83150e8e1e9c390871f0f861eec40e835f06ca472c87f814d105a05a40b78da51ace1b2c7114da58dc21f3c3dd8275085e0e9a6b3c6cb1afe359c6ed8101005a22a61c5829907ba24144d688a9024136864bb89a51365360e0b3807a9a9f0c841464d43a3b634fc41648b1935622c269fc1711c3926664d889990f6d0c5602380450f9e1f0c1f483cc843f0fdc10f871f062934d68e688b4862b1f0c3dd831523c134b64d688a89127224c889834a9a0f2d6420a8b6299f7374444343158f4a1c2c39086e1107a2074415831501a603d407c80ef0b42169467d84b70cbe) (ReplayFast.packedGroup 6 0x10848b25225891a1362911c75d0c061fa42d5864f129f128c2e3852f1272253a910c7dd0b621814908521f822244b290bc7ef242d487630285d8a4371dbc3fa8848a433374c2c55217886e196c42652159066111c1b4885d133226fa909c9651321484625191a2a41f0234064520d82ea1872905c425081948261628406a40f111c48b895ea40b02340685203910e23ec1a4518b8eba462a8d1c649234625fa89fd13f108d48063b18846a3ff21d444e51fd8fe60e9a8fdc137116221e28fcc08d22bd47de04680caa3eb10dc42751f38c8a14244c551f18c8a46fa8f7c369080947b621b884ca3d71b8c8f4c5c712a225ea8f3c437220115962cb8564a35f142c8d790c6a3bb250c4b151d98ee6212a8e6c7932269471e32e8773109d47163b991c18cba21228dfc5090c4546be4b189430ad146ae1528274a35316b48d3c50b0c450d761ae835b00f5468e2e39195929a25822b5c6cb0ad5464644388fb069546362d98636a317128c371516d8eb6211a8adc2b7080944f63c9885ea24f25044aa85d8a1e703b406750db856625a22c4c7490b11432e24684dca193259431150bf90e621e24bfc50912fd376e3f58dda930300ac4c050bb907a46fa84cc8372381400e22190ca9bf30ad484c4dd38086400a6d7c6d91bf1359e36991dc9a9f20f485d4d3f806e449a5dcc809234d2a3e41d9190937b1e0489e49b1809243224d6c83f217d26ae41b90da8acb1dec2b246f78da61bda1f6c80d07d926963e38a8e934720ec6d749a1906e374a4cfc03d17710c5641d831491fb1db447e44298eda10a24cec0471a9d265e1558d3e91530dcc45449959066359a4c9c837238d262e41a91ae92ff20d48ad497788aa43ca37cc6d30df1100641b84008dc71b443714121805a048237ac6d30de9096e017825a84bb00bc12e4259805e0962253c031094d129601884a4895300c425440a38056028a04fc02b013d028601580a0814b00ac0524137807a04da09ac03d026904ee01e813a827300f409c4133807a04ca092c02d024902e601d80b8817700ec05d40bd807602f213dc03f04f509f601f827c84f300fc13c4281807e0a02093c02d024d097e017825e84ff00fc13f4123805a048a261c0410985131602084c48983010426044c980821322263c041098d24de4d88936929726c44a54973937a262a497c9bd12fd002e4c9800a91c3264c47048d99326236244bc993112d23e64c988f89143264c450492d932624ba43bc9a310ed248e4d18922916b268c45a491d934624b2476c91d11d925664b9895892a325cc4a8493b92e624ea463c973118d25a64ca918c91ff269447f494d934a2532493c9a512ed246e48d89269267246c49948fb92d223ea471c96911c5236e4b488da90eb26b443a4921935a2482439c9ab10e523764d588dc8f6f26843db4991933e1eda4c7c99d0f6d262e4cb87b68e73264439c488f931e1ce2446c98b0e71016e447805a910f223402d4885910e016a43cc88500b5002e43c800a90f721ec005487790ee002a43ac8750015245e48b891d22d7271c42e495f8d02111c0be83ff0f6a20cc20087370f621cc442e89bf1362257c31543fd906e0ff2202c83708090ffe41b83fe880720dc20148479062211a87ac45321e92176419885c8c4f20d4313462b906a18aa311c8350c45189641a86248c5320d431446e58da21b92373c6d10dcd124e02484929c3b010c70e4de58eda37926f1c83b1bc520be41d882ea2bf010c8d54a098b3628221fbc76b07ed087e41c821ea2af0aec8e24865907621928a6c839234544ee41d918aa26b20ec8b6512d808a44b2192c29f064944ce01a913a8dff012437f512f907a457a892c83d2265444e41f912ea2070a7489250cf9076440a146c0470519137602484dc89c3012427044db8092136a26cc04909b1137e02484de90c720ec43148619076218242fc83b10bd219e41d8866a16f20ec85b426f806e09ba31dc83d0c7518e641e8638881f20fc207463f907a18fa31bc83d0c6d18f641e863c909b20e442644998dba1262066c0430199034602180d08e0b1b6c382414b808a052a067c043019d032602180c88197010c06540b1806602c2097c035025d09b601b826c84eb00dc13a4271806e09c2139c03704e512ce01c84b2896300e425844b5807212d225bc039096d101e41f8406881320fc204440b907e102a206c83f08191bc636c86f090a320e4428484f9072213a425c8391095212641c88489c47010c7114e139062384a700c8311c0127ae01b89ea99f71db467d50c1907a46a24c3c047130d1fc601c87f0a133105c8205043a32a1ce2820c17d220a4312439c8730015400e064808f012302443ab4fcf89ba1b7424a87d69dd71f5c08d8e569ccb1d3c16582c90fae39862da85b70051396e72d901f0d8a408272dc6cb0d92421a72bc74f0e9a025c8b04e27839a071c04380b08def1de437b494590661dfc2b4885d21822512711c0ef0ae63872249c49309b5387604880ca866f010c02383369c2720d441b8c3e9c131d7c12b82da9c0b19d43338b349c0320d44198ce09bf31b7c3a78271060537ce36886d319c937a628385970ad137961b0805c999320144038cc8990b19c43368c8487db0fb40a083cc9b5320342fc87bf1059358e33886671915296628c80c5012d28360b481671059))) (q (q (ReplayFast.packedGroup 6 0x1c0c3ab900725ea4c2c1228fff26231bb425a52f5859e0b547ff86ed049209ba37fc6a91f2213b481384e92052123402484ef2056097c02b805909c636c46d9919d05460aa415690071ffe403412292f50a3e151429d85431d320b5437f8ee90aee136426d85d10de61bf413e875711c6023c45c80cb039e04e237fc05300b20c3c03f86ff04f14c16276902709d240a424684e326091aa6354902f09da409c27184e920521234277902b261f1504258530d8206048a985c05300b20c3c03f827b0dff028c6e888de8d5313a481484e309de40ac2769027091a1aa42ba85f309b1097e271825f205a13b481384e920521234277902b0dfe4c2c2a086bb205d1bfe12f902d09de40ac274902909da409c27186ff0aea1ac481846a98d5240c2985c70709654c264cf88b3260f34b4091530589661c1c26d530384ba4c0613e92ff91ba234a886c8db1159097e12f910d205613ac81384e72052432c3858612a5fb091413e48bf80fe22fa97cc121257204d297bc06f0b4d178627184e709d640a4912902684bf05bc7a2817502d201bc27185e104be169c81584e709d640a481392f5891a12c22f0d2f70bc2166c81545e1a5ee143497a902700c201a42718db11b66139c81485e10bd6179424692f90ed61f5c3c48a090eae023c12792fb86ee00a297bd2f5204e17440b48f9102de3d140808175202a015c02c84e3221a40ac2739029091a1bfc25a87030dc21bb48038fff048a0e2c09b825d11b622e2886c17522194bd60ba84eb205644363d2848686971f041e5425f8ba23e442ac84e3221a40ac12f8fff25c20d2a886c4e309ce13ac81484d10962409a12fd015071617447c885590f4a403412f834ba04e139481485770bca3ba481892f50d5640ba12fc4e3096e12c4370802104be0b3c16a80b11d31097e029805904be44341a552f580ae014c0f9899f116e228496980bb1f8a01fc0d58e98a5e74b3c44f52f180fe014c2f68f9103e622fe05d92f311391c062f284df0e16186a2cac10702fe04d445a88be8487015c02984e30ab236c46d984e70b2a13bc814902d00921bfc24684d90e0217442f085ed0bca3e4481885611dd24be43eb824325e24bd47e252f18072015c0299205011a045c0e780cd005201bc07680e906de092c8068e991ffe0b540518895116a267c0978f44848736cc6d884e7205213bc81684e3091a13642f086ff0e024be43eb85ed1f22174437e8703009200e402b805906164bdc7e2808d022e00a412182c325e20cd447180ed22be0ab445c81cf00f6267c0b78f44a5f31ba425a52f789ce40a4277902d09c6123426c85e5206217b47c885d100ae014c0bc92f5820e07a4113813525de22cc74c92f39ba20282978c4e309ce40a437f86f30e0609ec80348bd8102027c0bf88bd11214bbe04280e901954bb63e987c507994bae28b86930c7d43b673092cb0bea051487652e9854a09c2973c2a704dd4b9640783c8a5c707640a892d3020e227c45a8134a33b00e48ce52e18dda12da96fc0850161329e3288647194d26a64ac89a8a5bb1fa43f587dd17ed4b6e2d885ab1955421e84690870d6e408296cce430d5e38da96bc10702654b5606c80d7201d4b4e04180baa5a3039406d8ee2a59f22d4099427f852609fa966c7df0fc22fea965ce610bf14b263ea85f8a58f046c014431b856e0c6a865c4f121954b16122825885e30bc413752c388860adc0fd910908014b06210919aa57f16ac2e552bd81d6033a95dc78f05121c1295ccd2d11654ade22492b58f022172938c1e51dd124f62ed92710b8d24d649e8934a567108c8cd52b188a2108495752018fca4802957c40908161f243a58860a55b1d7493d45378a1214da955c80f24d14aa614583d0a54f04440a551fd87c647f2952c8152547118c43052a18d8a14ba94fc25109361bc294ec775086a212a94dc3730896101a94cc2570fd61b9294bc44b07d2108424152958f622172949c415134147f61b591fca523112c1ef841d09054a3e0d08482a47f107c91f524f8fee212a547c4510846493c547884aa51b2054867528b9002266a218c7f70862212a944c375051926ae22182b713554a1e1b583e307494a1615d8338a5070aec3ab528182fa100a93fc257071d49f62d68624a4f7128c3735265884a499293cc509235949de8b887568e73220439c5275929626fa926c863216e1f249265273902e1f5a91cc78f2471499e3f3876324cd49c64a58952a4df021401452498f2a4922889c44d222549b64069268a4d718142e352698fe60fcc41652678832211a932c36d0811436e3c190daa4c70b2c2055113858a444a930c0b70f060c6a92fc0af0eee497615d834d06093ec60e881d51f61233e4678232a4b701e403a861ca4b302dc3c18de8a2ef16ac8bb456b8e0a12e42b550dd8fe6437292bc7550609495628580b70f0615a2929d10507fd494628591ac951f1cec3a18a8ea49f1ee43e08861249b1d2c20346778cee0d2a925c36d074d492622d8866a43b16ac90e52479a5a2212922c5112465490e0c8923ca4830ad41b48402a47f0afc203523d8a22196431e523b811e034291cc4d70b0d444e20e9112a46f12442585235889a4822919c777015e154a918c7ed1335461e2109186a45f128c3ae87e90b5647aa916c9650c4948ae0c8840ca453092c13652278322) (ReplayFast.packedGroup 6 0x22d66e888b4a80f14b4050540580de01cc30e5403807a0744467540189fe03e42d353ff891e12ca2f2c4ff0aea179426c53fd8a9212c21cfc2af0e450e5e0978397073e1f5a9d3c1dd274d4fe607a854527f2008424780b105d64c52045c08901161d5a9fdc5e923994fe637684b2a62313f498853f7862e02e29b6c29d26d94fd62af80baa7e701c403c80b1004212c2969c1e525a54c660169318842b085490740a380fe14a405153978eda4e5a8e6c169254d317601980f100f5272634b91cc8b07160c4e486510ca631722c1c64713910ca62be85830ead0c7e18f83290ead4fc610992a6a7df175409a53ed82060e2c09053eb852a0f529f4c6eb07594f9e0b485e902954f96471827ca7c7160426c50fd80e643f29f0c28d003e03229efc58123ed4f760a7810103d24c229edc5a727b31dac2aa53d7811e0c7c066473581f61cd29eac323051a007c06653d3806213b444553d189f24c3a9e7c08301714f360469160a5c7035c97153cb8e9e4f2a70dc3e3270d3566022804725d935566aa8dcb1c360e346ac4d4581ae35129e5c30725d20c129e4cd5102b636f29e3c38902b204829e2c14f0267040409953c389fe1872962c38d25894f060af81571ad14efe4558122a77b03a49ddc08501914ee601b8033060d4ede06e93b58102027a974c6d90dbe4ba29d9c16f0c39357607380d91a8935569d98d5d070e35529d9c3890716373a9d8c0dd01ca346a45acd2d11694ebe04280cca71f13d49c74e6f9cce36f46e286af1b71399e9d78e670d6639ba9d7c6c70d6e39da9d6c17509ea18729d5c9691226100a9d4c8c9116204ca9c3c6d90dbe4e1a9d3c15102694e960719190a7471f143e886db0dba17ec2fc857509b54e86060858ca7231f143e986db0dbe0a3423383ca8d834e4436386c11ce54e4673586bd1ccd4e369c69390a73f1b6436f82a904e147ae3ae84a323d54e766da85c31b794e6e2bc92eea73335443648d68a72f0d843d353958d9639429c9c6d90dba12d26d7c06700e203d407d8daea72336e43628dbca71f1b6c36e85e509b90d161878344a71b1b243658e66a70b00d49c2538b89f212d29c4c0f50b4d4e1e15382709b4f369c6cd838b1aa14e16085808722c14e0e3de884887ff259c8da83fea7031fd4428537f831e062c014537d8f261a7485b4c338cda30ca8c9c4f723254dee443890b22314de639d874306714dde27b8722a6eb05a42f684f50c31464e1519192a6e7123425a53718a2e16329b7c16322654db6123826c880f0dcc40c83ca86f30de41648406a6d70aa43784197832e498a951c80b25454da607980fb0aa145960c8865922c94d9e075920ea6cb1e8c3ce8756845b0114021822ca2c71f548b153638eaa0b241658d4ea6c3128c9a0535f8a2218da9aec2a704e9493e01182709183228446044278ed2109c927535b901e0f2a5dcc6d317714d663f7914ca6af05940a553558faa18b431a90bd081d458e31f851d22c54d4e26b88170be94d46211929aa69f1444897534d8ff209ac9a5c42d07494d2634c81490bed23d606f8343013e374447a534786e6101a89ac7872269263e4b4898ea68b48dc258848d0be94d0e5078962a6831b8c297933f927625ea99ec2a904e94cee27e84b6a6730ad41fe533786e204ac1d3533586120c1413182c100514cce0b78614a66306441dfc5b32479044e08981690296178c1df882496eb4cc45ba864716f14cc6321865117014cbe390801100f5044e0898115104b209c41287d6a65b0c5c13c532b87160962994c11502261f5a814c50d0f2e40a2452c93311494c9e3c88334a64b05a42f6814a8aaf1cec3a485508a9f155c3a0854ea6470de4164840ca643048498fc3d5201b242c45644a589ca122c091900d09494c7645888dd026609e40e7830b01914c6e01580e110f14c669838884a62f1d0c3aa8552a62b1e7c3cc8756a6270e6c09753059056140c39186f125e320ac941c7670e45163e49988ba8b1316242c74345910e23ec1a250298eee4a0a806c91b115d23ce1b592e48dfb206c0a488f30bf917863a087550601150e3fb8850879f0a64017803d02a6222a1e3c3cf0f920f1a12fc15b0202175409b424389c64c14806931301f640ac27384eb2052409c24684b1260a403498980fb2056139c8148543205a097c27182430bca1852121c51f260a403498980fb205613ac81380f31d3203b4774807f0486139c8148543205a40c437e92f10bc11bf6818851f260a403498980fb205613ac81380f31d3203b4774807f0486139c8148543205a14342c686fd25e2432a989d305201a4c4c81384eb0f4a40aa989d305201a097c01c93132056139c81482ad22214c4e98287a520194c2e2718614a5bf03a496f5305867e150c81693051056121a982c543205a097c271861c822f045c3eb52f58202048a803c36b0fad235e37582709133015c029805904b2236c4568899116b0484002809e8dff20ac30c46a9905618722cec3bb07621f5a2a1c05700a6016427184ef09d213b48159029204e12343548f910dfe03bc07a80fb1dd23a64806807f0a8612cc98286e10dda15642ba8fff20620b542e981f30176227c45a88d7026a002412d454389de40ac37f80f51d3203bc77480fb201a01c4276902709d240a424684e31b6236cc28f853b0a86167426d86f30dfa)) (q (ReplayFast.packedGroup 6 0x9dc1e855098c9649f2a5dc64b2975482e1b6920aaa0f1efc31e55058946511a230c19508c142fe3c18968893b127485f5503808e012438255018c9619fc8d454ff848e0f32a7ec247051953ee0818120a9f300b401885cca9ef05f4a6454df8da6537aa7ac2c7058600a2a79c51723054a1e3f99286a9e3119495454ef823a172a98bc0af262e45fa29bd33f0a6d53b6369877b12d153ae69f83a2a9d316cc3eb54e78ef6220a29bc6490a6d53960a48226a4d716ac93554e38f2e145c3ab54e185160f22a44d489298d537e404899aa9bb18142e554db821604baa6cc4fb0961531e32494c6a13305f484c54cd906e05f485bc6490a125332183c7410eaa0c1a3cac03700660bfa233c79508ce42da92ac0ad01520322862c5ad02fa192428492552189535e24884fd096153562868552a9a700940cc51158ed64452373c6490dcd534607980b0a99f0e8c1d382a50ff209baa66d14f298d532e3028cd09f571d944b44f8f84c60c1a773cee71f1e07cc8124f139de23e640f9903e9d7f3c4c7d581e11d7d3c4e0ee81d91e2553262d6867f0a1618aa7b4c5c51ed114fe29f854b0ead1b9e3f484a30dce531e2d685090c511b9e9a186e6a98b13ec25a5209839a03cc7134fa99e22408c0ec8fa888bf117c90454b3a95e52cc25854c382de04baa60c04909aa00a2a5fd14f0c5148663a5874f0eaa4862a5ec16902954c9e1459326a553206495454bb8b5a18a2a5cc045008608aa24bc4970b7952de0778228a96b0cd48af833ca96713f4a57536385460a328b1d36322c6103aa58c0c7045152be378936b04d911861b98461081d460e3cb9182a95b0d7ca55c76d0f4d52a60608588a94f04240a554a58eb61f8c37254a3a9424dfc31c863b0b76147401454a18b72146c31b549f8a2202bc3bb8554a93b1db415f8300a9371f743f18cbaa9331da441787b910954eae41b93aaa54b4a943a58462a92f1e2c15d83510eda0cd41d68300a92b0aec3b68756a92742e426cc4f709b152463ae875f16c9523e209948ea6730da42099338921b1fac486548f86d20ad41fe8913122223ac47f87eb04ae38241c7833f07a61202a01c15128054cbe38f932ea1db1a6487653f989fe4fe2a16c157285918360ad860c872f05b41cb532182b24c82732c83f1cc93f3e0248fcea00720dc801546b81aa51aa19dc1e5067530ce3338c32a60b0abc982548d89f2169a903c681240d468e2d691a2a4231fa49084d3f853a34faa3dc15528f511ae022846aa6970f7c9a553ed82b24fb29fac0db27e94fbe0aa93ee8147036c05152c585224b129eac0ed27a922fe06a88bea6570a6499552f18a064bc292cc67324b151d627b9474a8e30aa4a38544f887a513a46bc2a911ad4ff627d93fc9b5f1cf46d753cb8e7a4f2a9efc21727bd4c4e0b6931291e70f8c4794bb98ef62ee295dc81925750bc615282f0a5ab036c96a52d181ce4b4292fc43324bd1bde40286f6933f053c4cf431590260c524cec29f133922a640788a8934720544d1547981d251e29ebc0ed27ad4dce2789372a75f03a49d7537d88d24df2a2fc4fb272548962789224843f1cfc10f5103806e440a9a3c797018e0cf2231c463268d0dc61b8945ea4ab24544b28628901719fc92a4237901644ea11ac237046a01eaa45c5110cb218eaa44d1bb0805521e43e885ca90b10dc8a6548386d64d361ef934ca903206438251d585564752a3fc2a504d951f627780e710f1137e279857509bd51ee2ea8107026d51e604292ef0f2e0322a3bc24504b5024607680cd27ae0242a3ac70309b551ce0778579042e47da970c4fd25c151c63768270a8df03b4907546d8e961d542c8546b8a5a22fa380c5750e0151a600d84b4a79f074c9e754678e761d2c180448f891e12c2a32c24f059950de07a94368e6b0ab439a5463812a024c3ab54618a8a5092a2fc36f00515176013826ea7a312349e8545b8af2516607785a6a8af1e2428694558ed61d5aa29c7610a121934297446b82ca11aaa28c813105d513e32e8542831b06340c49160a89b1dac2868a0928970c7ca24c0ed1ba5511e283852ea6970dac9a554458f7e1f1c41649a58bee20344d285f4a5e713cc26d433ba5a6041c979433386761d2c199544388c24992a20cbd7217233c29c0c76f270150fe31d863d0b661a9a91fc373089648fa904c373241150f607591f6a8770d5c8e1543987be44aa855cf2b2162157c855518d8d1e4632099c10102650ede275848b0aba0eda97ac14f25e950de2a280b0a86b1514258411980ea01e430a41178232045aa19c07f01aa0282a0dc55d283550c627a807aa7eb020c9fa539b843a4e6aa17c581041a4bba62ec1730c390c262818c5c85ff0bfc3a18308a85b01fc0298dd11a5a028424f8122a85720643914c5d82e63172a14c5030c39509e27e84b4a75313dc26e530782ea20ac281861892b74ea4119460d8c1a4c1c4ad5137824244dc1195425891a13c425854238a8a169aa10c173283f13ec30a541d81020282a0dc4e709815066157807a8267053c099541783fe4a9aa0ac07f01aa02eaa09d329029504ce09188a7116204ca8ccc23323320f6aa08c4f509b1503e10791cc876f175c26043af876e0ebc3eb540d85524442a05c9e313c201eaa04c00f002e01ea1cec00d002a01ea1cac39d072a1f5a9fdc21327f5) (q (ReplayFast.packedGroup 6 0x567c6268315189e21b462596338fde5212acfc86b062a313a9a4c33f0f4d4d1e4358c4ea5970b0ca7149978292206c34c8797018e1194877822b2b3e4d1c14382852c664b2c9a485f9012613343ea8339132e0f2ab19c17300f613d427f8588a68f119434c86fd0bfa4d1c26882c725f5567e063879701f203dcacf56319392313a05cc07f017158be3b4962d8fde2122b15c8290bc61f5ab14c6c9214104960ad81030249589e286953b8b361532909c83523e616c490949ad935a196ca9d438fa4ce106412b838f136558960c890d4ac4714244b45543907e550a93dc7e924f5538e41e94e2a22b20f488a55eb900e57aab10c83d24e5491632c9244aadf114cab752ad8fd24ab237dc8050df5547e227951eaa5f1daca9756058fd2462aa79c69329e5526e3f4949aa5331d7c94c49ad8cb610ac0c8840d0f8258144d6561fa22201ec0218588a2d308e48b455f3869a57ca4bcc75f2532095c4bc5545aa8a03b4115561d8eba511ab0dc48906be389ab0cc28f04f5585e0db8488a2d311648b4561589fe169aa4fc35f293d584e3df923cac2310cc5ca560f845e1b32b06c59b0b0d582e21b91c6ac13104c5ca55218b5a16ac661476f8ede5482a4fd17f0e96527a86cc42f21b1511e2519446ac0f031c87c50fb8a0e43eaa23c597288d58163a08850ac07193c63e50438a0e410ab00d17d2a3957fe8e38be6a5f3040497c55fd856e0ff2af7c8172bdd57ee32d9124abf3182465155f78f12162aa58c23908b21a64a584fab8efe3eaa93bc78924ed57b6123947090fb57b433e887ca5e30abc97855f58b36569aaf9c2bb0601491e22c8334824b491c09255f18b261e9aaf7c4d70bfd57b63bf867d10b957ae3bf868310b90bce3c095ea85c70b8c1798756abd71dfc5d955e986be1222a60ce610a1e530401455e78152144c2a955c580de5712af2c0b70d123c72af1c2b72bb949ce36d9272abc31e24a2655df85a64982aecc0172bb143661af917f0e964362a4fc43321b2527aaeec3fd2362211a86cc76d06be52b42808433015e1694ae788fd21b21222a4fc35f0cb202bc8bf949f11fa576e15e9470871f23fc1c754dd8fbe5372aecc061025d453e369877d229d575e0c892b0abab0fdc2cd946f0b15574e1559128a6ef1d0c1fb859b06c60d949bb9218aba31d0c42550b78eca42daae7c3f107de472c03d85a50f4d57362688498ab9701140218222aabb18742fd440b8322557420555c9886e212a939c5b324e5571e32d95c2ab8b04fc11d9544ab8710dc42755c18f724532adfd2ef28e6154aadec5010b4d56ee0bc923cab731e243d355b78472562aadac837056a3eae2838faaab67196c86b55b18fbe462a447c75f111d56be1ab83f6ab5b0d7c1fb55aba2060f326a1cd431c1156a619f83d3090d0e4e12b929912020e4aad3c357231d344e40187df0b5618144b98d12a1d3112c874484d88562132ad2c45522b1568e11c8455090956863af890c8a8710f42a1499b9336258431151958b964654311559fa3061d5419c490da672095c486498f9066263aacec7690861263e3698779131d213e3b4884eab37440c1e3559981660cf2acbc36b07be0f22acac2c70679564e3c18507110556463c5883d0ed653d24c9c41713264802ac7c3e7047e121aac6c963217f142c85f4793902a218443187930d41562e219835f0909562640a882eab0f1a4ca584d3586ae0cca09ccd350271561686b81a121a94d7e32c935e8ad3164c2b455838eda0c0aac0c7d525f6146c31f54c1a98212b424c557f831e147431f54b5850e52d2abec76d0609539e36994e6aa3f1084a8f46fb8ef21beaabdc42f2af30f7c241557788be0de4146557583224b02ab9c369056e100a9bdc29b26f555c69b781c2aadf0aec1a69326aadb43dc940556b838e07340438198a7ab0a7c9ea556981d6032aab3c8152acb115c4175563903616cc0a4868f0bf14bee1ba92faa24b061c892443b8fee1dd421d884aaac31d5428d851d277200a289ac68d226918ee28b86930c7544963479124932746c44c9555f8c6e06b431f484d8cb621343df87c10322196c206955d8eaa18f2aadc037006a0eaaa53c163294d43be23290eeaab344ec330897f12c6283c8c5555792ca25faaaac67d2351554e2159180aaa3031c504554f853a0a3288bc83d0f16445aaa6c59b28ae53542a680ad2a974dcc90c5549867e0fdaaa3c4fb0be921f643e91a6aa8b08ac113808d0199550e3c59184a8870614a2154958f165252aa0c5f90bee16d426d544da89a0fda932c19124c954fe348913ca89f1dcca275165884a4592a9ec5a3096954ee0c890bcaa7311a44175537830e522aa7ac5110cb248f486085b90b7653d43ab54d58ed6166ca6a5535a37649f2a99d373015a02a4064858aaa633c6c7d981d9205d54be2cd952d8a1a1542a95c11d02f2071aa94c17d298d549e215845eaa4b0c1c2aa551d8c8654721f0c36b025a0f841d3552389f612da87dd0fb288d474e43a814f23a5548601c80370de1547e0c28408aa3b19948d452118b5a4842a6ec5ab29b94a1615d9285296a4bbc1238302aa3714442a9551982da04baa8bc9b5094624e429755158da61dec2858968a5171b4c94555138f9a1f44a2b551190363992a87c74d0fad127624f849c99b72f1c1458cdaaa1b16aca6f550b8262) (ReplayFast.packedGroup 6 0x1ef43dd94570b36143419587892b2e464c3dc9597049a50e41ef87bd0f76162c2c3808f043a0b3490c9449083a090423f432b8f12114cacb91930656162a963d5092a56172a95dd5ef09ae48e495d814722e149d63aa857d06791776a8585dca4ab0adc85f50fb9bae192c89f46fb89461d7432790fa8aa7084c0e144258fe61fdc212956719e910963f987f70aa62f542128449088a1bec5a144258fe61fdc212929118a131362cd850d0f121dac3e087bf2a5e15340de81ab24aa162c35185f309a24b1a4dec59b0a1a1e24504858724aa4dcca9746fba88631422b5c64f29ed10963fb87f30aa62f543e087bf0f721bec5a19275084a33344038687256e2714463856b19ba56eca668c99016e26f40fe8277189953363fb87f30aa62f5437d8b43084a33343438807256e49d42b58cdd138225343fc94cd0cb2166c288876b0fee1fcc65d87d90a9a126ca7b54cd8b361e24288876b0c825354a99854c8ad71fdc3f9855317aa1bec5a18425199a1a1c40392b7137e459c65d85ab24ea1dac3fc87bd0f7605f4a64927d0c56326432085052a9910963f987f70df62d0c2a98bd51976109466e868102fa533495b87b1135624544b2856aa99b1fdc3f98cbb137e459c2b5c64324f910963fb87f3084a154c37d927516862f543e087bf0f7256ec9af963f0cc2326405b856b256e26f44e28277118e31340fe456b816e1e043d88805080a33bc48989150f0a23c44a188c7063a07ec13b856aa4eb1fcc3fb8c790fee1fcc91186d10df62d0c212855317aa1e043ae8cbb299a3374a758c9909461f6433a864f299e333440394f724ea4adaa67c42f0a2e1e243e087bd0f76561486b868b21aa069c1ef83a309120d7ca67946f04924d949b854f78b5657c2a75c75d10661b44ac995a4a2e7061c91e51518cce445a2e6c5ad094619242e6493d8eda519c3d346fb8fee1fcc2a98bd519761f043df87b907be46bc22a912b199a04c437d86790d0633749758c988df7201c3c091728aa71fdc3f987c12c9232642a98b43127a1becaf591af19991bee3f987f72c9232642a98b430f7232ec33887c108825384acb91af287233bc13b8ccd199204c425f917722a21bea49ec7f70fe61ee4b248553168632643bf87c1138646cc22c94e12b2e46bc6778277199a33248a945538fe61fdcb248c99197653ac4df855322ce547466e4553a9d626fc868893d0aa616942d187f30fee444c6288447039e59243c5842515aa2b5c3df87bd222a56ec16380cb080210441ab90f508a60f7c03d823f08fd53ae3f987f72c923264344911318a2111c3bf885d100a538467745538fee1fcc8898c51127a488c65d84250ed6592464c94f719ba144456a8ad72b2219642a981a3033a06a43c5845329d553de3bf878b10661b4428594f712c61e9c4b483510ebe2e42b24d5af1279591e3b595a6a45719642a6493d8fe61fdc9158b430cea1fcc3fb9223197631e449e94e119de20143bc885d0a66270aaf8c6030b8d56964ba9604a457569491187f30fee31e43ae8cbb0946109436887bf2456199c66e55a58fee1fcc63c92230eba32ec25184250da21efc88b922b19b94a56419877f0a0e25a448989c3252a0ff2915cc79106632ec32792eb19321dfc87dc59721f545ce8bb917310b924f63fb87f31976488c251911318a21f643e087b90882111c5a183df29c25694a1c8ccd199204c42d5866d0c9e180c49e511792fe14de4b18533941e5812212c7f70fe610945c882b5056631448898bd4884b10e43fb87f30a662f541a8876d1976109466e87290562488c180830504a2026429b917f18f114de2518537255914ce3f987f7056e48fc62844258fe61fdc2998c51084a1fdc3f9853318a21f04158922a8a671cdc39482b10fee1fcc65d92230f7a1eec15b82b517aa2e443c5876d222e52541a88c790946591c2f0830504a2026493d897b127657c429956478fee1fcc15a8439172159162298480a543180c6665291883a1f043dc929107be112c8cd819b2541563622a9630a9d71f043de87bb0f720f7cacb847f07460b8ca755501ab1a5402950d2a12b2d4d0e32a96051b42211a89bc157226d488e3fc87f32686488cab3886b19d5400e8be90f72005590e3c59114ac83145c31f54e187be114c3e087b929c14dd69549375217158c611c957aaacb1e843ab548789a217fa9a1c86f24471fe43fb87b92446559467652a1883a48fca7552238ff21fcc3fb886d19d146be1ef95a4989b04c41ef83cc932b19e4a4389949887311c9088c1c862b0c546264c3b88ea1e9a61ac0b7235d30ae12b8b04862b570c32e865b062930662cb850724450c5660c8641062a30ac61d8c2123ce310a610c97f12c624e428484a30eba4a849084b0592fe4d0c9564315862a2c14339866f0cea3084b188c34ac7f196486b563d89ea1372b1dc43306be45fa627c35f2af91e4e22b879296bb1db45ae4c4d989a21ac6275639847e09049975419803a052a9a3c5012831117628b9606862b11749a383151876312e32d91f4862b4d1c18a8c351896180c61553478ed21172625d347189621b4627d567189d4d1e9a38c1908ba47063f791c0a68f0c5461a86630e2a310c9088c2a88bb313422e9346a5d7061c975445d989a21bc625845d1bc558de2348864ac6b0fa4407882cab3f04f41f383ca862b))))) (q (q (q (ReplayFast.packedGroup 6 0x156c39c51ed90d6293a408ca4310221fbc8f68a39189a1974519481180c2019430e478d8f1a2044a815607a3065494b0345698eda0d448ab87a7016615a2a06c0372819584e02280490bfd47fe8ff80baac1b206c1ba87d6a4e701242d9883d0fae49cc36e916100da136aaf8c31f1ba522fe2958561117d577e34c8226a8630124a1855cfab9e2ccc33a8cdeab9f199c3348b44ab77193cb0e4871853621c2adbd10903f1566613b9598ab4b4a444e1559f8f8e1f54abcc4552b3d498e064920f24c555360e98f1caa97108494d552b8e622172a94c9b12c4244bc28e9580aa4b13cc26e550f86d21f9caee5501900e1a1c42e51539012454aa74c83d2a1e18faa72c80510b953861449480a46316b491854cf8a3203142c854cd8152155229cc2b7299914c629c87270a6152be36d86d90e454dde05582fea6a726d4948ca0f2531223e3688837056a223a935c4552b6d488e3b394ae9e670aa41374eb19e6607647584fa786e60cac1ef841d07493c2e785901d03b23e9a782cf0503b23e8a905c4ad0aa9454e3bd9152a363108422f51af810e00a288ac83d29d1245e3da87af088a245c8ad50f5888e1a2442e50438d1e5392814c60b0c06333a788c227011a08aa645c32b006e00d41d449a786d646ba497d1b10805231622b88649187198c3358c8a8df71b4437d481f8a1a58323fcc17d25021ed431247f78eee5492212c67308490caeab3832a8b331b443ae90431bd11096221817d0a161fdc2cc891312c610922ccc231016e1e0c2858443056e20dc478894322ca498418e880b052616649d247f782fa142c0fd88c322ce4344212c62b0f6a456a195cf110fee0caca958cbe86571094437832a8fe720c4a80467b89ee136a195d58d1e221fe43fb87bd0f76231464e832b19c219ec1fb859b28ae1dac1ab83652a9648aa33dcf110fee0cac67088c5193a488c3ec8c7d2c0a128c4bd89510cf6435c2b58cd08cf71fdc78887d9084a488c63e84a32c0a25ec4a8864124d6334433d832b19c2231464e958d299d19ee78887f718fa19ec9119605141e269c4bd895109461fdc78888c5193a0cac6708517084a1f643df860b0c9e53dc40f8cd106ae208c34590d707a6557c0d084888cf7488cb02897b12a2128c3fb8f11118a32741958ce10a2e1f643df90d50c7a334432094f686573c443fb958d168e488c33d8bd9065631f4b02897522fa531ca949115058a3152195c7f71e2219ec5ec87bb0f7a231464e902908a60caa33dc61f0fee3c444628c9d2b1a1fe4185867b18fa26f4ac687f90fe61ef43dd83f70b36515c3b586a306ca4ddc26b92188cf716b43fb8f11118a3274ac68b47084a488c3ec87bf0f725814324911723d6207c4ba86610cf618044978cd10bea4d4c25c8cf30deb1df437a48c59e221fdcac68b4715c62b9c91188c51c02338433f850b222e31f487a8bd92a3a258c8b290d9172945963689290a22b05e40be920b18a943d63fb8f11244610944628ce12b1a2d1c33f911718fa1e2c3b5867f15c62b9c30586432a3a45f4ad3835712d6164c2d186cd2b9e08bc2178488918b1fdc78885592b1a488c3fc87f30f7a313463e876b118a2f643c595a7222a168c2d282c7019643d4a708722918b3c443fb958d168e02dc9118c4d18fa14443b586730ab22b8c57387d90f7e459432c842f21b24d7c91e8c552b7e2e540bc83df118a1b2c361954d1e4d23163af82b7088607ec96188c5141e23c4aef86e4aa9b08bc883522b8a221dac9154c4d8eba58143278c4ca4bb1db492e55498a9a07042a8543d85aa4e9290ec80324390806100943c903f1ebc40f91eaaa6719cc646552b90de10924d8d563228e13d44d85375888a2bba592c46526e92c8ea958b250cf22c8aa95c6810d0e327aa75c2e101be0b6aa23c7bf25d54afe22a9578a5231d7c86d518b89a2161a788c86d084914ce9bf923c884b109443595670fe614cc5c98425197a1944911875b0fb21efc3de87bb1e22326c3c495ad295a31ec2c984a3231625ec49d895128a614bca7b8cdf0a0a333c9759495299d3c46ab387f30a662e4c21292230eb632f432887d915be2b6c78890d918f53c468c58c4da67e511a299c4250fe6559c65e865124461d6c3ec92912ace1fcc2998c7b197a488c212875b0f7a1eec4da89af11d645f4a75849b257e337ca8e8c9b28ae54bc1588099189a552416f4c4daace1fcc2998c7b29d6126c3b589af22fa32f495f8cdf2a3a326c286859b0a9a54bc0e087bd0f761e240458f1115be2b6c21287f90f82105c62991132a3e4c8c62689bca57f3c44ab387f30a66584c63d51778c064afa788d4eb093626bc87b917d2ace1fcc2998c7b0ed6109465e86510f7e54ac66f9177168a14440bc8adf15b6459432c935f18a615342aa8417056a1004a3981a9033a3c440ef9022aa5705e43b58cbd2a3a52ec64d85050b3654bca85c1ab0a9945de0bc89af21ee26cc4aa95670fe610940ca8c53082e0ad4200840308821ec4ab387f30a6631ec1678cbd0f821ee48d794390656333c0988c9b0cd645daa75c7d9084a26d450792230eb61b8aa66c443080146362888659231914ce3f99567197a488c21286510eb61f642999291908e105c9488c52a89319a461045338fe6559c65e92230a6626d2a21c67f21f5464e3e0951e86571ee43f987f90ed6) (ReplayFast.packedGroup 6 0x35ea9cad3952ca711f46da547b8372212a6e7c0e101aa394469e80430e69000614a8277007e1b6436f969b006a594cb498dcf2d4236d407b816b2d1e5a54b4883d91af6240c48488b111ba09e400082451116375415282f11a2a035469e80432ce628fc03d8d911ca613cca3d8e4ead4309dc6e796932ca60a5401f86d90dbe0f6c481890911ba09e400082451116375406e82f11a295a56b4d8163008a09dc6e79693006a03dc39a96909b9f0f4c3e287d302ba373c6da56919ca20f4c3e986d90dbe1ef4b4a837d2d2203940708db51a2a0bc40da83a4aca75a6c1e9827725da138c01a87c50f7a01140b196530e6a5a84416569b87a60bbcb4d56a1acc25a7e728969d89ce393a974d6611c9d0bbe3e987bd05de0e9c974569b9ac2056414a8dd5048a0e2c13c88dd2d33240c1ea5695a5d25a546da969787a609dc3e287d31b9d5a560ae8dd5048a0a5413c88dd12065a4c1ed568f86fa4ba46ea838b2d1d5a4e40e96530a06208472956919ca20a5401f83d91206242446e8279000209144458dd509ce00dc15291111c9d5a3e1c38d61036238bab46c1b51c5d59263a6873d2c924b7ab45c15702415a268f682cf013d5a1e7e78e4ead0b0a5413c568383064582b40ce592cff219c42d8522acfb035c0718d328a675884299873d2b4e59ee15190ae8a670d5c1f48453090e120421b8532aceb59d40e881d31a4d59e63e287bd105a05bc51956778e8a1cf43d380f9265d59d66b881e51a5559ce01a86df0dba02340858028a4a705f4334864724a5577615a95dcace3226c4648232ac13341c62a9609182d491e3a2874f248d59be3648e5293030b544c0566d9a2a34742e18cfca73b4e746a852938fd24a4ab26d64d1c1d06363a787d3031937de6fb8da28a47148c3de9484acd727fc5008a32accf140cb295657855e42bab29c2ad295d47b636c86df23d958e668a852b1ca1452e6d182d31b59148e29182af0e8a1d3c36c873d0db60fa41ef8723215e4e1c281965322964a6cb1c8d071c6a38ec3d3847d0d8e36b2b29c7450e7a11dc3d356398a460f7c60b93870e9e1b648a5929b2c71341eb298d06a2971d3c39e914aaca7106420b8be0a687343c71785291c694a4e3ad9342a167095c5174df78d92383a6c4ccfb13fd25a66c48d8b05aa34020c6c18d081914ce6ac92928a4735643e287d30a4625a4299846f1bed14ce29189690a6642cc3a787d30db21cf43de83a525360c0460b9639acae31524b4c7c50fa625a46e7c475079114ce2918d590f8a1f4c11f8dcf0a660f226e7c523216635643a7873d08de58e41808dcf2c2321bc5c94dcf8f7a1f4c1d293971aaa10640d78dcf1bfa0b54687539790de3052949c7c50fa637de1e583c902ca14ce3a286d90e7a1b6c3d3850101f20a8c99787228a4742cc9cb85230a664a4c6fb84111ab21b6421084870882584462482572532366c49389b30d86499ab08c7e70ec60da415a93392bba244c50792992ca54a4e29993971bee148c36c8ced253225d487b842118aa477c99c4df78f8a1f4c2368969079114ce2998c17085e4e5a299c5230a664e5a6e5ce111bbe0b5468f4a299bee372c16a8d0a92d31b6c36f89688a671f143e986db0dbe4a4c217842117c228b45158a290db230343b184111ab21d143e8873d0dbe1b74236845308aa1e9c5cd8b032c222f9c2cd8bef084a14cc60356118db230343f1934317f5148e9cb8523086610bc5ac4523a72e1084b0887c50fa61b6c36f852308824a4e1e4848712d30d8c1ab828c8a474e5c21985228d9f1d1439e87a68a471f9c4189397082235643a686cf0db21cf436d8b8913fe2e3c5b1875b239e2d343be9293056e244ca878a0f12d21904371961d0936148c5c18b6b0a1615342cd8b70a39f114c8e75397a1661f4c3de83a5091259741af93972cce2d629cbc7d3091259743a7929b0f7a42cc1d293972ccf4dbc6aa53978f7a42cc3e983a5182e2f8420b8dad0f4a1b2c71a50b38db21b7c85982a506be09ba859d3970e8a1cf415490b2a72f599c01b8d590f8a1d1436c873d0dbe1ef438f87211e664e5c3d3807b141a5972b33c0371ab259a4b3380f902e628cab34c7c50f7a20b2b33c6d90dbe4e7c3d28f332ccb10b424456638a8a12ca662c6d90dbe00dc1528cc504dd598636d86dd0bda1372b2fc6510ca6318ab29c6d9159219043239652acbb1f143e986db0dbe0f2c4ce92ecacb7202490956598c8a3382b2bd657172a104c6e7565799da595612b8b94aca7587466b565187164c82b27c6470ca631baa66c74d0e7a5332b0ec6df0dba5872b26cd570b86380ab25c73d0f7a06d40db8850ac9306dc2a656218546261a33dc6db0dba19eab0ed37f21814f363e287d3064e0c8c1e442ef8db21b7c17791ed854a09ba8ebc111279915a63c58568a1c32b6c4378ae2a1671e9c857c501295d42b685686cb0d9242ba856d03b0d8a40da523c0dd1487055c1194a3f89fe475a51cc0270512136a51ad2fb21c128ce38f872100f520468598f2d0abe42b239cc739149e21ac4368a4b2c66291a39cc73900c2019411b861c8e7320445218739146a46845198739146a198403080650c02185451c868b242228fa8d0c7890092010c28691a090231c545238739146a0184032861b0d2e21b4527473980c2019430e87151022292cab391ec8ab7)) (q (ReplayFast.packedGroup 6 0xc121eec0730fa604743de83a7068700042394303800206746da400180e6387c0ac811d0002038c06e80d71c06345469e82ef006606a4021947323ae355472c8d7b2d26077497c400180e6387c002800104ff0df4003c38b273e3752002c29b25cd00060398e1f02b20f74119827f1c8a073c36d86df0cf6225448c88f7000a001c4ce8deb00020c2ca378d3d03c2076472c8d7b27f659ba003c073023a1f4c3de83a91baa387c0ac8e030606001c68a81ab0352395471782d3083619445a94007805a0b5404f88b513ce001c44c888486071d3c39e830303520c02002c073023a1b6436f82ef1c06001413983ad059e36bc6f5834306160c3c9078d3c800b01cc08e8e1f0fa61b6436f87bd074e4c8400281a91a2a027c1678f328cf701cc70f8159120e0f521eec0731c3e056408e802d0db21b6c46588cd1a5a241c33d8dd505de380c14d939f06fa04841ee8003103a222427191228cf72334483863782b20a641c583d484ff078c0ef8e5928e634f212fc6c31ca902f62ac84c080e701cc6da80bd0d92373c729407384fe380c12f80bd00e637443a687d10e7a1ef40cf819d034238bc68a85551caa214416b80df013e01fc69e9473097b18dc2c1427f84be01cc69686d90dbe09fc68a8033010e0bc40d48dd51c5e0e340ce8db502ae048407f810122c201146bd427f897a01cc6e8827f1a7a01fc04f82cf23da19ec6ea427f897a09fc03988a11baa11f46da8157116a19ee16c8e1a897b0374b294473833e36d210ac327042909fe1be93871baa0e3470d425f88e636d40398dd11b2209fc68a825f08fa380a12fc0df04be4ed2239cd9104fe34540398dd102ae4edc9ca825f08e638ba13fcd9102065a3c05e80731a5a19ec6da815702420df49c38dd5097a09fc14b92e78f4a380a25ec0bd1b9e03d40198e53097a13a40b38e4f055e444233dc67b1c064b9cb469395820601cc696812106fa0e349c38dd4a5cf05c405e80f5006601cc46a815b029e394c6bd84ff223611ac6f582a71baa06d471782d3258919ee05e8033020601cc69682ab0cf604840ad814f1ca635ec27f846a8cf71b7c36c82f11baa0e34b46427f9b22040c0398d2d1b6a055c090837d270e37541c68e2f04fe11ce23b8e0284ff36d40ab8d91005a038c444889f04fe34f49e7830f062237ac1d98e4484ff00b46da815701c6364401980bd023a1f443e986df0dba010c042802902364e6c72c81d7119d02f605e86ce84bf1b6436f82cf05aa4b9c6ea40bd80e6235405e8deb068e374413f8d3d0cf6345403f825f1b6a027c16791ed08e6375212fc27f1a7a19ec68a807f00e6235405e8deb068e00fc12f8e511ba200b40ab96891baa50cc1488889113e4e540ef84711c894e562cb80ba8cf711dc36f86d905e2375405e8deb00e623546968e2f071a4b14167867b010e3644081812102ae594a33dc74d0e7a53442a681ab036e36446da81032d1509fe03988d5017a37ac1a38d2d008622846ea827f1b6a055c33d8033010a458407f82f51c5e4cb61c6812085eb1d3439e82f50382153496f467b817a37ac03988d5068e22846ea8d150cf6386e23b8e2e91f758e445cc1ad1ca9228602182ab00e6374436c86df006e4e1c13782f106fa0b3c68a88b5276a053c6c891d71af509fe03988d5017a37ac6ea827f1a2a11ce2398e2f0cf70b6496244739a2a01cc46a80bd1bd60d1c6e8819f0372364472a9639283909fe0da964904fe38ba1a3ce510db21b7c07380db01c203947018d3d1a2a36d40da82f12c9238bc6ea827f859e4b1205ec25f1ca20a844c380bd01ce036c70183231a79097e2718472817b02f41dc8d7b029e0a844c3830b2d1e00b4444888b11ee22dcb48827f1c0502f6150898706160ecc72283b91af6097c45c88b711f622841a38e03064634f40f880bd0ab2157c33d8e4e868f0a844c3830b0db21b7c14b8dd504de0b3c1a3425f876639141dc8d7b0542261c3a2874f2d224f14701833903ea076c0f382971cb236d46c88dd501d64f7c01b8e4f223a097c72940738e8a1d3c459807305420ee41d99691130e35ec72293c50672053c08081f503b6079c09b8e591b6a36442e880eb27be393c12f93071ca5373e157882b215d12f627187c50fa61f2c36d87bd1ca613a49d1968688e71b6436d8e5109de394c415839e84ff039c1a440739bd61f143a2827f076a3914039968084f3083c90740738db21b6c039815b1ca620ac281839e80e700b42398073076a39140b38045007e237c15784bd1baa091499682791a7a0c2c186821d0192380c0068085073a34542718dcf110912f615786d90dbe00dc70d807b215e138c728888501c2039c68a82f11c0511ce1498e030f4a4e52039c167008a01cc2398291052637546628e0288e7034c03983b51c8a00fc46f86d90db622141cf8e1b10563754729824509de4cb472880ef1a7909fe6f5803f11be22cc01687c50fa61f2c36d87bd1af60f440a78101278a04dc2e884711c060a4cb498e5908e601cc069969b1f9e221469e8e4f061e12f413f4473ad2a11cc69e81d91b695a6e3e287d30f961b6c3de807301a603bc7e7969f11095a562398db501c607444428d9128e639449ef969cad27174436d86dd0ba6175c729963d1c9d5a4615583b3130e0ee41918e451af634f40f893c4ad1f00fc01e8deb0772) (ReplayFast.packedGroup 6 0x2d6c98e8d7c96b738d401982fb265a35925aac7a5081d2d4e122805127c923de027805311ed2d3e2bb8b238db61b7497949e584360c9c06448f791ee04d2496c48b098123de45b892d0981103e07180e50fa21f4cb3e88f71c16010c042803322c22794098840f1c2206ac4f3c1bd0235103e07180e51c16000420785bf1c1e13fc2e28d5702de23dcb3e804301a600cc519861c881f038c47b967d01ca382c069864113ca04c40218033010a45843a287d10e9e1f4c4f386ad1c2a51cc11085791b16046c2078dff019a0cd43a786d90e7a06ec0958dfd075a0fec6e4830117b630a412b8b5a93cf00cc04280430f8a1f4497780c92c3a15e42bb92491c2a17fc591852293cb35d49cd86b91c2926766a0938f1a99261e87193c4842b03b410a40a59376029248cc2af23390bee02282fa91f71fac1c948f781c6037468448f5808200fc6f648e181ca351245ec7450e9a4ebc06482210b0d22e63e287d30db61b7c146832f079522d614d93209143366c1818d9f048a03fc04280e91aa21f443e98d71023606a498e8dad114e4cb244ccdc10d7636f2445c86d1931222610294a68003000436e86d9284d21863e2874508ea2182422c29305ae0c3c47a46ff829e4be233dcd190ac634820c0c1812d05165647188a28a8718842eb859487bb105c4234343908a36b212fc6d90dba13e4b31409782ca505a004c4f52cc1000e6368c1d02fa2c4a000c0011ac20024729800303661b246da400380023584001810902c6025c004825f006a3954b0e83dc800735ec0048e53000639540008d61012e097c1a184730cf5097e3e287d1008a01242fd40098a8636d404b80090bd235ec001825e8a87025c00485e91af6000c72a80011ac21d343e8819b097b18f4239c74d0e7a1ef423943dd806a1cf48b0812f299a150c2c14347994e32dc3218cd8812f00046b08097294e35ec0018e5507ba05bc1a3834309790d1e1ee83470002358404b94a702de4bb403286fe87bb00046b08097294e35ec0018e551ca60f74860819b0cf71af46da44bd8e9a1cf43de861509fe15344248582868f00046b08097294e35ec004804706860d1a1eec0011ac2025ca538d7b000639543a6873d0f7a0f746da8473835e06c425e43dd8002358404b94a71af6000c33d8e52800700046b081a700050d0e0008d61006a1b7c36e961d26fe000e0d98d911b6a0d0c0014347a94e1f143a286a3068e0ecc430434785464e4204bc0090002358401a874d0fa21d3c39e87bd068e01140b1810927e208748b08097015206f40dd8e550c7a11ca1a3cd7b07ba0d1c6c8467b8d7a39521eec0090002358401a87c50fa6042c0c1821923ca45821a3c347000235843a6873d0f7a0f740d981af0362395425ec55508e721442c1441b808649ba1eecdb5039e097c001c151020e00046b081bf037a38bc68a8003276e4b3c44a4347839e00046b0861f030e36448608107037e06cc0de8e2f1b6a345406e800311790d1627f93b2868700046b081d103b236440038d3c85f704248b0427f8e9a1cf4a9d425982a65a141ed88e1121101ce39e9382801339640048e550002358439e87bd04b201cc42842598e9a1cf400482590aaa39543e884bc80e706c403942599cb2002472a80011ac206bc039c6ad1b69002672c80011ac206cc35c8db4800f010cb3940058db61b74a924003859e0b6416b8dd523da380a000c00100e6387c08e829b0532380c1778dd48003000472880731c3e05640018d7b0202001c68a800902420014073965d1c0500260398e1f0db21b7c1be838b0712375471782fb04e5001e0018d7b0202000472880731c3e0564070800504fe0482002c101007a39440398e1f02b200b436d86dd114e22ac458888b09c6139c72784dd0ba204da001c0011ca201cc70f8159005a0114002800711560d0c0018d3d007622146e888d5068a37541c593ed0242364407f800904b20d1c68a943305b258e445c8e2e868f1b7c36e8033235d0d160008e51068600b400280731c3e05640018d3d007622146e880071156011408e87d30dbe1b743de8037068a0df41d3812101fe040c0148d91010e345447d9432868b01cc08e82ef1c0600ec70f8159005a1b6436f83ad04e637ac16783448007001c455804500e6387c0ac80031baa00dc8eb8d91020604841be939e8007001c45583471c0600047288343000a01140398e1f02b200b41c593ed02423644001800923ae221401988d51a2a0b5412c434780e6387c08e82ef1baa4fb46c8820f279a51ba1a1c0731c3e034c07380db01c203947018d3d1a2a36d4b4b8085040a37ac19180c8800f000472888d9000e039c06d83471c0634f46f58303853e0c8c4c340078002394400280731c3e0564016888b0082393c27b802d0002394400280731c3e0564445803b1a7a010472786db0dba136cb3085811ca61abc72c400589c613bc27392e91ca500060008d91020601cc70f800706fa001499040078002364408180731c3e05640038121115a242c00283d4813f020406f809e800f01cc0038e1e800301cc70f80011b6a0c0c1c4819f1c5d0c0e0008db500e604743a687d30e7a1b7c36e87bd060634541ee8dd507520d0c71793cb05b227a44f281a126fe39542aa8b5516a619245a743dd800236d41818073023a1d3c36c873d0dbe0bbc1ee8273033e))) (q (q (ReplayFast.packedGroup 6 0x4dc6dc854d01b6149c6958343183a0fec45e8db0826f1e9405ec00700a2068c17a81af03761f443a681bd0c7a368c06c8d2b083604ac9cf873d0f7a21446e0874f0602366c8a58b7480a3001c01982f5009e014c0008137033a06ac6a88dc10202171409188a7125201446d180d901ce34ac6dc8043169e51cc0c08db71b8a4bbc24585d70179014617a8051097904de00382f50fa21f4c08d841b026e34ac06d80d9081e36e2178c5c5026504de3e887d3023604dc003804f02e606dcb2582f101b603642c084ff0c2a17443d280011b1638446ab810703ca171498442f18fa61d3c0da840d0fa21d340db863d0002592c0b9841b009e1b6436f8d251a9634a408085c508b60bc46998d5d09fe160c30a851f0ba212949ee899c88b7000420d81b71a9617140da8d392c9600cc3e986df0dba1ef488786211a5d04de003803300021d343e8874f0fa61b6436f86dd0f7a04dc17880510982046c22d81b7036a592c887863d081a18346a48d251a9634e469785c30c430e3450c8bdb17e62fe401484170c9a029c0548b648c1b001c09b80510982116c0db964b01b61e942c0c7d10e9a18f4000849b0e7a15342c18e6a88b70bd402780011b7a35446958d870b86040406d9675024636e4453845b000a22c49f78db689830bd40ce84bd9a56036c3d28db880a31b7c00386d905e20bd402780510fa21f4c20d811b033a228209bc7d10f7a001c17a87d30e7a04dc6d18dbd1aa2036407381011a5636e45a7841b08b636dc08d85d5035606a442884c0826f001c3a687d10fa606dc0ce964b0c7a046c20d81370b0235242ea84bc8b03174406d80d91c16383c00285d51c0d04de2c084bd01b60364705845b026d12f66998d41097a35722c0c7d10f8a12e42fd813701b2349408084c11a91106e01986df0dba106a260c0530002170c306886f194504de000849b2c9a38446518647193d001e17a804f0002126c3a7873d000e037c260858108b600143108e071b4635d470785d5026e06cc0dc8d572c9a0c1408084a5013a2dca09bc00109361d3439e8555026e3842310c7a50b01116e3e287d108b617ea260c4c10b03001c07080df1c160bd46dc847d000e038406f965d1c1514b63388a6c8983001c06f80d501a613fc26081730b0234cc021852d18ba28cc6e7806b001a22e40669247019514b62c0800701be03546998b4f098205cc27f87c50fa215e42964581898211f4b2e452d8bfe1852260c00701be0bd4207c7a51b4504de29685bf18b5001e0038d1905ea340c09b840f271e083467c80db1a3612f6002845b89e64e8a207c13705ea340c22d8cf901b2342423a8d210f8a1d14207445b9a420bd468187c50e8a082c207d67f1a2104de17a8d030002126c3a687d1026e06cc0cd84bd1a3d04de0038d190db61b7409b8d21081e001422d84e0881f000424d80071a3204dc690938f2cda33f42078cfe88b7160468d80db19f1103e2e8810105ea340c027800109361f143a687d30e7a1ef497a88a7116204d42078d010342067c2aa8d1f10a2160c0c5818f21ae49ca207c0d303ce07946888cf9169e160468d80cf01ce0c9c684413799fa001c68c8cff05ea340c02780010f8a1f443e986d90db61b7c36e8661026e17442fc817309ea136c89e8523081e171430e8d1f034206e46808d0f21ba07a49e592f904e60e34682440f99fa040497a88a7116219d409a41378db61b749d4400799fe00043e287d10972122c0038cfd0202103c33085d70bfe116c310813719f207cc2b188f6826f175c000848b009e014c06991f70ab2130449988bb026d188622d85d70cc2000424587c50fa21f4c3de8d0129d207a447b86651659116e2eb86610002122c25c82f51a061f143a281cf11ee19ec67c820b10ce19c4291440f800e33fc2078d1b01ce342467e810105ea340c028847d08f60bbc6858d552641103e69082f51a06103c67c820d0086034c3e287450f961cf4a3985790196033c006845b219e53d4352445b8a02516a207c0db01b2116c68d400799fe0bd4681816b081e17442eb85d51a4234740038cf901b6346c181c4ff0c29001e2e882f51a061d343e880070606083468d81b301ce18f468488610d45103e2078d1b05ea340c0d986bf1a3d103e2078cf901b2116e3d28d08881f0bd46818001091612e467f80d30f8a1f443e987bd000e3404083840f11ee156422d8d210bfe53a40d9800109361d3439e85551a3e50043108d1d0b7e327a22dc043006a000424d87c50e9a1f4410681b327b6587427f85fb0d41103e0038d01008600d40e781e703d2344469085790366033c22d961d0d490bd620782f50f4a4ec2181cb4f1a3217442ea8d1d09fe4cca17ac40f01ca013c069800109361d3c3e986d90db61b7c3de803305e22d5447082f51bb2010c04283031c6a45846f780ff11a6329c6c9840d18520bec4f28b5b0756359472388ad071a0fec0ea890b15e64fac10e8e21260a399a653c6df0db20bc46ec800109361d3439e93851aca4b14167950b016130a65aa840f055a23840218033010a458406987d10fa6046c09481bd00f6140c36048bd855a021401987c50fa21b6c36e8327019222f411093a9222205bc2fc48d381ca2d5400086df081e1b641788dd911c20c0c6f78245008600cc042916101fe126c17a804f00a2034c46988d91156) (ReplayFast.packedGroup 6 0xd5c00984871b4a56823bac43726b2003232bc41304ae128c8254553a4ce368486644a58ee6470221ec965111d04ce2108484806b21ac23340138e2a2b12007c5110cb24f62006c00d08ce2104342400d8ff204cc00984a513da1dcc00682c5089a108c8d2400d887a00d4019800f001a10dc32e81cd039608e40cc413388ce04cc4368ad4887b1dcc01980390a22195c2aa4133802604cc3ba8a5f289e288412b8437289e288421e8413148a47643e09234887b2a440348035006e00e4036904b1e9e170c30e904c8027004c3fc4133897a119c4368ac08027228421e8a15094a27c4a938a37082612f4546825700d601a4033806d0026119c01a8033006e114c21b9049209e3d3c22389cf026608e42a98f9e914301ac034806700da004c25e8467114210f445684a52a4e22f44bf8967236a234c50f89f71482104c4af89d911c310dc8b448d380d601a4033806d002625fc4b18a0f2b6122f625e80370072287455889f5147a128c12b8413086e412a456c4bd158228845598b0504ae12944fc48a1897a119c252843d0cb6193c436803700722b044fc8a2110cf128c12b90588ff32b543bac86d08cd16061b585808dfb00f48fd468590da21ac56a46838da2478a33dd1ad0e6e1fe233cc1ed03ca3e6a310cef303d23ae22a7cffb071a404a296cfc524e23e42233d28d08cd13060d690d487ff0ffc31244678a5a12f45648467098228ac54c854f157612944ff8257097a2b243f7803700721da4b16884b0cba06e453384a3160a1ae4800454f8a5a485c233452d95321304515846715c6362438a8ac90a5a2aec12b876308322a643f6806900ce00d40198037007201b43288847136a283c866927b14ce1964288854f1ea64f6c2e1963f0c2a417a296cd8904ae1d8c20c87ed006600e43258847136a26bc507917d24f6299ca8e952f150113064778467a51a119c21b90e088cf01ac034806700da46c49468013149a2a642608a2b08ce14b433d89ff21c212f48e3865b1592299c6158aba8a5b2a64034803900da14b431090850b861874845462180d200e403685c10b8a1874841452d953201a401a803900da3d7c7b185bf0c3a3d8226dc15d1eb5119e20884c10cf628ac20989fe881f12fc8a4422d8ec65772009c66108ce08b403d852d1532136c296840f045a01ec3108013151219e4542460d818e1e5c232833906661d54145960688bb1b4444188e71c11004e063846500261984a79845d09ba0a2c3064621881e136c063852d045a01ec33090ef030e199c54444db845a01ec31086fd045a01ec009840f08ca1a0c8a384db0d0a1dbe0c3912e8d071884116807b0ce219b45364621845a01ec3308467153214b62078465045a01ec009866108ce14b40a486830c42187433f84db228e1bf4540866515751bf6333867114e11a1e3f491ea8d0b1d541ab93268d0714b4330840f018e11940a48239045519fe145882b078d188640d81490bf255043ea94f08a5b08b403d80330072198423386210a5a1a0ca97867e8d0719b4533467f8cda19fa296c66108ce14b452b4681a532104c6a1452d955a00cc01c952f0a591886207822d00f6004c33086210d021a0c28b87072c0d1a0e25e866108ce1a0c5568aa90e2a21a455246838cc2119c33f84bd0d0629f438a886914f11a0633084670d021a1c55646818cc2119c336866315751886207822d00f6198423386210d021a1433686878cce2a7a342c66108ce08b403d840f0c421a04419801309ba11743428a6d15422a8c28384a30eba33ec4f9868729ce25d4ad890cd154a23bc50d468785620ad42308a3a8d0b1984233822d00f6103c310868108ca1a0c53a84a319f627bc3918037007223bc509825710b64142340c01309ba198455686631576117433fc66b1501188623280130cc21e4485c828b292649d406391830c1b1e94199440f845a01ec3308467081e1834a0586210cfe19b44e8467fab6621ac4ee46218ce2272a306c40f045a01ec30686208cfb206c195836b2229183633a866108ce183428b866f155a435486b865b0b66119c57187e50cfa4d7c533467d88ce2b8c32081790ec20644aaf8a4d098228ac1b48415108e26bc87b8403056a27fc33dc34d0f291886116807b0cc2119c33a8a988c1b19d43398a808b030f7c64544bd8fea1dba21ec43d0981129621f84bc881f08b403d866108ce103c25244c186560dacaad440f845a01ec333840e897b0aec3ba93b8881f1984233840e894b2aec33a89d4881f19a44f0422d8cc2119c0218049045a103c54190f90a2e106c55e84650cd2502a207c0490cc2119c1168047081e502c23286fd0cd62aba20dc04700861d543a4833c845b198420d84a5097a1194116867114de19e40c38a72897b12f44e98683139912f6343868914dd12960248047008a198440d85ff0faa16cc1e8846508b7116c340868914e5116e4e6867d13ad106e0248047008619843cb90f90a2e51b419e84650cea199c4eb440f80920114330867f0d0a2af4557881b22810c86a3a83210e06009c1464343a65644349f6413783a205444ad40518eba4d82003c2f50fa21f4c00380511ae206bc0ce811b0836349c02880db01b235f43d28d74817b15d45914051800e0bd4069800109361d343a787d30e7a1ef402881af034606f40dd8d871b8221446d6840d017a)) (q (ReplayFast.packedGroup 6 0x26c634789b08b9b1fa42e647978f2e49d2373c75d0dcd04860a7812093e3040c9e344a181de1282496c4e5125927be2da95cc8173035405c43e186560f824f6c32b24952796195934a93c70cac99b43a586560e921d5c32b07550e9e19583a68ff70cac3fd48d78656235a4f0c7bb0f7a1efc3dc839686a7114c1a982850665107e1af841f293927763c495d493b3007c94249d7842e56fa4c7c805131d27563a1921893a70cac88749d190663eaa4bcc7eb12f1273e22495e4933b1d04ab04967906a42fa380c5010e01097e12f93f892b7003428182ad23b50486080812091ef1c0c7e748ef86564fa2473c6990c2522f6006819126aa458a193c04300920c9c2c488bd0d46145cafb48bd91ce010c0248327096623bc43588bd2c5a277a477c8ef064e239c47b90d700860124259899d117a259c4ad499da1ae296c545864f00c2005c00a8043008a01940cc899d0c3a2ad43058ff31e5207947dd499da1ae58bc4adc86b157123de47788f70c8a190c52a48f791de0c9c86b88e7008601242598017002a256c0cc899d11ee58bc4e7499d917a21ac00d8065096258bc5258a9702fa26747f6495b808e22a44ad49cf90d629924b3c7ef12cd272e3f78850933b128c4358715158d259e215885092b7010c0248327096622f447348f983a63b2245ec06100920114032886b10da22f456b48f790da2982477d1a1064d22864778647114123be54586511571239e4738789064d239e0218049064e12cc2c486610b16143428b86a3157a239c57388ef14d2191454e8c210e2a2b2a477c86f15bd239e21b8851115b1fbc0308049008a019445648bdac5a2124456c7b90f7e5572259c73b0e82162a193c8ad09660c9cb178ae6864f22b4541832714d2165c4f180430ca63c9c05b8a0b0ee71e2c19bd5a706ae1d0c19b432789660c9c00d80650a221dac2a68715096912ce4568adf096621bc57344b3915a0c9c3b484b314d214443b9951b287e06a49c044b3a43622b454185970a3e006c0328acb0966239c54e48ad90d621b445695c315ad22b6435886d11de19d4456832700360194b178a7f0efe1c2c567880511ee569c50380b7256e270c4a18de914ca144445e48f790d658bc4568ac714fe006c032876b096629942cb88e7152d23be4ef962f13b5239e32784a32149234e3dc87bf0bf51dce193801b00ca14443b988bd896a1532456c86b1159116e024804508b522b6436921b0e2a2b5a22dc5b3101a17ea193c6a508b62af45418665064e19143238a692c162b9a22dc6a508b621acae18a7f15720c9c450c643152d20be36186bf20710c9e0248043102109fe1fb859b0ed614343c486dd0db61f1400093a90936161c2c5952f26d209fc9dd8327105e19643514343801a0fdc156859b0f1214345048587289a03b427b91110f7a1f443e294af0c2228342fc4245848a0d0a1d4c32b0751225e195936e90170b5c04f47f99c46033c06585a7011e1e2ca2a47a98ce2199459b4795801a4d1a1cfc1d102690e563eb839511ae1bac1cf878529c11dd6153839b249e4c4a250c57701950fae1f592e48727206c2fa85fb02921a921a4c3c725120f2a189c0dd283900d665982570fd61d7c368837d059e2a6c41b8369056a104c94c8681072625e4ad0897512fa056414d90f711da100ca7582e102064c3498c88ab09c623e444b941d0a3e128425b8775086e32fc01a831306911dd699e904a8e6b00343e791bd23091a1600687c90faa584cae68028833f06840cf811103fe025c9b3808d01d6117c06590d70331173e0aa81348b93173c3d485c88c970bfc182824904e116067729005061e402a29bc00d23911486006873480db00340228d8280d71f94325913f297501a640591dd2991019e01085132bce4e2c2aa400d8b020032019c7e7082a578a008c7550aa10036019800d00d2019c035806d0a6e148438a80110ed61db4ab38ae313fe243c5338655153114de006956714551486ab3800d0066438225ec4bd0d8a1b247a344bd9ede1b2c7a44033aace00ca01cc7eb24fd00de401921280670034ace8a2b0a422b6c25e8ac900d200dc01c806d0f2a27fc12b960b15321874019860b20ad14860068a99001a148490b8aba8a43003429084a514cd14862d6800d0c8612f456487e90eba128c284853723e247ac357934088bb56ec8a2951c88531da43d34033801a299c2518a9880271d7c22e400d90d61fe400987f910d622845318a95001a141c53e88d313f6142455b8033006e00e43f484a30852004432788ef144a095c8668e9f20b225ec290895120aa15ac3d18aa9208a435416b81ad209510a63fc8684801b21ac3fc88ad1142298c0068a050f0220cc0198037117a1d7447389fb11fa10a43ba8411085a29245188a2491cf21ac3fc88a114c622f4251875d115a0034502878110660acc4468927219a160451248d3806e00cc29248bd90d61fe4009c0130d0922b636886d3158a1c1c56648a18ff21dac00886848ff31fe421b84bd2b8e4d644368ab31582454454847f9886e471c436935914bd1e561af84350f291dd64358445247e2922292c43311f900d620c876112ea25f4493888311da26cc170852524cd003601a800c8cab128c32a8552801b46c40068775149100363ba800c88cf05241e3400d801a23bc51283e908a633ec4fd800d08ce) (q (ReplayFast.packedGroup 6 0x4a645938b77135648fc616456f8cce2714403885d0f0221b41ff8bb70cce201c2d885e110da1da41ff8641086e212c2b787c1246a30b22f0c86d0bc20ffc43ec86b19751786385886b07fe199c4e28405196d109e4bb8cee87ff21ac21383ff0cce2714436887d0bc205f44ca89c5080a24bc3858b3e89ab08e426a4995880a33bc56b8b430e1a08e422a8483090a0f9c52445e190da109c435887d07fe05e42f0919b18a1178633389c5080a109c2f0870b062921f6213910126b20ffc0bc866710da21f4959899490fb109c1ff866710da24540be865d0ed2212c195910126b221f499c8c09222e2f8a43ed10126b221f488b8b85167226461af95a290fb2c449358b668adf1da4425832b0fb24d644e28405106621f442e872b0f0226441b4856f181d24be11c83e909ab1154241442790d6199c4e2886d080a24542108437085e10cc26a8427125e4ce43858c12884f2e3499c8c1087ff199c1ff8427084210dc26ac9c5080a0c54436886b1541109e1ff886d09aa21ac2138aa1084e0ffc333886d22024d644cacc45222e197460d4427954a2714333886d09aa25ec419899522024d64213923f0cba296442e87ad152a445c5f1929916cd2a566388b8517920acc85b4a598f0229624cac6410c3e197c385886b10da2f5456b8995199a0dcc225929b23362a2c1bc82cb03122a543fd4aa587fe21b426a897b08be21ac550910126b23114ab7959d16be4a645ee4aa18e16314252cd3590e0e2ebc88b8bc892ef33345ea917b1931135633389c5080a0ffc18a84d50bc30fa4225928f2335135633389c5080a0c544bd886b19de4404ace923f19c6303c94c8b8a880b1de4a7243ff8cce19042d689c5122a187c1ff841109aa1cc43c087790efe10141b4886b10da17844bb93592b3a303a4bbcbd10cbe56bc64a45e190da187c2f0865f0e161ff63b58bd52bea32622f0c86d0adf1da49ac884b06562e5c5f590b905160d5c22995a70aee0cca26ac6410b5a199c4e2891507fe104430f885d10d61ec43fe88050ffe10148ad82b1056a13544bb935914b214663b4884b06561b6c28c878522020d7ca5685e121d6140429e83ad271215bc3824a5996920d5c229932692ef197cb1d892f8e162e4226ac4d50cbe58ec5c644d5a2021da49ac884b17162f3c1958453292d0ffe1ff84010f6254aa132c26526c508f614e94fc8183135406086670cca19845d88669047a2c8228cc8390f0a1da43ab423da32e309c15b814915060c2c4d3845517de57141b485190f0a1c343878a4900f608f411580ef0e0e324c2148c9d0c8e10544978a1e8a3305e455240c18cce19a433186610181133eabc8977018a2a42060c70f0a46135c59880c109a6133c40c878f2a0614643cb807b027a55e422a823b1e222a423cbc5a12741022e04580b08307060c52c457daaf2292228cc8190f1e540c060857d0ade1d04267897714921e9a060c52309ae20643c795032902533c15185190e161c1c3868ccf198e1f7440f8c690c8a1424060851515221e5ca54957915411e5e634875d0b264d042518ca48183207c634875d0fba533c2c885870182164c03d93410936126454895788a331e3c29184d70b52329432185190f2e164228cc52309ae1e3c65287d50b5214642c387978a1a1e5c6344aa58472089a3cbc70b0e0e40a43438cc68a3303043c7948105462064a8185012af201ea26bc8190f1e540c8b784d7051218343e68a6d0a3248e42c8808f262918368b782a30512135c40c878f2a062a942fa95ef028e05a45228a3f0b21135633286690cce198c3308ad51032030c3c7950309aa2f04578916f09ae052414494cf14da17fa26ac78f21720a2c8bd84d31662119430680c70f2e1e942c640c38cca19a43338bb116422a0c5da8465029242e414587912552135454880c32b292b565e98ccb15a62d044cb8c96959b20d4b114307815e0c1c919445188a2378a564c241047e28ca562c10d298523ee1b488fa95834cfc8664abb8b5a53e255bc8ab024100360069678830300340c042fb801a0bea51fc00d147d0636006818c95670034b0e4a33801a28ca11ac00d04692ac60069430946b003451a4aad801a458a554c00d2a512a9600692ba932f00344cb49ad801a26b2551c00d2c352a86006961e953f003493b4a9b801a527a54cc00d21b12a5600694c09523003497d4a8d801a5602545c00d2a212a260069590950b00349044a81801a528a235c00d08d50dc6006837094fb00348ea4a79801a489a53ac00d26fd29c600690ec94db00347304a67801a3992531c00d1c4d29860068eea94bf003472b435d801a0d7252dc00d23b5295e00690bc949b003485d4a49801a472a522c00d22e1143e006850e948300348b04a3d801a353a51dc00d223528de006911c946300348884029801a00a203dc00d00f528ae00690fe944b00343b69334932b1e044ca4a218f9220b250fc7e322d913862dc85b309c1287600684ff236d286e03c854527e609a425b4a19901a58aa4eec50d13b928563f49558942720d49184137820e04da019c3690065096614a825894131054a874a058eba54124ffc7e5288527ee3219448932b201c4ca49f9906a49521c7c7e7071d27de3f290fa91f71d7c47d49d58ea62752340c2b50d010f763b183dc93eb1b7cb0649178f02245a4f9c77f21e9) (ReplayFast.packedGroup 6 0x9241364cd982b6057c0b08f40828700740a180c8999703d427c94229987091c192804709fa1bb488182e30a1e4ffa65ac101274d32ce9949356994f05cc30a467983a619e2651cecf1f7e07647bb4ca1804600741664c9f8da6202430185ab192f12fc4cc895322913256098872503a2076476e4c8d9fa21b2c7f84c8b8d6a1ae47e54c878d963dca62ecfdd1e720e2c7e94c5b9fde1b2c7e64c2b9fc63f942948e92985330e43318c409843417436290609823304480c86c5202d304636586c920e92ff67448ea507163a825edc045008e0f1a5e9c66902fa54d49404bcf808e0a8c03d4bc182920d225dac7e921ce531a125c24b04e52ec6351821909052e2e1f48488971308643514ac1ab76128c5604b878cce19b45fe4b85980e198c6004b758fd21fb46064b738d961b2485846e58fd21b92480c03912024332598c2570a5d00d65fd8b7b006a30c2596cb2d0cea19bc3348cc2965b2cb459b866316612cb6336866716592d96018802f00563a7a5adcb5b21121ae480f4b5b8d6a1b2c8124b55a3ce31d25a0c67125292cfe35c86b120592c66339866f190d2bce5788b210cd62cc2578c6750ce219b458c48d197622342571d0151ffe0e2c7a243fd8fd60da43ae9605094625d49a090f70e6e0ff24c6c98d0d921b2c84d4adb8ce2199c33a8b1a954b3e1c0ec8ede8b93128c4bd89510b91189e1968e230ead0d0e28486450c4d09fe1a1827f2bc12a3e3c4937094274124838838b1eb91fbe1b7826e8c53559c5c4862910da2e12314d567171258cc4358b868183108c54780c12b3a57fc547959d0182108c8808c0d2aea301caa98b0313f62fea1c0d1932299064e1bd8193081103062119101084603043f78aa4818348fcaba8a8f155a03041c08cd719be095c547957519ae1fac55e86410cba32b4637860b255a1b9c4bd9521127656ec646935125661d5416482cb031200a499d89ee8a5f16b428484a3255a2c14373897b0d5e24ec297438181822ab43208a8f070216b465992b3232e05e459586692522258c31385090cba318a1c0ca8f070232cc1c08aad0cba2a3c63192b302f2030455686410a12284c31446e7894647a4956438181822ab4320837d2aea2a3c211935125661d5416482cb02f209cc1c082570dce45e40c28b150cd21894509d29112c50e0622f8bcd0cba33ac3058acb02f21fb463a8189034e0614a638029167a258c4b086691286468c92c849b192627bc66386a30c26200c1c08e75142503060608aac95ab05e495940c1951e2e2436895751706190421193512566117c1588179169a2b6c32e8b6b0eba142456a877d171e030488b8b7a95b716b45bd4ad5906a52fa556c42321d12a96ae893509543128c6064a958866070a533c2a9055e0ea252cc4b30f4d060e05382c10305273e4378c7a870b1c54676438390de333a1c0c38307020e147b243839eaa0e0c827468386d21a0a4d5c66d0cce33024cdc4332b160d7c11f879509010cf6145833c932f4b7460487ed195d265627e8991892212d2087c63d021e04ba4bbc2ab054e0bfa497c1032ca122a608093c6902f03549da472f881a4c8c3e9837b153d18362d9868b0c191cae397872b133505fe08381e502fd1ff60c88aac8f630ffc333922c8f1f0ffc33395568bc30dac1d24569805a055c07188788a3305bca0f44d38bd20824a53433d8f1e520426980c708ca0cf416382c3152200a40a194f0886b111495a43ff90d60ffa213c4f30aee51621ffc519084e10d41ff8667138a101430f870b062a1c54454923f089633941a38b8d2206414c7d382571821146621384350cce271420285e10a161dfc28c870b17a21c542298cb719ca54744478963171a250c2b445198a32109a2f0c5e1084e10d433389c5080a1c2c64a45e1884e178428cc70b0a311cc622a84808bc3109c38585e1084e10d433389c5080a24546648bd110ba1cc41f4835708a6120420883fd12be0da459f958d1821178621384350cce271420289150e162b3c28c8bd1132e2cfc4af841107d215be1ab96448a33109c21a8667138a101448a878110ba1ec4afe89ab07d2104426a8b3e884f10d433389c510da101448a886b19de1b6c28c8ccd0ade21743d885e118a21ff464c84271356135c34c8b428ffb156433389c510da10d443585e118a2214c2028cef0a3215bc42e87b1199a0ffc48a87fd102e2d0c4d38c1326722e442198994902f187c0e789ab0d4a2f5422990a28ffb21b421a886b0c8632ea2f0c43510a6199c4e2886d10d61014677870f0e1a2b5c1ff861f232e112c2f085590d4a428c32286bb0d7e1b0c63c90a1213a40c40b985a500f5178621a8667138a21b44358519199a465c5a18373107e101467788170db62b5c64c870719761fec67489fb0fae299ca898c788adf1e043bf89768a33199c4e2840510da10d44358cef07fe174440395eb10ba32643c08bd50ffa31e43228357051642e4229870d0666134c9f190a2886b570c1ffc5e12c66199c4e2886d0bc256742b783ff080a25ec6508cb517ee205c4978707195e4a645bb843505761462497c3ff0cce271443685e12b3a2fdc2028cb50ade328448a897b0c3e2edc3c0885d0f6224bc4e78c2d2bfa4ce44d5841116ee264459349cf98fe2edc42992b3232e112c90286a5139e2c9a497cbb70db61c1c26b8caf0d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9469c81d30f9934e676c81d11d8d20561f48457102914de0798536902b4a3440a446988d243c2691c57f2be1328e14d88ce930b261469181d303a23b0a64ad05b1a723dc247ccca311f2074c0e88eba91f33b8c0f28f8a8e4b3e5477681e51f950be617c8c9511f21c92389c71300f535d67cc81f11de135c68158f9503ce3f2a6b7c5170a1a197a108c2112399021e04380b080231d0c0084d65a8be355a6b0c62f0cbd35761ba824d25c9355e39e874d0a99353e39e874d0aa91fbe1d387ef074534963e987d11a490dc61b883a69a9b019403086148f8700f43e14d4989f6123a17ccc951f090bdea508b8485cb0bdc17240a5814a44c2173c2e705f21d5a6a3c74124ad351615d923a9a870ad49d54273849209ca1ced409073a06626a0ca450b152d7e5c8841516bd2ba657f8b0708262ba269ec56328d5153e2a78f3b1e820e1c7a14d39871641da4c1cae3140607dc4c18ee09a6705748cc4d29803e34a2695c43308fd296e52d8d2a8f8701043e14d2f83a23f8a346c69b0d1a066252dc0e314b534ae52d80e701be3a6a5c2c02129a514b65c2852c9a53008c0cc4815902a0d22693c0830175349608d8a409a473b540ec8f7c991b078475b474781c61d1a296c52d191a3b340f88f748f9f1f3c3a34d1d83a2076c0ee8fe88273054409c82329a370a5c14d8ffa8f9f039c3e74d19a8c600a2687c24b04e61b7c3eb4d0b91aa097266dc03d19b533fe023829f00f52e1e5c38f9d071a3e8a2a7c54f07120e2c7fe4b8787120e2c7cf4b738d722dca41dcb871075336e01d8eb889b7336426d4c3b9f06076c7f34c2189d612a25dec39d01612e1e5c381d303a23aaa5c3cf3103ca3aba5c2cc8d19fe077c0ed8eb696af099c1f783a28a8707a42a14a5b94b603740728ea294b73a5c070900e947728ec77180d51d2d03a602180e900f51d1e96a92d11dfd0b663a382d91d550ce627c83389477037406b8e809473147ca19433981ea0ce23c8c7912a0523462448173048201ea41dcead1e6e076479747cf81b23bb2278c04909e201ea3e6c1d91f011f0e01d8ec48ea3036406f8e7e817759c405d474783b2077c79a4339873a50da16cc1db1d65049e0ac931f024d0a863b596268187030c687420b970e2e120cfc99f25724bd2061c19f018620f43a8873f1072082c32f81b70aa21ad436294211cf1067e06183390186067c0d0820a833f030c10581b30186082c51d82a10f9a1f0cb098b570e8e234452d85ed0186082c0db8a3b0822067c15087cd0f86584c41e883b0f9e20fc41c83a7147203dc1ae807b2c120a9414f8adb1842348c7148d991ade37d416c824494b7030c10581b71476067c15087cd0f86584c3e785f516ae28e423a8a5b053e0f225abc241165f0f9403d4a3b8f9a1f0c0db8a3b09e2551a51dc83d0ea21cfc41c85510cbd23460a487478e8e1cfc46887a6947310443a9873f060a20f441d87cf107e20e41d3960904722b6c6918e171c5235bc43582d707122d5a468c7c30f9a17e4b09895a899b147ca124339841606e435a8e4284171afc685419f85421f3c3a887470b0e1634266819f04150a863e687c302ca05cc2fc420b84161d1c39f8c3a8417030c35a820b0ea21d1c2c380c31c9a0a8436286bf1cf239f42f68d850342079c6cc42a1907620e45a3886f043e2d12105c7510e8e163407587cd0f86584c061873f10721ad4726820b088e1b14435886d1cf22d0c0b9932e841720fc41c886b10da087c62840c3907a20e473880c30cda199c105833902920a82105ce71107a20ec3a88747107e2cb44688c33230616345de820b1b850ce673880c3107a1f343e187510e8e20e42ff85f90672163468d433989ea05cc41e87cf1072067c150c86b1c09067e10580eb22b228ec2fe40c39ce220f441d87cf0f861d443a3883f018630a462086690cca2c2c61381490b0e16340cf84cd07960f440758b2e8187030c7248e71033e0a8422a8338854320f441d86f2833f39c441e883b0ea21d1c2c3858d041603ac5968d1910761f3c3e687c30ea61cfc41f88390bf205cc55883e508de0f3471b9121053a1784b0440c38f9e1f0c3a887470882030c2c3858d01d6067c10283cb07a205c41508a30833f39c43a887470186163451c80eb0b0e110441e883b0f9e1f0c41c8b2d099a2d1c59b86471cda067c1e583d1165f05c451d419f9ce220f441d8b2d0bda39a40cf81b91b2a0fec96c4a3983ea07bc6bf819f1b29030e738883d1076030c19c86f38cd254ca19cc83d10761ea2061ce71165e1f0c3e7844123ca20f441d87cd0ea61d1c8ac81490bfa05c42ff85f9054213d45588a5b147203ac7068339051a351c18886f30186336a68dc86b1ac534662f686b11cd11ea63d48b209a1f34643658d0e9a3339c435c8dba9a2b20ec41e86a29a231cf43a685509a1f1ad46e348a58abe4fd4452892c9a171ad473e4d0986560e643eb4d0587120e3482344c78baa4fbc2c784c69a0322c49f74a8b86e62a2a3d8c5ad0f6125e61b484130d0256a44bc4cff9ef63f140ec8ed2991b32340f581d503ce3ae2646c52d03a6074476046798c4219e40e881d71d95322e6458c8c8c4333fc33c862099ff3b347ba81f31fa133f677b8efd05aa3a125e9c64317a533ee322927899f305c407c87948e6b1f4c39a4a3f808628fa175c2eb19c7) (ReplayFast.packedGroup 6 0x17451946fb8f2e1d0402e45578ed6169405685570f4d1306268881e87eb18443c4869900ba1e9c3908a33147e01141124003aace000a1c2d0d3086903f63ad862880071084219842f2c661844307860100061c54390882b04ea03f499d87a9090e11041c286012c6610bc21984210e2a1c2c307861101fa20ac243844110d637cc1fa8cb117f22de4617949112190fd620883f50df62a8449c84c116d21e3c5c044c1898256843c78cd48df71ecc37d8b688f670ad4260876516822fb4ad08c90898331ccad08be487eb307462383f5189a2a846124385882200d41c28ac50ca213045b592930c511ea60dc8239064e2b22260cb750ec60ad41168a090f6a2f9c3438c0c870b31f460b8b9519da193c4338c4d0982327207ec7150ed60fdc3d395a70e92552448784b5048202b401087b301f90b4611c87b280070e1443583851bda164c2108433085e58cc30784110c020b44b0a870b09822a8438a952300062da45bc862911062e02001d6330b0637cc0018cb118c22a5c5fc8c2f195632dcad2949114560da428486670ef220142028d43240e27fc0bc94b11651000eb1983f5056a24e41b487a9045e08e470286cd12da459c86893390806111c001897f166924e65f28c051816220e33392108f530ad4b1983690fda1ea46398cd519ca1d9428485ad131d1ea63d4933d10cd1ea6b198c6d14ca31dcad286671456477c20243f5987e199c1fa42d1870a37b4219842f2c6601c42d080f901ea1c5413a82d116d22de437dcb6f189a18a2168c833084210cc217963305a232c46308bf9190230bc368949104ae1dfc28382b51106376a168d52310661084217963305a20ad43d48be517da302c3bf86fa8f5358cc20887a918e632443388d7310531dfc3b282b526724a548da87ad22d51ea66b995a085a320cc6128c1d17be311c3bf825709461bec82282d11d3d0fd66218c3e870b37b410f8593084210cc21796330c2220343078411070a2a842d39401271203bc38a803507ea19443d48b7116d618a450f915d2b751ea6219842f084200d42089201136a24e43d48be717de281460647a9886610bc2108035082248044d790f7158a0ad43b1880d141220a422081ad090e36543d4852d17792b1660f8be116c6195462443f587ea305a550c4c121ad0fd65ca8cbf18fa168438a8c9d158233b21c2c21f0b261084219842f2c6610442c1838516622a8438a803507ea2dac5c186290ec21424a8b8a1e87eb10cc2178421006a58cc2c18dbb082218043b182b5240226d44d789b7127243dc43f8ac506d2282420183f5045e08e45de81ef0d992ef658a865516790fd63b182b5141211042198829177a0fd42434ac597ce301c60684a328a52a86217843308422cc4b1985831b76087c2d080f901ea1c54219842f084200d45508b7116d62e0c22e862895431084219842f0822180401a87e52402324c4d790f710522a845f34829856a1d8c20883691412100c2208179090e07144148ac49663307c5f08c3116c6195438a8c48870b58cc2c18433085e31f460b8ce1197e2e5457387650fda0e1403d871d166233b21c2ccbf18fa168464e845d070937b6308860f0ed6169421e85b30cb2144491e81a9121e15526b9c4411ae5243e38a9469146510f61fb84210866243c4359633087927fe2208445088e121c11c8aee887b1c5451988a114fe2b1c4fe8a9715721ce4aaa877f0a1610f2487c70b07ee1084219842f082237b4487844107d2121c11c89fe992719446498c071706154c66b4c938ca216b42e38949129a45f44d9951d143e324a4ffc7210e2a28ccb35940b006a2a0c55e876313fd243e3908715146659ac4878a2f2b421ce26f6d63319c232fc6798b9518aa2b9c64e877b00f6142ca8e871d12ca223c67649938ca2264a18fce1d063d144e28980cc9bd7435432f4dd98b66557a6eac6b5206d372622192529b373c4c6cd8fbd03b23cb26e3c7c1079107b60f68ee894bf552432f421b808a051410d8a5e969f1f143e887d30f7a53a432f87c50e9a1f443e5873d0bfe06fc0e09549169e1f3a6e1d12f21aa14740664dbb886e197a245c48b09ca1312646ceb9061e3e22552c17d0f6119e633c8ed703b23dfa33cc1d303a23b12310c6790c422a940ee8c8c81fb034407e44c18982197a6dcc8cb148d0e7e083839e9b6f55fc5464db59566160a6d8c5b321bd019e054806695531a3c5544daf9d7e3b9a26dc15709b51ec632187b08cf305e433c4da5906a54525dac675163120be3248bb48f2f1e243cb439f82a20e7a190c6ab105d0ab615683209b430a4497e4b57885a2d5a6cfc4f9286927be1489476903f1e2440f45158a2a27ba092c02d024919ee334867a953710cc54d4d9b83ba07847644ac5885e2b123d4c3b114311bce3d48adb0de51ea656d87a89b3316b43434d95844617a4114417f810605fa6c9c29b1a65346e4d58ce08a7f346c7fc829920150cc624d800106620cb429f4d91a6da48a41e44d8b81c6035c7814d8981ae03747414d85854a3612568c02d15a136163f782749b0703bc9074d399a72429a6bfc7250d7e0be26bec025096935ee3e083cc8c4f189c6e94a3b8a8207323a8c751147534e62b18f2694c3338c3ab49bb88660732189c23313760c4a3e7c7bd0fa61f44530475181c61d423e6c77706091d1e3a387ce8e4b)) (q (ReplayFast.packedGroup 6 0xe0e502838319a132de68c886b196d34669cb8c169a23010c024843c9a1f1b4c3be8acc9a031d8c86d456d897e250c8d9856d2b32454a2eec4bf136a17744d94cd58fb632ee60a87e719e91e4640383848deb474437a433d90321e4419e4cb790da304a658c86d197517768d989550bba454a652c75f04ae0fdc19f8d532531106e28e851b083600a2649c3572b4e42e41458427066532461dc833299031e2c1a894aa870b11141c289a098ef0fa45ed4c73886a434c6394c3b8a224f62619c5a70f65023604680ed041e30cc0664bf186220c5c8314b89a6f2463a0bfcb8902fe40c24f8c2fb1f8a07d47ba484580fe21121c4c9f1201a0e241eb4b858002126c6884b7396e6182c9504b73abf232ea0c6c18d1ae127b64f6860b0c062ffa4f6cbf10c122fda053c0a71f9a40b40f38f9686e327b45c283708d831b0461d420b8d92082a360cb730d8130ee5b9903d0d6a40d25d8cbb12c222e525d8c86d10d62e42405c7190e2e01ea043c087101640b2449c4f9246d123e27c848e9017021c7e681eb1ddd0b5e71187a30f3a512a143c2d71126202a042c085277a0a1c0144b8982fe2ec252aca55152e29543278a6496df203c6bd882c964713f45e74b1386d60e9a52ac6510ca62952587cb0f1625290679581d31fe922d61c488b490a321440ea954c90a33fa40ef8ede82ff05fc42848c186ae51ba428cd1d1f0e078c7bd46c18d8a1ac481c42fb83d207bc7c842e78d8a3e52105c6c51f9506360c681d503a23eba0c6cfe503b63e020c0c79d171105fe0ea81d11f69057e0e98b2281e703540bf88c125a502ee07982e70115029e7d88c3a810f021c7f381d31e31021e0ea81df1db50016043818d1902000424d87bd0e7a21445b78c93039e06040e381c9000a029ca668a410256082c648800109360a8434f40a7839e160c96f8dc11ce6365c63b8d4b05ea057c34f80830ab202ea002c867014e37047398a4105f60bd4360815f046603fc6c080051192340472f4c93965a1a8c648ce7b1b8a1af473b4c819566021a63bc455045130ce19183c68a6714cc6ba953088ff1154597847e98530f7cacd85e089ab25dc244410f9ed24242043caa1021e021c56286a303921a7c26a80f50b3e2cba5d8cfd103ce3e6a5c4c7a306be2b6a502c86b10da33324d5c59f0b4244a2043caa1021e021c562859b0d3d021e5508c33021e021c56242ab82a208ca043cb89010e073424280fb0d3e2ec4155859f2251029606e80a4841726ac502820b082a30a2639c44522b52ec65d88aa09867043c6198aa092ef0d7c3b688fd060a25dc15e827098672e24ac54a05986626ac20a820a93ff28144ff4c2f89f2155260ec417161530164078348949b0cac80347e3acbe580c65f408781ea021a226c7c707990b163f287e30fce2fd2130c2c5089a50ea087cac5149a301486f81c703921f542dd85b9015200a4087812d169e0fbc13083a4821f166c86f8511287e567c0874c05949a166c0c38c04949b293456240fd8ec603f2526cc1d149a07242809388949b072407a883d0a2e1e2431e85bb149a022c3d18c2f091129363c485170eda2932636c59f0b4228ac8834c1d983a2b12587c6510ca62c3a621cc790c9e32ea60ecc1d030e062c8838c05185f167c2d08a6302da44a41f7812e983b2b14af48187180a168460e4b2f87ce2cba60ec3e70f2930163538aa097032e04584844917552e06223937490cf219c2c14b798d9239ca5b7ce3b1c7e1af46d64683906e1a0a5b4c36b07c64a1c40795aa965340a465286090c0632f2562cb2921592a865508ac485870b0cb214b4f8b4a168c03d4b4180ee4bda562cac50d621ae481d4b35857a00a2594c6bf0d861aec81a4aa18d562a82589cb130c9e2ca2598c83d23112c8e06b8d2695b703d40454ac5a16a1b2481f4aa18d761b0c81e4a3fa3e625941ff49ab935628fc6684a5f87fe2594315490f8e3e243a51fc6631a35281635d86c3204127fe84586c92045263e077961492731e242cd893907ed25b635c8dd488531e24214487d90fa21b44378cbe90fb21f465e4883910632a43228c5e9107190c3278c6a90cf000424d80af1a9d1fe607787f88f5334a45c281111a3117fe7bc8ed103b23f02299c53303b6076478d45339f66077c764443d8f1216421faccdd10da33821f2c16f22850a1614283c6843711541f28486800758cc00140099cd61b2c6e04003800620ac2998009101a000c3a687d307ea3762004d5670006148c29987d3101a086c415800907eb17a41e6400980061cf421988670fa2203436c87cb0f7a10bc68786112c2600243d48ada8437183c30880030e7a1d349c9898f0ba2073c11c821b0bd2001c1fa85831b8204e46c043f584724e4c6a794cd12da06ec0d48d25087a11b4ae5421b8472183c00193930e8a1f4439e8611101a584c441818114661e9c1fa85571b9e4e245918487043617fa4c7c65f14be16943d2843c92db02b46a740098c1e000c9c980091cf6160c6a781b50d863712004c80d00061f44b09860f272606fc0dc81ad03822d3c0048001006238546f08d6d1cc63714690829702ae0104272943c9273512c2c5490d808601242c4488388f611b4a5c8a4886b316b48ca435586aa0d6403d40038006219e308860f08ee11b45ed8a488f6b0ffc4b295548f671d043a487a68f53) (ReplayFast.packedGroup 6 0xd5442583550fa61d3c39e83a9060a1b7c36c8f330756001c00487c50e8a217c70782f4875306dc169435583720b4a17acd55196d0b4e00482d3000e599c3d28e6e85a71b3c17a800705a50bd600486cf0e8a1f1442f8523000e1f4c8578a671c2a11042108433086e21b429180070db221ac5d88cb718a25684674400980121e9400482f5036606e423e88610e7a1ef442582ef1aaa1f4c1d38007196d0bd600480072cce4e32092c0fb09fe29f2004c0090366049405e42d3acae441a092c1bf001101c600380708013001c00480718a06496ca57400980121cf43de884b000e1d143e987a71c1e42bc28083a700e20aa46aa80bd034206dc17a81250cb2166c0b8d5670d49049600387c50cbe169ca9f8cb6817b001c70787450e7a441c3d340098e8a1cf43d380bd038206b40dc8d03000e38bc3a2873d0f4e42bc154828f2cf6383c00080311bc223d444280091a5a4e646fb9191145225a436493ed1bb900263e983a91b4e0492003c2d300120d540cd90c10e9a05c402f80010936285c20680650aa24f6c2ac873d0aaa58b402280070092010c49688a1123a365c6c08d4b113e4b4a1aac74d02e2000424d840d0e7a0b4c02f8a170aa215541aa962d009201144968a551256373c71f8d811ad634b44548e248aa3285c004835505a61cf4b1681710086011403286d9035e06748608ca71142174471f8d971b02352c6b581e50dfe0df41c689eb1bbd10361aa82d30e7a58b400485510d1a066c16990c1142e05c40248043008a01940048001194e2284206468d85a6285c0b88017002a019400487c50e8a1f440e58ca72c26080c19392a30d19154616980010936355c50b817100be012400a8043008a0194004819d016243044338ca7081b365c72f8d811a9639ac2e881e511490d562a88a1685a705c41698d58845b105c11642d385a6373c50b42d38e7a1ef445c884b1172285c3a787d30012068420686cf02e21ce40db8b850366000424d8b79074e0bbc9e58d551422289c4f484172685091671f8e111c4a37c46ef8d6b1b2e0b4c1224171801205c41aa81730a42002436d835502e61cf43de884b2ced05c60b8800912b61b3a662cbf917ca128c60547cf9ce61f2e3628e6a85eb1f143e582f48db70d542a8c003001214de2818ca686ab00240b887c50f7a33e441641718f8a1ef40b8882c85eb083410487ce82e31b3c00480f702e228ca0ddce111be20c3c6a5400d9ad20002004cb791ab20bd45bc87a5142e140c0dd8355001a000424d8d570e7a1ef4425800886ab1f4c1d383a502de3312006c2f50f7a2de43d281bb0e7a212c50b800109361d341aa93690aa200349978169015206ac692435585ea2de450b8d8705ea1ef45bc8a170a0606ec39e884b0fa60d5429b96210db618549b78d7a925b58542ac80011a9a174452a892d1cbd1b766f596148db71b7c36e865f14ea070a17ac1bb142e20ac24441bb837622e450b82f50f4a359217ac8b9142e000c6a6873d2c5a06ec3d280099566160c00441bb9172000424d86db05ea06ec6a746db942e22e46d184ff0006353430a816905ea000424d8d4f0352533469242f5942e000c45c8d4d0e7a58b46da88b91c22285c0018dc100021b6c36e963d1cbe139402082f5103a00c44158e2502ba34c245cc1bf16f2285c6d180030e4207040d684ff0c2a35440b488b925d9368e50b80030d9e2de428186151b0f05a4b2e4d518f8a1f2c30a8d4d02d21f3a5bcc82b142f0fa4b3441259b7a35446c38e29142e049244cc8990d862de2681c2f51b46037c6814d698b7e17146b44de19bc20002717d3c1279138a6000849b273920663098004878f44ac2f083c71032553a713d0f30a5909961ef82649853085c460426598521784a1c83c71032099270fce1f1c4321bc4358ade9c3f2b9c4368ad69c3b0f7c2f04e1b8d261a2ca534e0f8e8a1cf47074e1780ca018ca574e158e8a1cf42438e0facae1e9a690c5111a4115fe2bf87890af2512c3d34e0d8f3655926ffcd151bfd382e4378c529c0f0c3c79e4e038d4a36c43534dff8d4645d435345ff8bfe37fc77281e51f1937fe0e981d11d79316e4358c98880f0f1c203828c96872d0c436886f168d082e1058c5a9bfb13cc6f74df58f361e84a314df39e0a404a424d507109137be2a393889bdb4a0c3d34de189ca13b472e4ddb904205844384dd58ed6546a6e2c76d2b7136b6a9e8c3a96872d0c4358b4493ab13744ea4da98d4251443524d958f0e1e243524d7b90360f326bac2ff2bb60c126b9cf570d923cfa6b8c003105935b633886671911354e40694450bf5350e0018da894a71d0c5294a059a8628145ea4d4390da21bc5ec4d3999be199464d4d27a69e44bc86a8d21ab7a1eca502c86b17ad1c0e38193628693206c1a446b3a10e1acc50242fd85da0bf43ab411b86f6046a68bc02914da521a2f5c5eb1a2d336669c855d0ac23c92115c14908aa08aa389c2d504b5136e26d8cd90e25144ea9685130aa1341606682cd06511c4e80c815902ba3d2226bc6db09ad183e308860f00f51c463888712870f34147a883871eb11ace35986af203d346eae0913a8c971ddc3254a61a67a0aa43b88a6085c3095c3af82e0881f20242074d19856a20dca734a5790da317a4d4c86d0181208e302921d1352208a502d0890d8e4092230ca5708c1))) (q (q (ReplayFast.packedGroup 6 0x304a207c4691806103c5118c1308d2300c284960b17c511a65118c1312e22fdc32d95fb030e486c424863b17fe30242888beb18322f8a207cbf70c8616b42079637182a199c86488e0881f2fdc32185ad0cc2188c4b0896512aa238460a869b0d3a2ffc4f68beb081e11a460748e19446304c4d68bdd07fe11144708b96929f16b4284894e94472104ab38cb6935b288c59a8c03135a06449588cb6966b108459a92a518292cd64298b35196e45e45fb878f17c52cd6210919715fe112422f8b9696633fa42378fd0964b28645b449e9843e1a8c4f486a68cff52b428095bd048219fa582c6ed132a218256dd405000643f2559c39b26d92aa644b81c2953f05bca53810926de44b42f187d694ab151c52a4a8b8b1e0e7a53ec0030c29299e0a892d68a8702042a141f181aa07c2416c5790f891fc6406882d0fe22692530c501179d295e2ba922493c30424a5383bb076227842f186aa94ab4ef4711872f25bd29361578a308b9b1b2c83c438d92fe25844a68b05071a1732515ca2b0282354a162c2c5108d261e5348a9d157a445c56541f183e2261c9fb4a358a061b02514c6cb1f2d0be632f858305f128862ba92f2943328343e94a1790623402508c32b15162842189ca0318ba0c4c5fe4a11883a4a6a4f4c59b0ed61444385827f10a248ac34590ca925f47f4955871f2665234621783f325561c841f0871f14922342230d48b0cb2380a0fdc2b7088607ec88491ee832b0654230482988261114414467f88660d7ca56848912ee02bc9c4436f82922aa4ab189b10f8219fc59240bd93e20dbcb1995c30cda184c32d8641086e16ac4038853220221b463580bd1836465ca9392b308962c443518baf034e4cec224892e817b10dc8808c710da256745f1914d0fb21a0c1b489c1017a10d490a89e893e358cc52b49e9962223845d7467b84c2569c711874486df559c1b7963318ca21b4634436f98ce559c1b7442b8c8e19ea1b7c86b18d10b1e215935885170ad41b4841317a508ee38783572b4e114c85c93270516324c1638333169e128411d83e7239d098e1b7826293a731444368c54878f0f7c1e3499b90da2eb2308c80d24d21844519496d85822cd20fbc42f074d07b63c4858c82ff05fc0f681f692d310cc24746d98eda1b6249cca45231600a2497d0a1212a170c7b6492daae2089a48ecc81074b1cbc711915684c7098c1d247e5882620a2035c17d0fca0da420a884700d626bc39b956c8cef0d7cb3243db853619dc1ed48f5879a05dc5e748b981de47da454cff510423f72000c0011c1922960008df4913f00046ff4899800229822f5c0010bd5219e0008d0485fb000417e40bb800202ea16bc00105ad21860008d0890bf000496542c380020b0a0c0c001030121460008938904b000456d47f980022cc23ebc00114991ea600087a88fa70004a0946278002189a172c00105c91f460008d228f9f000465947cb8002330a045c00101150b8e00082e28f8b00043fc439580020e522cec0010b3919f6000867c8f7b000451a4757800244523a7c00114311d360008a9e8e8b0004aa1473d8002538a397c0012929024600080908e570004a2b41178002045a194c00106510ebe00083ae872f00041cb46ff80024d92089c00102251b9e00093148dbf000441246db8002374a086c0010219179e00085e68db3000488f46cf80021d5a355c0010fad1a363b1876116d5162e15b91ee8aff0a4c9d245518fb61f9465e452380021e243a187550a4514be01080270a3628f2291c57f0b15133e000921f2825131e7799011061e402215fc44708922ea20d8c76d057e06c2247c35f171511ce4368cf2881b3f1c7e585291d210eae7468f950a523e4a1d4cf7d0a523a2a18fd0f3000203b418f42ef97ae110c62941f782fe0bbc4f88d1d1ef507b60f189f083c307840f681ef03c607dc76641ed83c221447e881eb1de507861d481e103da3f120f0c1d703c23b4a1d4c85120610e9e1ef8b12871333d4a658cbe86ab1f045104305962a2cac59e9293168d023610a808c85f705641c440858086021217ac7d51b6d01ce321807285df075c17d42d38d5625b2143c53b091d09164cd94ac8377018426741b1907e1cba05ec72d0e5501ce3f4852e80e3038c6c9400d89d2131a004c7e90dcd001e14c892e800302f416981bb000e0024559807105a6000424d8472800f00240398071001a002455982d3000e000424d87d30db21b7c2c188671aae353c7999657036a274c6aa8bf90c8e2fca038c071036106ee0b98007285106c616980090002126c0d88d571a9e06bc0ce81b5048906c60048e7305a606ec0d8819b035e365c68f87cb001238fc00387a5215e384414780df050d06ee0048e73000235ac2e1815b05ea347c0038001001239cc276807303760bba17ac2d3033a06d417a82458012001c3d29657215e59ec154824485eb00243e742ef98be21bc63041bb8a5239ac3d290af2cf6384414782a901be00246f8803f1c220004018919124060b3c6e592df03750b4e03888990013002405ec0071c2d002639e87bd05a606fc42580bd0f4a0b4c0de8008817b0b4c0d980bc80131f4c3de87d100121f1416981a729d22e1432f40bd85a606fc05e42d38e7a1ef4169947b05ea0b4c00481b908fa0bbc6aa87d3074e001c3e2874510be32da17ac73d0f7a) (ReplayFast.packedGroup 6 0x64024804511a6214c4138e1e802b010c330801910a6098470f870b002a06440c3845b00061ce412c848f088e21ac56789fd080a26fc86893390cfa289a00ac01910a6098411b80150b36010c35281cf10d605e4330801913be29fc0c38219030a2ae457b8a4b0a16281c2c4891714bd005e4159106802b08dc0f8805f00ca169c2b88043002a1a6400b868b03321b64210883f04c200644298d6114c65764195836d0bce49b470f4043866e0efc12c839d0032214c0308049008a019430e88d30086471470f40438086011413082f8873b0efc19b839d04b10efe11b805f00ca1a2c1df85a6873b0064b198043008a214c17c91a10d490cde00c8043008a088c34c868f088209841938a7f15720ffc4b288a12aaa2a5a193c86b00310986456948484b30064436886b07a107c602f80650f12169a031c07f03e1006611b859300c6559c54e8e1f15be1f7c30587691896582cae18019157a29a43208acb01e71d744a7406381e609640319567046e58bc38a8593008e010c54e8ae714d21f8c56584a31e42419cb0292930f4a25ec836893b108a14c2031c25901e608dc02184a52ace2a7457386510e161c542cd883119ce2b2c541875b064e018c9ec8c3b0a0a1d5455e963b0cca375c4fb82611401018e3ad88310ca2010c0578a0100c62af43328dd713ee142c130c963082e459452782611905018e0578a0100c2017c021804500c601948c683bf2662502c0d4819d149e105c7d44327953a01245578d4d097e180c85442b9838a11bc0e5425980c2017c48740f3846e006c032930f046e164c030805f0086018c0328337153a0ae4573870b0e2a09645698acb089e0984a058a0b01e627ec334877d14d2166c61a8a828573196c2528abd14d21c543b490e5159610c4500875d216601ca12cc337149e2a74320881d046e018402f8047008a018c03288410e161c545698acb064e1d6c39d940b01e6187c334817d00d6197c1ce927d145e166c4b183f315061a946d289f91f0e3f747eb82b904b103ce54e823700be010c0228065157a19642d38a690ab2145c68884a31ac21a2c4c28aaf1a9a06dc3018fb71fd63c7c0798ea88e7708dc02f8043008a019411c873b157a061c32c82250d26169a39dc841153a08dc30f865f0b362a0c3328dd713ee258c20889f922d2320a391c4571bc5156e00c865e87a3277cb1989da866f1e340228063102908de11b958907a20cdc2ad8e210086012454195f70a2e468448686610e2a261a2adc86b07a30cdc11b83d114fe559c5ed83e90e462b9a1e8c047008a10dc8a687b90f820f4219bc2370ab6559c19b4589889211142c4455b8ab21da4b198c4b086e582c2ad8019229a22b44b3455b9bc61cea19bcc771c3d0c9e36886d3157d08de22b833710d6212c19b82370ee6282c2ad877314161c2c56988310e2a1ecc5298acb0eb60c9c50082b3139a29a43b5801b00ca2a7425a854d0cb22af4285914f2a3927366268a9c864f1db4193455b86be156c500484b9c420cda2adc46d067e0acc3b1878310621104030805f0092010c031806515ea112c22a8ad3149e502c3698417016e4984786855b1e1d1cee3b4801913990cde22b8337046e15640308049008a019439d8769189610dcb0580190c3a212c46989678d3e2a1c57d473b866e387a2c4ca4b089e277a19bc23708ae58cc57383370e761d2c3c58a07064e27f41598588864f1c541af8433189e0c044f583f30cee08e40db83268b1358cc19b878b140e1c2c56786d3088219c420289c3141e46cc38a8ac70ebe2ee494c89671556289c33e8ab8866f1c2cb198acf0da61104a5689fd066e281c1598671080a270c4e88a650b121dac9a44589888210144e188f124c211544ef423794b21624220823715fa1c2c53b8405137e459c539962f14a229aa52cc5892c66296402180492bee145c8d0845515f1296602180490f122964afb85172342243434b847500c2019432f86151589162611b80490086162425991a12bee145c3918a7b003227344c34a7b88ae387a391c04300921e2425988531c3e0124023806300ca006439187050f7257222c4ca7b0b1229fc3b48019139a21b454149cd80c601943c687228b132bfc53d42378092010c3308589046e273453d4aff90d22bf622b8a82939b21bc4368a7f150610dc68d42378cc208dc4e68a8314e721ac53f49cd8cc208dc4e68a8292ff299455c897f152d294632e865b14a225fc53940198862006400d910124361fd421f865d29652bee5418aaf153a29a460c8aca95f3197c193444f8086011411c844f030a088a57bc047008634d2537c433262d2736333866d0cea29cc53795fb13992a1e024804500c2019430e85f7008619c4855860995ee2a4c3048a8695ef182c3018aa695eb012402387852901288e59b865b168d27b633291a69023336440849c996362c3458b8d99163926b62178e1c92e331e466691f319b923861b4899890931fb4a86482f8d2654da1a8c2bb06a2497497791c28d3b23bc355457f8cd2400a234cafd15ee2bd457c8c1915f50c7605b878324c215fc18e440f935a2f745118c13081e2bfc2348c0917ee1a6c60a869d0cb619746018be302fa20bc22e89ed13922faa34eca23182625c48fa469b9446304c4b8869b1896300a34dc40f15fe26b45ee8447154a2fda234ca2323ce)) (q (ReplayFast.packedGroup 6 0x10cc1af88fd1a8a3f847ed83ad1dbe21147eb41f18292577a028c6e10c3e01440f886e1006a2fec00b80af057a2cac163c35f086608e426a42bd98620af492f8bba857b10541b48dc883e32fec91f861f04e632fc5bd8647070106c632480f28307002c9df405180a232fa039c2570eba01ca079c5cd0d6a445a035c6431315005e07980170ffa01ac65f864d07022dec0c18415247e30c20c1c64d07022dec219835f0eda1d743f58847136a26bc50790f7294a094420f830111fa57cc61882b101562eec1b492811a1e2cac65c82390e1a11fa035c0170dc2187c028c273087600d200bc05101e6005c16e86010c16180c63d8c6900d6170c0c1963318f9060e32187eb0eb60e043718b6b12ea249c8be89b308665424a8e884702f2316420a81b1183d01ae079880d002e190c3f5861f00d60b1c63e865f07022dac0c1841507c1060e3ad884713ee26d44d78c59141e45f43c4869903061b94863908f1cfa07c4128850505ca0bf415e9582858f10ec9ac82c716d6104447d8c1e80d758cc58a80f30c8631f43ad838100d62dac1f0d23f183d0b7602880170c8603cc3f5861f05ba31f432f838116d6190c2d686e110de31ec1af843308460944a52897512f60f848be8951045e4b1a211c43306be24f4a33867f0afa196a1f0c64312ea25ec8be887f2a3a1b3462c85931b890e069a9926685bb190c2d687eb0c3e20e43b4843b16d64a644ba897b12fa45f443f895111da547431186250b96316439b8505023a1e2436782dd0d9a164c529833f0d0209cc60f42dd82f210ec5b58769107208bc16e8099086e070a16ec2570ebe0b8416e8411067e070c41287a6802f03cc3348b15002e10ec5b580c1047211544bc8c1e802f19843348b150cc631a430f8c7d0cbe21bc63d823915420b4c001801680a316b407987eb0a12192488b86870d5e0142079cbfb07022f9c3708b750c92484435a80f287031ac45fd911717cd09ce2118381018221b41f0864508464404556865d0ed219ecace843b018258cc34d8c6b16662dfc6698bc304ae128c224933b26a2112c13990508c8b108c8808aad0cba1da433d80c12c66199c43686450f1e445c5e4844916711916060963316222ebc2248ad50f610f8606083e10876108cb19866722f21ff4322914d22021f0491a951f13522c9c6578bb716ee1b44a48878105662b344b189c3237e1ebc95b47dd8fbe1f843ee8bf4929f55ac08b81c6902730f46118c2d08ba31122b6c77b29da0ac42b647f5933624ea34bc697174a253cae38baa8d2f24ec34b886f17551a5e34b8ba30cc624ecb05843722022e745d09221174d1a5e4ad8bad1026253c5d5913b226a1da434b8ba5173e2e84b0595c9173a1fd422e8ba692b721b449d494f90de24ee5d48723175a24ec4358baa927758cc5d449398b561b4c4048c9686971ee41a549198f1e11145e44917857a3e3a487c3b30bc1234646885cda22e1ac4079443f8b9a406a21dc43b087e56741af929d2b8e570c8e39101121e1d2c15e867f121a235c6f285e72c2e23f2487c35f189e02ac0db84890bce140c4868d950f1256f4360490d8a0252b2469cc7b19be32f467589fb168923468808cea899f206c3eb443b887e213c880843b08aa133a456c14909ae5512086c10d025d189e07786268ffb1ff44f88c6110d61ff2450c5e7239d1ff6ab38c6288a31144b198ca92ace21b465644cf86be120424281b712ed1146450956719590f86228842126b221b465443c7865620fcaa592c108961ff41f082c9099e0f1a228ccab08a222b245ec78d14a51146655886b08a232b2456c86f195122864358caa909715f494b481986ca10c240ac4130709202e0869518802b00545154195802a06523fec01514211ef600a88d086df00541b7423b802a08ea308c0150c211ea600a896c8f2b005449c41b1802a06c2297c0150a5d049600a81248f1b005467c4773802a35023a6c01510311c4600a87108c1f0054307473b802a345a39cc01510150dc600a83708e6b0054ae946d9802a26aa32dc01518d9001600a80048c1300545a745e7802a2cba23fc01508fd162600a87a885eb005417a457d802a2b222b8c0150ff9091600a82448ab7005448c4521802a15f2287c0150e69129600a88bc891f005450e446f802a289222dc01512b5113e00a8794886300545194235802a08d21e8c0150f790efe00a874c873b005454d436d802a2a621aec01515210cde00a899c864f00545464309802a2a2217cc01515010b9e00a830884c3005453c4259802a29d211bc0150a41086600a919c83e30054538407b802a29b2032c01506b9018600a8a4880bf00545224049802a143a023c0151479011600a9128805300540144043802a01ea00dc01b0d920b9a00dca291f7100663c485170b21005600c8015008e01146a683e916dd006600c801b10da2a4a00dc019002a1824021801b0cda012455a886b15ae570c3b4865d0ab602f49088ac2809321b400c40438032214cae38e1e8037005400c886d154d005600a801910a6098470f880d2c261f5402480450bee011c4158d7a802b0c9c00a8261047208bc00c8853046e017c00d80651c3e010c30080610d160efc31785a7033a1c546d640618cc2006442982370b261a9445091a10d9a25744bf404384c2006442980431c3e20348f0404384c2) (q (ReplayFast.packedGroup 6 0x4dbc02b804d1c32002c67b86d70da60df40278de704fa237448183d9103a2a7c0a48612809f01342f08057009e36ac2698e41021206cc71e8cf7033636341e183c5048e38ac3eb82f903de06bc2f185bd1a1a222424a84911a6e38c469e8e2c80af013470c816919ee0a3c14a82991bce37341e2936f0a06218402185e321f9013e9b7804d1c3205a40058cf70dae1b4c1be804f11ba09f46f383c50fae178c1ea8a9f120e073c466823301ca015608d8614809f01341be8e1900165a62026ccf713c20ed41dc814926de23cc309400b8dae1b4c02a800b1b56055c0ae81511ab638646bb83b926de379c980804b8dae1b44026400b809e015436b86d3001638e40ad815502c2356c6bb8e19033604241dc83bb1b1a379c13e88df1ba2012a026c37d07360612025ccf7036606bc71e8d0d01020284a03851f0a5638b47198893072d002e026804b00aa1b5c36a86d300ae35dc0a78d5b0016379c13e88df0336081a005c0571aee054c70c814f1ab6013402586d70daa0ecc715819b035e363468681e7020e020400588b70276174498342079b1a041c43a808103ff06bc6864193833636320c2c25d1b99015e02780550dae1b4c02b81cf03fe081c1028d8d1c5634dc04181851bce09f42ca93f6830b015c1028d37041239040a481cf077238640ac8d5b036606bc71e8d0d194e22fc08dc4ff1c65015e026804b00aa1b5c36a86d3023634dc02b80ff022204246c68d5b0106056443a8e1911be0ee40a2c27d1bcd015e02b8055029a33dc36b86d50da64d5c992912d0ba2178c71887d7098a24c4471827d0309046e02b8055029a33dc36a86d301d605149ab9325225a17442f18e310fae131449888e3023606166f383b91c324dbc0ac8d5a828b015c02a814d0dae1b54369801d02860424065830b1ab615640ac8e190772379c13d88e51266130c5268e3082371b5c369827c818b0b647a240c3a22610741e3407b8b824bd2034c4470fc9014600b876b00d2166c02880af08660d7c6ba952c80a3005c034861f0dc2004403d960b0b360144321960905ba26d44d78a0f11d645f40628661018609fa062c5ad0c4a188c39b80c5093654bc04c811b02fa2c0c1708aea82370ac45f040c58b5a188c39386e116ea1b8a03dc50d0ed620fc3a289bd0d46214441f872b05960b2403d859b0ed64dcc26885f3233e54bc01481bd0356046a008c01700d2166c286876b0dc200440c280c52a5a4dcc40f95f7041a088421081930386546424140c58dc2005c0348011018a14342cd81450a924dcc40f95f7041a08842108185038e00140c994c2828b004400b80690b3614343b595492301031641f872b05920b2c0c2859b0f121dac34c807b103e1e549b9837b028a467c4f3952e80231b8400b80692c16166c3c4850d0ed60b1c125869909821e5c2c6881f0186554400894c5018a0ca4a9780af10ce093c2f588270ff50b1ead696088497005c03486e100a2190cb05859b0f121dac5ba824b182e30043ad8847136a26cc4d788eb129a45f4a7b806b09361cdca978099015e2d649a482de8497005c03486e100a2190cb058b750496315461c875b108e26d44d989af11d625348be94f700d6126c39b952f013202bc158c2e116c5092e00b80690dc20144b058b7505620b1c12542b186d2190c2d6875b108e26cc34195ad0eb6190c42389af22fa26cc4a689b511d616b437088350562184c59480110b8e198424d90c72a5e1cdc04c82e11726200c5be42b18e160e045be8849171d092e5ca82b5194900462cd87890a1a1dac2c6881f01860ca49b98011233e55240db86b280d3005cb0580510c861b845ba8017049601a45f78c9d24ce1d6c4238b71082a48fc6134069802e0144321806904961b845ba82e50eb6211c20882fd015e08e415842fd9a0e061417e42e580a2190c2d686e1002e305c4f68963141e0b1c94c8b94858f02bc16342b186be1352125c5ad135e45f412589ed1939092e4da8a0f04960ac45b880af294a094429242b1ac0226ba125c9af22fa54741c08bee80d3014432180690562092c5f78b21193a05f4613923f07022dc2125c2b100a2190c03481790c3e1bcc00b86d10a1646a44b1824b0eb627dc17283e1168621bc5d8817d247e314a1f0c2fd060315f44b442fda582341a125c96312c225944db86e116ea253455d824b182d0b961678419142e341c8c38b9a857b326c4378c9c8563582c00b406980a2005c15e960b0dc22dd430f86f324fa25844a68abb12ca26dc4b1876b0da20ac45818c1717de1d6c423850b05ca19ec0348a1717350b96516960917c2497c2128b9a8563187c379927d12c625844b289b70dc22dd44a68abb0da2092c3ad884724ce105403496091616309cb1d925f10de0ac43f9893a80d3187c35286f30ed648fc33d8aeb16e248145a68069016e1b2c79681a11de5092e30f86a50de61dac41a8c9d0a16092c20882e5247e2e548b28bd90f16143c91a42e5968e2b9416e8c5524be10945ec424b8a162d1c41a824b05ba3154b1d836905622f4a125c6e1247e10845ca82fd209e4594125923517b10af630f86a50de6014400b86e1057a187c37986a51fee197417242fdacaa305a172c61f0de649f44b289b70d4a0b947f0842105b90b96208919b2c110b76b048a1f182e31545a3828b17290af60578e952c76) (ReplayFast.packedGroup 6 0x28648d8925000e35dc01e800b0da613d4558828f00b6039c6fd8cff054a379c5a98dcc80db05cc49288e3123e24a436980f909fe329c2e8848b1c622f3c03640858da613b427584e51c7238cc718817301f22984036d40d1bce36846e64055923622bc0038d7700aa4bd46ad4055923e00c4026c0071aee00f436b86d5035e066c6868d8d0102041c439403f800e35dc01e86d70daa080c1068d8d1a6e041c01f40418d72390201fc08310e5001e0038e390082379c074816700aa38b401f828f052637ec10c8237009900fe0428d5b005a015471680e902ce01046f3803f000e38e400586d70daa1b4c13e88e511ba238c49980a1054e04246fd806d1c6613bc98d88871a1a034c07280db09e236ac69b8e31040a4bbc2ac84c280db13e407d806c821303a405082a70dae1b4c0208de704fa237446480851ab600b402a8e2d076a38ac01f80071c72002ca3e8e3309f211ac0368dab01ea03bc6868d3703be291a050c6d70da601046f3827d11be235402a8e2d01d2059c0038e390da237344f782cf014213bc7198237055e37ec19c82d51a19028636b86d30082379c13e80e9010a238c6ad802d00aa38b40b3803f0016221c069855a810b03a40208de70dae1b4c368810926de4c4c1be8dcd05224c0a02ac0e90082379c02a8d5b0212021414893131b9901560038e3909da03a41da8e2b0082379c00586d70da6170c02a89251236238c457827d05020a4c18583171bf634dc0768279014103a60208de7000e38e436b86d31c320a5413e88df124203a46ad811b1c5a049e2768054823738640208de7052a1b5c369827d11be23540748d5b0206373458984fd0dda51c401384b482071b5c368838b04b903a670c80411bce0a5467b80851c5a4dbc064c4fd0bc22c1415486ed101e50aa042c6d70da601046f3827d11be248446e803f000e38e400586d50da200c42768879095216fc71e81b3037a36ac06e8d0c80ab1b5436885c3095101061dc8e19078a0f0467b86d70da201540a783c5078233dc3df80e9023602146fd805505460ee470c80071c72002c02084e9020638cc07380c91c5a124498885e11b9a4dbc0178d5b07164dea081c0071c7213a4020800b0a0211ac6d580e3019238b4a6b84912622147c2a28dcd13023432074c0851bf6015415183b91c32001c71c800b0daa1b4c2e885f11c62010427484c5126224a4485911906fa4dbc6ad802d0ad251f46d58e330a0211aa042c103028e05240a082371c66049c2f885b51c6203a406d80e11a6e02146864127820601541dc8e19078a0f0467b86d70da2133c09386aa820701541dc8e19078a0f0467b86d70da2040c0a7c6ab0fae049e477936f1b9a356c1c5825d11aa241431b4103878a0f0467b87bf022a040c074811b9c6213dc47b4103878a33dc0818e3301ca036c6d58d37040a1f3a081c0d3054614042358a611b5604f406e80d71a1a34dc19193bc81d3001c71c84e9008201541dc8e19001633dc36b86d1019238b43e585e11b9a4dbc0178d5b110a0e2c68540c9800e38e4274804100161b5436986d100624f4c02d89091266246c26284a90c0a170c1ec8d5b06fa4dba02ac2a3077238641e080071c7233dc0a78299053604546e68dfb048e0c9407480c91a7e09bc0b1871700a903a60038e390bde050472082370d5e38ca064c2e3066e125a02ac2370086013671980f70d8e36aa003c169009a001c02a8de707723864589814f05320a6c2f18dcd1bf6140c5e783ad26da091c30c834f0e124d8a02ac00719ee0a5414880551c32373440d85e30bda0ec43a785030729015614a93071c31001e0268d5b005a05a400586d70da6001c6f3803f04fa23740648dab01d2015469b80d7261621e202ac0e9019236ac36b86d3000e379c13e88dd11be00fc0268d5b005a05a436a940f1b1a040c43a80811a1a046c10e8e410d6e015208dd40f1b56356c0168169001652f401281c727fa38b41818e3301ca13ac43c40e981921b5c36980071bce09f44728933009a1b542e885e9029217b47208e312836132471985590ac634dc97788b90385032636b86d3000e379c13e88e5126633dc36a80c90ba217a40a485ed1c8238c4a0d84c90a0638cc2ac85630f8a34da064c6d70da6001c6f3827d11be34b401f804d1ab600b40b48cf70daa025c6c6810310ea01f404180811a6e34340758205019206dca5e8e3d023600941bb85c51c5a13eca6c861901d20cc41f54007809a356c1dc83c1078a386458981271b56054c04b8d8d020600b467b86d70daa05543df87cf040a001c69b8dcd0076020c9b6829d10e60b3c1738891102e34320aaccf70dbe184a0a9c3c10bc605a467b86df2851049e1e18e2b009a0ee45898e191ab605a40ad81271c5a13ec0a985e91c82078c52188cd120e18dcaf68dcc82a705a40ae81530c31049e0b48127077238641e18e2b009a356c2e28e3d02ae05540aec1cf03aa4a9c6c6415b81ca038c7198dfb053e123a0abc04d1ab600b40058cf70bd205242f68e411c62078c02084e5119e039406e80d71c66343452a8d36824f0ee470c804d078a0f046ad8cf7024e0e2c6e6869d02d21efc2f187d3039e05562818bcf0c32034c0a9c81d1a65053e67b82950532379c6e683c1078a1a7209dc6cb1c65046e005930c81434c346c640578526013e22d8dfa809b))))) (q (q (q (ReplayFast.packedGroup 6 0x15642bb8d3701aa01fc0f98054804300c471680571b3e008402b80311c5a50dc16780f5007e356c0038d7719ee097c6e6804111b222ac090838b1c3205d42274041807e356c36b86d113de4cac6f38a371c3100fe0188e2d00ae13e436b86d1007e05bc04f80411a1a151407a8085008637349f982cf04b64bfc0364041807e05bc02b8041046e37ea020c09f007e05bc0188e2d00ae13e436b86d10096228c020804300da0aa446f8dcd11aa1c4a025c04f00a6027c0188e2d007e015c27c80071aee238c03680f91b56013402588c90555010601f805701f236ac0208e31009a03bc69b80311c5a33dca0a80b90ac60c441878e411c56379c28c83e50bbe0ef436f404b80ae00c471684f9013e00fc471806d01de34dc03f88db0056001c6bb803d19ee1b5c36a887301fe530c02580c8809f027c01f80311c5a015c27c86d50da6013c49488dd00da03e46d580411c62016c262404f813e00fc01580071aee00f4005887901ba037c0278daa813f00c4716803f02de015c147848f1bf60a6c14b8e191b9a1bb43ba403f80ae00c471680071aee38e401780a31a1a027c71e93d11c6213a401f81b3126636ac45d839f01cd028e0178057006238b40038d7728c206bc0d18e311b5636342748a8b007d027e35e8dab032600bc01580311c5a015c27c80071aee00f467b86d70daa041c04088751166173c0e781e903ca39044168d36805f174402b80311c5a001c6bb85d30baa390452b8e30805700c47168057005e37340158d0d0a8a4b82042c0f509f205bc50d804280b7174428c405780ae04ec6d54057806238b402d8e3909f638cc0038d77007a002c36b86d502e602146c68107013e343401580e1010221d4439889100ae34dc0758043051e2214273941d099a38c202bc0071aee041c0f280568107001c6bb803d00161b5c083802d0daa060c0418d370246229c494807d0da6067c9ee81cf1c8255a4a1780a18ab21324718409f806238b402d8e39036e38f427d8085013e3524a919237270218f42c1409f806238b402d8e39036e38f427d80f1010a05cc369854b194e18746d889cb0e220d1a042c1a11c661afc71e405b8d8a38ca02bc0db006238b40038d77007a002c36b86d510ea015445985590abe04d471885d12449015636b86d523fd00fe36a86d30baa1312018c6d50da200fc02b8e3909da049c2538d5b0146015c71c86d10daa00fc27684a90b7e38f40938d5b000e35dc36981a71b1a041c0d98dab009a01540188e3080ab4fbc2c780548063016c01f80571c72049c6ad86d50da213b4253851f095216fc71e81b31b5601340038d77034e36340838031007a002c36b842709e637f469b85a71a1a362404180fb10ea21cc6fd889d110a224404f83410171016e01f80571c72049c6ad86d50da213b4253851f095216fc71e81b31b5601340038d77034e363408386d30ab2003471884270aea34dc72085d325c5015e01f86d50da2015c6ad805b1c6613fc0508dab02e603e404284a70952147c2e2861d0c2a38f49ac81a10db9021602d8e3309fe02846d5817301f2010c14780571ab613940428e3111be1e34a0688d51c32040c6e640a180b638cc050804d800e01346bb40a180b638cc27f80a11c3205d435440a180ae356c0038d7701420bc471e40a18142343405d851f00b638cc29e80dd00ae356c0038d770202002c67b9137014a0df41c582cf1b9a1e6444c40bb81ba016c71980071aee015c6ad8101006202ec2728e31084e34dca168db88143016c71984ff0062002c0d585471bde36342ac80a101761394718842702be34da05dc0071aee00f40058ca30f4a37ea050c78919ee038c06b8dfb1a6e1e8c2b980ba80b7015c6ad803f0daa1b442758c21094e17142948e3d1a1a06dc3658daa80af05bc01f80310daa1b442818057094e12a40508e33046e37ec0728e1901d236ac07c805a81d30a6c0038d7701c6193ca018e3d01cf069c6c640e5814238cc415834481431b4436a803f00ae028425340a39c66028629485271a1a06f471e405b8862187202bc16f0dae1b4402c84eb09ca38cc71882371bf601046d5808501f2237ca0688d51b9a096c16a81fe809b07440ec81dd1b1a34dca398e40808305bc3808040807f00c40038d77124a247c471889b007e36ac02684e300b213b427584e51c7238cc71880571bf6016c6ad806d01de03d469b8d0d03b202e4a0a830b061e15646f39475004e1c0a02dc8b1000e35dc01e86d70daa040402d8873039e076403e84a11a6d01b636b86d302de2f3c0a24057809a13ac3d28e32809b00fc6d5891f1162246c01880071aee015c0368d5b0146013405040a38062246c01f8dab00ae24844658007055635da050ca671b1901b6018891b007e36ac02b891f1162016e00393c51aed015e0038d77007a002c0e881d903b6363469b8e2b042a37ec071805b05360a4c70c83b31bcd01562ea848a809b03740d18d0c807f247c0188055007e38e42e1804d1ab500fe49288e3010a248c44a891b123e00c40038d77007a002c36b86d500da38cc01f80d301ee03ac078805b1bf634dc686805705360a5c051807f1bce38646e682cf10e62acc0808d5a807f01b47198173124a238c042891f125200c40038d770daa1b4c0508e31076e122c2618e410ba215642af803f0d4e34dc95e910b0c25) (ReplayFast.packedGroup 6 0xf6c47c40bb87d200542be8488817332347c540b1a0ca41ac1878f1c802b1c8c00a40a5884201f2051cb0310d62c02050c5c9255901660578058813f0324589405f9006017a02dc58500b5002e3a1800a811b02348fc4089894a102a042c7dd132d02068cb80c280fb120401e848280f720242ee406d9b5a375202fc7df1045016e07687d08097017c342403f8642366a015c1c31ac2073200ac21f06c60d5c1b2880f007e012c02d860f0f7e1f04218871f002a0fb40a082ad005617e42bd80008097012c01e836506be0d5c1f4880f007e11b422a806d0e2a212c10f963308621e94413816f00f62a8c4a789e926be2654915407b8f42203c10f807b079a0dd40408001113e01f2040c2cd011222940e1407d86ea0ddc024865f0c660bd203dc70b043e0ef49b186df004e008c12685bd0c620002025c03d06ae0fa401f846d08aa01b45b7870b220e1e849b1824d009501b601f8455101e087c50c836506be11b41f4803d00da0014883879b0f421b0435189e90c5e022c554406d807e1154407821f14320d941af846d00da0fa49b78363103a00f40b48211091e52f455481c7003a02c44f48659165a2d6c645843f05f6321c7a6406d8e2a203c10f832b0c222c9201fc3e9007a203c1b1835706ca10c43d287a10e163014506814102d204f401f93631aba012a02bcced00a23382025c89f0d8101063b5854c807b11d423e803d00964d6c0b28818807b00f423d806d0082118c165835708ea03dc02b9263255e1e1c432945106f208fcaeb818900c21a84014859f09961dca036c03d00ab21341394041807a0d8c23d847d08ea020403d919b06e6073c0b2921f079201843869576807b01b423d807d109e06cc1af910123561da48a6847529320d5c23e833f010a00f44368055008230340288c4b180d01564279499108208e4ae3804d088631240288c40809b288c0288b3c807b11ec03e884f03660d7c8808475293221041b1835708fa015411c803d057e111402640858d2e02142078bd716922f241a5841304ae523c42d82bf209e0824576408590da2f345cd8681169901f61ab808500fa559c5024085aace020611c8b4280fb0d7c036847b08fa11d419f807d2ace32dc5d8807f06d20acc20984432bfa41c448991b511d623c44dc926101060214040886b19aa1d8c1ee82df0c82194c04c94d518f5020603f8443196e2ec420983692bfa46d44e38cf50cea1e0404095010d163332041c2bd10da316a03ed56708ea11ec036835f0106073c1b1847d196e2ec403f84430826027c03e86a310363644020816b0366018483f859f0d7e41ea04fc1cf0cea19a4ae7886f19c10216410845b20f9020e0e78da910ca1bcc040ccb7176201f403fc9d310d6382a03ec44308264202036c06d08f611d41af835704c901b623e847b13c608e411f80f708ea44b470e959719fe0d5c036407b86f2117c203406d8e1a08f202dc60f2c6901663bb8049185e48ca02bd24d04064aba02acd850fde0104207405388e633ba027cbdf10d62f82026cb072c662c22025c45b06a901061c38a12807f1ee46e3403d85de2d12018c0af05fe0c1c3fb84f900c900be4068d70805709343814021a94e133c9b7400d801a0ba4373400d85521bb4a2e931080171d2c176808a800f015c01f8d5b004238e4017800d009a36ac0188e3d0b82001c686819d01063632003c0211c7200fc6ad80311c7a170402b800d009a36ac07c804b005e001c6bb8101005600f400586d70daa1b4c03d8183114e01f403f89291a6e128405080ca8063015c0188e2d09f200340268dab0a8203e42d38559004238e401780071aee00fc6ad8101005600f436b86d50da606dc68680411c6213244958875010206846c6404180ae15d40208e408097073c006c0071aee00fc6ad8101004238e401785cf116600c471680570da6012c2ac800d1c6215d4720804128c23432025c6d50dae001c6bb803f1ab60404015803d10ea34b40108e39006238b402b84f91996343403d807f1c7a34dc2a09458804300fc02b804b00a6013c69b8021006238b451d898e8097014c0278d37009638c40108d0d006238b402b84f9000e35dc0058cf7280208043e285411b1a083471e85431c81014e02b804f1a6e03bc0258e31004234340038d77007e356c080802b006238b427c803d0dae1b5436985590af239042eb84c9125624c4499887511c622ec040899f196a36340e781f51b56360c715817306160cbc02196191bcd013e0258e31004234340038d77007e356c080802b00ae00c4716803d0dae1b5436980d500fe21ec43a88e31256013c2ac80550986013402c8dab04fa05cc07c8b231bcd013e36a86d7000e35dc01f8d5b020200ac01e80211a1a01fc43a88b3278a015c0038d77005600fc6ad81010042343401e86d50dae01fc43b8895009a36ac51c94008097008468680071aee00fc6ad81010056015c0188e2d007a1b5c36a848d0bca390402094110ba2012c69b807f03e6474a025c04f006238b424680211a1a015c2f28e41008250442e893d11c7a001c6bb80ef291a147c02581cf03d222e46c6404f8042343402b80311c5a12342f28e41008233dc06980df01aa52346fd8d370a764f5c37f404b807e356c0038d77133e22cc3568dd11b5650741008d8c8083001c6bb803f1ab604040158057007a)) (q (ReplayFast.packedGroup 6 0x103c078845119a62b045bf40f1886e45343dc91012b86190421d96332b3a103c33280fb16ee32bc0788b272a7200448b487e5088a2eda07dc597229a1f643dc91012c665674207951d08ba258c31480f1056a104c59c80072a72274446840f7886e440421d960b01de20dcb198c6b0ffa2d9c62b850b2a3a03c46388963162245948b48bae81e358ccace840f01e2582c07ac7fd051631aa078d6332b3a103c20982b506d2147c28388830066114421b8ac12202334a077c2732c66582c21b8c1b2202204a074c33314c22e22073cf2b0d763cb2072c247053a08f4383826e81c735b469c40e19a4218fa06ec3f107de010a06dc1a70009035e5f88efb061a3c0a06ac5ab0aca12fc301912681a715842ae8f1481932f6405b8c9c8187206c96483ca81770ccca3c8334817305b4a6d40a3976232dc209807e8127593cb2c8c7c80e305bc281806080df1dac289406d802a121a027c01718e900fe8138d2f1f5900ce8d691bb2501009615a84170cd205f4882842b080625943d589b707b9006e26c87048033249c94c400f801615f46ce400b801e212cb199567007e1ef4027830101760324051870b0822087c38a801507d22074390933d0afa121c00d879f0f32002c00c86270cc200cc09883c326de136c01281ad03821d44036817b00de14fc2c093211ae6381c757406f8d92074c7808ef91d0e3c1c16a83da80db110c29c8915118e07f40fc86c91fb20c3c7ea4025807e1ef4390870b0602212cb1980bb0afa006c3cf800b07d2559c064801900664dbc00a8487078604c4330944506aa003c051804f08861044012843107da1a9c35185170c7a05e429c8915118e07f40fc86c90d8641a4187906e804b198422187bd002a58cc02e802502f214e448a88c703fa02dc5f48b5113262fb2019cb6f051a009c1268a211aa6227a00dc01507d200fc42596330f7a02ec2be84870e42003cab3804f0192028c3858411043e1c5440e80330006002c089801b0eb21dac03682d31afe05e429c91b51372271c99d809300de1f8c0388cc9086901be03790a481271b2c35f903300df0b14662406d8e8e06b40df952311f217fc392883b130a0a6c36584eb19b62b42019cac5182206b40df820b09b612f4a7d900d07ad006e00a83e9017615f4243800f0192087c40e801b294e044c26d8ac5182212f40d683d70416241469694fa80371dac3ac803f0602212cb1987bd017603249de801507d215f42438715267a1c7c3909567001e028c02784430e161044407801b08624f849078b6f079a05bc1b382b92bfa190448991b5141e26e41628be5181658145fc401b80de006c0d68adb1589006e30a8ac51822006c10581bf03a2041c25e853f2641003e385800f007e0c0442596330176032438a956700662e040368c4716c20c5458488050cea569495b406d8822268448891b5138e01b46728b3b0cea1012036c06d100a101434186611c0a19d433885a92abe145c58f406dab422e32019cb4718aa33b45ca84432b41003e01f87150602212c064809310d61f9c38a830101fa212c3de80bb0822559c01a8651108e26d4475803318922d8c028855305660b84620849b0132003a019c715060203f432887bd0192559c019844315d601b459e409381fa1ef4ab3807110d600d4049803308862ef4575409398922d8c32a8c1e80e3194432987fc807f0c04385884b0f7a00fc38a95672c6603240388bcb17a22f645a58aef0ef2201433a8b812b4a2172038c7152ace01c44358bcc80e31ef401f956710d62d34036c7152ace212c01a8651070100feab39633173221ac5cd4025aace1a9400a82b9287e03d43d9401987d2002c38f94450176005400c8d430fe226940a08a3100ba155c249955f1b762a8200cc3e900161c7ca2283010f7a1c5413a8015090e02ec42596330192559c40e830b00da01bc02e8019007e01c40a58025154212d42ab865e80e30fa438f83010f7a1c5413a8015090e110442596330192559c40e830b16de0a3400f802301a204bc038403fa54e34a41468b6e80330064185957f01a24d7c22084110c7206fc03883c3029603fc01f8af116320c1201fc093140600fc06d409388d200fc29f858126423d32036c3e90e3e511400a80bb0192087c185843101ae0064036948b2c8230ccaaf406d829a0fa400a8487017658cc3de80c92ace2cb455081bf0382197c0bb87510a3e0f0c03680a3007e131a036ca03062600fe3648a40803306b4550400b86021ef438a827507d202ec425963301921044407821f2ace0c2c30085030006034c06a806f029a05bc06b800b035206b405c82f709ba024c1e6828d1a5201b400c85a7007e2c3c1828469192a2bc43658a028127087c1ba837706ba0be4049809500ce0efc37385831022366c4e440b9843e1a8c44f8635031e519436f400b8616087c05d884b2c661ef418080c901ae0fa400a84870a06000c069844108221c54ab3881d00e2198435186a7113e27a42ac8a53001612dc26f82b90c5a1b7c1de80db0f862d943a885ff11f226140618d3109ca33f433c8fc9067602e206dc30510d633245848385160101c63108071165a14bca4584dd161e00645788469168e2c2c346803281af033c3c486da80e318840518a0318ba362c09b8fa500e23e8206ac50314f9034e0b486148193005416840c38bfe) (q (ReplayFast.packedGroup 6 0x3eec11c86c91f31001634a868f0009014e29681a91e15001e00380528147001c05140c9800e032202bc00700ad01fe003807e8057001c0154083800e020a108c00712e108360038d6e8413001c4454207800e0e22101c00707e908060038b4283ff001c46141f9800e28120fac007196d07ce003838283e3001c65841ed800e2dca0f4c007176107960038b8083c7001c62141dd800e1f8a0ebc00710f9024e0038092838f001c6b041bd800e2d7a0dbc0072c1106c600382f28343001ca4d419f800e160a0c9c00725b506260038e04830b001c7094183800e358a0bdc0071c0105de0038c8482e7001c572416f800e33b20b5c00715c1059e0038bc482c7001c5e84161800e30920afc00719d105760038b9082b7001c63c4157800e32620aac0071999054e0038c50829f001c66e414d800e30fa0a2c007198104f60038cbe8277001c5a34137800e2f5209ac00719e9049e0038bb28247001c5ec4121800e334208fc00718a9046e0038cf2822f001c64e4113800e31f2087c007172904260038ce0820f001c60b4103800e197a080c007169503f60038bca81f7001c3fd40f986ea557cabf82f90c660c9a07ac0f501f2424c2e08f6681f3170c2df8f6a81eb043c84f40bb800e219407a81e102fe073c8cd957b00fa0fa407c93bd0176028a07cc1c302c60f7c07c40bb85760d3405d83b91a5503d607a80fb03c607bc7e140fba03a075c7ef40f581ea420207cd133038503d67f081d5204903ce2cf81ec80e710b41d380730e9610b41cd8677035e00f4abe4073885a099c1d380f302d601cca5640f386be0f7cb32400b87c6002c07983a1125d03ce1f184390bc103c61ba94fe81b7001c33a866f19a103560d9819b0c79034e335880901a902763aa87490a3a146ca5a835d083616ec355409b967e58a4818407b89ba51b201cc98901a63c5c2b19096806b16b42bf8034802319ac64f400b88722c4a004d56700220024437886b056e0c2c420800b1686337cae784430c8e37e48208b931086036ca41836d11a50046435800910de0c2c0058cdf197a16b42a8864708aa0fe4418884104725634ac58cb7002258245d8836919d6499c4d989af22fa43dca8e9573193605e4019838329be1c1c67840098012559c077886f10d60c2c005803918f61154437886b108219641ce82392b1a20bc8c691732a6e2ec465b8c9b070616a43ea87c72b3e1984309926700f62b14678870f0c1100e600484550616002cab380ef10de21ac15b83f910821d8411c958d2b1632dc65d960917620da442389b311fe026c1e9809d00721c1c675409d830e21bc4358831108233c44d88383109221f204dc76110de21ac420958d1976211c4d988ff129a26d447589af196e061c11c8ad915ba1154185883100fa121c19f82db05be094c12a809b013a03c465e80f30706184c8bb856b09b6047c24e40f38d1e22b44d840f1830e073c08e81bf072218ec6998c9b1b7e564a004d56701de21bc435830b1082002c5a180f10cfa03cc63d884107060dac1ef886f10d607dc2178cbd0aa22ca408e85e10b5645dc128894d001226cc67583dd269a2e4a079c8412ace0c2c43580ef00162d0c078867d0cb20e74217861316522ec420b908a81e3110c437886b056e210465b8cbb06d22824116876101e22e4a077c8410ca203ba078c39d18f503be007956710f9036e437886b056e0c2c420800b196e2824329864718f60e7466f40d78da6596a060c6d30ef22b32034c68900d1011e011801d022e011a05ec447213102c65308332810b0f7c2b740738a0203e4021405190361d5a027c2890035013606b80b0806f529c1d34017834a036a003c01710da001a01ac94929dd006615a86d1106600644464007aace005cace92cd009e0304420843b086e571cae1914d22021ee43e0803500e601446248cd7181a0ad414583690826013400394890472115401b8179090a331c29081490bfa00cc38693d50445014602884a3180e31041b4841312020f4cad0844100f901ce31480511705015607c86e70a2e56f2027d5672c162d54b0595c72ace1b84637959d009d00ce22a823903e1005eb19960b087610dc88095c701de0154ace840f01e245343dc933b01f600cc2098b6716ee18a450a838d0cce005a019d6332c1610ec21b91012b8e03bcace840f00aa03c4039933b01f60da44418085195e1ff45bb8509056a095c0198ffd164e1ae4364904f11ce4132042c4372c66582c21d91012b8e03bcace840f00aa03c499d80fb229a1ee404280bd18e218a41458b392a7245a448c8cea817b10dcb19914d0f7201cc441843b01e62d9c07a825716223ff4a9c86b918f6413c34c80bc81f711446358b7f0cae334a07bc7e901e50156ae1963301de10dc21d81b301ee01545bb8413074e103a02ad6332c1610ec21b91012b8e03bcae181b3047203dc07d805501fa103c574841316ce2dfc334838c81fb570c0d981f681f718a420981f7081d03de11c803d2b8e582cb19888301de10dc880843b2b3a01cc20784290f1a164c03e844101ee03ec3148cd305162ce207dc3fd2b422d9a07bccaf2b422dda078d1ab26ba1222077d63300aa30b421b9101188a1fa4b058c1b2b8e06c461e4073ab8e58ccace840f01de10ec21b910101ee03c46448c7f16da01cc64740f1886e440421d96332b3a) (ReplayFast.packedGroup 6 0xd9439c413b818a11b42388b12822300d422b801508da00f43a6403588ae00541ab81f9018a020401a807f03ae190c0048455022219f411b403588ae00541ab81f9018a020403f81d7001200d422a811190da115c0628081002a01fc22080ed0cfa2a940a74035802a115c1ab81f9018a11b4040807f0012075c23881350fbe182c22a8b130cfa08dc01a80ec818b115406240f982be21b40b74013802607e2062c0c506ae005422b81f90012112c03f40c588da11c401e8253007a11b422b80ed002a03141af80f90222112c0518675211a1b24812411186be031422b846d08e200f408840f986be031422b846d08e200f407c8111889606dc8838e5a81f319841af8357002a03b422b8441067e112c07c886d02ba054c05a82b3102a201c09d815481f31fd408095a1267203f48da8707138e10140b140c5802a03b422b835f01f2103c062845706ae07e41af81e905660cfc088844b027707e4220807f0012268409a89130cea1e041c288f1063220149308277000e45bc0ab411183f207cc337844b00fe00243c8813481f30054076846d08e200f412980f908ae0d7c220886f10da07a4225807f2b4205bc3098457067e0d5c0fc835f03d20acc2209339122623c4930808308da00f438381d7000e0a2c3be81090636435434585170166062c6d79325087903e622b801506be031622580a2816b031405a40f58a9e37cc758838b170e076477a40ed88ae005410040d795d6307409d40c5848e103a05ac1bd081d02560d5952d0205009e013807c811b0234224844710a6003c0fc91b100fd0236429806d801e080202dc7931659014e3d487cc805f03ac0a19356804f000c243401182de043c0838113022e2b0409e4003807a11b423b806d005e108404680112ace000c23b846d007a0cfc20880c306be0d5c1b1842f03f2110c15b81f51342244c47580270ece00240b78e09021d009e0fc8443056e0cfc20881f51342244c478926101061e2402d81cf004e338c44f86cf0e561a2c0298093041a40ba013c1f908861044013901504863ffc77480b5012a14b47c881a5079e03145718ab6812b0adc2218661026202540bc95b7080102562218fc502fa07d40048ae31c360422013c1cf00a61a2c44f8ca1012a4f9ca53814b00ee009c5948086804f06a40d6818f29aa0b3401384b101ea075a04ac52d035a1b0c29940538f12073c20886a3012a14b402981ad0a6653540494095839e17a42c486c9010d016e0e7883d1a2a34ec6d986a503b2074c6bc8d8f0be606b44ee80931c9500be00881cf2ace000c23b846d007a025402d883d005e1a94061857906ae07e42218d5e812b10bc219808d0022559c11580c306ae1d9c0fc84430012043c08395a102dd00be3dd802f1a29023604a808c8187108403f409590da025202dc05b063d025623b846d007a01b404a886b0022111cab380030cc210441ab81f9085e103c1c288052b42001c383815e812b21ac00a835f02b90046ab3801504020254046801106ae0d7c00a80030cc211dc236833f082221ac0ae8137085e11143c0840f26720e14489880711e205541258318812b21b4008408d88420054035d56700fd00460088357002a559c0fc84210027002403f401186ae0d7c00a9567000611dc236833f082204ec09a810f0246108421782b301ae004c09a81f31006047c08383690fc220dc0878661027a16ac04a816f0e0e046c36994df002226644b0808312a61a4c2ed8109026201ac1a587270119004e08f8837020e0d7c087835702460acc1b18015067e1a64347808302121e0c285801302de1c1c06140d78c1604f2061c81b178102563688e0911da1eda046c5b110121b4c32187ed1092035c4b988e90226252416d8771253e53da001c8c5000501be309809a800700f400187a50d81000e00180150c2501462cf8a348007014423b846d007a000c55086c1012a01840a080c28007023400a800308da00f4a14816902fe0802001c05108da00f400181ad0382089c114813f01da00541ab8061012a1b048a1806f1b7502562d18dba800700f4550800308da00f40468227027e50a2046c05108ee11b401e801506be02340d6809511820694210842f1a5251fc10081f51b361b0c4c1409586ae0d8c01e954509ae0d22046c051041e0d941ab82790222005401e8421035a066455080950bda05a49e1843d0425014604685b308ee11b41a580f900a102360f0881b028205240a3822b08ee11b401e8dd90a3a145c28d8633011a00a45508283264a123c10941e1829216cc115846d007a18fc86a851d22be0784100422b88ee11b401e806c84270c84140420f841e084c01e822a85032044041427f90da220a13ecbb515e509ee52d94730ea104eeab3813a84eb440c4874273a4b224d429a426f8bce121a00bc19b002d097e11f82410085097601e86c084b7096491e425786c22d7212ac1910205094e03e848908ae00540fa40cba832032a127c03d1c4d0936229891c80e701cc4f2424b84ee119a0a2c6670cda0512123c4190826054a0aac155048e333a0aac24b186e4a345df800902a9092e12389a3199d091e435815480031d0c3a0873f00024c9a11eccdf10de042211bc42f010231040428bc700120422119c37308110096323802484431cd41af8a62843f146400b42198a0605d402142158292)))) (q (q (ReplayFast.packedGroup 6 0xb2010c02702ca025c9ab8115007614dc03e80eb01960084b20830b036a06e4007807d0006018406183f7009a0234049823d02fa3fda026d06b214241cc75380df1bb500ee13e964100b500b604b94a700c2022c026809102b200b404a803b03d641ac85080d90536208489c860702a902560dc80e6809b02541da83bb10c6013204ac537007a025c7ed8fdd294e3ce40ac8edf01b205940a580ff045e22d47f08b3111520c44438404d807a0ed41dc8333009a0fa40fc40919eda3ce40f58eb481173c2483981eb1fb9022637780fa80f7055c92c815a80ef1154abd40718eaa03cc03d406d8cd20422022c00508a60112030d56700d9011e2c88d830b0d011615d883d0e5e1e2c8e187f90eda4bbc4ec809d11ae560a01cc7db0fce103a01ac19b043d0036143800c806310cc018402f88ca0dba010c205005d007641e8046802b1d4c291400980fa00242444005aace0084002835f002a0d94004803d0006009c01c8035003a2b1455080dd0b3605c4130813e806b00e4004803d0006559c010800506ae0d8c1b280350cb2009c36086a5041a0f9c518855b2bee4ef4a974039800603b201ac5a301410086ab3801506ae465c00980050042190432c8015232e00e42cd937d041a000c1af835706c60d94004803d008a184c0f980610cc201c425c95f7043a099401a4071832607b40c28071023e04d409e81090fbe200c90e895322ce252c31194dd0e6604744cc83a706d2041a038c15d0bb225544e08071029a050c0b3407192b20ffc0fc844500fd01862cd825c808b166c32c876b10361a6426080330376207c278809480730d5c004803d007219840ff8183118a55140a4812080730054001835f007a00e4ab392bf014500e600a8357001200e40f6945100fe07e40eb80830c16011409a4039aace0054001835706ca00240bd803900fe07e40eb808300fa011409a8109134e179c3ef85ad235207d4386896106d24a2c08d404590da11143da814e8073184c34f908c8043000c010402b83622172010c00500120d94062803d003b168c2818ac4800b0014038801d0006002441f835f007a040c12a9265032e1024a6887c10f92070c405807c803b001400a804510a6000c1af8365001200f4010802b0072007453181030d1e184c4c68e5b04160fec03f401d805600840018009007a007411192bf26dd007601c802100060d7c1ab83650012029c10e810304ca1a4c066801d025e05b403e403980560084001835f001200f40a3402b804200140c3802a80430d5c010946f000a005402288530006002401e807d00e2033c08181c7131a2a3c9d680390105008600a804510a6000c004803d004202ec1004021800a0084015c10300e100860028015008a214c1ab8009007a033c4c686130bd21a2c0444005808a214c001835f06ca00f43d1879d022201dc030859f09e6026c00286a702e216cc41e808b004200aa002c09b0006002401e8483002a0114429835f000a040c06b8a85014e0524111957b0171001604d807700c2167c00181110f3a1e8c004803d09060d7c1ab8365107a061c002808b0122088c0e1862d112e167204dc07700c2167c00181110f3a1e8c0228357001200f4550809b020620f42b88091019e061c11440cf90d6079203bc003001200f4241836500ee2d041108103107a05fc0924087aace07e2022c003010e198406780090ae204ec1af803d118a19f40db804502222d6a09dc0090cc2000c1af803d0276061c0a3c22925be55ec496413b8cc223141b28009007a09f4092c07d00a2179a067c0870cc223140018015007a033c06bc1030e99021e043800301da0112044c24f04010116067883d06ae0d94044804505ae061c6e14089819e0224001800900fa51441af803d0d82396c317823302c5011606780890b6620f4001800900fa0d9401e8181008a00ac2f384f3028d01161b18365001200f402281a709e6035c347822881af16cc41e80218042206c2fd40898b6620f4001800900fa51440ee835f007a2a140388089224a049416b802113fe14cc06b40cf8006002403e945106be0d9401e810304422a1403b8071024a167c55086a50292029c111957b29b5029e001835f007a029a038c03d00060d7c54280711589029e96f813a810f057c0678015007a000c30981690e9a040c1af8365001201f404380510ae203740db40878006002403e8015007a184c0b4874d020620f4594835f06ae1a4c0e3817f131a082c1fd80a700564ef4a688087032e2c2a053c6931652184c70d80a7040105fe0018363007a1b640c0802a82d3000c1b28009007a231403e869102062b142cf8220819f559c0af8015007a000c3a681031652184c1af835706ca00240b486a7019e026c2b88f2b207a077c06b41698006002400a803d0e9a040c1af81870c2e55ec0db416387be06da0afc003002a00f430987a51cb505763ff880702a9051e2fb83bb0be904fe05189fe827730a40e44111801200f4092848281db0d8c1b28009043201f2062c5e700f902861b28009007a179c24140358146396a004c0c508da02041af8357002a115c23881f9006a0444320807f03ae07cc00485ab0c0604ec08e81a7027e03e40d085cb1292430c0a184551c3a0dac13a80ed006e09442bf83cd014204243e3923d0225050e403866d086904fe062813b025a) (ReplayFast.packedGroup 6 0x114030876f0d1e05240c3809d2ac61d54017870f0e1a08d40138adb04ad011602b881b039e013c02280ec809f037402b86730036025c2cb81230b6620f492c893f128624dc4b795bb0222013c04c80590d9a08bcac58091086623f437583ae80b3182c38a80ee809f037492c893f126e56ec088894312de251c4408673059e165c089810f04e614c4394849f0e2a03bc91f860b01ce1b3422182310639007e05086cc8037015c3b586590a22003c00d924322e64d7c91e80e700c219840bc801f01ba275c027867d019e01646ea85a300ca08bc12f81fb06a603b2032c057001e006c91e801f009e196402c8dd50b4a168c2f3851127b2126c002924301ce19f4067836901de17449af876b13ae037441b818f02f219848b980610fbe20f408787510012104421980d9056a49044898911122a283c47888c7219a0444256825b07a20b0c383808901da032406f92f319fa110c9619261068207f494584bb02a216bc37e405980ae003c00d923d003e013c92180e70cfa033c288865926be1dac4eb817922e6018404c80af015a068c0d4819d01b2046c15a9241122623ac170811110361ce438c814107ce02ac07a404f80ae006c9af923d001e007c8b98114803f1964b1f94d50352067409d401b80ae19643b5883d0b7616e42d9804f0036166ca6a872b0542579c05684fd132a00a438382c313a9006e0278061001e015c2d9813f01d616e42dd87c70cb2037400d80df09c212fc02c801f0586034406486131e45016632c811505f1006e3b5878500360a2438380670051013e00780570b6604fc07585b90b761f1c3df80ef0fbe196441e8187105e54dc0ca80dd0cc2039cacf823908aa20dcb1880cf021a0da40e289390152037c0148785009d015e06b8643005a039c002805701ba0fdc04b805901ee044202cc00507ee025c3c4876700ba1e9c28087390e32097c2f388a12b1e0024048844108aa104405b90c500c1015e06b8643001e03bc30587df005a039c2d681172a3a142c332896106b204740fb80cf00ae0da4383928b01bd014e12c90d4807b112401e4049830e410cac38176807b016c2238696806b21b40a7403183ee0f7c0d980088047039c4368152802f165c4a2400b8866002c32080af247e005c03c807506b600c48bf82690582008c09789bb039608e41ce819880471ddc05784331a8e35f42aa4017815e10cc3208017004600d401e81cd0216072201ec777015e10cc120803d0086351c2578554806b08fc01a4023802e008c0578433001619043258271007a00c401ac1290399005e05784330c82005c01e81c9039a002c05c8008802f1ddc057800b0c82351c029920b0c95002e0058641002e00d413f8092806b10e40578777122e00d4096812b006201641cd82670086090400440358eee02bc21c8b57137608fc120803d008629bc6a38c2e802f002c21c864107e6032c0cf826313c602bc3bb805900ce005c5ab89bb039608d41b8401788720fcc13189e300b2032c3bb80af009215544c8832b025a00c4032839904ce45fc021875304821aac0e4880d0069002e32084390016005c08c8b57015e49140e6823f0c11005e0058641087204ac00b90d70a2e04ec0d780d50b7200f423740178016190421c867d002d046604b81230c9e194c0f840178c2604ec00b8239035e00f46a381188007559c001404daace013207cd56701f10046ab380108187559c0614013aace004a01ad5670069036eab380da802f559c00b40e3aace038a003d567000d028eab380a28193559c0644057aace015a041d5670105050eab38460827f559c103413daace080a09dd5670e9904d6ab381f28267559c0f44125aace2ca2091d56703b90486ab381d68127559c049411faace0e4a08dd567036d0466ab3943e822f559c0bd4115aace1a9a089d56702e50446ab3816e821f559c0b54109aace33aa083d56719bd03feab38cf081e7559c34f40f1aace04f2077d567026903b6ab3812281d7559c09040e7aace047a06fd56702350376ab3811681b3559c08740d7aace0422067d567020d02eeab38cbc80ff0aec219925f1902095cade402590d6559c8d88025001e01fa012c86f019e0c2c05d809701de559c0128419039e499c4d790f7248205e4230800f19bd02eeab382b506d221bc20c87630fce20c43299267045a26d44d7894321ee02ec92081ef01ae165c283856729da12e4007944081af559c0078082819f033cab3800f03d1033e21981cf08a60d42066d56703e9032e1f9842f04d61c741d1871b025a010c0329376801719f400540c5829e49440ab40bba67207ac92040b7856a0adc08040ab81e209b201fc03f081a02ac0f383aa807f063405b803f03aa0ea201fc03f0a523a3a05bc1db03a230aa055d0271d3214a481540a7801e184a020c1190c2a182427d80408143028499c40a5a1aa1a2c0c7873a8143075492040978142025cab381128143559c04b800f139d02760c389b0812f21ac007809681371c3400282390e6211fc055870712ed025e436815a812b1e246f6409188660022045c00900db140c906402daa961084225807d000a00b4242405b800a11040998441014a00f423c88bd25350136030818900d900ee0ab80b7026d00b623e88bc804f370c11240219922088a001c07d004e000c9ab80970a6e045401d8021001e)) (q (ReplayFast.packedGroup 6 0xf7c01680b510d2046a006c009000e002c0048005090a0fdc3c4800f158a1e9c360873f0ece040c07d862d075d002e0048005090a1e24007850302ea186c00587a725e20ecc8b7400b8a060024003c5a10bcd000e0078003001a00d40038061001a002c04b801107fe259467d80188023001c030800d00b60082005c017000e0184002800d0016110401e848500fa1e34b23400b8006001c008804d00c2002c00cc02d00d5002e00683ff12ca00141fb817d07f200344368083018a1dfc285800b0c5602d43d79206802f000c003804d00c2001400684110866005c1ff8965018633ec4af8097236a21b409983f7138e0ad40ab850b13e61ebc05e4017800e02340064011800600343de8035000e0034217808100c21ef404281e503e221b43d8817d02a5001e11c8077047200140078455090e01b400c800504721154242958b2b1e086c0078017001a000c0088183039e006c07985d1003a2b143048097033e085400f8179042e536c0d4827b068604e44b1902f1d3a3d2c77891b3000e018c37b401f8292088c96f8427038a047c2db812e803b000c11c800504361154ac7800f001a465c081876b0c12569c4c68023088a021a00dc6c1154218240814019800a08e422a84850822562c0078017001a000c0088183232e1c1c00c8001800208ea00cc06b019a00340d8801b024e040407e850b0ebe006200dc00d088a0e144d087ad1226020c09980f90ebe27e200bc00f000604f2008c0030022003400780348023001411c80110d321bec0288017000a11041374017800a003433383f7012e0ffc4b2834302f200ca008c00d000a0fdc04b801b002228fc00781548023006cac68003001a051400283f7012e08e4220805b10b2003cac580cd014604cc1088153070a1d9415a8963010e030419e80068007005c0078003085e001441e801100621d5428887b300aa04ea001c003001e033200bc00f000619f40664011935a56340fb83df00e610bc1b580370012021406a80e50899000e007801700c20044aba80270006114c00e800c8007000c0139575001a018400ec675001a01ac04395a1102a03e4402801c80070014ac7957500c20034001801f012e020c034806a80071e2c0139575000a000c3d3876701f256840354003800a563c41e859f0b4222842f3804301d25614142882d0005009eaba800d00c20086223806a803f00140a19647117216940584017800a004400681870472003c8cb80170882121c10d90432b1e007c01381770042025c32c85110c1201045624021804200340358829010d009e11c80050d26014437d85e680430034093844502c1007e0c38239208600142439197001a0c24ac380210092025c0598083001a1dfc2838de9128246e48aa806b026a223c5dc80f9003b1c1c00340178472061c002800d003a11641849587090e025c01080b3017e349c0ae81770412141c00b401da32e08e40c3800d08aa410c0ae806f0cc21a4c01589bf21a24ce4035401b90da0032008c011001e49ac099401186fa0044030800f001a19d44368133247e10cc1ce801502a604dc1b4843518e6270c4e28179128621fc03d87891bca4354a56890d0bce07b40f185932c1e441a00ac76d05761cf403f4011801a201c402885710aa00440078061001a21b441e8833026604d4003923f073a0934383860d02a6025c09b80f9010600ec15b859880230034402800f0266001c219809a801b03c4007802d004e044438c8057002203bc305801f107a1e2428b87670d9e00343df832b0036511c00e80df1002033c38b8029014e018406d84dd005e03ac2d587c10f721b4c3ef812301ce20dc1b48d131332005412f811d12a616842ed85e7026223d2017c5170f1220f4b20955f00e242342c38191008e0cb41d2811a805301843c485170ece589434590d500a6039c0bc885f01da011c221858b09721bd200ec02702220034374805700220034a2380610656033c3df80ef003e037c40086d30c161f7c28b8515093203ac06d84b90b5645244a9802d01ce20dc470400d80ae00742dc800c803b015c008801b004e044400e8717107a1e2428b87670d9e007c26e84b10de24dac01782490b761ea40149223011e57dc12f83df085e441a017c00d00ae006c008802702220074975883d0f12145c3b386cf003e1bc49b582490e2e4ea412c863d0c7e097c01781bf002a1b64004402f84be07dc67182eb1529003602b801b0022009c088801d25d6018406d80eb0b5603bc00f80df10021b4c30587df0246145c0068499097245246b3805f12ae254c39691b31296266437c917706fe0a540829320801b009c08884ab005a015c00880ef0fbe03ac00d8097093615ac4a485ab004e04443b3801f01be20043698789107a039c41b8973000a0da402e87a7019e179c04f8739001a04b452e401d8a2e1e2441e881b0b661a2c86a875713ea0074abf8259009602943ca84ab02824f0c9a2402780ae0044077860b0036048c04b883d0dc203ec34385a90b564cec075851513ea014a00fc057002203bc305801b0246025c30680eb0e0e48bc0884011802203ac06e801b012e306408880d30e0e037a008c0dd0036025c02b867d0246009c0088059005e018438380df005a1dec369867301b21d942cb80cf0a0e039c08d8d192b6a25ac489801e805f1c1c04e402780ae) (q (ReplayFast.packedGroup 4 0x22c846400d8002000c435800f010621bc0058009000a20c48cb801300d601fc8b48459026610bc2438039019a0f4c1b48015020e061c0068121024a14bc09a9493127203fa00ac369056a1d8c32383dd071e26d40848da500231c1c07f400d88b200240028187045202fc693400b80120004007800500061984437808301c619ac3399575026a018400985b30ede061c22c80e1296e1eca004c239000f0184000800f0006001c01280090199001e016800f0026000a000c001005a090411f800507ee025c3c4800f000621bc435806b000e11041228133082e1ce408492930175001e007802d0006004c4378007081e00262178084800f003c000823900c200b40358003002621ac437800507ee025c3b08653082a28241b482b524a604cc00a81068003000c00283f7012e1d84329800f0012104421784330072211c4d790f700160014243800d000e0014006800f090e0abc04a80090842000c0008012801b002421080050f12003c001859f0f4e13dc259800d00c2031c009400d8b3e0014281800d090e002456281ad038213f4529842107ee025c3c4800f000600fc1dc8335002500360028009085e003c219800307ee025c3b084110ca600e442389af21ee002e22080c3019a4ce4099400980061e240078009001600342cf890d1cb6) (ReplayFast.packedGroup 2 0x580090002003c0028003106221bc4358083001a00b4009806b0f1601fc0998763082e001c8b48459085e121c01c80cd07a60da400a81070d1e061c09a8309012e194c2838847071e26d4084856d00210036016800d00c2000c437800b00120004007801300d601fc0128133081e105c21790250d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33533 : (runProg 6 (evenMask 217) (s33533,get4 s33533 0) p33533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h106 h112 h116 h120
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33533 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3001 57),Z7403,(R u1 Z6 1)⟩,⟨Z733,Z4188,Z733,Z733⟩,⟨Z1471,Z5389,Z1471,Z1471⟩,⟨Z2242,Z6460,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z180 1),Z3339,Z7738,(R u1 Z180 1)⟩,⟨(R Z943 u27 27),Z4550,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5715 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2417,Z6719,Z2417,Z2417⟩⟩,⟨⟨(R u1 Z389 1),Z3568,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1124,Z4950,Z1124,Z1124⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5966,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u116 Z2647 116),Z6977,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u78 Z626 78),Z3786,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1293,Z5170,Z1293,Z1293⟩,⟨Z2021,Z6218,Z2021,Z2021⟩,⟨(R u53 Z2821 53),Z7182,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3071 64),Z7448,(R u65 Z30 65)⟩,⟨Z751,Z4302,Z751,Z751⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5537,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2299,Z6510,Z2299,Z2299⟩⟩,⟨⟨(R Z250 u14 14),Z3386,Z7788,(R Z250 u14 14)⟩,⟨(R u68 Z1004 68),Z4598,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1724,(R Z5758 u106 106),Z1724,Z1724⟩,⟨(R Z2449 u112 112),Z6803,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3633,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1160,Z5011,Z1160,Z1160⟩,⟨Z1928,Z6018,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2710 116) 120),Z7012,(R u120 (R u116 Z2710 116) 120),(R u120 (R u116 Z2710 116) 120)⟩⟩,⟨⟨(R u78 Z682 78),Z3841,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1331,(R Z5225 u106 106),Z1331,Z1331⟩,⟨(R u120 Z2066 120),Z6300,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 (R u116 Z2898 116) 120),Z7235,(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3158,Z7491,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4398,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1553,Z5565,Z1553,Z1553⟩,⟨Z2348,Z6557,Z2348,Z2348⟩⟩,⟨⟨Z316,Z3446,Z316,Z316⟩,⟨(R u117 Z1059 117),Z4682,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1787,Z5794,Z1787,Z1787⟩,⟨(R u48 Z2469 48),Z6908,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u91 Z529 91),Z3683,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1183,Z5050,Z1183,Z1183⟩,⟨Z1961,Z6074,Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z7071,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3883,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1381 91),Z5284,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2149,Z6334,Z2149,Z2149⟩,⟨(R u121 Z2934 121),Z7296,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3259 u128 128),Z7558,(R u68 Z161 68)⟩,⟨Z892,Z4504,Z892,Z892⟩,⟨(R u91 Z1591 91),(R Z5670 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2401,Z6640,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z347 4),Z3503,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1101,Z4729,Z1101,Z1101⟩,⟨Z1817,Z5837,Z1817,Z1817⟩,⟨Z2560,Z6932,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z566 4),Z3737,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u120 Z1224 120),Z5113,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1986,Z6138,Z1986,Z1986⟩,⟨(R u53 Z2761 53),Z7132,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z714,Z4118,Z714,Z714⟩,⟨(R u91 Z1423 91),Z5339,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2217,Z6390,Z2217,Z2217⟩,⟨(R u57 Z2950 57),Z7359,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3013 57),Z7420,(R u1 Z15 1)⟩,⟨Z738,Z4250,Z738,Z738⟩,⟨Z1496,Z5405,Z1496,Z1496⟩,⟨(R u48 Z2248 48),Z6468,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3353,Z7756,(R u65 Z207 65)⟩,⟨(R u91 Z958 91),(R Z4558 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5729,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2421,Z6745,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z415 65),Z3585,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1128,Z4977,Z1128,Z1128⟩,⟨(R u53 Z1879 53),Z5982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u116 Z2694 116),Z6989,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u78 Z631 78),Z3803,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1300,Z5182,Z1300,Z1300⟩,⟨Z2025,Z6238,Z2025,Z2025⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7189,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3094,Z7454,(R u65 Z34 65)⟩,⟨Z755,Z4309,Z755,Z755⟩,⟨(R u78 Z1534 78),(R Z5545 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2320,Z6524,Z2320,Z2320⟩⟩,⟨⟨(R u78 Z263 78),Z3413,Z7823,(R u78 Z263 78)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4614,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1736,(R Z5765 u106 106),Z1736,Z1736⟩,⟨(R u48 Z2455 48),Z6858,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u78 Z467 78),Z3642,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1165,(R Z5019 u106 106),Z1165,Z1165⟩,⟨Z1937,Z6038,Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z7027,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3863,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1338,Z5232,Z1338,Z1338⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z7253,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3205 u128 128),Z7522,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z843 65),Z4414,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1573,Z5576,Z1573,Z1573⟩,⟨Z2353,Z6580,Z2353,Z2353⟩⟩,⟨⟨Z328,Z3469,Z328,Z328⟩,⟨(R u117 Z1067 117),Z4690,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1791,Z5809,Z1791,Z1791⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6913,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u91 Z538 91),Z3707,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5070,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z1968,Z6082,Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z7077,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3891,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1389 91),Z5300,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2158,Z6354,Z2158,Z2158⟩,⟨(R u121 Z2938 121),Z7300,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3265 64),Z7623,(R u68 Z165 68)⟩,⟨Z903,Z4512,Z903,Z903⟩,⟨(R u91 Z1598 91),Z5679,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 Z2405 48),Z6656,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3530,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1107,Z4918,Z1107,Z1107⟩,⟨(R u4 Z1827 4),Z5860,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2600 116),Z6937,(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨(R u68 Z581 68),Z3756,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u57 Z1242 57),Z5136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2001,Z6150,Z2001,Z2001⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7140,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z718,Z4128,Z718,Z718⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5363 u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2222,Z6416,Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z7367,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3036 121),Z7431,(R u65 Z22 65)⟩,⟨Z743,Z4268,Z743,Z743⟩,⟨Z1500,Z5410,Z1500,Z1500⟩,⟨Z2278,Z6478,Z2278,Z2278⟩⟩,⟨⟨(R u65 Z214 65),Z3372,Z7771,(R u65 Z214 65)⟩,⟨(R u4 Z973 4),(R Z4578 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z6764,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z424 65),Z3593,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1137,Z4999,Z1137,Z1137⟩,⟨(R u117 Z1905 117),Z5994,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2700 116),Z6997,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u78 Z635 78),Z3809,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1311,Z5190,Z1311,Z1311⟩,⟨Z2029,Z6262,Z2029,Z2029⟩,⟨(R u117 Z2845 117),Z7193,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 (R u53 Z3110 53) 57),Z7458,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u48 Z765 48),Z4374,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u96 Z1539 96),(R Z5550 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2326,Z6541,Z2326,Z2326⟩⟩,⟨⟨Z277,Z3422,Z7834,Z277⟩,⟨Z1023,Z4626,Z1023,Z1023⟩,⟨(R Z1760 u106 106),(R Z5777 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6891,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z493,Z3649,Z493,Z493⟩,⟨Z1175,Z5028,Z1175,Z1175⟩,⟨Z1946,Z6052,Z1946,Z1946⟩,⟨(R u53 Z2729 53),Z7038,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3875,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1370 91),Z5256,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2095 57),Z6314,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7260,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3209,Z7531,(R u4 Z153 4)⟩,⟨Z864,Z4472,Z864,Z864⟩,⟨(R u96 Z1583 96),Z5584,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u48 Z2360 48),Z6606,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z333,Z3473,Z333,Z333⟩,⟨Z1079,Z4706,Z1079,Z1079⟩,⟨Z1802,Z5816,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6921,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z3713,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u120 Z1212 120),Z5077,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1973,Z6110,Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z7086,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z706,Z4086,Z706,Z706⟩,⟨(R u91 Z1393 91),Z5305,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z7304,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7688,(R u68 Z169 68)⟩,⟨Z914,Z4522,Z914,Z914⟩,⟨(R u96 Z1637 96),Z5695,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u48 Z2409 48),Z6664,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3540,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1114,Z4936,Z1114,Z1114⟩,⟨(R u68 Z1848 68),Z5867,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,Z6942,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z589 68),Z3762,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1271 121),Z5147,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2005,Z6174,Z2005,Z2005⟩,⟨(R u117 Z2785 117),Z7159,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z722,(R Z4150 u106 106),Z722,Z722⟩,⟨(R u96 Z1432 96),(R Z5373 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨(R u121 Z2974 121),Z7385,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u91 Z3040 91) 121),Z7439,(R u65 Z26 65)⟩,⟨Z747,(R Z4276 u106 106),Z747,Z747⟩,⟨Z1518,Z5527,Z1518,Z1518⟩,⟨(R Z2292 u106 106),Z6493,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨Z228,Z3378,Z7779,Z228⟩,⟨(R u4 Z984 4),(R Z4586 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1706,Z5750,Z1706,Z1706⟩,⟨Z2445,Z6784,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z431 65),Z3601,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1151,Z5003,Z1151,Z1151⟩,⟨(R u117 Z1913 117),Z6002,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u116 Z2705 116) 120),Z7004,(R u120 (R u116 Z2705 116) 120),(R u120 (R u116 Z2705 116) 120)⟩⟩,⟨⟨Z651,Z3835,Z651,Z651⟩,⟨Z1322,Z5206,Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z6284,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z7198,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 (R u117 Z3136 117) 121),Z7476,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z4384 u106 106),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u78 Z1543 78),Z5558,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2344,Z6549,Z2344,Z2344⟩⟩,⟨⟨Z302,Z3428,Z302,Z302⟩,⟨(R u53 Z1041 53),Z4644,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1765,(R Z5782 u106 106),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6902,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R Z518 u27 27),Z3675,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1179,Z5044,Z1179,Z1179⟩,⟨Z1950,Z6062,Z1950,Z1950⟩,⟨(R u53 Z2736 53),Z7065,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3879,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u91 Z1375 91),(R Z5275 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2126 121),Z6326,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),Z7278,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u64 Z3218 64),Z7542,(R u4 Z157 4)⟩,⟨Z885,Z4482,Z885,Z885⟩,⟨(R u96 Z1587 96),Z5662,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u78 Z2383 78),Z6618,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u4 Z340 4),Z3493,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1093,Z4725,Z1093,Z1093⟩,⟨Z1813,Z5830,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6926,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z3722,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u120 Z1218 120),Z5087,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨Z2753,Z7119,Z2753,Z2753⟩⟩,⟨⟨Z710,Z4098,Z710,Z710⟩,⟨(R Z1418 u27 27),Z5312,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2210,Z6378,Z2210,Z2210⟩,⟨Z2946,Z7338,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3323,Z7720,(R u68 Z173 68)⟩,⟨(R Z938 u27 27),Z4542,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1644 96),Z5705,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2413,Z6680,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z378 68),Z3548,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1118,(R Z4942 u106 106),Z1118,Z1118⟩,⟨(R u68 Z1857 68),Z5954,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2637 u52 52),Z6954,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,⟨(R u121 Z1279 121),(R Z5155 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2012,Z6200,Z2012,Z2012⟩,⟨(R u53 Z2817 53),Z7177,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z728,Z4178,Z728,Z728⟩,⟨Z1447,(R Z5380 u106 106),Z1447,Z1447⟩,⟨Z2238,Z6452,Z2238,Z2238⟩,⟨(R u121 Z2981 121),Z7399,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3002 57),Z7408,(R u1 Z9 1)⟩,⟨Z735,Z4206,Z735,Z735⟩,⟨Z1472,Z5394,Z1472,Z1472⟩,⟨(R u48 Z2243 48),Z6462,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3341,Z7743,(R u1 Z186 1)⟩,⟨(R u91 Z945 91),Z4552,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5717,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2418,Z6721,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z392 1),Z3581,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1125,Z4951,Z1125,Z1125⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5970,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2649 116),Z6979,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u78 Z627 78),Z3787,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1294,Z5171,Z1294,Z1294⟩,⟨Z2022,Z6220,Z2022,Z2022⟩,⟨(R u53 Z2822 53),Z7183,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3076 u52 52),Z7449,(R u65 Z31 65)⟩,⟨Z752,Z4304,Z752,Z752⟩,⟨(R u96 Z1530 96),Z5539,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2316,Z6512,Z2316,Z2316⟩⟩,⟨⟨Z251,Z3388,Z7791,Z251⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4602,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1729,(R Z5759 u106 106),Z1729,Z1729⟩,⟨(R Z2450 u112 112),Z6823,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3635,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1161,(R Z5012 u106 106),Z1161,Z1161⟩,⟨Z1929,Z6020,Z1929,Z1929⟩,⟨(R u116 Z2716 116),Z7017,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u78 Z683 78),Z3854,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1335,Z5226,Z1335,Z1335⟩,⟨(R u120 Z2068 120),Z6302,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2901 120),Z7238,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3173 64),Z7502,(R u68 (R u65 Z115 65) 68)⟩,⟨Z811,Z4400,Z811,Z811⟩,⟨Z1567,Z5572,Z1567,Z1567⟩,⟨(R u48 Z2349 48),Z6560,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z321,Z3462,Z321,Z321⟩,⟨(R u117 Z1062 117),Z4684,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1788,Z5795,Z1788,Z1788⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6909,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u91 Z531 91),Z3684,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1203 u32 32),Z5054,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1962,Z6076,Z1962,Z1962⟩,⟨(R u117 Z2741 117),Z7072,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3884,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1384 91),Z5289,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2151,Z6336,Z2151,Z2151⟩,⟨(R u121 Z2935 121),Z7297,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3260 u128 128),Z7575,(R u68 Z162 68)⟩,⟨Z895,Z4506,Z895,Z895⟩,⟨(R u91 Z1592 91),(R Z5671 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 Z2402 48),Z6642,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3505,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1103,Z4730,Z1103,Z1103⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,⟨(R Z2581 u52 52),Z6934,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u68 Z574 68),Z3738,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5114,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z1995,Z6140,Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z7133,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z715,Z4120,Z715,Z715⟩,⟨(R u91 Z1424 91),Z5360,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2219,Z6404,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7362,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3026 121),Z7423,(R u1 Z18 1)⟩,⟨Z739,Z4252,Z739,Z739⟩,⟨Z1497,Z5406,Z1497,Z1497⟩,⟨(R u48 Z2254 48),Z6470,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3355,Z7759,(R u65 Z208 65)⟩,⟨(R u91 Z961 91),(R Z4560 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u1 Z1663 1),Z5730,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6748,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z418 65),Z3586,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z4978,Z1129,Z1129⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6992,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u78 Z632 78),Z3805,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1302,Z5184,Z1302,Z1302⟩,⟨Z2026,Z6246,Z2026,Z2026⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7190,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u116 Z3098 116),Z7455,(R u4 (R u1 Z36 1) 4)⟩,⟨Z756,Z4310,Z756,Z756⟩,⟨(R u78 Z1536 78),(R Z5546 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2321,Z6533,Z2321,Z2321⟩⟩,⟨⟨(R u78 Z268 78),Z3417,Z7824,(R u78 Z268 78)⟩,⟨(R u68 Z1013 68),Z4616,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1741,(R Z5766 u106 106),Z1741,Z1741⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6884,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u78 Z472 78),Z3644,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1167,(R Z5020 u106 106),Z1167,Z1167⟩,⟨Z1939,Z6042,Z1939,Z1939⟩,⟨(R u53 Z2726 53),Z7028,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3866,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1339,Z5233,Z1339,Z1339⟩,⟨(R u57 Z2086 57),Z6309,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),Z7254,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3206 u128 128),Z7523,(R u4 Z145 4)⟩,⟨(R u65 Z845 65),Z4416,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5578,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2354,Z6588,Z2354,Z2354⟩⟩,⟨⟨Z329,Z3470,Z329,Z329⟩,⟨(R u117 Z1069 117),Z4692,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1792,Z5810,Z1792,Z1792⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6914,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z541,Z3708,Z541,Z541⟩,⟨(R (R Z1208 u32 32) u56 56),Z5071,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨(R u117 Z2745 117),Z7078,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z703 78),Z4078,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1390 91),Z5301,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2159,Z6358,Z2159,Z2159⟩,⟨(R u121 Z2939 121),Z7301,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 (R u48 Z3267 48) 64),Z7657,(R u68 Z166 68)⟩,⟨Z908,(R Z4516 u106 106),Z908,Z908⟩,⟨(R u96 Z1633 96),Z5684,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u48 Z2406 48),Z6658,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3531,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1108,Z4920,Z1108,Z1108⟩,⟨(R u4 Z1831 4),Z5861,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2601 116),Z6938,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R u68 Z583 68),Z3758,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5137,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2002,Z6154,Z2002,Z2002⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7141,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z719,Z4134,Z719,Z719⟩,⟨(R u91 Z1429 91),Z5370,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2223,Z6418,Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z7372,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3037 121),Z7434,(R u65 Z23 65)⟩,⟨Z744,Z4270,Z744,Z744⟩,⟨Z1505,Z5415,Z1505,Z1505⟩,⟨(R (R Z2289 u106 106) u112 112),Z6480,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3373,Z7772,(R u65 Z218 65)⟩,⟨(R u4 Z976 4),(R Z4580 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),Z5742,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2442,Z6770,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z427 65),Z3594,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1138,Z5000,Z1138,Z1138⟩,⟨(R u117 Z1907 117),Z5996,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2701 116),Z6998,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨Z637,Z3823,Z637,Z637⟩,⟨Z1313,Z5191,Z1313,Z1313⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R u117 Z2846 117),Z7194,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 (R u53 Z3116 53) 57),Z7464,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),Z4376,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5551,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2330,Z6545,Z2330,Z2330⟩⟩,⟨⟨Z281,Z3424,Z7837,Z281⟩,⟨(R u53 Z1027 53),Z4638,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1761,(R Z5778 u106 106),Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z6892,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z514 u27 27),Z3651,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1176,Z5033,Z1176,Z1176⟩,⟨Z1947,Z6054,Z1947,Z1947⟩,⟨(R u53 Z2731 53),Z7043,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3876,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u91 Z1372 91),Z5266,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2121 121),Z6316,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z7261,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3211,Z7535,(R u4 Z154 4)⟩,⟨Z869,(R Z4474 u106 106),Z869,Z869⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5585,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u48 Z2362 48),Z6610,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z334,Z3488,Z334,Z334⟩,⟨Z1087,Z4708,Z1087,Z1087⟩,⟨Z1803,Z5825,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6923,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z3718,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1213 96),(R Z5078 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1974,Z6112,Z1974,Z1974⟩,⟨(R u117 Z2750 117),Z7091,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z707,Z4088,Z707,Z707⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨Z2196,Z6368,Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z7317,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3317,Z7702,(R u68 Z170 68)⟩,⟨Z915,Z4524,Z915,Z915⟩,⟨(R u96 Z1638 96),Z5696,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u48 Z2410 48),Z6674,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3543,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1115,Z4938,Z1115,Z1115⟩,⟨(R u68 Z1851 68),Z5868,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6943,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z590 68),Z3763,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5148 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2007,Z6176,Z2007,Z2007⟩,⟨(R u117 Z2787 117),Z7160,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z723,Z4154,Z723,Z723⟩,⟨(R u96 Z1433 96),(R Z5374 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2233,Z6436,Z2233,Z2233⟩,⟨(R u121 Z2976 121),Z7388,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 (R u91 Z3041 91) 121),Z7441,(R u65 Z27 65)⟩,⟨Z748,Z4278,Z748,Z748⟩,⟨(R (R Z1526 u14 14) u32 32),Z5529,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2293 u112 112),Z6494,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨Z238,Z3382,Z7782,Z238⟩,⟨(R u4 Z987 4),(R Z4587 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨Z2446,Z6787,Z2446,Z2446⟩⟩,⟨⟨Z436,Z3613,Z436,Z436⟩,⟨Z1153,Z5004,Z1153,Z1153⟩,⟨(R u117 Z1914 117),Z6006,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2706 116),Z7005,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u78 Z679 78),Z3837,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1328,Z5207,Z1328,Z1328⟩,⟨(R u120 Z2059 120),Z6294,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 (R u116 Z2892 116) 120),Z7199,(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 (R u117 Z3142 117) 121),Z7479,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z790 96),Z4386,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1544,Z5561,Z1544,Z1544⟩,⟨Z2345,Z6550,Z2345,Z2345⟩⟩,⟨⟨Z303,Z3430,Z303,Z303⟩,⟨(R u117 Z1053 117),Z4646,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1771,(R Z5786 u106 106),Z1771,Z1771⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6905,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z519 u27 27),Z3677,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1180,Z5045,Z1180,Z1180⟩,⟨Z1951,Z6068,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z7068,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3880,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1377 91),(R Z5276 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2128 121),Z6328,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z7283,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u64 Z3221 64),Z7553,(R u4 Z158 4)⟩,⟨Z887,Z4484,Z887,Z887⟩,⟨(R u96 Z1588 96),(R Z5663 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2384 78),Z6620,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u4 Z341 4),Z3495,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1098,Z4726,Z1098,Z1098⟩,⟨Z1814,Z5831,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6927,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z3726,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1219 96),(R Z5105 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1978,Z6129,Z1978,Z1978⟩,⟨(R u53 Z2758 53),Z7123,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z711,Z4112,Z711,Z711⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5330 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2212,Z6380,Z2212,Z2212⟩,⟨(R u57 Z2947 57),Z7340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3325,Z7735,(R u68 Z174 68)⟩,⟨Z940,Z4544,Z940,Z940⟩,⟨(R u96 Z1646 96),Z5706,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2414,Z6690,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z379 68),Z3550,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1119,Z4943,Z1119,Z1119⟩,⟨(R u68 Z1859 68),Z5956,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6968,Z2639,Z2639⟩⟩,⟨⟨Z611,Z3782,Z611,Z611⟩,⟨(R u121 Z1280 121),(R Z5156 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2014,Z6202,Z2014,Z2014⟩,⟨(R u53 Z2818 53),Z7179,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z729,Z4182,Z729,Z729⟩,⟨Z1450,(R Z5381 u106 106),Z1450,Z1450⟩,⟨Z2239,Z6453,Z2239,Z2239⟩,⟨(R Z2998 u106 106),Z7400,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3010 57),Z7412,(R u1 Z12 1)⟩,⟨Z736,Z4246,Z736,Z736⟩,⟨Z1473,Z5395,Z1473,Z1473⟩,⟨Z2245,Z6464,Z2245,Z2245⟩⟩,⟨⟨(R u65 Z202 65),Z3351,Z7744,(R u65 Z202 65)⟩,⟨(R u91 Z948 91),(R Z4554 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5723,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2419,Z6724,Z2419,Z2419⟩⟩,⟨⟨(R u1 Z395 1),Z3582,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1126,Z4974,Z1126,Z1126⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨Z2665,Z6982,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z628 78),Z3789,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1296,Z5180,Z1296,Z1296⟩,⟨Z2023,Z6224,Z2023,Z2023⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7184,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u116 Z3086 116),Z7450,(R u65 Z32 65)⟩,⟨Z753,Z4306,Z753,Z753⟩,⟨(R u78 Z1532 78),Z5540,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2318,Z6518,Z2318,Z2318⟩⟩,⟨⟨(R Z254 u14 14),Z3390,Z7804,(R Z254 u14 14)⟩,⟨(R u68 Z1008 68),Z4610,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1734,(R Z5760 u106 106),Z1734,Z1734⟩,⟨(R Z2451 u112 112),Z6836,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z464,Z3639,Z464,Z464⟩,⟨Z1162,(R Z5013 u106 106),Z1162,Z1162⟩,⟨Z1933,Z6030,Z1933,Z1933⟩,⟨(R u53 Z2722 53),Z7018,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3861,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1336,Z5227,Z1336,Z1336⟩,⟨(R u120 Z2072 120),Z6304,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u116 Z2904 116) 120),Z7245,(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3174 64),Z7504,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u1 Z814 1),Z4410,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5574,Z1568,Z1568⟩,⟨(R u48 Z2350 48),Z6570,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z322,Z3464,Z322,Z322⟩,⟨(R u117 Z1064 117),Z4686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6910,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z532,Z3686,Z532,Z532⟩,⟨(R Z1205 u56 56),Z5055,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨(R u117 Z2742 117),Z7073,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3885,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1387 91),Z5290,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2154,Z6338,Z2154,Z2154⟩,⟨(R u121 Z2936 121),Z7298,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3261 u128 128),Z7602,(R u68 Z163 68)⟩,⟨Z899,Z4508,Z899,Z899⟩,⟨(R u91 Z1596 91),Z5677,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u48 Z2403 48),Z6644,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3506,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1104,Z4731,Z1104,Z1104⟩,⟨(R u4 Z1822 4),Z5855,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2582 u52 52),Z6935,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u68 Z577 68),Z3739,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5128 u106 106),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z1998,Z6146,Z1998,Z1998⟩,⟨(R u53 Z2763 53),Z7134,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z716,Z4126,Z716,Z716⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5361,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2220,Z6408,Z2220,Z2220⟩,⟨(R u57 Z2952 57),Z7364,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3028 121),Z7425,(R u65 Z20 65)⟩,⟨Z740,Z4258,Z740,Z740⟩,⟨Z1498,Z5407,Z1498,Z1498⟩,⟨Z2266,Z6472,Z2266,Z2266⟩⟩,⟨⟨(R u65 Z212 65),Z3357,Z7760,(R u65 Z212 65)⟩,⟨Z966,(R Z4566 u106 106),Z966,Z966⟩,⟨(R u65 Z1689 65),Z5731,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6749,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z421 65),Z3589,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1134,Z4991,Z1134,Z1134⟩,⟨(R u117 Z1900 117),Z5989,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6994,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u78 Z633 78),Z3806,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1305,Z5185,Z1305,Z1305⟩,⟨Z2027,Z6253,Z2027,Z2027⟩,⟨(R u117 Z2843 117),Z7191,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3101 u128 128),Z7456,(R u4 (R u1 Z37 1) 4)⟩,⟨Z757,Z4311,Z757,Z757⟩,⟨(R u96 Z1537 96),(R Z5548 u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2322,Z6537,Z2322,Z2322⟩⟩,⟨⟨(R u78 Z269 78),Z3418,Z7827,(R u78 Z269 78)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4618,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1744,(R Z5767 u106 106),Z1744,Z1744⟩,⟨(R u48 Z2458 48),Z6885,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u78 Z478 78),Z3645,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1169,Z5021,Z1169,Z1169⟩,⟨Z1942,Z6044,Z1942,Z1942⟩,⟨(R u53 Z2727 53),Z7031,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3868,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1340,Z5234,Z1340,Z1340⟩,⟨(R u57 Z2089 57),Z6310,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z7257,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3207 u128 128),Z7526,(R u4 Z149 4)⟩,⟨(R u65 Z849 65),Z4418,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),Z5579,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2356,Z6592,Z2356,Z2356⟩⟩,⟨⟨Z330,Z3471,Z330,Z330⟩,⟨Z1070,Z4702,Z1070,Z1070⟩,⟨Z1796,Z5814,Z1796,Z1796⟩,⟨(R u48 Z2476 48),Z6917,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z546,Z3710,Z546,Z546⟩,⟨(R u96 Z1210 96),Z5072,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1971,Z6090,Z1971,Z1971⟩,⟨(R u117 Z2747 117),Z7079,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z704 78),Z4080,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1391 91),Z5302,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2161,Z6361,Z2161,Z2161⟩,⟨(R u121 Z2940 121),Z7302,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R u64 (R u48 Z3270 48) 64),Z7663,(R u68 Z167 68)⟩,⟨Z911,Z4518,Z911,Z911⟩,⟨(R u96 Z1634 96),Z5685,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u48 Z2407 48),Z6660,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3534,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1110,Z4934,Z1110,Z1110⟩,⟨(R u4 Z1833 4),Z5862,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2602 116),Z6940,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u68 Z586 68),Z3759,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1268 121),Z5145,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2003,Z6158,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7142,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z720,Z4142,Z720,Z720⟩,⟨(R u91 Z1430 91),Z5371,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨(R u57 Z2956 57),Z7373,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u91 Z3038 91) 121),Z7435,(R u65 Z24 65)⟩,⟨Z745,(R Z4274 u106 106),Z745,Z745⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨(R (R Z2290 u106 106) u112 112),Z6482,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3375,Z7773,(R u65 Z219 65)⟩,⟨(R u4 Z978 4),(R Z4582 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,Z6776,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z428 65),Z3595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1139,Z5001,Z1139,Z1139⟩,⟨(R u117 Z1909 117),Z5998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7002,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z641,Z3830,Z641,Z641⟩,⟨Z1316,Z5192,Z1316,Z1316⟩,⟨Z2031,Z6272,Z2031,Z2031⟩,⟨(R u117 Z2847 117),Z7196,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 (R u53 Z3122 53) 57),Z7474,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u78 Z785 78),Z4380,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u96 Z1541 96),Z5554,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2334,Z6546,Z2334,Z2334⟩⟩,⟨⟨Z289,Z3425,Z7843,Z289⟩,⟨(R u53 Z1032 53),Z4640,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1762 u106 106),(R Z5780 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6898,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z515,Z3671,Z515,Z515⟩,⟨Z1177,Z5034,Z1177,Z1177⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨(R u53 Z2732 53),Z7044,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3877,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1373 91),Z5267,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2123 121),Z6318,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z7262,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u64 Z3216 64),Z7540,(R u4 Z155 4)⟩,⟨Z875,(R Z4476 u106 106),Z875,Z875⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5586,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2365,Z6614,Z2365,Z2365⟩⟩,⟨⟨(R u4 Z335 4),Z3489,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1088,Z4722,Z1088,Z1088⟩,⟨Z1805,Z5826,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6924,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z3719,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u120 Z1215 120),Z5080,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z7092,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z708,Z4090,Z708,Z708⟩,⟨(R (R Z1415 u27 27) u32 32),Z5310,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7327,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3319,Z7718,(R u68 Z171 68)⟩,⟨Z916,Z4530,Z916,Z916⟩,⟨(R u96 Z1640 96),Z5697,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u48 Z2411 48),Z6677,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u68 Z373 68),Z3546,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1116,Z4940,Z1116,Z1116⟩,⟨(R u68 Z1853 68),Z5872,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2634 u52 52),Z6949,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u68 Z592 68),Z3775,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5149 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2008,Z6186,Z2008,Z2008⟩,⟨(R u117 Z2788 117),Z7173,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,⟨(R u96 Z1438 96),(R Z5376 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2236,Z6440,Z2236,Z2236⟩,⟨(R u121 Z2977 121),Z7389,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3052,Z7444,(R u65 Z28 65)⟩,⟨Z749,Z4282,Z749,Z749⟩,⟨(R u96 Z1527 96),Z5530,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6496,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨Z244,Z3384,Z7784,Z244⟩,⟨(R u68 Z999 68),(R Z4588 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1717,Z5752,Z1717,Z1717⟩,⟨Z2447,Z6789,Z2447,Z2447⟩⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨Z1155,Z5006,Z1155,Z1155⟩,⟨(R u117 Z1917 117),Z6010,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u116 Z2707 116),Z7006,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u78 Z680 78),Z3839,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨Z2060,Z6296,Z2060,Z2060⟩,⟨(R u120 Z2895 120),Z7204,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 (R u117 Z3148 117) 121),Z7480,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z792 96),Z4390,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u78 Z1545 78),Z5563,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2346,Z6553,Z2346,Z2346⟩⟩,⟨⟨Z306,Z3441,Z306,Z306⟩,⟨(R u117 Z1056 117),Z4648,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1773,(R Z5787 u106 106),Z1773,Z1773⟩,⟨(R u48 Z2467 48),Z6906,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u91 Z525 91),Z3680,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1181,Z5046,Z1181,Z1181⟩,⟨Z1952,Z6070,Z1952,Z1952⟩,⟨(R u117 Z2738 117),Z7069,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3881,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1378 91),Z5277,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2131 u106 106),Z6330,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z7287,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3237,Z7554,(R u68 Z159 68)⟩,⟨Z888,Z4494,Z888,Z888⟩,⟨(R u96 Z1589 96),(R Z5664 u106 106),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u78 Z2394 78),Z6634,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u4 Z345 4),Z3498,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1099,Z4727,Z1099,Z1099⟩,⟨Z1815,Z5835,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6928,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z3733,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1222 96),Z5109,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1982,Z6130,Z1982,Z1982⟩,⟨(R u53 Z2759 53),Z7128,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z712,Z4114,Z712,Z712⟩,⟨(R Z1420 u32 32),Z5337,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2215,Z6382,Z2215,Z2215⟩,⟨(R u57 Z2948 57),Z7350,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z175,Z3331,Z7736,Z175⟩,⟨(R Z941 u27 27),Z4546,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1649 96),Z5707,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2415,Z6692,Z2415,Z2415⟩⟩,⟨⟨Z384,Z3563,Z384,Z384⟩,⟨Z1122,Z4946,Z1122,Z1122⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5958,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2645 116),Z6975,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z615,Z3783,Z615,Z615⟩,⟨Z1288,Z5164,Z1288,Z1288⟩,⟨Z2016,Z6210,Z2016,Z2016⟩,⟨(R u53 Z2819 53),Z7180,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z731,Z4184,Z731,Z731⟩,⟨Z1469,Z5382,Z1469,Z1469⟩,⟨Z2240,Z6454,Z2240,Z2240⟩,⟨Z2999,Z7401,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3011 57),Z7414,(R u1 Z13 1)⟩,⟨Z737,Z4248,Z737,Z737⟩,⟨Z1495,Z5396,Z1495,Z1495⟩,⟨(R u48 Z2247 48),Z6466,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3352,Z7754,(R u65 Z206 65)⟩,⟨(R u91 Z954 91),(R Z4556 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5724,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2420,Z6726,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z398 1),Z3583,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1127,Z4976,Z1127,Z1127⟩,⟨(R u53 Z1874 53),Z5980,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6987,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u78 Z629 78),Z3801,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1299,Z5181,Z1299,Z1299⟩,⟨Z2024,Z6234,Z2024,Z2024⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7185,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u116 Z3092 116),Z7453,(R u65 Z33 65)⟩,⟨Z754,Z4308,Z754,Z754⟩,⟨Z1533,Z5541,Z1533,Z1533⟩,⟨Z2319,Z6520,Z2319,Z2319⟩⟩,⟨⟨(R u78 Z262 78),Z3412,Z7819,(R u78 Z262 78)⟩,⟨(R u68 Z1010 68),Z4612,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1735,(R Z5763 u106 106),Z1735,Z1735⟩,⟨(R Z2452 u112 112),Z6853,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R Z466 u14 14),Z3641,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1163,(R Z5018 u106 106),Z1163,Z1163⟩,⟨Z1935,Z6034,Z1935,Z1935⟩,⟨(R u53 Z2724 53),Z7023,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3862,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1337,Z5229,Z1337,Z1337⟩,⟨(R Z2078 u112 112),Z6306,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R u120 Z2909 120) u128 128),Z7248,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3183,Z7513,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z840 65),Z4412,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1569,Z5575,Z1569,Z1569⟩,⟨(R u48 Z2351 48),Z6578,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z327,Z3465,Z327,Z327⟩,⟨(R u117 Z1065 117),Z4688,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1790,Z5806,Z1790,Z1790⟩,⟨(R u48 Z2472 48),Z6911,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u91 Z535 91),Z3688,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5056,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z1965,Z6080,Z1965,Z1965⟩,⟨(R u117 Z2743 117),Z7076,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3886,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1388 91),Z5291,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2157,Z6340,Z2157,Z2157⟩,⟨(R u121 Z2937 121),Z7299,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3263,Z7608,(R u68 Z164 68)⟩,⟨Z901,Z4510,Z901,Z901⟩,⟨(R u91 Z1597 91),Z5678,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u48 Z2404 48),Z6654,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3527,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1105,Z4732,Z1105,Z1105⟩,⟨(R u4 Z1825 4),Z5856,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,Z6936,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z580 68),Z3741,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨Z1999,Z6148,Z1999,Z1999⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7137,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z717,Z4127,Z717,Z717⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5362,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2221,Z6409,Z2221,Z2221⟩,⟨(R u57 Z2953 57),Z7365,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z3029 91) 121),Z7428,(R u65 Z21 65)⟩,⟨Z742,Z4266,Z742,Z742⟩,⟨Z1499,Z5409,Z1499,Z1499⟩,⟨Z2276,Z6474,Z2276,Z2276⟩⟩,⟨⟨(R u65 Z213 65),Z3359,Z7763,(R u65 Z213 65)⟩,⟨Z970,(R Z4570 u106 106),Z970,Z970⟩,⟨(R u65 Z1692 65),Z5740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z6755,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z422 65),Z3591,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1135,(R Z4992 u106 106),Z1135,Z1135⟩,⟨(R u117 Z1903 117),Z5990,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u116 Z2699 116) 120),Z6995,(R u120 (R u116 Z2699 116) 120),(R u120 (R u116 Z2699 116) 120)⟩⟩,⟨⟨(R u78 Z634 78),Z3808,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨Z2028,Z6260,Z2028,Z2028⟩,⟨(R u117 Z2844 117),Z7192,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3105,Z7457,(R u4 (R u1 Z38 1) 4)⟩,⟨Z758,Z4312,Z758,Z758⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5549 u106 106),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2325,Z6538,Z2325,Z2325⟩⟩,⟨⟨(R u78 Z274 78),Z3420,Z7833,(R u78 Z274 78)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4620,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1750,(R Z5776 u106 106),Z1750,Z1750⟩,⟨(R u48 Z2459 48),Z6886,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z490 u106 106),Z3647,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1172,Z5027,Z1172,Z1172⟩,⟨Z1945,Z6046,Z1945,Z1945⟩,⟨(R u53 Z2728 53),Z7037,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3873,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1368 91),Z5255,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2093 57),Z6312,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2921 57),Z7259,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3208 u128 128),Z7528,(R u4 Z152 4)⟩,⟨(R u65 Z854 65),Z4420,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1582 96),Z5580,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u48 Z2359 48),Z6602,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z332,Z3472,Z332,Z332⟩,⟨Z1076,Z4704,Z1076,Z1076⟩,⟨Z1797,Z5815,Z1797,Z1797⟩,⟨Z2507,Z6920,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z548 4),Z3712,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1211,Z5076,Z1211,Z1211⟩,⟨Z1972,Z6092,Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z7085,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z705,(R Z4082 u106 106),Z705,Z705⟩,⟨(R u91 Z1392 91),Z5304,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2162,Z6362,Z2162,Z2162⟩,⟨(R u121 Z2941 121),Z7303,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u64 (R u48 Z3276 48) 64),Z7678,(R u68 Z168 68)⟩,⟨Z913,Z4520,Z913,Z913⟩,⟨(R u96 Z1635 96),Z5686,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u48 Z2408 48),Z6662,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3538,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1113,Z4935,Z1113,Z1113⟩,⟨(R u4 Z1836 4),Z5866,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2606,Z6941,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z587 68),Z3761,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1270 121),Z5146,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2004,Z6160,Z2004,Z2004⟩,⟨(R u117 Z2784 117),Z7158,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z721,Z4146,Z721,Z721⟩,⟨(R u96 Z1431 96),Z5372,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2228,Z6426,Z2228,Z2228⟩,⟨(R u121 Z2973 121),Z7383,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3039 121),Z7438,(R u65 Z25 65)⟩,⟨Z746,(R Z4275 u106 106),Z746,Z746⟩,⟨Z1509,Z5417,Z1509,Z1509⟩,⟨(R (R Z2291 u106 106) u112 112),Z6484,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨Z225,Z3376,Z7776,Z225⟩,⟨(R u4 Z982 4),(R Z4584 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),Z5746,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2444,Z6781,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z430 65),Z3596,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1146,(R Z5002 u106 106),Z1146,Z1146⟩,⟨(R u117 Z1911 117),Z6000,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7003,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z645,Z3833,Z645,Z645⟩,⟨Z1317,Z5205,Z1317,Z1317⟩,⟨(R u48 Z2032 48),Z6278,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2848 117),Z7197,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 (R u53 Z3123 53) 57),Z7475,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u78 Z786 78),(R Z4382 u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5556,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2342,Z6548,Z2342,Z2342⟩⟩,⟨⟨Z301,Z3427,Z301,Z301⟩,⟨(R u53 Z1038 53),Z4642,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1764 u106 106),(R Z5781 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u48 Z2463 48),Z6901,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z517 u27 27),Z3672,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1178,Z5035,Z1178,Z1178⟩,⟨Z1949,Z6061,Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z7053,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3878,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1374 91),(R Z5274 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2125 121),Z6322,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),Z7267,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u64 Z3217 64),Z7541,(R u4 Z156 4)⟩,⟨Z882,Z4478,Z882,Z882⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5660,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2382,Z6616,Z2382,Z2382⟩⟩,⟨⟨(R u4 Z339 4),Z3491,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1090,Z4724,Z1090,Z1090⟩,⟨Z1808,Z5827,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6925,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z3721,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5086,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z1976,Z6122,Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z7113,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z709,Z4092,Z709,Z709⟩,⟨(R (R Z1417 u27 27) u32 32),Z5311,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2207,Z6372,Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z7329,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3321,Z7719,(R u68 Z172 68)⟩,⟨Z917,Z4536,Z917,Z917⟩,⟨(R u96 Z1643 96),Z5700,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2412,Z6678,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z377 68),Z3547,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1117,Z4941,Z1117,Z1117⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5914,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R Z2635 u52 52),Z6952,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z595,Z3778,Z595,Z595⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5154 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2010,Z6193,Z2010,Z2010⟩,⟨(R u117 Z2789 117),Z7176,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z725,Z4166,Z725,Z725⟩,⟨(R u96 Z1439 96),(R Z5379 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2237,Z6450,Z2237,Z2237⟩,⟨(R u121 Z2979 121),Z7392,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3058 64),Z7447,(R u65 Z29 65)⟩,⟨Z750,Z4290,Z750,Z750⟩,⟨(R u96 Z1528 96),Z5531,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩⟩,⟨⟨(R Z249 u14 14),Z3385,Z7787,(R Z249 u14 14)⟩,⟨(R u68 Z1002 68),Z4590,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1723,(R Z5753 u106 106),Z1723,Z1723⟩,⟨(R Z2448 u112 112),Z6798,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z450,Z3632,Z450,Z450⟩,⟨Z1158,Z5010,Z1158,Z1158⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7011,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u78 Z681 78),Z3840,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨(R u120 Z2062 120),Z6298,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 (R u116 Z2897 116) 120),Z7205,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 (R u117 Z3149 117) 121),Z7483,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4392,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u78 Z1546 78),Z5564,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2347,Z6554,Z2347,Z2347⟩⟩,⟨⟨Z315,Z3445,Z315,Z315⟩,⟨(R u117 Z1058 117),Z4676,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1782,(R Z5788 u106 106),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6907,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z526,Z3682,Z526,Z526⟩,⟨Z1182,Z5049,Z1182,Z1182⟩,⟨Z1957,Z6072,Z1957,Z1957⟩,⟨(R u117 Z2739 117),Z7070,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3882,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u91 Z1379 91),Z5282,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2147,Z6333,Z2147,Z2147⟩,⟨(R u121 Z2933 121),Z7295,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3258 u128 128),Z7557,(R u68 Z160 68)⟩,⟨Z890,Z4502,Z890,Z890⟩,⟨(R u91 Z1590 91),(R Z5669 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6638,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3500,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1100,Z4728,Z1100,Z1100⟩,⟨Z1816,Z5836,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6929,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z3735,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5112,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z1984,Z6132,Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z7129,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z713,Z4116,Z713,Z713⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5338,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2216,Z6386,Z2216,Z2216⟩,⟨(R u57 Z2949 57),Z7353,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3337,Z7737,(R u1 Z176 1)⟩,⟨(R Z942 u27 27),Z4548,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1653 96),(R Z5714 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2416,Z6716,Z2416,Z2416⟩⟩,⟨⟨Z387,Z3566,Z387,Z387⟩,⟨Z1123,Z4949,Z1123,Z1123⟩,⟨(R u68 Z1862 68),Z5962,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2646 116),Z6976,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z621 u14 14),Z3784,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1291,Z5169,Z1291,Z1291⟩,⟨Z2018,Z6212,Z2018,Z2018⟩,⟨(R u53 Z2820 53),Z7181,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z732,Z4186,Z732,Z732⟩,⟨Z1470,Z5387,Z1470,Z1470⟩,⟨Z2241,Z6458,Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z7402,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33533 ok33533)
