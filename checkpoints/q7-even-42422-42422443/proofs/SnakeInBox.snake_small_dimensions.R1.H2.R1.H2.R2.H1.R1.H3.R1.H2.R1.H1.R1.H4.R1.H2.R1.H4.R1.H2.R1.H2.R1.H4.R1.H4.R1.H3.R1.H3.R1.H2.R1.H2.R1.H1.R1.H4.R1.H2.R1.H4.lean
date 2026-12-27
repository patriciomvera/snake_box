import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s38216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260681) (lf 1153035866567475262) (lf 90117)) (node (lf 12013887651) (lf 117656804573260) (lf 12013887651) (lf 12013887651)) (node (lf 4094042145) (lf 8855446061760190873654) (lf 4094042145) (lf 4094042145)) (node (lf 1843297) (lf 1022420480244023328) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3473723) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1135024762768031830) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996939) (lf 1135020364117164108) (lf 5167996939) (lf 5167996939)) (node (lf 1007725) (lf 1022439174357893188) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 8264979109117012951084) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595473) (lf 9372081009808703979598) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792527724592) (lf 7231862348601457147924) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12550627467) (lf 837768495663366196) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 9298086853637220974644) (lf 1531963) (lf 1531963)) (node (lf 12691792317210304249880) (lf 9372026978707803340900) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577781943) (lf 7969840206738331500580) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 139646903238732) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1008908577555447866) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 1022439172210409508) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1144034161046044762) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7315529805) (lf 1144031961552699468) (lf 7315529805) (lf 7315529805)) (node (lf 1958091) (lf 140754334449752) (lf 1958091) (lf 1958091))) (node (node (lf 84023517546404981246148614) (lf 3449251) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 9298086849239174463532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 1144037459110920276) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 1153024868766679062) (lf 974947) (lf 974947))) (node (node (lf 103364831690892) (lf 1080962875541815348) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227824150620029082) (lf 9371972909123995729972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020317460381850) (lf 1022431474018287628) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 7674674293757002055728) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1613957) (lf 3244321) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 1144027563976278094) (lf 3825606697) (lf 3825606697)) (node (lf 118210990497987) (lf 1080966172667183162) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859747) (lf 1022431476434206768) (lf 1859747) (lf 1859747))) (node (node (lf 13892706443) (lf 3473751) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731336846) (lf 1144039658604183652) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858300559) (lf 1144040757645852748) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501005) (lf 1153035863212032012) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 98965106622469) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091763) (lf 9371927868729675431980) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 8855446079352376918102) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 6789194540624220913696) (lf 2056371) (lf 2056371))) (node (node (lf 12819062927) (lf 1008906381149601846) (lf 12819062927) (lf 12819062927)) (node (lf 12685107381) (lf 927841584031563830) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034767) (lf 1022413882368851988) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089087) (lf 8191291214212866113584) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417387) (lf 138547391594580) (lf 1417387) (lf 1417387)) (node (lf 5973286981) (lf 8855446063959214129210) (lf 5973286981) (lf 5973286981)) (node (lf 16175128805) (lf 1022421581634715708) (lf 16175128805) (lf 16175128805))) (node (node (lf 14026940559) (lf 3318163) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 810742496027377708) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 8486484171881704013902) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 1153024868229808142) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 963864887317676076) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 9297978767246163886132) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 8855473103149164445786) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 7305793446681575456800) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297089471455625232) (lf 981886982274367546) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325111) (lf 1026920777310175286) (lf 12819325111) (lf 12819325111)) (node (lf 123710025162959) (lf 1022431474689376278) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304358904033) (lf 7674701321951836094524) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 1153035866970128452) (lf 155659)) (node (lf 88253503491431971867082756) (lf 119855827861580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969645944864) (lf 8855464076158700388406) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690018385) (lf 1022431475360464928) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1812062219) (lf 3375425) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 1008926169741606917) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198019) (lf 123151745450060) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 1022435875957178438) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 927836086473424940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229322158224) (lf 1135024762163740756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507191877809) (lf 7231952420594004721684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805797005) (lf 927840488210939956) (lf 10805797005) (lf 10805797005)) (node (lf 33539064422427) (lf 1080962874132299828) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 9372081023002843512934) (lf 14564384921) (lf 14564384921)) (node (lf 2023641) (lf 1153029267752779812) (lf 2023641) (lf 2023641)))) (node (node (node (lf 1597579) (lf 3162391) (lf 1597579) (lf 1597579)) (node (lf 12282306727) (lf 963883578881130574) (lf 12282306727) (lf 12282306727)) (node (lf 125907571876035) (lf 1135009369000869946) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345441441) (lf 1022424878693253158) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11610988683) (lf 3490125) (lf 11610988683) (lf 11610988683)) (node (lf 12819243175) (lf 1035951068658057312) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 1135026961187029068) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 6493947545257412608012) (lf 2056395) (lf 2056395))) (node (node (lf 12282175639) (lf 3391869) (lf 12282175639) (lf 12282175639)) (node (lf 9002857884217955877012) (lf 1026915279752036396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933445) (lf 1080990361923141716) (lf 5704933445) (lf 5704933445)) (node (lf 111830139851395718072385586) (lf 8191291199919214952470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797007) (lf 1144013270325116980) (lf 10805797007) (lf 10805797007)) (node (lf 1548349) (lf 9372026952319524274228) (lf 1548349) (lf 1548349)) (node (lf 8389402715) (lf 140754333827084) (lf 8389402715) (lf 8389402715)) (node (lf 1007675) (lf 7231970450385677025328) (lf 1007675) (lf 1007675)))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 1384615) (lf 119855693643860) (lf 1384615) (lf 1384615)) (node (lf 127008023044291) (lf 8265105217603160948794) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 140749300326448) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731791) (lf 3227993) (lf 2214731791) (lf 2214731791)) (node (lf 7583703081) (lf 1080990363466727526) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 963883575726997582) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517101) (lf 1153003977508569102) (lf 16980517101) (lf 16980517101))) (node (node (lf 5973155865) (lf 810742499986800684) (lf 5973155865) (lf 5973155865)) (node (lf 101717107859607) (lf 9298167914032467279916) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110882003) (lf 8855473100950141190230) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 1153018272367902752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966513807) (lf 1080963975053443126) (lf 14966513807) (lf 14966513807)) (node (lf 16980091067) (lf 1008906378532192310) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701903) (lf 1022425976996937748) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544365527102) (lf 1153043562209460272) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1646727) (lf 3375413) (lf 1646727) (lf 1646727)) (node (lf 1400995) (lf 139646903238740) (lf 1400995) (lf 1400995)) (node (lf 14564270279) (lf 9298185936127558189114) (lf 14564270279) (lf 14564270279)) (node (lf 1892553) (lf 1022435875286089788) (lf 1892553) (lf 1892553))) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 8412526040109193527340) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434569) (lf 8412724217184495861838) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974511) (lf 1153030365788028942) (lf 1974511) (lf 1974511))) (node (node (lf 1270064576834265098) (lf 1026915281966759980) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825655833) (lf 8043618184630142189620) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 9372081016405773746266) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 1153030366995988512) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813465) (lf 1035930177802911802) (lf 15100813465) (lf 15100813465)) (node (lf 1564855) (lf 8043744286519220420662) (lf 1564855) (lf 1564855)) (node (lf 17114603743) (lf 140754333909014) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124345056) (lf 1153029269363392572) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 548883) (lf 3326221) (lf 1153040265150922822) (lf 548883)) (node (lf 125906229436579) (lf 126452763508812) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 9371981917422762115126) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 140754333990944) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 1026940570734198874) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 138546787287116) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1022435876628267088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981059645284720644) (lf 3539313) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740197) (lf 1008900880974053420) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069898621072) (lf 1035947767908483156) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 1153025968144105492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684845197) (lf 98965106884660) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 9298122882434240004148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1022399588180606988) (lf 1794139) (lf 1794139)) (node (lf 2007257) (lf 1153018272770555942) (lf 2007257) (lf 2007257)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 1008919575154917454) (lf 15503646887) (lf 15503646887)) (node (lf 125357547602052) (lf 8265069188806141919290) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153045214564843680) (lf 140752723427366) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1215980696489771014) (lf 3457359) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16040583345) (lf 1144037459580928096) (lf 16040583345) (lf 16040583345)) (node (lf 61029271347279) (lf 1080987063388209228) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941613) (lf 1153009474932572172) (lf 1941613) (lf 1941613))) (node (node (lf 14429905047) (lf 3539325) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930791) (lf 8043744281021662281772) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852466261) (lf 1144046255204073556) (lf 7852466261) (lf 7852466261)) (node (lf 2007251) (lf 1153024869035114522) (lf 2007251) (lf 2007251))) (node (node (lf 12819112087) (lf 100064484229174) (lf 12819112087) (lf 12819112087)) (node (lf 33539064504365) (lf 837769591886659638) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510256205) (lf 1022420479036063758) (lf 6510256205) (lf 6510256205)) (node (lf 2056379) (lf 1153024870511509552) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 123151745449991) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 8265123232001670463546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1022420481854636088) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3391835) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1144040758250029158) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 1135020364117213262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 1153009475066789902) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877015) (lf 837764097751072812) (lf 14563877015) (lf 14563877015)) (node (lf 135802505322647) (lf 9298185928430976794668) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653084887) (lf 8412724223781565628506) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 1153022670414479392) (lf 8389566517) (lf 8389566517))) (node (node (lf 999887088542466190) (lf 1144014369970962486) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 16980091053) (lf 1135007169977614390) (lf 16980091053) (lf 16980091053)) (node (lf 69825364418639) (lf 1022405086409916438) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099734106302) (lf 1153024871048380472) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646725) (lf 3408183) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 981902375571374166) (lf 12550758539) (lf 12550758539)) (node (lf 1646789) (lf 9372026955618059157562) (lf 1646789) (lf 1646789)) (node (lf 16175112361) (lf 1022424880303865918) (lf 16175112361) (lf 16175112361))) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 819749695819005996) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 9371954909019137376334) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 1153040261392826382) (lf 17114718415) (lf 17114718415))) (node (node (lf 1532059) (lf 1080958477629521964) (lf 1532059) (lf 1532059)) (node (lf 101717107974313) (lf 98961684267060) (lf 101717107974313) (lf 101717107974313)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 8191327234213792120864) (lf 2089207) (lf 2089207))) (node (node (lf 1335331) (lf 1135009369739460666) (lf 1335331) (lf 1335331)) (node (lf 4228358201) (lf 9298122883533751631926) (lf 4228358201) (lf 4228358201)) (node (lf 140202699612367) (lf 1022418280818081818) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260675) (lf 1153035866433257532) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1153043564356943952) (lf 1335429)) (node (lf 8412490009117514285188) (lf 138546787221509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 927843783054819386) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 1022420480512458788) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 1080983766262743130) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921869) (lf 1026938369496236108) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 140751448006736) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 3473779) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 1144008871808434220) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 1026943867054456916) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 6789122477532624715798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12684796045) (lf 1008905281637974068) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559987) (lf 9371927873127721943092) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 1022418279878557708) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105529) (lf 1153030367398641702) (lf 2105529) (lf 2105529)))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 1080977169192976462) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 981886979388637242) (lf 56630687899719) (lf 56630687899719)) (node (lf 843875) (lf 1022421580829409328) (lf 843875) (lf 843875))) (node (node (lf 1187983) (lf 3244369) (lf 1187983) (lf 1187983)) (node (lf 855780697633505422) (lf 1080989263955099748) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465414) (lf 1135032458745249868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194605) (lf 1153024868095590412) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 3441023) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 8265123224305089069100) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1153035864151556122) (lf 2023635) (lf 2023635))) (node (node (lf 14966841505) (lf 100064484294710) (lf 14966841505) (lf 14966841505)) (node (lf 8389107765) (lf 8412553067204515938358) (lf 8389107765) (lf 8389107765)) (node (lf 1567320846489043028) (lf 140752723230734) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 9445872513900345131196) (lf 1153029268558086192) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 204817) (lf 3244331) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 126452897726548) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 9298140900131284402234) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 1022431476971077688) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219409) (lf 3342685) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 1144046255808168048) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125265038) (lf 8855401038958056620110) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 7674638246268285353998) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416458905) (lf 927836090298646572) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 9372026947921477763116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 9371954915616207143002) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 8191201133424225517600) (lf 2072821) (lf 2072821))) (node (node (lf 999903581216882830) (lf 102263507550266) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 8523341883) (lf 9298086854736732602422) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195735) (lf 1022418280549646358) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249067261) (lf 7969876246530466807864) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1384601) (lf 3309881) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 1035945570965700694) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 981897974504865868) (lf 1663051) (lf 1663051)) (node (lf 1974441) (lf 140754334236734) (lf 1974441) (lf 1974441))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 9371765739143089799212) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461164236816) (lf 9298194954321929224270) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662171728) (lf 1153003977911222292) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14698111115) (lf 1135001673158066220) (lf 14698111115) (lf 14698111115)) (node (lf 12416639129) (lf 1080962874132234292) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 9372026976508780085344) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783975) (lf 7231916400593078714404) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 113258757996620) (lf 11476967587) (lf 11476967587)) (node (lf 4228325409) (lf 8855419040162426601526) (lf 4228325409) (lf 4228325409)) (node (lf 14967038159) (lf 1022407286104293408) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 1153029269497610302) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 1153040264614051902) (lf 155653)) (node (lf 8338730055520019054755) (lf 119852807847941) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 3825606689) (lf 9298167919530025418806) (lf 3825606689) (lf 3825606689)) (node (lf 6510338137) (lf 1022421579755667488) (lf 6510338137) (lf 6510338137))) (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1135024762902249558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302214723) (lf 1144027563506122828) (lf 5302214723) (lf 5302214723)) (node (lf 892971) (lf 140752723673156) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 8412553061706957799468) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353737) (lf 981902372551442516) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952559) (lf 7969732111551181389844) (lf 17248952559) (lf 17248952559))) (node (node (lf 14698111115) (lf 837768495797583924) (lf 14698111115) (lf 14698111115)) (node (lf 34638710399019) (lf 9371873829932193398836) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272279) (lf 9372081021903331885156) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 1153024869706203172) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 10846928731713944436742) (lf 139647037456460) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926090784102505085681668) (lf 1026922976333365306) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345490593) (lf 140752723410980) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 9887797121270128132100) (lf 3260743) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 1144034161180262490) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448781) (lf 1008926169741606988) (lf 5436448781) (lf 5436448781)) (node (lf 1958059) (lf 140752723886174) (lf 1958059) (lf 1958059))) (node (node (lf 10256777044238889312262) (lf 3187075) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 963864884029325356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1080989262411497556) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 1153025968278323222) (lf 974899) (lf 974899))) (node (node (lf 103364428988556) (lf 1080962875676033076) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227824150619963546) (lf 9298194940028278063156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956382669815962) (lf 1022435872064864268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 8191183127821809025072) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3277089) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 1144027564110495822) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 1135009369000935482) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 936845487771353136) (lf 1876069) (lf 1876069))) (node (node (lf 1695887) (lf 3490135) (lf 1695887) (lf 1695887)) (node (lf 1071961176328683662) (lf 1144039658134208519) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609573945543) (lf 1135039055815114828) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389500973) (lf 1153002877996924942) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 100064618266629) (lf 5972893717) (lf 5972893717)) (node (lf 101717107957927) (lf 8412724198492798189612) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 9298167937122211463254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 6936768493214165762080) (lf 1859795) (lf 1859795))) (node (node (lf 14966546575) (lf 1026920779524898870) (lf 14966546575) (lf 14966546575)) (node (lf 139100906021045) (lf 100061195894838) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701915) (lf 1022418280415428628) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529118) (lf 1153035865627951152) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1187975) (lf 3522861) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 138546787287047) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 9298167921729048674362) (lf 5973352521) (lf 5973352521)) (node (lf 1892581) (lf 1022424880169648188) (lf 1892581) (lf 1892581))) (node (node (lf 10805715085) (lf 3342687) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 810742496564248620) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 8855419053356566134862) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1153025967741452302) (lf 16175194343) (lf 16175194343))) (node (node (lf 1270046982567772170) (lf 981879285692973100) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825655861) (lf 9371765743541136310324) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 9371981937213971415130) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7674728328156437577760) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319065) (lf 981886982408585274) (lf 1319065) (lf 1319065)) (node (lf 1564859) (lf 1080963973643927606) (lf 1564859) (lf 1564859)) (node (lf 15101321431) (lf 1022435872735952918) (lf 15101321431) (lf 15101321431)) (node (lf 17249050865) (lf 7969849227131725791292) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 286731) (lf 3244301) (lf 8191291226307494019142) (lf 286731)) (node (lf 88255274378863047984037892) (lf 123154228576332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969377509408) (lf 9298185933928534933558) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 53332690018337) (lf 1022435873407041568) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2885804043) (lf 3408193) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511141) (lf 1008926172224684122) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698537163) (lf 125351037141068) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 1022439174492110918) (lf 811051) (lf 811051))) (node (node (lf 10182836929063844724740) (lf 3441009) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 94563637755948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360086160) (lf 1144031961552699476) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248952557) (lf 7969822183543728963604) (lf 17248952557) (lf 17248952557))) (node (node (lf 12684894363) (lf 927840488345157684) (lf 12684894363) (lf 12684894363)) (node (lf 34638576050203) (lf 1135006070466052148) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272265) (lf 9372081028500401651824) (lf 15101272265) (lf 15101272265)) (node (lf 2023609) (lf 1153030367264423972) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 963883579015348302) (lf 12282290339) (lf 12282290339)) (node (lf 109964384813188) (lf 1144016568389828666) (lf 109964384813188) (lf 109964384813188)) (node (lf 141302345375905) (lf 1022425978204897318) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11611021453) (lf 3359055) (lf 11611021453) (lf 11611021453)) (node (lf 11879637135) (lf 1080987064931844192) (lf 11879637135) (lf 11879637135)) (node (lf 52232238784587) (lf 1144034160575987788) (lf 52232238784587) (lf 52232238784587)) (node (lf 2056363) (lf 6493974566855176880140) (lf 2056363) (lf 2056363))) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 1080958476085788716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933397) (lf 1135033558256894036) (lf 5704933397) (lf 5704933397)) (node (lf 2023669) (lf 1153035863883120662) (lf 2023669) (lf 2023669))) (node (node (lf 12819112091) (lf 1144013270459334708) (lf 12819112091) (lf 12819112091)) (node (lf 4094124085) (lf 9372080995515052818484) (lf 4094124085) (lf 4094124085)) (node (lf 6107603021) (lf 1022405085873045518) (lf 6107603021) (lf 6107603021)) (node (lf 2072827) (lf 7305757426680649449520) (lf 2072827) (lf 2072827)))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 119855827861588) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 8412679170193105797178) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 140752723509296) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288473615) (lf 3277145) (lf 3288473615) (lf 3288473615)) (node (lf 7583703057) (lf 1135033558861054054) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 981897974504915022) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177901) (lf 1153006176531857422) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268893333) (lf 819749699107340332) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841255) (lf 9371954890327439704108) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 9298194958719975735382) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 6936804522011184791584) (lf 2007157) (lf 2007157))) (node (node (lf 14966841495) (lf 1135007170581987382) (lf 14966841495) (lf 14966841495)) (node (lf 12685058221) (lf 1026920777310109750) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 1022435872601735188) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 7010609525898806263864) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1187973) (lf 3424565) (lf 1187973) (lf 1187973)) (node (lf 1532075) (lf 139646433132551) (lf 1532075) (lf 1532075)) (node (lf 1646791) (lf 9371972912422530613306) (lf 1646791) (lf 1646791)) (node (lf 1892521) (lf 1022439173821022268) (lf 1892521) (lf 1892521))) (node (node (lf 14027071633) (lf 3391845) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 8486511193479468286030) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 8191291195521168441358) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404369013426299748362) (lf 1026915282100977708) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 3825639465) (lf 8264979113515059462196) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 8855464099248444571744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7969930276531855818784) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813457) (lf 1080966174076698682) (lf 15100813457) (lf 15100813457)) (node (lf 17114325175) (lf 8265105215404137693238) (lf 17114325175) (lf 17114325175)) (node (lf 122610245099727) (lf 1022405086678351898) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162371) (lf 1153030368875036732) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 1153043563685855302) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 126452897726540) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 9298239977124063477814) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 1022408385884373028) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 1026940570868416602) (lf 130304007577741) (lf 130304007577741)) (node (lf 981897982089117834) (lf 139646433132620) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958125) (lf 1022439175163199568) (lf 1958125) (lf 1958125))) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 1026915279751970860) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1080983764853276756) (lf 1728595) (lf 1728595)) (node (lf 17248952529) (lf 7674728321559367811092) (lf 17248952529) (lf 17248952529))) (node (node (lf 10805747853) (lf 963869285229969460) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550600218) (lf 8265123228703135580212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087579) (lf 1022401787203895308) (lf 6376087579) (lf 6376087579)) (node (lf 2007225) (lf 1153022670817132582) (lf 2007225) (lf 2007225)))) (node (node (node (lf 106501) (lf 3326231) (lf 106501) (lf 106501)) (node (lf 8486322021408760414342) (lf 1008919575289135182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125357748953220) (lf 8855364999165921312826) (lf 125357748953220) (lf 125357748953220)) (node (lf 9445746397715736690848) (lf 140754334040102) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9961593089371192508422) (lf 3490127) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819193999) (lf 1144037459715145824) (lf 12819193999) (lf 12819193999)) (node (lf 52232238784527) (lf 1135030259721961548) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194661) (lf 1153011673955860492) (lf 7584194661) (lf 7584194661))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 8265105209906579554348) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973385237) (lf 1144052852273938516) (lf 5973385237) (lf 5973385237)) (node (lf 2007219) (lf 1153025968546758682) (lf 2007219) (lf 2007219))) (node (node (lf 14966595735) (lf 100064618446902) (lf 14966595735) (lf 14966595735)) (node (lf 68723570860085) (lf 7896044233139708969014) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402709) (lf 1022424877082640398) (lf 8389402709) (lf 8389402709)) (node (lf 2072701) (lf 1153025970023153712) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1630343) (lf 3227943) (lf 1630343) (lf 1630343)) (node (lf 1450153) (lf 123154362794068) (lf 1450153) (lf 1450153)) (node (lf 8486466157489772093574) (lf 8412697184591615311930) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012121219142) (lf 1022421581366280248) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 3473755) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 1135039056419192944) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 1144027563506171982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366828) (lf 1153011674090078222) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10805780629) (lf 94566926090284) (lf 10805780629) (lf 10805780629)) (node (lf 135801968320663) (lf 9371972904725949218860) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 8486511200076538052698) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564565) (lf 7010609512704666730528) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581619568790) (lf 102263507484730) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1135011022429913260) (lf 1144014369366573110) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12913153249393756520526) (lf 1022407285433204758) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 9445881521099733975230) (lf 7305766438277950718008) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1253521) (lf 3424567) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 1008923973335646294) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 9372080998813587701818) (lf 14564335817) (lf 14564335817)) (node (lf 1876169) (lf 1022431477373730878) (lf 1876169) (lf 1876169))) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 8264961094718503436332) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 8855464089352839921742) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089199) (lf 1153043559927758862) (lf 2089199) (lf 2089199))) (node (node (lf 1794203) (lf 1135001672419213317) (lf 1794203) (lf 1794203)) (node (lf 101717107974297) (lf 963869282075770932) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348821) (lf 9298194964217533874272) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 1153040262600785952) (lf 2023655) (lf 2023655))) (node (node (lf 2617548835) (lf 1144016568860000314) (lf 2617548835) (lf 2617548835)) (node (lf 4228358193) (lf 9371909859828724056118) (lf 4228358193) (lf 4228358193)) (node (lf 14967070927) (lf 1022420479841370138) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 8191327249606954909756) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1153043564893814872) (lf 1597573)) (node (lf 8412526037914533249156) (lf 138547391594572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 102260219150394) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490649) (lf 1130506871569350692) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1080983766396960858) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448837) (lf 1035945568885194828) (lf 5436448837) (lf 5436448837)) (node (lf 1941675) (lf 140754334384208) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 927836086876094508) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 1035951066443415636) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 1153009475603660822) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 846764701211852940) (lf 1026919680013271092) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559963) (lf 8855446060660679245876) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126021967331868874) (lf 1022420478901846028) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17248755897) (lf 1153035864956862502) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1155205) (lf 3277083) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 1080977169327194190) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 1008908577555513402) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1022424879364341808) (lf 1876195) (lf 1876195))) (node (node (lf 13892722831) (lf 3260753) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176731369638) (lf 1135032459349426276) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929465358) (lf 1144039658134208588) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501029) (lf 1153025967607234572) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 3473791) (lf 3825410071) (lf 3825410071)) (node (lf 65424633159703) (lf 8412697176895033917484) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 9298140915524447191126) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 10403111055) (lf 963870384875814966) (lf 10403111055) (lf 10403111055)) (node (lf 8389107757) (lf 8855274924974350483510) (lf 8389107757) (lf 8389107757)) (node (lf 1567320846489043020) (lf 140754333843470) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1153060609606975676) (lf 8191246178216592326704) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 598033) (lf 3375405) (lf 598033) (lf 598033)) (node (lf 3959775267) (lf 131950321729620) (lf 3959775267) (lf 3959775267)) (node (lf 5436416071) (lf 9371927876426256826426) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 1022435875017654328) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956877) (lf 3162463) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833297) (lf 1144052852743716988) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092016033906830) (lf 9298122896727891165262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 8191147080333092323342) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563942553) (lf 94566926155820) (lf 14563942553) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 9372080991117006307372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 8855464095949909688410) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007269) (lf 1153024869437767712) (lf 2007269) (lf 2007269))) (node (node (lf 1318945) (lf 102263641767994) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 9371873831031705026614) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195727) (lf 1022420479572934678) (lf 123710025195727) (lf 123710025195727)) (node (lf 141304359002353) (lf 7969930289725995352120) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1646745) (lf 3359035) (lf 1646745) (lf 1646745)) (node (lf 26941055082509) (lf 1035945571099918422) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1008919572671742028) (lf 5302231115) (lf 5302231115)) (node (lf 1080990369708572840) (lf 1022425980218163268) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 837764093791649836) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573321) (lf 9371981930616901648462) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662171696) (lf 6789122476433113088020) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14698373275) (lf 1144008872278605868) (lf 14698373275) (lf 14698373275)) (node (lf 12416622761) (lf 1135006070465986612) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 9372081019704308629600) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 1153018272636338212) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 8926167116) (lf 12013838499) (lf 12013838499)) (node (lf 4228259873) (lf 9298140897932261146678) (lf 4228259873) (lf 4228259873)) (node (lf 17114587351) (lf 1022408385615937568) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 7969885257028256448574) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 1153043563148984382) (lf 155655)) (node (lf 1351717) (lf 119855693643852) (lf 1351717) (lf 1351717)) (node (lf 1441185969646010416) (lf 9371954895824997842998) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 6510338129) (lf 1022424878290599968) (lf 6510338129) (lf 6510338129))) (node (node (lf 1812045835) (lf 3522875) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 1144031962022789206) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 117653516222540) (lf 6107553867) (lf 6107553867)) (node (lf 909411) (lf 140754334285892) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 9297996777246626889772) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 1008923970718318676) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 7674638249566820237332) (lf 16175194321) (lf 16175194321))) (node (node (lf 14698373275) (lf 98964972601396) (lf 14698373275) (lf 14698373275)) (node (lf 34638710399003) (lf 981883680853753908) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509721) (lf 9298240003512342544486) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105591) (lf 1153025969217847332) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 113258623828046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1035930175722324026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 140754334023716) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9887797121270329483268) (lf 3342663) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488437388) (lf 1026943869269082208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167947789) (lf 1026940568519524428) (lf 5167947789) (lf 5167947789)) (node (lf 1859787) (lf 140754334498910) (lf 1859787) (lf 1859787))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759956) (lf 981879282807242796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981902380672499858) (lf 1135032458745249876) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 8191246163922941165590) (lf 811059) (lf 811059))) (node (node (lf 103364831641740) (lf 1135006071070359604) (lf 103364831641740) (lf 103364831641740)) (node (lf 9224218816401005428890) (lf 9371981916323250487348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510305365) (lf 1022439170599796748) (lf 6510305365) (lf 6510305365)) (node (lf 1040507) (lf 1153022671488221232) (lf 1040507) (lf 1040507)))) (node (node (node (lf 122887) (lf 3326241) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 117656670355540) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 1144016568389894202) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604257418382426180) (lf 1022435874480783408) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1187857) (lf 3178841) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1144039658738401380) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 1144046255204073548) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 7305586271203111387150) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 8926167047) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091751) (lf 8486511174787770613804) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 9371954913417183887446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 7010555469509138186272) (lf 1859763) (lf 1859763))) (node (node (lf 14966841499) (lf 1035927978779656246) (lf 14966841499) (lf 14966841499)) (node (lf 12685107373) (lf 963870381587398710) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 1022420479438716948) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902529086) (lf 8191327243009885143088) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253511) (lf 3244337) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 138547525812308) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 9371954898024021098554) (lf 13490512069) (lf 13490512069)) (node (lf 1974503) (lf 1022425979681292348) (lf 1974503) (lf 1974503))) (node (node (lf 11879456909) (lf 3490145) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8043591158634331406380) (lf 3959873587) (lf 3959873587)) (node (lf 44535523155985) (lf 9298140911126400680014) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114734831) (lf 7674728318260832927758) (lf 17114734831) (lf 17114734831))) (node (node (lf 1270064574753816586) (lf 981879285827190828) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 31339772813353) (lf 837768491838160948) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 9298239996915272777818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 1153029267484344352) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319057) (lf 1008908580172857402) (lf 1319057) (lf 1319057)) (node (lf 17114325179) (lf 1135007169977679926) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862863) (lf 1022439171270885398) (lf 140202833862863) (lf 140202833862863)) (node (lf 17249050849) (lf 8191210156016643063868) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548875) (lf 3260685) (lf 1153035867104346182) (lf 548875)) (node (lf 88255274414891845003001860) (lf 123154362794060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 9371972910223507357750) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1022439171941974048) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 1008926169741606919) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 126450682986572) (lf 13893197963) (lf 13893197963)) (node (lf 1007659) (lf 140752723689542) (lf 1007659) (lf 1007659))) (node (node (lf 10182981044251920580612) (lf 3457393) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025196665124454420) (lf 963864884029259820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080987069898670224) (lf 1008926169741606996) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175177937) (lf 7969840197942238478356) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403094669) (lf 98964972666932) (lf 10403094669) (lf 10403094669)) (node (lf 32439015923739) (lf 1144013269855010868) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272217) (lf 1022395190134030348) (lf 15101272217) (lf 15101272217)) (node (lf 16577667257) (lf 1153035864822644772) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1597587) (lf 3227927) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 981897977390645326) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 927843783457488954) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976446263456) (lf 1022431475763118118) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 774698310208405636) (lf 3408207) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468647) (lf 1135030260326170720) (lf 16040468647) (lf 16040468647)) (node (lf 52232238784583) (lf 1026943867054456908) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 7231844329804901122060) (lf 1663147) (lf 1663147))) (node (node (lf 12282159251) (lf 3441021) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 1135001672419541036) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1144040757645852756) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 1153018271965249562) (lf 2056437) (lf 2056437))) (node (node (lf 14966595739) (lf 837769595174993974) (lf 14966595739) (lf 14966595739)) (node (lf 4094124077) (lf 837769591349788726) (lf 4094124077) (lf 4094124077)) (node (lf 8389353557) (lf 1022413881966198798) (lf 8389353557) (lf 8389353557)) (node (lf 2089211) (lf 7674692308155511570480) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1171591) (lf 3260709) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 123151745449989) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 8855401027962940342330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369543845) (lf 140749300523056) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957263) (lf 3293529) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1135033558995271782) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 113813078204559) (lf 1008919572671791182) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 6493974567954688507918) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780631) (lf 819749699241558060) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 8486529189186280128556) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 9298239994716249522262) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7010591498306157215776) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966841487) (lf 1135007170716205110) (lf 14966841487) (lf 14966841487)) (node (lf 139100905971885) (lf 1035927976699068470) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 140752723279892) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358756543) (lf 7674692312553558081592) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1253509) (lf 3473717) (lf 1253509) (lf 1253509)) (node (lf 1400971) (lf 139647037456468) (lf 1400971) (lf 1400971)) (node (lf 14027399365) (lf 9298194943326812946490) (lf 14027399365) (lf 14027399365)) (node (lf 1974501) (lf 140752723607612) (lf 1974501) (lf 1974501))) (node (node (lf 14027202705) (lf 3424613) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434513) (lf 8855446074954330406990) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 1153035863346249742) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269907) (lf 1035922481221517356) (lf 1269907) (lf 1269907)) (node (lf 3825639449) (lf 9297996781644673400884) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 9298185957018279116896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 8191291205416773091360) (lf 7986798647) (lf 7986798647))) (node (node (lf 15100813465) (lf 1080966174210916410) (lf 15100813465) (lf 15100813465)) (node (lf 17114325175) (lf 8412679167994082541622) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 1022407285701640218) (lf 140202699612375) (lf 140202699612375)) (node (lf 3187075) (lf 7969930291925018607676) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 8191327260602071187536) (lf 1138821)) (node (lf 125906229502117) (lf 131950321729612) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 9372026953419035902006) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 1022413883442593828) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3195205) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 1035947769988956250) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 981902372551442508) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941731) (lf 140751447810128) (lf 1941731) (lf 1941731))) (node (node (lf 12147925139) (lf 3391859) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1080958476085723180) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1135026961187029076) (lf 5839167571) (lf 5839167571)) (node (lf 17248952497) (lf 1153029266679037972) (lf 17248952497) (lf 17248952497))) (node (node (lf 12684894357) (lf 963869285364187188) (lf 12684894357) (lf 12684894357)) (node (lf 94905178115550791936065562) (lf 8855419039062914973748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 1022405085738827788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443449529) (lf 1153024869840420902) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 1026933973664432206) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 1153045214162190496) (lf 1022418282294476848) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1216014781417381894) (lf 3178833) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12819161231) (lf 1035953267547095140) (lf 12819161231) (lf 12819161231)) (node (lf 52232104534087) (lf 1144037459110920268) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389533805) (lf 7674638245168773726220) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 8412679162496524402732) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 8265123247394833252438) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 7674728324857902694426) (lf 2056439) (lf 2056439))) (node (node (lf 12819112079) (lf 927841587722567734) (lf 12819112079) (lf 12819112079)) (node (lf 68723570860077) (lf 8043618185729653817398) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402701) (lf 1022425976594284558) (lf 8389402701) (lf 8389402701)) (node (lf 14020088513050675347516) (lf 7674728336952530599984) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204807) (lf 3260711) (lf 204807) (lf 204807)) (node (lf 1515689) (lf 125353251864660) (lf 1515689) (lf 1515689)) (node (lf 8486466157489704943750) (lf 8486484160886587736122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 1022424879901212728) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288604689) (lf 3490139) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 1135039056553410672) (lf 16174686377) (lf 16174686377)) (node (lf 8781587041621250719886) (lf 8043744299713359953998) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 1153012773601722382) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 94567060308012) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 9298194935630231552044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 8855446081551400173658) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 7674692299359418548256) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581619568782) (lf 102263641702458) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1564735) (lf 8265069186607118663734) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026390) (lf 1022408384944848918) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 9445881521099197104318) (lf 7674701319752812838968) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1384593) (lf 3178809) (lf 1384593) (lf 1384593)) (node (lf 26941055131661) (lf 1026938371710943318) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712329) (lf 113255335444556) (lf 1712329) (lf 1712329)) (node (lf 1876137) (lf 140750239850558) (lf 1876137) (lf 1876137))) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 8412535047308448284716) (lf 12282388643) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 9371972923417646891086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958095) (lf 5903633724897170210836) (lf 1958095) (lf 1958095))) (node (node (lf 12550627475) (lf 1135001673023848492) (lf 12550627475) (lf 12550627475)) (node (lf 12416639157) (lf 981883680853688372) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603545) (lf 9371981940512506298464) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023639) (lf 1153043561135718432) (lf 2023639) (lf 2023639))) (node (node (lf 2886000675) (lf 1144016568994218042) (lf 2886000675) (lf 2886000675)) (node (lf 4228358177) (lf 8265123229802647207990) (lf 4228358177) (lf 4228358177)) (node (lf 17114587355) (lf 1022424877887946778) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 1153040264479834172) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 138546787221511) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 963872580610654266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1022424878559035428) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9887652990688889487364) (lf 3162439) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 1135026961791287386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 1080981565829988428) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958115) (lf 1022439175700070488) (lf 1958115) (lf 1958115))) (node (node (lf 10256632912558071889926) (lf 3539315) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702591025301) (lf 8265069181109560524844) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 1080987063388209236) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 7674638250666331865110) (lf 974965) (lf 974965))) (node (node (lf 87971266199692) (lf 1035926879268028468) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911211163) (lf 9298167918430513791028) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868826) (lf 1022424876948422668) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1777849) (lf 6936804530807277813808) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 1135020364721520718) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 1026922976333430842) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1022425978875985968) (lf 1892579) (lf 1892579))) (node (node (lf 1171595) (lf 3342673) (lf 1171595) (lf 1171595)) (node (lf 1071953479747289230) (lf 1135032459483644004) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929432590) (lf 1080990361923141708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 1153029266142167052) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 3506559) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 8855419034664868462636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 9371927891819419615318) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 6789140497428692369440) (lf 2056419) (lf 2056419))) (node (node (lf 12819062935) (lf 981884783251111990) (lf 12819062935) (lf 12819062935)) (node (lf 68723570810925) (lf 9297996782744185028662) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1022405086275698708) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910140) (lf 1153030368069730352) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598041) (lf 3391789) (lf 598041) (lf 598041)) (node (lf 3959775243) (lf 131950455947348) (lf 3959775243) (lf 3959775243)) (node (lf 5973286983) (lf 8412724206189379584058) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 140752723574840) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715087) (lf 3244383) (lf 10805715087) (lf 10805715087)) (node (lf 1080961228892078224) (lf 1144052852877934716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712209) (lf 9371909873022863589454) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143))) (node (node (lf 14564139161) (lf 94567060373548) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 819754093328646196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 9298185953719744233562) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007221) (lf 7674701306558673305632) (lf 2007221) (lf 2007221))) (node (node (lf 6509830169) (lf 963872583764852794) (lf 6509830169) (lf 6509830169)) (node (lf 69823216705591) (lf 981884780365381686) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 1022424877619511318) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249067249) (lf 8191291218610912624696) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1646761) (lf 3391803) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 1080981567239487574) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996995) (lf 1026933971449659468) (lf 5167996995) (lf 5167996995)) (node (lf 909421) (lf 1022431477776384068) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 3359083) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 837764094328520748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353743) (lf 9298239990318203011150) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 6493992585651732906004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627475) (lf 1144008872412823596) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 1144013269854945332) (lf 12416622745) (lf 12416622745)) (node (lf 12691760790363645214744) (lf 9371981942711529554020) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783927) (lf 7231952429390097743908) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476983971) (lf 9060384844) (lf 11476983971) (lf 11476983971)) (node (lf 4094107697) (lf 9371927874227233570870) (lf 4094107697) (lf 4094107697)) (node (lf 17114587343) (lf 1022413883174158368) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 1153030369009254462) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548871) (lf 3178765) (lf 7969930296323065118788) (lf 548871)) (node (lf 55528894341157) (lf 119852807847943) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441185969646010400) (lf 8486529194683838267446) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 6510338081) (lf 1022425977802244128) (lf 6510338081) (lf 6510338081))) (node (node (lf 5033271307) (lf 3350935) (lf 5033271307) (lf 5033271307)) (node (lf 97318390292621) (lf 1144031962157006934) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214667) (lf 119852807913548) (lf 5302214667) (lf 5302214667)) (node (lf 909387) (lf 1022431477910601798) (lf 909387) (lf 909387))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9371783753541599313964) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898670280) (lf 1080981565829988436) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363537) (lf 1153018271562596372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805797013) (lf 98965106819124) (lf 10805797013) (lf 10805797013)) (node (lf 33539064487979) (lf 1008905279020630068) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384969) (lf 9372026979807314968678) (lf 14564384969) (lf 14564384969)) (node (lf 17249001689) (lf 7969876235535350530084) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1335435) (lf 3326229) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 113258758045774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 1080966172667117626) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 1022420480646676518) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819243179) (lf 1026943869403299936) (lf 12819243179) (lf 12819243179)) (node (lf 100344827885064449117683724) (lf 1080983764853276748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 1152999579327774732) (lf 1859755) (lf 1859755))) (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 1008900880974118956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 1144039658134208596) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 1153030366324899862) (lf 679987) (lf 679987))) (node (node (lf 10805797015) (lf 1135006071204577332) (lf 10805797015) (lf 10805797015)) (node (lf 9224227823600260169882) (lf 9298239976024551850036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510305357) (lf 140752723214348) (lf 6510305357) (lf 6510305357)) (node (lf 1007707) (lf 7010609521500759752752) (lf 1007707) (lf 1007707)))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 117656804573268) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 8043744288718243676218) (lf 127007486173379) (lf 127007486173379)) (node (lf 13134604257418382426148) (lf 1022439173015715888) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1140973581) (lf 3211609) (lf 1140973581) (lf 1140973581)) (node (lf 7583703085) (lf 1080990363332509798) (lf 7583703085) (lf 7583703085)) (node (lf 122609573945487) (lf 1144052852273938508) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177957) (lf 8191029986742780477454) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959257) (lf 810742499852582956) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091735) (lf 8855446056262632734764) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038389123694614) (lf 9371972927815693402198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 7674638256163890004000) (lf 1728691) (lf 1728691))) (node (node (lf 12819030159) (lf 1035927978913873974) (lf 12819030159) (lf 12819030159)) (node (lf 139100906021037) (lf 981884780365316150) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 1022424877485293588) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902398014) (lf 1153040263674527792) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1384583) (lf 3309873) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 139646433132549) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 8855464078357723643962) (lf 14027399367) (lf 14027399367)) (node (lf 16175128745) (lf 1022431477239513148) (lf 16175128745) (lf 16175128745))) (node (node (lf 14026940557) (lf 3514795) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 8264952087519248678956) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412361) (lf 9371927887421373104206) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 1153029266276384782) (lf 16175194319) (lf 16175194319))) (node (node (lf 1270064576834265106) (lf 1008900883591462956) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825655849) (lf 837768492375031860) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 9372026973210245202010) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 7674737335355692335136) (lf 8523800663) (lf 8523800663))) (node (node (lf 1843361) (lf 1026922978548154426) (lf 1843361) (lf 1843361)) (node (lf 17114325179) (lf 1144014369366638646) (lf 17114325179) (lf 17114325179)) (node (lf 15101321423) (lf 140752723296278) (lf 15101321423) (lf 15101321423)) (node (lf 17248952545) (lf 1153025970828460092) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 8191327255104513048646) (lf 286739)) (node (lf 99517413499043) (lf 125353251864652) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 9298194941127789690934) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 140752723378208) (lf 6510288977) (lf 6510288977))) (node (node (lf 10403029131) (lf 3473729) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 1008926172358901850) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 131948912214092) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 140754334302278) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447603) (lf 981879282807177260) (lf 103916265447603) (lf 103916265447603)) (node (lf 8855446076609906933904) (lf 1026940568519524436) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 1153024868632461332) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12684845205) (lf 98961684070407) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 8043744285419708792884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 1022398488668962828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2105589) (lf 7674638259462424887334) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597603) (lf 3277079) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 981897977524863054) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026930679425286276) (lf 8043708259921224646714) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564909216) (lf 1022435873809694758) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 12819243151) (lf 1135030260460388448) (lf 12819243151) (lf 12819243151)) (node (lf 44535523106831) (lf 1035951066443415628) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 7674566187574735667212) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14429642899) (lf 3473789) (lf 14429642899) (lf 14429642899)) (node (lf 31339772796951) (lf 1144008871808499756) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385285) (lf 1135039055815114836) (lf 5973385285) (lf 5973385285)) (node (lf 2007267) (lf 1153022670011826202) (lf 2007267) (lf 2007267))) (node (node (lf 10805764239) (lf 837769595309211702) (lf 10805764239) (lf 10805764239)) (node (lf 8389107771) (lf 7600896327959819272246) (lf 8389107771) (lf 8389107771)) (node (lf 8389353549) (lf 1022418280012775438) (lf 8389353549) (lf 8389353549)) (node (lf 2056411) (lf 7969840213335401267248) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 1384613) (lf 123154228576340) (lf 1384613) (lf 1384613)) (node (lf 8486430125394151096454) (lf 9298122885732774887482) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 140754334122032) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3342681) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 1144040758115811430) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 1080977167783460942) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676909) (lf 7674566188674247294990) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393367) (lf 837764097616855084) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 8855464070661142249516) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 9372081014206750490710) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 7674674284960909033504) (lf 8389566549) (lf 8389566549))) (node (node (lf 855771900466610318) (lf 1144014369836744758) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16980091061) (lf 1080963973643862070) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 140754333892628) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099734106334) (lf 7969840217733447778360) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1384581) (lf 3522869) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 981902375437156438) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 9298239979323086733370) (lf 14564270277) (lf 14564270277)) (node (lf 16175112393) (lf 140754334220348) (lf 16175112393) (lf 16175112393))) (node (node (lf 7674638256168252850316) (lf 3457381) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 819749695282135084) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 9298167932724164952142) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958119) (lf 8191327224318187470862) (lf 1958119) (lf 1958119))) (node (node (lf 1269899) (lf 1080958477495304236) (lf 1269899) (lf 1269899)) (node (lf 11511025036863824265240) (lf 9371783757939645825076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 9371972933313251541088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1153035864554209312) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813457) (lf 1135009369605242938) (lf 15100813457) (lf 15100813457)) (node (lf 2089151) (lf 8486466144289054965814) (lf 2089151) (lf 2089151)) (node (lf 14967070935) (lf 1022413882771505178) (lf 14967070935) (lf 14967070935)) (node (lf 3195139) (lf 8191291220809935880252) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1153040265822011472) (lf 1204357)) (node (lf 6641602578041397330052) (lf 131950455947340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 9372080996614564446262) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 1022418281489170468) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 1035947770123173978) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448843) (lf 1008923970718318668) (lf 5436448843) (lf 5436448843)) (node (lf 2056429) (lf 140752723771472) (lf 2056429) (lf 2056429))) (node (node (lf 12147957909) (lf 3424627) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 1135001672419475500) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 1144034160575987796) (lf 6107603027) (lf 6107603027)) (node (lf 16174948529) (lf 1153035863748902932) (lf 16174948529) (lf 16174948529))) (node (node (lf 12684894349) (lf 1008905281503756340) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 9298140896832749518900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066955) (lf 1022413881831981068) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105561) (lf 1153025969352065062) (lf 2105561) (lf 2105561)))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 1035941173053407310) (lf 2751782949) (lf 2751782949)) (node (lf 56630151028807) (lf 963872580610719802) (lf 56630151028807) (lf 56630151028807)) (node (lf 827491) (lf 1022420481317765168) (lf 827491) (lf 827491))) (node (node (lf 1216014781350232070) (lf 3211601) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16040583311) (lf 1080989263820882020) (lf 16040583311) (lf 16040583311)) (node (lf 52232104501263) (lf 1080989262411497548) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194637) (lf 1153018271025725452) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 3408255) (lf 1677910037) (lf 1677910037)) (node (lf 30239992635415) (lf 9298122878036193493036) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704818709) (lf 8412697199984778100822) (lf 5704818709) (lf 5704818709)) (node (lf 2023651) (lf 8191291202118238208026) (lf 2023651) (lf 2023651))) (node (node (lf 14966595727) (lf 927841587856785462) (lf 14966595727) (lf 14966595727)) (node (lf 4094074925) (lf 8264979114614571089974) (lf 4094074925) (lf 4094074925)) (node (lf 8389304397) (lf 1022431474152505358) (lf 8389304397) (lf 8389304397)) (node (lf 1153060609606975724) (lf 8191237171017337569328) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 598023) (lf 3309863) (lf 598023) (lf 598023)) (node (lf 1400875) (lf 126452763508820) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436088337) (lf 3539291) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 1144046255673950320) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 8265105228598277226574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 6936768483318561112078) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877013) (lf 927836090164428844) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 9371981911925203976236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 9298167939321234718810) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 7969840204539308245024) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581619536014) (lf 927843786880041018) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4228341815) (lf 8412643139197063512118) (lf 4228341815) (lf 4228341815)) (node (lf 12913288357932669026382) (lf 1022413882503069718) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 9408965512754617893054) (lf 1153025970560024632) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646737) (lf 3277113) (lf 1646737) (lf 1646737)) (node (lf 33538124898317) (lf 1026938371845161046) (lf 33538124898317) (lf 33538124898317)) (node (lf 1777865) (lf 963883575726948428) (lf 1777865) (lf 1777865)) (node (lf 1974473) (lf 140752723623998) (lf 1974473) (lf 1974473))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 9297978762848117375020) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 8855473096552094679118) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 6789077440436839301140) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 1135001672419213319) (lf 12550627467) (lf 12550627467)) (node (lf 12416639145) (lf 1008905279020564532) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348809) (lf 9298240000213807661152) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023607) (lf 6936768495413189017636) (lf 2023607) (lf 2023607))) (node (node (lf 11208532131) (lf 113258623778892) (lf 11208532131) (lf 11208532131)) (node (lf 4228325425) (lf 8412697182392592056374) (lf 4228325425) (lf 4228325425)) (node (lf 140202699579599) (lf 140754333941786) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 1153043563014766652) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 138547525812300) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 981886979388571706) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 1022435873675477028) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887797105876965343236) (lf 3211591) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 1135026961925505114) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 1135024762163740748) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 140752723837016) (lf 2056431) (lf 2056431))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 8412643133699505373228) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1135030259721961556) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 1153018271696814102) (lf 958515) (lf 958515))) (node (node (lf 103364831690900) (lf 1035926879402246196) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227824150620029098) (lf 9371954894725486215220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 1022425976460066828) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153056760913395896) (lf 7010591507102250238000) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 1135020364855738446) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 1035930175722389562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 936845486160740400) (lf 1859779) (lf 1859779))) (node (node (lf 13892706443) (lf 3424599) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369614) (lf 1144039658134208517) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644899552838074382) (lf 1135033558256894028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693613) (lf 1153030365653811212) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 3539327) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 9298140892434703007788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 1153011675298037792) (lf 2056403) (lf 2056403))) (node (node (lf 14966546583) (lf 981884783385329718) (lf 14966546583) (lf 14966546583)) (node (lf 103916399665325) (lf 9371783759039157452854) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034775) (lf 1022407285298987028) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 7969930285327948841008) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598057) (lf 3440941) (lf 598057) (lf 598057)) (node (lf 10994520700901422022666) (lf 138546787287045) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436416069) (lf 8486511182484352008250) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 140754334187576) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456911) (lf 3277151) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 8265123242996786741326) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 1153022669206519822) (lf 7449927759) (lf 7449927759))) (node (node (lf 7969822190145161576596) (lf 963864887183458348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653868811560468630) (lf 8412535051706494795828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 9371972930014716657754) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 1153025968949411872) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830161) (lf 963872583899070522) (lf 6509830161) (lf 6509830161)) (node (lf 12819325111) (lf 1008906378532257846) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 1022425977131155478) (lf 15101321435) (lf 15101321435)) (node (lf 17249067233) (lf 1153035866164822072) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7379454317793767374980) (lf 3440955) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 1080981567373705302) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 1080977167783411788) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 1022435875822960708) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 3391851) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8043618180232095678508) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 9372026966613175435342) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792661942320) (lf 6789140490831622602772) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14698111123) (lf 819754097153851444) (lf 14698111123) (lf 14698111123)) (node (lf 833265998702641304) (lf 8265069185507607035956) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691792317210438467608) (lf 9298240002412830916708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 1153022670682914852) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 117656670355532) (lf 12013854883) (lf 12013854883)) (node (lf 4094107681) (lf 8412724203990356328502) (lf 4094107681) (lf 4094107681)) (node (lf 9371954918371161194702) (lf 1022418281220735008) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227913) (lf 8191291221909447508030) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p38216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743328679229618dc33b87a10e821cd43d8917318c635cc36e876522f216240a88d431a3e173428c875307b21f2c49d8939121e248447d89170caa1ca411082e506b6300a8bccaaf229945ce2e1917122d319dc8a586431d4a19e48bb879d0e2e19943d787ad0e821ec439691790bfe45cc228802f229a055c1698219064e0f4c72f91691cdd45e62c4914ca2ef056c8bac0e900fd45ce354869f018613528b8c5a514c945be1d683ab12f208544d3516d81d601fa8b5c0ab054145a61ff8e10a2cf184c74d5165901224944154d378b8634da8b1c5ff1d49458642487fca2b70b4c1e9514b8cda452c3d7915b0b5a16dc652515f808210ca400c801021a2414411515d8b02425603090951195456e3d78d0f0b5e322a8acc7ff123e22e28abc2db00fd4556355869f20f601fc8a9c04d0585212e48f884aa2a32b04562807ea29f038403f514b8f5e452c6ae514d85ae01fa8a5cd250b5632e2816d02d0809452649d91312235451e0ae807ea28b173c66d514384b20ed41c9514185a644fe37482bea27b146c20c844ca24f1ebc2cf859d0d42449a89dd11d0b421abc291852104ce098c018503782e20f1481b50db8f5a1bcc86d51398f5a1de437587d084b7096412d8208917f248445f48ad8db6138c34888ad097122ce47388b2a26f243c36b910ca26b03b403f513391262212898c90f11f5429634890a51101428e3d483dd214544be499887b0f8b1e943e28723071d44b63d2876707b21f12895d05b124d44a637d82c50575449e39c87d6a24b1ea41eb90a2a24703b4288807d05b9448621d8e8c915724d445550a98c7242a288fc7650dba1f0a88ec6a50e86168288dc43b0ca54466238807ea22f1ec447f83a520520be417d90d0a22b20f441ac9231069409e84a806091ff1ec4356826f04e2409a456c8ff125622b243cc8e110f1444e28c8544a22304a403f47f98ff2216a887c6d90f8544364818690a2171b943e751098d96122c87251078ef61f3a867c7b10e8e0be417d90cf0b4524a63d889290b3944163d8817b0b3e167435689298e8e0e9a3f9c7f31251440e27186fca2031fe449387b4a1ff09ac35750fd8186135a87dc17121d91f263d287c8a1f3112c81150f78dc21f2281ec7b1207943d637287d4a1e724a4495888a91cb1da43e347f58fea2392878c6d90ed21f0a877c5730a8943b63d882f307c20e82875c7b107c60e9a874c7b1030a4312873c78302620d7a2b6c9070df9159e2b687390acd439637386aea1c712342448030a1c342bc86fc7a50eca1b743e246578c72195a86ec63d0dda112c3bf865ea1b70f943e850d987d61f4247ec7f911fa1a4286bc5e30c6543563488927126a23f246ac7f511a9434e49588d0a1a31244867c48f0061143628688d0a19b1ae449987f9120e432e16386faa19342ac49c50c78c7e190401850c58a3617bc2d150c38ece17443e148a7921e229a860c929125624223f6c7ed102602ca85fd02b120d42f636c90bb8f4a1f1285cc2c70df942de3d883e304d6426a85ac7b1213542ce061826b07c60afa858c78302620d62857d099126542b63a3856ea157248447c5031a0621a42854c43b0cad429e47d890f118142964878902a1470b941c750a18a2a150a84fc51b0f0617bc098856e8f871e943e1509d89ba1be284dc171074d426649a8926a12f03e408c5095920a2002849c2f70e9204141ac50918822113a847c03f048607dc10d432b868e0dfa190c3210e660caa846c81f02d3249441f41678a36167207fc1690012059a07ec0ff01fa1d22845c2ed073d42261758358a0471e0481150878e761d1c2b245518a9215443a45085807a055403f50798cb611ac83c508383ee0862840c75d064910b631d863f08593d9e122824305393d867b0845b08b23d8a7b0cf6708be3d82265c4cb082e113283fc7b104ca1aba83bc26120ed41f601d8297015941e60289078a0f70144123807ea0f308cc0178450a0ef1bbc15e507580a611ac03f507385220b72838c63d0f5a1de43a4506f8eba0ca2836c193032e0ca2424c925109100660288018a0d7090c02881f704650066119801900fd2276491889ca0d31eac366875f0f71419e23a807ea0cb249c3fc887b12260e3c3458728a0c719fc3418729071e418648b892110fd417e039858ea0bb14542b9854283071bd426d417f82fe060c01850358a361ebc81a85a3091e113a82dc93510f514363f989368a0f141c03b850ca0b304c40ec5025a04a168a82bc4450061415606182bea07718dc3aa86bf2075414e1b18406a0a30bb4194504f87a21b443dfc7ab0f7d41363d586d107a21d643dc503d87420e8c399869b0f7d34a6416891f102d32f665e85b11a5122461ec903c8fef1fdc448504b842601fa2f5c7af0a3617ac245859aa0931ebc28d85eb0916168a823c7510d860ef43da50458f4a411281fc7a5207e1fe4493903910fa1fcc49b90458f8e1f2438e867d0f6940e61c8871f2071410e49b9041925621f281fc7a510f624cc1c887230f8d40f6171838ea077081c324503987261a0c3da503784ca0e8a81ac48b0a36168a819c691126e40c649588fea05f1044232875b085d40b6444902b926a24ca814c5a10e8e0e92813c5a1204b14842918030a04718f437782310cbd40863be87d6a03f171423d843b09714076039807905b9) (ReplayFast.packedGroup 6 0x204e50d8a050b5a1ffe4fd85af14911fb602287ec816b011405a47a18dba194a3a0c91f0ffe018239fc8bd03c2221c422473589ee13e68ac8060886713e439687350cee19e434f84330e36452c43e89bb232a19943d087410dee384439f879d102601fc0ab88c91cbe1a7c38d82d3117136a60309161041123263a686bb0c6e0c9c19282050752191c3da88ed124224b245cc7b107a622e2409ce5f028a3a6c06b80e501be36a46dd8083008a02cc4098923107a459c0f048b987fe39ba39fce9b0e5a1cd48ca8e1101ae1e7c7508463028e185427b88b9116a247c49188c9102616042bf85390e7e1144208852f1d091cfe747804b0a7e37a40a7807f01ca037c6d48dbb010602ca27cc72d0e6a19dc33c869f08661c6c8a5887d1376465433286f709523a6c70880d71d4a1e7c7508463028e185427c8453214e3a3c06f804b00fe42140a78dcf22ea37a227cce9b1d42118c254873f0e6a14e42bf88c9123e22e427c91a5214e15ac06f91a7829e01fa8d2d09109363a12752ce9b234a162403f80df1b76429c259854f1d49469674d84a90f5e1eb422990a71d1e037c256807f1d4a16342ff51a38a9e155c0eb514da29a15fa8cad177137e1e7a8bac0f30a7e15fc08f9145918a20a649188289c67163403f49bf82b245d24ddc69f0cca18dc354804d00a613544dd879d137e429c71949159256245439450a79d363a3c2578dba9c671cfc02780530e6a15ac5158ea10a7e3a3a4dfc04f1bd126ee354804d0d3e014c26a8051009e1ebc3d687410e6a1cb43cf835b137637a44df83351cbd26fe0288e32937715c44e889bf138e26dc36e85cf228a160c4dd85190876429a8a2c5a91381389629f8a2a8867452c33b84330e6a1cb48ca879f0e2e199433c86431c9e3a848a2807f210a04d41be8159029e0de46e78e111bd200d407980d5008e468c119908f005e3894217823d1d0a118429a8801900201828d1c0471c9e0354355869f057a0aec0e68ea50a7a182c66e91a183c245268a4882ca33f466c086919d918e207e492881e886719dc8a5919501ce03ac2828432a33711842c044338c863a8470884331b51465e8bc87fc886710cc742852f094a184464451958e2e1e748cb80eb1cbe465472751998b5246428cbc79d0e2e19e472f8e4f228a01fc0ad9195880638428c9cd0d0b6e328a8c8c5af0b5a32228a2c69f009a1aac8a24cdd81e6047a66bccd70b7e17042e18cdc99af335c67885cb1a89335e2e685cf19ad34f666f85d11a69339669e85c519cd33562e385c919a921f633c86770e6a1aac34f872d10fa1c6c672879f230e46343d788099012464465985ab1a3d46462d285a7192120266ab8ca90b6234520b4c1691011463e22884daa31b16348c5c50500fd461e026914580a20af2672c69f10fa1c6c33c86770d5633941ea9145230e0de403f918981c20afa8c3c7ad0f622e44639918587ae305a8a2c3d50f5a1d0439a87b1009e014456e89f106be0f744e64b6185c60b945b04e1b867e24e46fbc92110e533963ce887d0cca19e433b8ce51bee4614032837d02b205540a78379228a08cc01387b107a602b40d24df78d3e21f438d850101c21414031879d0cca19e433b86ab1cf237dc1a282bc9bef39e439f87350d561a7c15e8233005e113c6fb85651c3537de3d787ad0e7e1cd40e5856b0bfd33963ce869f10fa1c6c33286792296190c33b86ab1bee461407382a119ca0a7a8c2c6ab0d3e01fc83d804d0579460e3aa91639242245c3944ce58f5e1eb439f8735062e086c017802100fe14142808e79089e0cac2b58ce522c537de3558065026a05640a78379228a08cc0fb829d053e064473c82b51bee38428c0c91f119137de7278ea11b7637dc06a8045011218440f080b122ff20f48aac923102545364649149923e21028a2c73f0e6a1aac34f82bd0576073406185691c373a94672c7af0f5a2d546b48d010b96353a5aacb55228a34ea5aac5cd0ba2339243ec6650cf2452c33b87350e5a1c5c8a6879f22fe45241be8159029e0de416987b11722190c10f887d16a92e461ec83db177921f673c82af10f92d563d883d316aa31b470d8ba290fb18dc3d0873f0e6a1aa434f87b122aa460443e8b90a2ab1d9436e856b22aa15a28c0c7650dba135c26a91558b7a10d43e590c90ca52e463d883d3189e2e4459b8e1b8756386a43ec7650dba45543e5893b126e243c49588fb10fa446c61a8b2117b245ce12c83ad214545562de85c70ba218cc67751498cf2199439a872d0f3e45fc38b86370f5e1e8439f86a90d3e0b5c8aa807f20ea0f54157804f159a15ac26a86dd0eca45cc8a48a82a2ff1eb456e87b118e6190c16b82d300fe2d6c1be83ad07a6087c5d58e1b840e386a853c76b0a86429c329514d8f5a453469987ad0f5e45f66b491698b56331a8a6c7170cca19e48a586430c6e19dc3d786a90d3e1bdc8b486010b1a160c8b9914d22fa1d9c3d086a90d3e1ec4026805313e22b341ec84d50dba45263e59149147d45f603f80c501ca037c2198e9b1b5236ec74280330946020c22f84f9013e45ee45b9179924a20228a6ca83229945ce2de91730b9a173c5418cdb00fe037c26b51738b7a2a7c69d807f0ba2037c26b8ce4a2d31c5c33c86770f5e1aa434f91731aae2a7c8b485bd0b92171c6728d3b09ae162406f807ea2e7)) (q (ReplayFast.packedGroup 6 0x46be0d2819f011e02b232ac6dd0ca946b620b844ea3571afc1038280a3531e9c3d28d68a1c343848cfc0530acd465e23d84e10975463e16d85009a971d943b38d4a9c230de47085159a2b217242e38cdaa2b333bc2e88d42a20300a4246918ea1c31dd42b385690832113a86dce330c69429e246909b817e0262719c58b1c653dfe0a8814f0f3d18ce2c686329e1b16242b34e1186ee01fa4cec0670042086a4c0c04f00a20d7a280c6e70a021c6a4bfc77706f204a41ac490384b20f748518885910a224c853487b8f4638423fcc7f910f523be31b88e90c8d21f63a686bb0f6b1e8c3da47a18ee21b9200cc7a11d4a006433688ef133a21f448189e7133625a412c83d92296270c8518885112624fc86f89338cca2ad2481c01910fa3a94477899d0f4619b435d874d0f6a249c49a8903229624cc4b6c3db07b226b2499c99d0f461aec3a687b5124e24d443d88910cca26748ac896d20c227a2481c933003221f475288ef133a1e844c083d307b23dfc7f3487d80323a9447787a10cda10cc4bf914b10fa240a4cec3bb075e253a481c7a30cda27cc560897b139e0ebc35d874d120525fe37487a3133626044a389a90d761d341d7877121b225fc481c90320c123be8b3801908661e844778f0d04d6465c3d1866d13361d3435d87b5124e24d44998f7f21360bcc4bf83db13393dfe1ea899da1be19944ce48ef8ee2436a3d0c01907720bfc752806d00de10cc3d083d311de0dfc8d448ef87723a94374866d0eee43647bf88ef1582279c1ec8fe691df0ee401f88ef1f063f9c10383d9129d42964368861921e21827bfc3b90ea23a9433683d50cca43841dc8751007e1aec47788911f06081c4b648ef807e42944bd47a1886609ac3d083e311de1cec84d48ef80da0bfc037837f0cda436c4778ac113860d8c1ed8fd691df436c03682ff00de0dfc00c8ea50cda440435d83b90f461d443da892f121e23bc31b86650c8e3dfc10383db1295440603682ff00de0dfc8cf50e1958243844b44f7f8ea21aec1dc8891007e25b47bf9100a35300f401f91a59f063c3c1828fd0a33f00fc4e7897b1eff0d8c1038f7e8f4309ac21987a0a32f00ec01f83a9077645841518946a2eb00f401f8dc51c320c1472851678782458601e803f0eba41428acc9c30e9a4402786c03d007e26a43ae8f0ca25f1b9c27e84d8a203270c4e286bb112143863618891156942961038f82a1331b9c27e871a9c231ed484c912e9163243c45849178b9a1f0a481d10110f523ee49887f7080922463d190e10f6912d629a919e803300643a2872f0cca2b2c3368abb007a00fc2198ea512ea12d44e5876d0e96269419483270f3a298429383c113dd149e3a986bf0c6e1ea483082e510f621fc49a892111d2245c32287290a5a149c6e5474b840e23ea25ac9750d4e1d14397803f1c22269410383b71c321d2c1e940198cda2aec75286e90cca2b2c2198019096a240c4d244b592ea1afc31b875511f60edc32389cb11d21ddc86c84b5126a2b6c162887b11ea24cc3d287650dba195411090a50576095c135889113dd42961ea90de92071994565875d1c22272c3b6866d15763a944ba86bf214a27bc3d482e520c221ec43f8935124223a448b8a610ea6240a8a5c75d1c21429e49f90dea14b00f401f8f0d85da0f0419448fb8d7e18dc3aa83b705c20d8c32388738612217e477890f10d912d64ba86bf0c6e12d470889a50eaa0edc32388ed1242217c140825704b227bc3d0c2f30e970f7c84d44b58eee1afc31b87330e961d743c98647134a23a447683b7126a248447a885f05021a2412c89ef21b60f7c56d83570eca088432a40199d4a25d43748665159619b455d806d00d600f401f806f00e210cc10389a50eba38444e58019096a1e84193873b05da452c4f79061110a224c49f88fb0fa221ca481c6370c8a1ca42948a6091f70fbc439d0df15b51e864ba8207134a1d7470889cb0eda18dc1b0879d0f16452c48182bb0fa209ac56d89ef0f4a1b741729061110221fc442890f1242224c47d8873127e1e8419f87cb086a046c2de85410ace2a02481c76d12ea081c4d286bf007a0f8c4f787a9075a0b94830887b10fe24d449088e9122e298431b87530c8a1ca4289852d0a4e1d241878f0c896b1994565866d15763a944ba8207134a1d7470889cb0eda1afc3748637007a00fc2198717214e0c9c39d82ed229627bc3d4825920c22204442890f112623ec481893f214a1f4456d86dd0f961e8434885bd086a11e425a84d114794296752897513961ba485250a7840e26943ae8e1113962b2c1b0879d0f16452c853875314c1452e1ea83db0fa22b6a853c9cb040e26943b686bf0c6e42943e88adb0f4a1b7485389ef05ca4184440887f110a243c490889311f621cc48b893f0f420cfc39487cb086a150408d85130ad62a02853c26b0782422a852c2a707c60fbc35789ef15b611e43d4825920c21b74852506184b20eb48924ea5807600fc1698261053d3a86476892110bd3a3e170836306793a16351871a9cbf41843944e11807a00fc1758375064d37a61038e189b9f01848cb80a493771ba413583df058523e62108f888dcb1b943e848b98bf6442a43ec7710dca0fbc3e84813a0b622223ffc8f9124222ba219c4330f5e204c3ff8a9d0b5629823ffc7af0b6e1ffa422c90f11dd) (q (ReplayFast.packedGroup 6 0x495628c85151a29494e58083bb18c549462e385cd1aa11c8e391838ea49f03dc08e524d819603247a3524b811202ca766c0d7019a3b32780c035007200dc78052498a660432923c6c30e9e1ed2922c8871065490e8dd8568a483041c01849bf88ca26fa6a3c1f3041134fe14682189a6f351c69b8d3e95bf0eec1d783b915bd48fe13283a2a46f0bcc91b523d821648ee40f882aa41f09ac90752118d7a484291cc2e307560e4291bc3df04d60e9a91ac6d1078e1ee290dc777243548ce118835ea4630d8c170833ea45f0dd4910522d84ca0f141cf522b98661384613491f875e247a914c2f30e91486e3ae921aa44f081c3aa8646a44b1a3c1cb52238e461f2a910c2eb2101487e3b087b8921b1df4379890ca43b1d643cf521b86ea1e7a90cc2eb06ea0c8a90bc2610541485606780a4a427081c18452018d824802908c4210c9147a61e082ed23d1483e1e0908aa41b0f048fe50538772414a905d0e30d5d44ee3b1913aa4131dfc3a452078d8232c2902c08d0061480e3b9865ea4031b0c58a51ff8c721db48b151fd85da0e828fdc741102d47e608b807ea1df145487751f785ca0e428fac86f0e5147ce0398510a3970f148e551f1842a47be367864ea22f05ec88b51ed87a21efa1c9c3ad04b20e4a8f5c2ed0e9147a613583a489f313e427a503d879240f28f3c26521154796107829ca3c7105421551e18d860eec3da51df8eae458a8eed0af0f69476e208844c83df07bc31a4f699ed212bc76851d982aa0dfa8ebc423113601828eac6cd0ebe1eda8e9c915126d474613582c2a39f1d6423b879ea39b095433d51cb84ca0e928e4c3c10749471e80e91c584a20dfa8c6c7fd22df215c1115143857e0b041348232a03f1af480f513b842a0c8a88dc121221b20a43f8510787921eea880c6990f6d436637987710f9d41ce270900a921f138448750638de2441a2f2c6f10bca1f3a81cc24b043d40d6129867aa0531764812c51b0b35407e21086449b9f1dc437887ce915f22bc66ec8bf0a85134e35084d2937f104422848ef8eaa23ba39ac04b0e6924d60198dce91931e8c464492b8f5e44ea456c47b1159249600e91009247140c8c649218f5e4092340c68120c5247e3d19038923b1dac88d491b875e45ba48cc0532069244e3d89028921f1b7c80f46558c721952486c7ad21b124160238cdc91731eb445c490184a226fa12dc03704b523d63d491428657053c19548e58f4a2392475c0e520e50e4e3d483928c8b18dc322410b806a042a329c6390ca5082e01b820a841b00dc1064209806e0822212c0390849108e01c8422884f00e421340a180660282051c03301450276019809c813f00cc04f40a580660292090c0470241047e023811e8247011c091411d808e0472087c035021d02c602280b08167011405940b7808a02da112c0490449088e0248222844f01241134111806a0442086c035021910fe025843e887b012c21e47c78f4a1f1a42ec92b10b9239e49588ea900724d440148bb926a23d2009c90500252266482889890ab241442a484d920a2132406c9051019206648288189147241445d48a1920a228a44bc91f112d214e48f8852905b247c4164821923e2082449c91f114121be449886e90c7224c43148c391ce230a454c8e7115123b6487910c91c7243c486486b924221aa470c92111d9221e44388e291b3221c46c489b910e226a467c887119d22f644388bc914b221c452486791c2219a42bc8e110ad213e470884e8fdf24943f74895924a225241bc925106d1fae49187ea91b7248c46d485192462142394c91d0e51216648d8728900b2464394480392261ca2348c9010d21097e42c825e80c3201403047fd900601823fdc7fd00c11fc63fd806080271fc400947ef8fde004a468c937125623442ca50f78f4a43da1c7c7a9071d0e5e3d4839687231ea41c843958f520e523e5c7a50f9516563d385948c8f18dc32346498c6e19228d6c0532359463e365918e8f431eb43d046e58f5a1b92219c7ab086544f6029913ca06f1ec481b514184c2450287ac7ad21e9442e3d6910aa20f1eb48835097807a425a848c053212142ce37a90b2a1871b8486150c58f5e43120b3c7af02cd422e3d8908a8997014c26550838486420a83cc24920f141f6073907c84670144119445180a6114222ac05308a9113e029844e889b014c226445380a6114a3e9c7ad0fa51f463d687d08fab1eb43ea47cf8f5a1f3a3ebc7ad0fad40863d69020843300fc10c459f8f5e167a2cec7af0b390e9e3d883a68b471ebc2d1459b8f5e166a2d0c7af0b411eee3d587ba84071904101441d8c7e107232fc63d0cbd04ce0278132815b00ec0564119807a046210bc03f042d087e01f821e843700fc10d421d807e0872215c041085510c60208430885f0104217439f8f620e7a1d0c7b107410e8e3d883a2874b1ec41d250478f46411a327c63b0c9d1ef63d587bc8f731eac3dc47b78f561eda8d4c7a32351267601f899c9d4b1b2c752511d8f5e4472216c041085940be020902e9d6709f413c8eb28fd71fac00951c38c3a163a39ac45b0e694706228863f08321d228dfc749020e46da8dec6a704e209bc3a491bb8a3a147c01851b99eb63fc430a8ff4a36f1a9c8db44b5828600e425a51b78d4a46d604c90c6a3670d5c0e5835aa3633d6c7e884031f61) (ReplayFast.packedGroup 6 0x4dae18183051c314da601c80371c3936a60f98da8a6cf4d8c3fd5365819e035c6d05363903e04429b0c0350072371a9afc31b21294cee234933a9c1b4d7c7058e0d0c1238229afd35f1d22182c749535f8c2a183474e535d905e047a9adc717239912d607a84b4a6b304f429e9357823e45142bd5355818e409a9a9c0cf010a4d4604e934f82d2078284ac63b0c82425272cce591caa127c6cc534d8272047a9a5c899105d4d2602580471bbd4d1e3088dfea68b1cdc3a1863d0c7e15ac2b484c3089d4cd69a293351c154d1630986111d214d0e31d8641049e086a9a0ce830a6a3a7a99fc2db0e354cf631d863d239a40d4745533b8c7a18fc2a78450a673039c38d53379d3e3a5c30a8e0ea66b183c704498f807a263a999c7370e8a0fa41ac533188da4caa1c8c93720820e42997c63b0c7a4cb603480670cf54cae0738510a63f039c2845095849a086a69ec7c119ae34f2745ce0f1cba100c7254de59d163a7429f8de4a05f09541bf498f81f6023c86349458c7618f403d80790cf519763799020869b11d438b80ed0a1d043e3af87be800f011c0038ec8820742542bd405783fe0bf202ac1510aae04ca003c1030eba040c00387911de1001e84b8ec300923b5400383491dbe040c02b853500aa3b9a02bc0491daa263c1828ed30eb6423a02ac103009640bc77440078206012c7748007205e3b9a003d32b1d864c7c0258ee9069a155c778855f1de614e408180491daa14d44a28007131e015432e8643211e3b4c18287931dbd0156027860b0c123b44776814d01d601fc83d82431dbe0c1476940078a6a14e4003800500aa015c17f8761021e298c41188271132233c21185b50af54cae08193298eba425a992c411085d4c7e025846b1dd11976003805500ae15ec213889911950d360248ed5009641e4774410380923b540258ee91b7636e408181510aae11a41a68133005a4acc32e8450869b013c1a9834d0cb64702849c48b09ad040e98f8ed100923b540258ee92126196c0248ed500963ba46dd8db9264a00b4015810304664c9c03e8450a64b05340248ed500963ba46dd8db902664c9c0d881ff1dc608cc12282471dba0fdc76f5093a63e3b440248ed500963ba40278dbb1b720d3c1a9834d06923b8c8498749264e3b7c20c852507ee06cc76e932523821154233848b055a135a992c04904623b5298fc04b1dd236ec6dc9325263e4c9e2ae85630e914c960248ed5264a012c774834d03fe196c1195325848a091c991cedd08063b7a990c83f103e042a98fc0491daa012c774907906a60d243cf531d848e08ca84bc14b212d4c6e0fb8216873f0be4137839ea633093c32747118ee61e3c3a447098e221c2435741d9809e01340ec5317a19e061413883a6a19f1d1c86742718d5a09bc1388920a62b0584989c5190b294c463b490baa61f093410f52358eb248d2986c81910754c2e36483c3243d4c262ca88d5127a430a983d1dd0f854c1631c891ca6071d1c2cc88ff074d4c068f090c121954bfe1638e4aa19f168c24890cea5fb112c3bf8564922f1d9c48b52fb8fe61ed2914c777245143a687481850d5a0e9a914c7b124514be6899893f21754bde2ec8166a5eb061493652f387b642ea978c6d721954bbe2fc81310acd4bb685d8689071d4bae1638280a5d30bcc1cf50cb8d72432a973c68b071a2452972c8ed100947d693382e123e94b8e8f1842b08221592970c47122bd4b7e36c83d924e5204e4098404a5bb1eb43be92db85d61d2296cc2c708094b5e36c86b709de1be296ac259071d4b4e16286faa5a31cec19152cf842a1b3c14e48e791ce2422966c86312214b2e178811506494b2615282a1041e099c01852c78eee0dd484452c58ea20ecc3da52c3a17e1f0a960c1570b1d35c685f86f8997b32f46b852bda57a4b0459285a916594b062d285b3167d4afe33c801900fd4af65938b390b5a2d2295dc5070a22038426d52b9820604143c4c7910f121d2295bc30504114ad609992b3820a040c3a452b1887a206e452881aa55f1bbc15d473f81ae1cfc27952ad85de0bd41bf470d90520472382c4750a221c3438286aea5570c6c08c48678ec6193a26cc8a51065134e26984d88ffb1ff443382cca55303b428852a780fa01e42c752a5823a003c11152a382e61672950c46b08a5226e44d8826a53f2224203529d8d6a1d441dc87b4a5370bac93150ad8f0604c485690e6a5331a64356829ca52f1b441aec7610f7d0d561ae873b06a94a5651285cf14914a4e011842aa4b3036c92c529181e60432432c82110c9213e0fd821a901f213c407528f8c9a10ba946c0f50219237e40c88dea51720ac944c81f02194a1e004809ea50b03cc086881d10522412412c84f104926fe20889bf0cc610ba93fc08324fd4a0e8bc8814a477042c91d811ea4ff02cc93f8814a50303dc0b2811f105a20e293fd179013d49f6042809d24f7059493cc835100d1f16815905b0f8949de4458889208240ac3e252758e8a1cdc1ad52738f521c84476888112761f12390c7210e4a49c685d926fa0860e3a936c48b0be6168a82bd1bb248615940979056a4d7092c10d5269849a0862933c2e124cb0d8c18452638eee0d5a930c139249603dc40b882d023d44660209118a4bf19348af525d96da0eb4575525b876e0eac5825259811a02b292bc5250e91)))) (q (q (ReplayFast.packedGroup 6 0x22b635b88aca5f31da497c545f818e517aa21c6b52885418e1d69062a4c303dc93053ef81ee4fba2ebc0890bad505e0669416a7b7033c9ed52e78c0e4f82390c13903c11a3634692e68d0b1a14390545585ca5152988c6d9262151ce0a89472a8df04f4a3754638282518aa2ec46d28b945b6027916ca77705049dd53cb819a4f2a9e6c0cd27994ef609e93bca6eb08dc9ba535382724d4a9d3c361274d519609f810ca4ff031c93f52b7847e4ada4dfc471137d247636f891ca7ab0544a3a5385849e5192992c62727a9351e11b8d46a60b1a549c252ab82aa4aaa94dc3752535493636f93049a7f092c69f5201819a4932766c0d91d9947c635a92008cab1d9432a4905826e241245cc77b117123ae12888ea800f0114003446588ca4c92216c46f0859476e3b191f08d2f11948ed44338d2e10ca848c4652121420e01f9082a8f71bd406182c2a5f30f7497c90a2a8ab09641ee838ea06718e481990dea46b0bc4a2a47dba3ba4c42152c2a51a3a1adc64442a5a8f60a9461d92350fb50a96a3d82a507a2347c35d866d1a3146760a1919ca8ff0b4c90b42a5854a1f6ea428d1e854b0a945c382e30756322435e8d1920d21f6ca3f42a5a8f61ac41e594851a3e1d8464487b90d7a346410a8715054952163608c88a8ff51fc69054498ee25122a41c1e503c601faa40d05b071d487e1e6921ea8ff0f64938876528fb199468d52358fc648d2a3dcb270d8a3222938c67d0d0649c2a3cc7810cbd451e1289146a8ef10bc01480aca8eb15640994871922a21c419e547386921534099547188ce130c229546f8a7e03dc090546d8bf2159aa35c43d001a02caa34c5830acd519e37a84d4a4bf11c492f54658c9a086a924c0f502864922001c6a30d5a136a000c00100060592a31c30502211fb641e80090fd9518629b93b2a8bf129493f545d8082039c03f8023085d516e3ba856ea8b3039c056506784a6419aa2bc0eb0a2151561778030a8a700bc10c545188224eaaa27c4c7289b0384284516d829a45b2a25c77b0dc951263ee910aa3d71ec48f554478de60fbc3e8544585de0bc4871507fa39641fc0bbc17702eb05d48635443858e478486086fca8831cc439c879ea87f18fc31e87430e6e1594a00c467089d0b0692580f728010ae616086a3057150f631c86d711f950ee6c486631b0550e63ac87baa86f09ac1d1410f8d9a043aa1ac937208247daa19c6b52589403e13380989ddf3bbc80a84af201d3dde1038f76a04b17bc812543182ca20d440e528b81e64a2a9efc45f081e12b49ef5291826e4a42a17c42b27ee104c268542d894650ae04180c7013d50a62c98164a2df45bc4185427881e4fc2a12c4ad27e1508e30285930ba550860f98222a83f00e422f9026a4c30224064813924c24a042e093eea83b12a4925541b88d201faa0cc61503c14f2e04493caa82f128c93f54158f1a1e5407e5413a69e027aa08c467098a1132a07d027119615faa06c82b103e4922a05d0272813210c0f054078dee141aa02c61303c1470e234815b0a9e470aa01c46f08550a96130829c85370a6c34d82a4a80334a408e44c982b613229ffc57d2512231a32cc65904654c8699081e0a7fb11c421553fb88d611429fcc08301614fde20884650855237e237858e8baf033425986050b2602cc46f85d6a7eb034c251809ea7e7021404f53e1827e4f829f8c45b08794fbe09c91a1023d4dee12a807ea51704dc945937aa7db0d24123837ea7d71a6426d53e9818e127c259927ea7cf020c9f2c0c701651e863ee87a0a7c711a422653e181e64eca9efc541087941d61279074a7b745e444a93daa7bb1df43e947d58de21f529edc4a50846003404f4015802a007403f53d988b612b427953d7894a027a9eac47327a703ac28453d1882610ba47bc91511ee195a9e7c04b081e475a18ec11906260c743a4528d827e4a32049c09101261aba9e6c4b301654a3e238928ea637090c98d53cb895e02ca400c03510014f2601a814308c6200299fc6cb267d132601d80e300fd130626084c90d5d4f1e23986250a214f16940816500b220ec406809ea7871bc43eb53c18dea1342831c3d904b21f122fbc5f720c54efe3b483db06c640b485d5297879a4a5a8c9c415086120269df8809232616cc2da8c86a77f466440453bd8a7e047a407c0e7012602b2051c0a3101e351a9ddc0f5060a042a9dcc13901ee468408e53b7828614cc8cec10d233a15ea82fc07720bd4ed611b81f304194a1609b9284a7670784846810ca763119426791daa0cf03b483353af88ea142a9d6c03908c2409a9d5c46d08554ea604480b0a74f4e7c1fc8e60a74b0fec1fa8e369ecf3d9c154835904654e8e9d08e37080639429d0c3ff080238d29cfc3ff07ea394a9cec095218d4e6e0649260a70b1a9c9c2539986ea42529cbc04f00a249d29cac0bd01314e4e8db9391817a431a9c7c16d271b05bc8634dc5825a041a6e1cdc51c2e39441838dc2a71703246db51ed8da21cbc8f653899b664e1e0da8e70a70b0a8c93582a0a70736f40a18e0aa7030abc8db40a5893e034c052537f86060504085537d826e4dee079811ca6f31cdc3a281b5035e0d7a9bbc2af1b654dd61838d46a6e7051c09f8dcaa6e300fc01d82a2a6df033c9b6c085013949ae31d864124d54dae0db82c29b8b4dac6e283011b7d) (q (ReplayFast.packedGroup 6 0x138c23d94b70df922a63ef85ab1ad1166612c87a9182e418444086631b1218e489b42978fbe331c56e8adb0c921104a8c85ab1ad216646c1829707ae54222ccc261079622a214bc3cb0d6e1d7456e8adb0ea60a5c1b092cb23f2525c2ed8d010db6138c37e890b11c2407a14bcadd15b60a5c16782d11c6648646a785992a13305ca5894a68b331ea41728598a4331ebc3ae87750a364bdc2ec90290ad205e4a5185650d4a48d499345998ea618dc56e8adb0a2a542214bc4210ea60f2c14b8598a3f3124424792350062083c19148f18eba4862454c215259e1e64339867505a247e419046498fca1f7c16382c50882546456d8add198e2d6c1e58261259e360c3a984210b5635a42cc86930d32192414b83d507ae0aec60b888d8456529a324c2c716b60f2c56e8adb06c20ff420194970c46187c2ed888d1ea916663d782610d6e2b7456d82a1053a527c04d82051a021924271847b11e222a425342978f5e0f2c13092cf1b061d4c3ae8add15b61a5434c90291a9e1454a8d877706ea0baca4b83230e92188c14b85990341546e1e58261259e360c31b8add15b61ea460b82e52a131dbca848870aa331f94639523387d248caa8bc3e92161545605c80eeaa270f5c8fb511183aa074c05c9110aa0f0fa4a83551196b6204c1ea94faaa1f05cc2ef859caa1b18e436f88ecaa17146c3a448fd8dbe23f2a84c2212942529aa83c5e30262074aa82c2f70061527e37a848b0bb65294134949eaa071b6ca7f55018dea122c35754ff89c61be2a7ec3e9298153ee0f385df02e653ea409c3ad10264b52a7dc1d303aa425ca7cd259033953de3b59162a24f05cc89354a185de5282a7ac0fb02313c2e05481a09e133c2c78454a184c65282893c5dd224d53ce20a94e6a9bb098431d86cf23b65374a7354f1858e1022a77c03f00760a6a1c3c38722c553b6379902187d64082a75c88b080953a6141849989321bf2433d3fd10cd539e9fe91daa9cb1adc3598cb8a9c70eb459f44418fce1102a6cc3e3241d479e07280ac9fb31b1447644418fbe1102785c5330a6e3f62784cf090a5e3c2a7e2c3bf23cd3ede7e2852f1f6d440e36d91029f9716742cf87470d5a0e92220c1711f96110413283a387c60e8a7e5c3c508813e7e3ba85689e9b4a0c9f348e79f963e7c2008f4c911f239c37d488d89c63402220c4410fca362c4478d8316b62234a6c54e18dde197aa6fc8e7219522361db888ca9bb104c357488d8d661d4c91394d31b12081c16386b311e62384431886f121646ac93382570d12305c1ef948c88831104447810f111a362aa6dc1a501ca46ba876c211006122365ad82c715ba2b6c88b8171235235a48768517111a536647b8baa911b1d5c1db888ca98f4c64a63842aa117104c21548f787c6422a447c3c1111d223660b836305c2101444691ff11ed223e1d484410792362c5ad8bab058e1ae40b881e7297e305c1b18405111e0f8ca6088e31a02531636d86fa88830f5422094c4a9af055c08c54d580a611240184f77858e0edc7bb44418fbe1102436d08305760b0c125908688830f141e48d8b08820f045ad8d8307520f545d5886d182e0bcca698d8904621e6493154d38d664bc4473922690db360c10386b30ea6499c43688450c92108466352af84624abaa65c25305b948ce3c09232a93f527c2cd4441a9961102a68c04f009a075aa67c0ed05b9533620d8524925324a4356859ea9970f2408754c980a2454aa63c4712631110622083d5298b09aca61c17107450a0e35c8282a62f1e9c28b8914a10f037c16e4fa382e252f2220c3d50fbe2b6c56e8859078a110242cc1850bbe4c5a220c7df1b1646a46b494bf08821b5c47b4441982e145c1ea83c1175605c40f3875705c2530468084410b7a178c6a7885911ef198c6c448598ede18e421d88f710b20ce4461854688835304680826b074e0bec17c8c1706c6362c5ad82c715ba2b6c0ea81d3017202f40188fa30b06421c09584410cea01fa7d1cd4f0266172c0a7901d1f4553062f380c303a94c663279319042d52fe0b892368caf44c432b54bd85e60f841d350fd8dea43f2a5dc3db262143ae13590eaa973432ca5bc8fd120d52d6365871aa9673e1413f8ebaa5a31cac96851e584c64792a58c2eb041e52aaa57d4af07b20f5c5f354af988a0f6c5d851298dde44a2845c26b211502ee05d84d2a95b1da4815905b21761a2489254ab84d208ac10154a9a04611ac89e84cb0b41434635d874d0c8d0bc63a382f121a2168aa53c5df294b528c0bf859d0b3e148c2488030a9471484247859aa93309840f385df02e6167c2ce94990e8e08b4a50c20f0405527e3a186aea93b05c4a4dc2ed23955266247849102fe00c408a819ea92f525c3a3859aa92f167c2cd87310a420c8c107817ea92b0eac359948f0ff24b52a49c6d9076e0b1c9df54918fbe1dc43e8548f840e0964975548d8dde08c4894548b875e1ed4493905b07b21da4892868923b9520649386892901522613086cb0d5d521e811948588d61132a3ac863126147768ee90baa317140c8c552d585c60ec496a4013802620ec0b248f78c7223da95fc677257d415e2fc9056a0671e9481947db8d6a1f6aa30c13f28c14ffe0a193fea79f11649e740a3846e028a18ec15506391c4631e8710a76704fc9d951bd8f6246f28e0c0532381) (ReplayFast.packedGroup 6 0x24e2abac6cb053d55ce815905b25d905e60bc84910b4523f631c88fcaae3095ca46556f876a491aab6c6b311d955ae397863b21060c8aab4ccb319de138c6bb555faabe2ddaab3c7830a3604c42f78568aa0b032c9d442f585ea5412ab2c1732ab1558e06481e0a07f0f6481f55618d5a123c24893710061557e5cd84e316fd491692285d2aabb418c42d555b891617cc2cf55598bde059aaabd12b11e955563709538aaa71b14aa94f09808200f47844867a1da219a7e7d0410e4a40c27d7cfaf08063f3a194c03f007a0ca2aa9c6e108f649caaa8d05b25a9553e36e9032aa9b0f0c87d505987d24162a9ec0c3057154b6a9e8b6b0772318a929d52d24a5552e28b8728aa93061487547298f4a1ca2aa3d2712915551635c90b8aa4f1ea48209526aa8705ec91b55418db21ad48ee508987d24222345c87f0d151ca6342872922c644cc345c93925d91a163458684aa7f4c5c49b553d875e0eac5ce50ff8dd243faa9dcff51fd214d478755398d860eec8ee40a18106031c050553782da041aa44c6e9291154d62358566aa671cc42b755318ad2159c28e844eaa5f18e424288fcaa5b0ebca95c3ad169148360bd920caa5317d4810477d8bf61f4a372c77d07da1b92a93c72512295496236915eaa47108462e4fbf8c263efa479c0f3026e23caa90c3ef278717f49e150b187da42c2a8ec3c921f5546e275927eaa230bac08b8373064953ee237915ea1db010401f864e90cf43b443354f78ef617eca5ec6f329570fbc3eb42978fce0a5a446c5df0b3a1ce43a381e729ee0fa40ec888d06ad526611582baa87b07dc14f52f782aa0462832c17b23d1247613082d303030fa495741758e6e0bcc1f094bd030226040ba4297852e24743ef92f68d030ebc3d183d705ca1dbc34090650f694bde2db8cc4a37b1a943a44cf587c22162673c7750eba0bb48de91c897070fa4a4642f185de0bc248ec2970e9e1ad467383af0f6a249c82d892d125e1f7c3d195110bbe05cc2cf859d02ce22a423c8513123a2f6c1ea872517060fa497b838d22c616dc650876f17a52f6e0b985df0b3a1d1c0f394f729a2074ca7d94a7212e06740cf8295295633d25c1c725071e23b417186db170524760b985df03ce53dc48e83d529a2529c2cc8cf4923b1e8c35a83af20b605cc2ef859f08f2079ca7b88a902ce44c43928bdb04b216dc58c8a23190632841e59499123a33025edd05b224a50f447686db17b60fa4a60929b046233eaa8cc3cb2275544e91a8748a9531d3c3d1864b8a2a192aa51d4872952528a392c68b0e4a0e3a97bd51324722d8a3f5c7eb100d3f2e2db951899cf0a5c3ef8ce70b6e30aa67ac5df294e05cc0f3802b25ee53040ea81d3017233d4099862d00f6142a673cfcb07aa339c2ef9104a9ef00ec01e819c99cf05c491b82970e9e1ad43ef951d07aa05c490694f70f6a24bc47181e719ce2c64a608c830db6432a67ac58d0b0604ca673c2970e9e1ad43ef951d07aa05c490694f70f6a24b4435892f11c6079c3d19521058e440c87594c105be339ca8d8b8317b60c2428b820723fe33d43318cfaaa4316bc5a0551f8eb64c62a8ec3d5206d3f2e7e585df2a21546e5ed83631705472617691c8aa23544414b87df2a3316b465555118b6e0a5aa84c1730b3d53de1dc83bb15d953a60c294bca9730bcc1ef922ca93f0f8ca60543b84d60e8a7e5c2970fbe1d3c2db85ad1f9632ac61583df22093f2e6558c2b211a05ec7e58bd316320f04220836316f94c8689591e0a5b30fbc893521980a2014c32f485590aa20ba846c3c5211946b60bd949aa2f745ec2795137878a445a5d7cbad09c62eba1f2c3e5220943ce37987d6888347848798440a11b05ec7e540b3816640a68bf81e09a9f0214067941291e748f408e488f81ea042a437c0f5027e4c82401d08d03c111061dd92d8852f1f9c3ef82970881192e31c94f688831f946c542978fca0a5c22087df2a322eac1d582e30eae331c35b8add15b6223c6b487af10061ddc4378d4f1b0650ec33186d70f2e19cc37d890b215623cca4f848b0bb6192c2cd94a50e8e52aa479c8f31a01353e80f86d311d21a2436d905b072a34040b088a890df1ddc3d784410fbe546435b8add15b60b1c5ad886f1b0650ec36786630dae527c68084e30f2e19cc37c890b215623ce9268d4f0a36176481491ad0ac921be1d582e30eae2b7456d901f11d223cc470905b10de242c89b83f70612529c102916985ea52aa89bc3ab05c61adc91c838f02c21a2437c84e31a0222a624585db0b3d200e3ef888f1ad22eac2209519182e0d8c4018b5b058e5442401c7df1756223c6b487df182e0d8c3d784412a32331c1d582e30eae1adc56e8adb0f52200c6c186cf293e340436d84e30cc61be46c4890b10d647fc295830a90071f7c60b8363088254641eb8cc707560b8c3ab87a90c6e407c47488f320b621bc91c830b02c214ac97b88030ede353a447c7df22d1218624590fc8da71d4c35b888f203d0a5e3f282968c931ea417290610ede397a2ccc22b25350a5e32487df198e0a5c45484412a322d6c12c86b715ba2b6c3d486d31b061664175943b0c721b5c430847b1a02176ca5282112955218612c87a92971166612c83ad0d6e305c2cc90610d0e220443088e329d11b4e3d78cc70d6e2b7456d86370c861b4ca4f8d010db6))) (q (ReplayFast.packedGroup 6 0x11a402a8557005a1132b44c76907b63a3ab43c04f00a615bab42ca3b147200c2b41c51b0eea46f2b40c173115159fe0bd88a88167020c059567d894612cc93f567b827a4a02b3cc40107f63f9aa0dc053283559de49b90412ceb0f6496a487185c21d5c1b188708d0f1d9c34356738dba09643629032ab1b0f8cac652258ea254e21cbc5cd0a321a1c9128397126e1a243e55671a1be432432a563fac7e24eab37c46708a159b638f87b4a1531dac85455138eba1ebc35284912a2546f63d791bd0b4559ae28a87670e5159a63b287caac93148429186992c91599e96a90432a8d477e28b91dea56718f43bf844b0dda56ec3a4865f02624acc02b40bf891a02fc26d5665826248caab6c6372ad9435631b86bb21aa21f2b31c0ab05355986497965f908a489ab2ec74d291549be12c83b507b221ee43d965d0e3e49bab2ed0bb0e3a21eab2dc3b528a959661ee9310a5db1ad43da4883927a220c172876925d9235e364957891ab235449e88d7226658ea20bc65f082e5212b2bc24f043109be17c826f074d595636487b8aca709ec6ca50a98dbe42a2b28c08f0061542e3d7950aac9f09641d6838eab5b0f64a40d2712b5a52043da564d8eba00fc01e8326ac9705c48e44ce599ae3392b24c4910ec51c9e0248da8873b1c9c2ca4271873a09c2b23c46b089d51fe365947eac8b1bb422595bb0376136a48cd567213e11a448c5643875e0f648ee564187b65552b1fc845203d433636c90ccac7b0f6c47248f587b223d2b1dc3d90e4542be85787c88e471f243e386890e4558e60f394c0899b1ab426682c2a21717d4a5e47e18fc217a4885523d81e604dc91e56378b9e43dab1ad133127e43da911c7a50dc211ec47688811276488c1c746578236088432b85469cbf1e941728e5f214558ce36c87c8ac6305842ca562f81da142ab16c5e9297955be3b48f14aaaf555cab7562b8bd24f72b12c2e512294dee85f90baa2d711a42284c6d8d9645aa62fc0e905b931563a691e0987f11d49bd4c25a17e587a222cc3f184a111462f8c6d0fca58942d58c54ac531f948ea5627891657e2b12c44518be440463656238d9258863f196149b9f17f46e7561f858e440ab0ed05f2bf9586e2e38767221d55fe0b9926ca1e70fbc3b890f2a7bb0fb49ee52ef818643f40c184fb08a1111661f85b11849110e17087571229025e09887830bf21bd406183e920b2075cabf8445045608a4b0c924325de15a404b84430e8e0afc4808358ac33056c03f846908e6134a222c3e90bf242b4873947b088a09b417a557f81861bd407580e92afd585e3b492f298db31b461f85b7184936a611b8da8a54b20b442992a4ac2b1d643db56138f2a15343a4561181921c848bf93a8ac1f3f1c78385351f7158361e283a2ac170fec7eb560981ca0b721d1c26b02e20e8ab03c92d0f6958160da82bcabef0ebcafb5321a6424182967c26105a60f2c967560388fe23b2afbd0410fe6449434187b4aad71d14ab5552f8f4e54ba87fc7b121fd54063d79500aa8f1d9caa352098f5e4822908c75324211df63bd877c82eb1a9c0ba501f8ea6407aa72c6b529c921862f98860a44f1afc9135473820a51ca489c3c902f60e9439995f7122521ce35f9227040e21cab00c13f1001537637494dcabff16b42db8ca6a20305cc2ef9100abfb11cc28455f380f657ca3b0c3cf0ec157ee36690ec8ff31fe41c755f98186060aafbc6990f7d57d62d88cc6abe701cc28555f18db613ac37c55ef8dae1be2af6c089250148ee09b923aabd705cc0e855b58d9652241308ea505a6461c38d95b5253148ee079923aabd30b4c8f255e78bd24362881c6b7220556ee3bf95baabcb37dc34555e3839a0af2af0c3ab0611489682090d324494dae0dc936aabbf1b9c26a55dd89d61bf2aedc4ef0d6e1bf2aecc6d90df1575e58b85b11659575635b8b16aba713ac66155d18b5216d4587520b8dce482a9abc13d26ad4b4e96992ceaac30a74150820f0062558404785a0a44b48942ca47618ec21eeaae7c7a904b21ae44764c7d89d613bc63e55cd8b9243daae5c4fd0bce18c2ae4c04f009a074290fc6d1243d56f637a95bcab8f34a49d455c5a176437c3708cf8ab87098437482d305751a1e899893f1106235428c85cd0f961a1c2ca55c18dd20af2adfc6ad057956f606182bcab77112c2b7428f84b20a3aadcc6e10b9e1f2a880c59d0b3e1cc488055478dc217443e54f1585ca0f74aa345298a5614a478a55b784c20af2147c6d925f10a16142828f0d5d56d6127918aab671a642cf55b1886a12e2ad7c16d025e074a433c14b02651d8e3b18866ab5b49c48ee52098c7a4822ad3c01f2b4d56ae23a931eab531a8415e47db8db21f6aad3c065023156961289084ab47111420e55a18db21b84676559f809e01340e752098a364822acec25925f1566e28b85151a69195e32b88c0ab330ae41249142ab2f05ccaad5595829e04caac9c4750a11564613092ceab1f09641da956f22560e3aac6c26b29870f24a614fd98f52096423d8fd8ab1739d4a9f50e9830a17bc86790e88a1b143448b55898db2245aac3d08306b5561675091aaab0716f42cf430d840e489c42f830cab0300b401594c686bb0f3c1ae557fa1fa55f635682bea5cb1e9431c86dd25c955ee82d88e8aaf31d841e787b8aaef030c0eb4cdd99ba) (q (ReplayFast.packedGroup 6 0x1c4c72084a3198e5b067e58c92aca7100cb298df8ad671d0c35387450d2a190431f829f033202a40c89240ac0f0d5c18696b32c0e1c547075607ac0e0ffcb5bc7151cb95ace18682d3014e4e5c3a2872f2d660f4cb268327031e04540cc96b6ad674e5c974d23702ee0e5656d8a210b6e29a21abc0a7061a0e54169835725d2062c91b52e98e8a1cbc1e98195064d0d5e186839506ae0b4c15480a70d4e1d14397832325d2360c56f96078e2a39b26c1c63b16b6360c5d543578e8a0e5439b835703620d626ccce351c2e09ec6cc533f847e090470a4d8398e6360cb0342439b5636bc1ff8db0814f18ec32093432cae029c1e5872f2a21029e18687370e5e090c3cf87150c761904b2b8677268600fc9cb874507960c9408a80a68487090c186803f272e1cdc34e863b0d2a190439786770cf2595c3cb933f0e3601fc7bf835884870c34b5f82432d655afe39b872f0e261e7ab59c30d0e2e1c4c7454243807e11cc9cb87370e8a03ac0ad807f04865acc1ab56bd969616a45a051578c76190401f824b22ae0862b5dc63d0c7e155c228504b8b6616d464940a7a18e1a5431f92c9014e412a47dc8fb10f95ae60bb83a486b31cdc3a28359055249d2b5bd0a5236d5ad60c98187236d5ace0d8835aad634e8c40456a985a60a7ab03c3b11c31360e6c1820716b54e8e320863f274533ee36b86db19f50c3631d863d061a47343ce879908ea11c474f8e831d2e14bcb55551b8d2a1cbc3db53a18d2a1cbc0cb87be919313bca8d430d8e6e1d14397830d119119167118e4b04f6369a186c63d0c761cdc3a2830d0cf609241f48356861b4e5c0389333025a431c05e9333026211ac23a96070c7a19143f2839523da0c3448590ab0f2e1a7435286a709aa4e8470681cb057d4e866a28d75249a33c26bec63b0c7a233603b80750cf50c3618688cd0c7618f45a992f11af9233631e88cd0d664e846ba8b5709de0b1c38053a18d661b5c97886f909de2d2a466ccc125e22c62322c7e90c8a233431e863b061a0a5c5978d271a5a1d3443cc6d7260119163f488cd065a0c34b0396a910f21b5c3f4863b2c0e0c3414b8d27052e1ad435386950e9a4e8447090d10c8a081414e83a925da24bc47186f92d57126c64953a18d4e1d1434a872f125a21f41d483fd27420a741508dff2686064c19256a98fd218f414b8d2c90f31fa443c88cd852e34ca43cc6d71c6a18f431d87971c8a1a9c34a86b50df6242c48488e121561fcc46684750cf6093c14e83a925da1c74329845d10f1233636b86b50df624243f9890b11c238d43cb8e451c82118c43cc1490c0218ec14b929d0b02233443c836f047e434469356478c7a18fcb2356078c7a18ec18687370d3a1a943978253206a429403b847508d611dc16e84d50f3e47b43f48297192634cc6968cd309c63a1c6db84b7087616bc7498d0b0bb2345a9d1c17f22394cf62df8d5ea14b1cdc3a282af05560d5a710c0f9236d37b69d18e011bfe0ff46fe4dc58c7619041458dbf849608621cac69d0d4e0fa499981af057d0c361868c71072a2ea46df8dc51bda1a5439790a507861efa6f6c7370c7618f4397824f2d5137166df839517520c3463887450e5e0f041914dbf9b8a0e5656b830d18e22b6434e86a50e8a1a5417f8395212a36fc83f8dec96b3081c5ac4ded8c7636045ac82071c4536fe17f8395212a18ec6c0830d18e236fc5ac83b7040e38641e490a49b7f2b5c1868c7115b21a7435287450d2a41fa1cac30d18e20e5485282ff0c76360432091ed16b208741db8207079238621cac30d18e21cdc3a296ab07be0d5a186c7370e8a1cbc1ca830d11935aac3cf835706b611dc0d8933c861b0c341ca832d214a0bfcb58863b1b021a943a1864123da2d6410e82071c2e38643f287f91af237e40ca818b1b7e16846f68d670b261694710928b0366374a3fcc25905c6100c1fc87f923550c365d4830d072a1d1439788c9064e581c23b8797032a4cf2b03cba9061a0f3c39b83950e5e1e7c852c7e9052e34c2464c63b1b021d14320872f063e595c8f688c91b150c361ca96b10c7636043a2872f0646081418691ed1b161aec3a690d111c2581a6e2c37517510e561ca82c506c25ac431d8d8106ea2ea46e2830985c61d5412c8207235642941844de98c7618fc2184dc596b247b46c58cc50b6e34c21cacde906c25ac431d8d8115b22b5c34e87430d4e1d14320863f06ea4e645d4875505c637145ac8259040e3854184886920b64b541ca83d507f6058415d82bf1bf20d2405e81952481371656c8ad70e861a9c3a286950c8218fc14f8191015206646e280309bd30dd46f456b1875a0ebcb584de98c7636043538695212a2ea414e83ab1bd22d62b58cb5923da362ab57d2cb0152431ab56c79f08ee40d29cec10127395aae39b863b0c7a1cbc12496a98f3e11dc33d430d8c7636043208b592cae1afc4788ba90eaa370c17183b102120c32b53ce531c72100c70156a5852e1fa2b51c4730a1d453e239914ead4321f4687569f8f2a154280bc6130c22405aa17c471285d5a7618c837ead3719dc33c807ea7d71a4c9f549db93aa16dc4ed56999dda12dc8065697a032404c2578ef2a8b7014c027851b28b55a563bd851b2d0d5a4e03480650b1d5a464f285b513a95a3e375877924315a3687e966f2bf141d601f9074ad17) (ReplayFast.packedGroup 6 0x14045d08e5123922eae4d4876c97431d1435383a51ca24724b2681768487490499c8ddb0a0239448e4863b037a06c40e38df31bda380412180890552032471380b1102e212c7108ba117562dbc935874d1c324c846a34e218e8a18ec320872f2c9a0c8c1928d3f1c414ce62808e51014e18f432083351c4e4ba61248232a48314041b18e50a393013c028933896af140431d8b572392007c032899d135604646e151c996ae47248f6924113522bb41d6876d16dd49061db83ab12f61db458351c9a3922b6c5d583ab0eda31ca8e4c3b9248141fe36b86fa9b131d14b26872f2d5d2d5e053863d0e5e14043a2832320d61a74353863b0c822d5c0348067009a086415e82d320692d5e28087450e5e0c94b2686a70d2a2d5c1d28d890f660ebc974960728fe0a8496591b7188a0abcb528e769b131d143538b57074a029c31e872f0a020c8c835869d1b1231cc8f68d831bda0af40da82ba9b132d5c3978695075a1efc28087452c9a1cbc96590c70d4a1a9c5ad80a927292d5e28087452c9a1cbc19280fb27191c9e353863d15a22b3c5ab8d892af60ebc39383b9088a41fc0bb91c8aaf718f45678ad10a02029c3a2863b0c821cbc7288e6106c62e94191832520d6389c19a8ddb01f206f40d881c71bda34fc8db4b578c7a47b45ab872f0d2a1ee428087450e4e39441b18ba50fc60c8c6c38d83058e38da393c63d159e2b441d68726a7330d8c9adc2071c2d4ce66ed83351c4d4cde03d807d06fd372e29785371b954c2e0aa969ca5ff18f4320931ca57f4474404524193520eec1d7907ea32b36746d185351b1d45460bb90ea9be3129449a47278eda1112322c251299d149e99d90fc8a03029c31d863d04aa1e743cc85010a4e4cbc4a291cd1afa446423a837f0e4e37c418d86450e8a1cbc83686348c8b1a9c34a82a305ba3a5c7418da70c8a127c58c4df18f32095429389450c7618f48e68475265e35f488c879d1cda3a5cb558e828e4f09540538527128a0dfc31d863d239a11d49978d7d22321e643ce83190e4e23ac6f847278a4e4cbc6be8255128a4464053837f06320c5c17f87990c7618f48e6847508ae1e7432082331c46454474b8e4b26c2036474f8e311b9a050c1638726a2a3149c9978d7d04aa251488c879d0f3239b46984ea3896a37ba5accd8116b22ea23b6c6a70e8a5ae2293c7990f3a149c751876d0e6e1a7435287430c7a013c026805315a213542b58a4322422a1a870c3d713e51db63b6863b0c82149c169863d014e09541198799232a1e7431f84311cda29a45978d2717ce5a6c3a5837d17191db6293867704aa0b5c84245278c7619dc3cc85010d3a095434a871b0a0a1a9c8c390850f3a029c31e90e123160dfc95f9151139e2b3c752897b14d24c2c3b6852713e5438631f86770f32140434e874304aa1a5438d85050d4e461c842863d014e190411982bb057a1cdc3a2872f00da3dfc0e080bd248114063cc863d014e190412a82330e6e1a9c31d86950e5e14045588ab31ade301487091952d360df47bf9343173e1d2c5a582d32d660a728cac69d0d4e1a5416b82bd01c21c6a870c5011afa09546bc879921c22d2c16e92fea1c314045598ab123da5ac2751c63b0c7a4382280c7990f3a18f4053864104aa08cc2808ea2a1c311d49ad4ea38d3a1a9c16182bb0e6e1d0c3a2872f28f6591c1a6933726d606a48de85651d4514063cc879d0c7a029c320825504661cdc34e87430d4e1d1439785010cee465438b82bd2b7a07340e381c121c24ce28cac7990f3a1cdc35287430e8a1cbc99b81b921fa06ac8ca93388a031e643ce863d014e190412a82330e6e1a7435287430d4e1d1431d872f265e47340388475266e4dac87e850103564ce68de8ea399ca3a8a280c7990f3a18ec34a863d232a4cdc23a9345239a053c0e587172d361404a1f51958e6e1d0c0dc81b10ad136fe3cc82550e6e18ec31e872f239a46549cc430da44e55ec96a40a7814e0c3439787e30d2a1eda6c1c63b0c8236fa1abcd9d094639f213ccdfd04f238020bad1792429029e0ba8add1b06029c186869d0d2a1e641ab80e52671581e01d86a70e8a263c1d292e90152045486353998d3a1a543cc871aa0ff1a7435287450d2a2dbc4d5907f15d905d66c1803b02ea029c12a8d8300760d84186863b06ea0de433b879927320b140728e1122a20b4c4d5897d13ea4ba41845399814e360c01d830d0d3a1a9c34a871b01ce461c70853419b36398c24f8e66a5d30ebc1dd8b069be33a5c6d38e831be239b69a08dcc9b074ba4053830d0c761a549cc837706ea0de4736960704e60f4c6c183bb1c3219dc1ab9151040e26aab03c30d014e4ba49cc83751cda1a9c34a96a9014e0c3434a897d06ad39b635386952c0e0b5c14f83d316b62b7c736560784e60f4c6c183bb1cdb1e6473653979d4a25ea974c7370e8a0f7c4c092e89be3127c649435786f21e6495f41279bde37c42018dea814f029c1ab96071bda1d14397830d272e5b0c193965303225a9c01d93a30c8218fcb5e96b3015602a401881272d355af67458b5b0fce5af2b53c273246e0f4ab29c0a70e8a1cbc186939706ae581cb6183271bda1a9c34a829f07a65b146cc96531bfa0fe41f096a6ad8b25ec0ba56c39bda1a9c34a803d03324e8c14f96c316b62d042d78b18ad873a2c6cc96531b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x377402780f9035e090a198c8750662394411d80490c7619047138d831a7e09cc6ce80330ff61fc48bc88510446002c04e4e27809238749b481f323190cc67288da9007a08ec02486a50d4e18ec320833506623774738804f01f2431c72e81c7037a02647028db31bea34fc0a28e2727524da48fd4e518c7618f422b8e191d05389e06493769b530d845ac8dc71c3a0c140a09361009221d47418e271b5209cc5764e278c7618f422b8e189c435aec73d4b598e8a1cbc6e2832524d521d611d8b591c3a07cc7138e3b1ca221d470288511cba088a43ac8751ca238147298db3018e367472c8e209cbb0cd41988ddd036239c272cce511c0a2d6470e805904760c041f8836f1ce20cd40d88ddc9ca73944702887516b2387402c823b055e39c419883f106de398c18281951b8d39461fc80c926ee39c25accb591c76389e06a80d107fa38146ce8e21832e398a5acc63b0c82371469f8e631b3a0ffc1f880c72712381221cc821028a2d6470a8e290872371c08582ff060a38749358b6288732d8c0198145019e36cc022803d10a6026c35286a707f20ffc7388e631b8a38740f984391bba013c0de80f92369386612987150cf5385697f8d991caa2d8e2018e3a96b336cc0638083013601140078b59182a06f40e281ab1bba3a0470280f30272371c70b8817102a45e44298e1516c638a270bc0830c7a18fc9e693e51cfa12a425b94011cf5385601984391caa063c9af8e631c3a09fc04e4439905a1cdc3a2873d0c7a1cbc11d8335044a1d0409184570a7210e4638d1c11cf530560788df501ea03dc6e38ddd007a304602791b6975709fc6a34b6f84760cd41114b6396b203c404d863d0c82014411992ff1b3201bc72a8e3b236e06ac2018e0496b31a7435382c31b320afa57cc7550ea22d42389c0c901aa36b2280d39f274e3942121c03d2d69044e6eb80f91b81029e34e86a72991006600c83d50d3a1a9ca64801902262d8c87083d515f21c4c28080a70d3a1a9c31e83d716de31cc1dc83631ca2090c5ac82bb057e38d483583fb2d6606bc6ff4b6380320f54353874521692be628087452c9a00641ea80a70d3a1a9c31d863d0c822be483582bb0586360c16982cf05a234fc0268fc5128a419c88c8113003214041eb8b5918560fc472c4b598c7631ac3898c730e9a1aec31e8445058a0b4c63886d70df643049764af98a021d1439783272c9a00641ea80a70d3a1a9c5ac80511b322be415f4b598a021d1439783272c9a00641ea869d0d4e0b0c0268af9822a4e42121cb070c7631ac2808641043a4d6c5b74113814e1c4c08982430e2a1fa414b8be68487029c1214713822647b4576951a822700641ea80a716b1006605380190226090e397863b181a140439b879f085a3a0c5e9842117cd044e053863d0032304431d8c0d0e260ea40898c170d7621f449788e304860b1438a907f1829090e3538695014e18ec00c8c0d0226305c38983a910fa24bc42290d1040a2be414f86a50e8606442d0824295f3029c31d8019181a044c60b8713075221f4497884521a208143a6863d1822274428087450e5e2be45768879244e30545b18327032a5b0a089c713014e006431d8c0d0c8247b457c965715da2eac0898e14975747b400c80a715f20b1c3f18c1495db1c545d04713814e00644e789d10d2a1cbc3df8c172746090e5fe85af17a5044e10383cf16c500661218aed0032044c3898e1705a6371428087450e5e0f4c193818f03320454b26863b1cee2eac9c040198e26044c5768e170d2a00645ab4e178a02383639b863b0c7a1cbcb564d998c7a1904122823296af36640288b568e27090c38985010e8a0f0470683631356385a706c7130a020f8c7294b578d3a1a9c1f191531b311c4e5ab829702260b145768243075218ec7068b8d1a661c4c6934e0d8486044c70683cb174138363f38b578486044c57685010e8a18ec3f4915b05a62eacb268b5697572b1456e89f512fa2ea63a6932096af37145d4471386c623ea089caed0a02029c34e87430d4e1d14320863f230e2d5c5d58b591c320af405c81c1036a02f40e381cd1d1600c40838e21052e1fa43cb87132d3638340898b9e9c4304545c64e19814e1c9a70bcbab1b331d148a84babac9a26a25d4c5010e8a1cbc1938199031e04549c94b57814e2d641f18b56974b00f4320863f012a03ec0184b598d3a1a9c39382ba96af0bfc576824307a60d8c353869d230e140405386951ca64d0c393829f057a00ec0e396b295db090c1e7850116ae394c5768b590a02029c34e86a70e4e0af472e91ed0a021e5c3f28e5b169606d49a34b59a3da2e945d04aed8c7647b42808641043a2d5c5768e5304864e645ac863b158a2b0432091ed043a1404053869d0e861a9c3a2863f0e4e2e946cc82bd011a06640c88031038e041a5d2c5012d6d2d6631d91ed0a02190410e8e1716b2140472982c70c76204c1f18c6a95db2d5c28091ed15da1f8c72e4aed8a022bb45d482c71c6a2e866be94ca96af090c31e8b5706c62e925abc6950e5e1edc8f6836307922eaa393c63d0c824ba2121c72716ae39841218ba124821cbc34a87b923da140434e86a70e8a2eac191956b1b0658146f64bab96de2bb483087e311022ea447192f097432d5c2808e5123922e841b18baa8487140472891c9048638648ba876c9c33) (ReplayFast.packedGroup 6 0x204445e93d91cf611a4b5d433181f6029c104c6251d0503ee05386011cfe10e4702814716c608246fa83311bba31c407b80fb1823047c41988cf0afd0cc60028dc71822029c5b1803d009e03e4863808d1b66360c21c8e05019208246fa80a70c0239fc0a381e1107a455492584a916c63a04a1f84b70661304610484391c0a00146e3803d1b3a033c7148ddd01f230440028dc7087238146ce80cf1c52377407c803d009a4e42714c2091bea2d8c21c8e051cfe029c30080fb27dd082673f84391c0a051c0538601000a371c4a4818f031a36cc7318d9d0192082404193509b07187c7414b639cfe10e47028147014e18040028dc71cfa035c5b18df5129206346d98d9d06ae4d3ca154b638872381473e80d7014e18b473f81470c0218f431f81e1107a45542f185e708aa39ec9e58db30392377429f93ee8873079c05340fb8a7214fc19840a7800a371c07d80f90296029c7148e55007a4e8c21c40fb814e38a472a86950e5e377407d8b631c5239fc0028dc7014e395407d8d831c0a184429c818f033237d46ce8e59819e4fba72ac7370e86013c029856a9c7703dc08f4e298f2e3a0a70acb172ba22c426c1c6950e5e385221cc69502320d7440440fb800a371c01e93a2814f360c0028dc7007a1a9435380a7009e03e40d981bf039607248638e051ce202640cc83f51cc5029e0028dc70c7a190431f8ddd014e37d421c807b00f205540a9815708a239549998e051cfe39ec119853f1c520cd43088bea814f360c0028dc7007a03ec0b781c5014e431a21cce59000a371c34a872f087238560ca8b62887339640028dc70d2a1cbc21c819916c51e6e02692048873381409c80f702c236740d08085019e10e43cd811d277220ac8bc8837013e169c0b2479b865a1e6c72a83351c2a38a23cdc0051b8e39dc71d82512d3910e66ce813901ee360c9b793531016184c308882d1cfa39fc741811d08e60cb4a27879b0872395272cc17322393886239858e9c3b03e48634d839d02360c6fa85930d4a1d0c2cd80051b8e18ec34a86410e5e39648f6835d0f7e08740ca8e1d1c0a181c7104e598d4a1d0c2cd88089c4335445c982071671360e0028dc70d4a1d0c2cd86950e5e063c5b1c7bf10112d663038720929301345d243319cf60c9631e863f2cdd0826139827f04fa38746c18e3a800b00141988e550212090411f8e3b16b23872002c3251cfa0cc472a8141000a377407989491b3a2d8c08588230412213406c8e591c7638a41ac8d9896c70cc472a863b0c820bfc18283031c3a398c14a821c929300146ee80f3064a39f41988e550282034c104810b05fe2522104c0f3008e39f41988e55028200d431e863f103a208c414902708ae116c73d84510a72048419683350e4e38a2002c3251cfa0cc472a8141006a013c5b18e211046090c0028db3008a1fec8bc8fc51c3a0c149dd810b1bea03c410490218c8218fc01d96509f8b0c9473e8243006a2d8c1988e55028200146d980450ff645e47108823009e190431f803f26860bfc08580f101ea00c46fa808f041336741ab942a800b3884411804f066239540a080051c3a00fc9ce8df501ea042c17f9342800b38844118fc51c760c9473e824316c6013c1988e55028200d418293bb021637d4002800f273a1fec01d88491b3a09ec1044fc5866239540848b591c3a4eec0dd8df484870cc472a80d9019a38ec6d982431f8938861928e7d109a388406c80cd1cb238ec6d98fc5855638a2710c3251cfa2d8c1988e55028200d4813804b1cf611ac01a83251cfa2d8c1988e550282409c0228db3009639ec002863d0c7e113c22896bb099e14e473f8e810c124eda5b1c45708c6116c7108e7e864b0cc472a814102121d1439783251bea03d45b182ff064e042c5ac881d1c7645547e295051b653f1619881090e8a1cbc5b1832716b238ec72a840307ee4e1c7024b63866239548108e0516c6408470283311caa454c7e28db2a2a70fe41578e709f8b408470283251bea03d41988e5502823f14085881d22aa42d606493a8a0430c946fa80f5066239540a08fc50216207441a869d0d4a18f431f9153048638a46cc8359216a42946d981b30262408404481651d025a3466b5153a2b638741928df501ea0cc472a81411f8a042c411880d1c76454c6ce827b22a1454e71d83311caa065c8a9515b864a37d407a83311caa05047e2810b10462034084863b0c822d6410e8e3b04e645446ce829522a70ff47315151810a034404e4fc5866239544a4c30526863872192c3311caa446470283250606062c7314325866204243a286410c7e1cbc8a88d9d064a38741938fc51cc64c1413f8949128e05fc5728ae30b562b82192d1191c0a454419881090d4e18ec34a864116b20c9410e818b05410c96198874502121cbc1928fc5a2323f128a8d1190312381288cc3311caa0fe42018e711c760aa41218e28a1c3020c04e50c1853e0f4a85ac62b1d053f160c58e049cef18ec320827304f649a470e4e61860e042a72ec29124b1396673e863b0c82036406680d301ae38ec6d98d9d1c0a065c69f92591cc6387413993749ca718642c74e518a722412638c4570e6e1d1439e863d0e5e39fc22e934518e1389e06393f89b53035c0f048758a7218f431f853d0a8239fc8b58e7a86631e6474142439b520cc40a2813b1c0a)) (q (ReplayFast.packedGroup 6 0x19ea314c17d05f643aa293c467098a142a198c033008a4d5213cd2b7104a4eea089c3310226001435287430d4e1d1434a872f0a4e064c0c681991bd61efc2d08e01074a09e43148e09019a126c6d58455022a1c64614838518e11c6670083b916ea16b45b84629894209e61988527031a044c0c987450d4e06641d287430d4a168434a872f0f7e00146fe80cb01b236ac7048455022a18a42978e0b26861a5439787bf0d4e0a746fc8279257a189470746299c021a9c34a9343053a37e413c8ae3165a0ecc57e4527866200ec08987190312149c6fe80cb1b5601349c745278226149c31447198662044c3a18745020e115438c8dab019a032c6c88e088e330cc49d087430d4a1684386c1e7101118a66d580cd09423822293c641066218ec69f811300b21d0c3a28455020e0624157870c88ab00ec320863f0f350cc622a80d10662149c2b583250c5238f46eb8e450a7e363400246298942149a2b5c7370e861c642b545278662115406880c701a6044c7048db71c820aac7168e911bc21cdc34e87430d4e1d140da8e7306be06dc0d483391d2615a43eb83a70a7a2ecc1ec801886631a9431483310a4e0cc422a80c701a618a46db81131c121a7435281b709a10cc6314845501a6034472080c71b6e044c7048331018a11dc155804d02b618f431f844f10ea2d8e129807e90eb3a1c6f087370d3a1d0c35387450e5e4daca5e81a91d2615bc00c91bd0a822d8c51446298662115406880c708e618a42508dad1bde056c39b8743036e15bc2c7462988aa03440898d90866311540688113066218a43138d908c53034c0898e090c523a5a198c45501a6044c39b874310ea15ac2b485e11bd20cc4704487588aa034469e88751b1e12847224d8f81a2044c6c78d91894237f26c7c0050c4208246c6487588aa034c08988749b1b12942978c849a7b11540698113064a21d60f38e0888ab21d46cf81131b2a115499d81b71b1a03346d083250e33119c9a2445590ea367c06287370d3a1a943a1863d0c7e11542b48469089e030c6c684d701961c646cb40b7811202da38ccda70e324f1a22ac6a50c7a18fc19290fd08a921d66c887370e8610d469e8d8f01e6364c2de856f1b4a15042de8005081e10d40898d950e6e1a743a187450e5e1c4c43a8d8d036a06a43eb91bd16c600626d2c5411b1e03cc002840f0226365420f8713095a368431391952509364e0898d951b4a364c0db8d8c9b2703340658e291b4134f66c881131b2a054c69e85390a8214fc6d28da30c3a38dc6c680cd1c42368269ec005081e364469e8da1019a36344a48d9301ee38e46d284ad0e2538e60668d8d1c6f044c0db8d949a7b34f46c680cb1c5312846cb4d3d82263654002840f086a364439b87430e8a1cbc4a48d9301ee1c4c25481b71b4a15bc8de8005264a164c6d1852f1a05044e0898d3d09424d9269ec0d71c52044c69e8e5d1cce0abc1fa8e729c531284089471380b2016c3894def898a37a631e863f2801128623a84a08e271c4c08f4de3881e10f24c7d16f02391c4e41788a10879044e06a87131bc6035c7208113009a00ec04690c701e201640028e290a6e37044c78def1bd212a426384c51c8e38f430385930a82491408f4de981aa035c72080051c5214bc72284730a6e37040ab8de30e2601344c7811300761a74353863d0c7e113c71b8e47039a38e415d8de907f238d271bce3d0e861a942d08def02361cdc2de86070b2615042b78d350c4a392a714c0d50e26378c089811b009a00ec04690c70d4a1d0c3a286950e5e38a471c81c1039a37bc08385a11c8e164c0cc81150f7e38dc5c283b91a2938a69d28e2903323702714c11b0e861d1408495368227013401d808d218e1cdc3a187450e5e044c6eb80a7039237bc8de8e471c524a3440e88350b2603fc09681c717ba0f5c71c4e29809a00ec04690c7022614dc0024e1d81ea4eca70cc45b204d385e694937c9c0b377424b93489beb18ec31e8df48447002c1114df5ad7e19ea6f4c69d0d4e18f43208247046641ec1a280ed231137960278e1c9bc703540678d969bbf051c09c8de29bbb012c0248e2a9b8f2c446588b77195a534c6574db3828a396a6cece6507fe395a6c1d029275134f606b938a99c303dc9ab4cd58c7618f470c4c71855e380a386ce031bf20aac6fd80f11b7a1d0c3a28dd1020e0ce40c8870d1c0220747304c1584aa42125d2c31f26852d8e25485c91a7921d66cf84b71b49188e35382be8c37164c2a09280894318ec31e87172069125e1a492fe800b37a400244398d761d3444843579a522412198c6231d2d090e66a8d3c84133794104853b0a7a377a104ce890a82378a053c04f02024082002c0051b8e029c6fa9119030e381207dd2830139029e07d80a7066203ec05382090872090c6d98e810b260d5c3a186a502c2168404480051b8e1a7431e8e7d09ae4f3425985d7102a31e467086dd106e07540cc84a1092e03fc1ea8e63071240ca1abcd9d0486058460a8db301120d5c74085931c2e4c340b243579b3a090c6d980fb014e186499d8e7d06ae39ec257927e8487029c07d82431d020cc630d8e8284870cc473e824316c6377443a804d000a371c5d28df5014e18049f784391c092d8e1988e7d009a00146e380fb014e180401e80f90392431c7408081011a36741ab80d3013e) (q (ReplayFast.packedGroup 6 0x452c037806d00d601c4001801b131a29844ec895b208e24bc49388452056447c52b8663244e29524ecc3cd077e29844ec914b131a1d44037806d00d601c4001801b04c23a9452d86d90d6a1ed4983892f124e1d94471902b14ae27de50287c893b3452c4c683a9076643ec4ec43bf80de01b40358071079a000c00d803b007e27dc4fd86bd1416256c1308ea50da20efc14f8a5b13b20b1436c83d90f9224ec47186fa941727dc1e6914b131a006c5058a570cca296c36c94df244d282e1e6914b131a01bc036806b00e2000c00d911f2cee54744ec49f79b1e29524dcc3bb00360f6c3618751112224ca227cabb0cda2b4a1e6c3cd003600fc02089b914aa19b43ad8a5b0c9e1b3c4ad86d9219642fca5d43cd8036282c1e689b9089e29844fd887d07521aec01e803b0b5e29240d1817b2cba2762227c01b0fca585436886c912b6296c3b0949313190f3600d89b9089e26e45058939126e21ac82089f712b628841e689d893ef27dc62a8a6093ef41844fb820705c21d541db926494430efc15f8a61131a0ee443e43cd803600ec01f906112b609847528a5b0db21accb2e8a6118e21b441e683a9053e263416293be889f58f452785bd089e17242e38a25148a122c28d9049030a59144ec8a5707ba437a505c9272056006c4dc876925e6006c36c86dd14b6199452b49f7931a27644fb916091f323e44b44a0587aa52324ffc7691cbd27de4c683c313b127ce1e78320939f011c88d49a9a23e2ad24bdc637230523e67528ab6872b1ac435d86b521da2ada00dc01b0ee2511ca5e85e922161f641ca88f9151616b455648f98b66169454e4395949e29242d48a6080370e5400d8a69139e2a8469e897b11f21f942d28ab091f3363c56089a9040e363c560803f008223e451049cf872a006c4d4803d007636b46c78ac10eb2413c4bd820714d201b401e803f008201c40f38ab12aca2a142c785731e0614dc7c3491384d6244a4c9c75b23dd006e8a589cf14d2006c14b89f315b61fa43a78993272d27ce3f18ad71b1e2b043ae806b007a00fc020806f079e41446388a2113e625ec16e8421075a0b1c7d4401b80361d8456d401ba296273c534874f00362b044c9897b057e27cc1d7804107963fa42108a2093274c848b389f293130f0c8b047d788764282228c9e71b1e27ba1e3c9c31b1e272a1dfc3c718e10afe1df916081f7020c06380fb27f1006e6c7866d0cc61d6c56d8ad7159e43b436b86cf260225ea001c5bd29da1f5c03f800314d20afc00187d700fe262400d8a490b9a291200dc0c307d2006c2de88612c4e11441188da528f5262615f80c300060fa43eb807f0b7a04c482c81d702e6079c227ca490b86293a15fc0030fae01fc15f92950b7a1f5c03f801b07d2262409884cd213e264c2274989857e000c3eb807f144a174452242bf80061f5c03f85bd29da29a2001c3e90fae01fc00d85bd29da000c09882bf099a27dc4c9844f213e26245208ab10b822a824c4c9891516172451649f78b7a160c26642bf800604c41f485bd0186075c0f380030b7a030c82c83e90262075c3eb807f29da0afc4fb89ff204a28142d885ab1515281650585c3140927fe51085b1156127de34c848b2c4227dc51085ab154127de4fb8a050b6e2a724fbc5c30b56282a15fc0c30dea144487e86990d5a062c15f937105b9264e118879d06a926262e185cf146113363c181310ad254c43a3923280071f5c03f8003099a27fc1f4801b0b7a53b45108a0f0b9a174450289f72c4e030c228823128f60ae48a5825704c209ac162898512a6274c369d22707625612266c0030fae01fc4ff87d700fe000c1f4801b0b7a13342e886d30462521c330947b01862622369c01b007e01043ad864f0d325a344fb44cd8b7a53b4510400387d21f5c03f801b0b7a000c26686d30186122cb4682310cc251ec4c4c2b911fb098416e46d38da6363c2db8a808da7363c2de94ed0da616dc56d46d39b1e17442db8a3c899b16f4a7684cd0da62a8453785d114591b4e36985cd0b962902369c993150913362de866300365a3434c875b21d9000e1f487d700fe006c2de94ed099a11446db88fd13121bd40618003057e0b1451485c70b9a2a2c5488a95225e1b743698a98945316ac537498991fa16f4a7687d700fe13346db898914de264e2e78a2891fb16f4a7687d700fe13346db87a500361144b138989145229d453c847b08421af433d8ea512be28d447e88e92076452c4c94a3584ae0964a7489dc931316f4a7687d700fe13346db867b0ba228d421085c714623a944ab803f0082452c3f38989040e3e226dbc01b08a200f401d85bd150a16ac55096271482171455881e71b5b05cc0ce44cd87d2006c2de86ef204608c4a4384cd018651ec87e8da5857209846cfc71705b9365e3f296149b271e0c3ae82eb2a153646210903a9b1f1d7cafd4d8d910a4b5269ec3d118e3098436893708faf16f4a76804d00a61f5c6388a4303060fa443a4c7180a616f4a7687d700a2013402783e903ae42b454385c503ce2aca43ac051009a1ab435082c28faf013402785bd0fae21d41f481d703b231c451585cd02e628ba638c5c90ba2079c539487580a6014402785bd0f0615bc3a383e906bd1f5e0298051009a16f437a800307d20b0a3cdd42b095e45ea293c0e10a4d1c66124846b0cb6) (ReplayFast.packedGroup 6 0xd4c32c48ef827a047a3ddc26d2135179627784e3186114ae00b8b6288a3005c833444f832a063c0e743cd828614f42bf914512090f1e00b804f234d0efe199937c80ab0154b4584c50202130c0ea43958ee21f7c2f24329a5aa081c82d88ee857f3ec475b827f1ef501c63aa921280db1d643f287ba80d70eb4ace4041a29a078201fc3c9007b1b243ac87e30f7100ee1da887a803724ec47195d8802f0efc00d80410076452c00b8ea523b601ac01e89cb15a6265c55d403d8076005c15f8ea522961d741df801b0e9e0e5401e89eb2916272201ec0170076006c8a582bf12da01048ed83bf00da249c81594bb135a270c1d783cb007a00fca778321058a0d8447d406d8e9e4bb42db83af13a501ae69e8017879a00ec8a583bf0036005c3a9874f078e01ac036845113120bb4227964d00df0d84295406d807601ac00d914b078e0f6cace94ad0db21b7448389a912662ada035c3a9075a45842284017879a00ec8a5801b06520bb447c896d002e0eb44d6806b21be52ec4ab406b877e363c01d82ed13ce18dc00d914b135a1da416f8939126e252c98b956513c1005e1e6832900760bb447c80170036253c035806d2b3a235c4f5406d8076452c3ae806d13921f8cb2a406b80d60f34194803b05da23e46c7806f00e21bdc33d406b879a0ca401d82ed002e01ac01e803f00de199416e895f058e258c0368fb10f320c824b1c8f90076006c01e803f0a560d844f9495f80761994328914b0036255cace89c8929f00ec8a5801b0db21b744ab894f139219944e2495785da27ac33289e8929f006c3b486e10db20b7c01d82ed11f20efcb3587290a2e255c332894f14f9255e00d86dd0db200ec56388d78fc6235a4a7c665147217ac54c48f9802e00ec8a5801b139627bc1d6959d0db21b74569866515950ca61e6801700761d741df801b06520ea4036876907b6459c1e789ef04b21a14ace82e51cbe1b74b35851715962a049048a9c8a570f6c163902d297501b601d914b079e272a00bc03b229647841dd892712621fdc29588f9129e005c83289ac802f00ecb26836120b640ac8a5875d003601b400b83d90726418c391840702c21b842de81db2d0626d40998953818607424a7c03b22960efc00d82df05da26b41ec958e91f34c8447c852a92970efc00d87a505be0bb48b1851513b923e601d83bf20ca16dc4e9452b8a560eec361803b2296006c4de83db0fb6224454c8665152914ae2d683be879b0efc29583cc8a5b1da41d78f148a57006c01d914b12961da41df87a500d600f402080710f66363c4c48969129e18dc3a982e511f225bca5d8939126e458c98b851512c6257c2f5895312ae142c21084e30a563c4a294d02d0f9100ee01d85290a5a1aec1df87530c8616dc4c283b90f6a24bc49388e32056254c00d806d00d601bc03882611d4a19ec50a86d9297626c400189f6928f1b6437d45298a5a251c29688f900760efc00d806d00d601bc038852915a61b644cd89cb000625d449d87c907b252fc4f7499b877e006c4cbc76907b642f449d8975908a25d2294cd3d132e14b447c83bf0076006c036806b00de01c416e896f0a52000c4cd894f07b258ccb1f89528a5314b41df803b0ea618dc00d87a500da00f4020806f06fe252c3b483db05c20d8c85e8f0912721e5c2949162932f14b447c803b0c8601bc038867a928f251c69e89a492eb407c50d48f99d4a588c4ba452d80760efc00d806d00d601bc03888f9040e265c29680030cca588c4d08acb223e24ec422921114352686332806f00da01ac0388003077e006c82385b7124e40ac88f8a108a5b00ec47c83b7132e081c1df87530c6e01b4037837f0a5a26c41df803f008210842db8f890fc6272a296c3bf00361e9401e803f008214b24cbc8f9076e00ec103899704e60efc3a9863700361e94036806b007a00fc020806f00e20b744d0800306fe2724296c76906c647d477f852d1ef9268610383b7077e1d4c00d89a113920f6c93388e5205621a24d0c3bf076e59849238ad300362684563911f2cee54744f549a18036489c474905b2cea27ac4cdc26b07be4aba4cbc273077e01ac01e803f008201bc37b8993858e0b747bc85371df923e6139803b00d601bc47c89a513260b744d082c7130a26841df806b008201c42108fb90fca265c28884ef1f69264e47c96231349256e364961491f30efc2db898480770efc00d803b1336363c336895b134a26844a3874f0db24c0201dc03b132625a447c8261137234f455d49b980361b64036806b00de01c494e86b5125e249c471902b2976270c001911f0f92281455a4993877e363c4ad83cd92a616dc4ba403b8036264c01d8907205626e46c78663089e2b2ca498765079a272a4dcc01b00762424820967513262aec3ac89e713722a943f291069373264c55d801b00762424820967513ce26e44898a909373169c507403b932626a4507899313522aec4dc86c52c4200ea4dcc6b10d92283c01dc273003601ac01d804100de0b7455b86d9058e1bf42778aa50fca3ee424f8eb69353006c6c7898d089d264e823892f11c6264c1df801b0b6e263450a4993a08e249c815801b00da01ac03780710cda26e44e180030cca26a24c6c6d92195256e01f804113250f36037806d00d601c4001801b223e1f0c56586d90cca2b4a1dfc3bf079a)))) (q (q (ReplayFast.packedGroup 6 0x2be48108b530a5a2c0c73a8ae9104a2cec42c8fc5168520961dc82e106c640845a983db0ed216b45a6893910d637dc18592672d1248c40f982370417082c4129290969b40845a990df0cca2d3242cc96b10b13e265ed9623169d39d6907902116a62c0cb118b511f1214b25edcaf517b62d448108b530ed20f6c85e89370fe64a745748e751606483459d85ad165139d67c495f697b740cc8108b5315ea1da41ed90bd127224ec36c86f716261adc589902116a60f6c3f28e7512d62f6c581885916761e9c12b94c297b740845a983db0fca39d43b08b2905ca40845a9876915d2296c5ed8b3aa0672ca45a185b1162540860f5903316861f04810503383d61f647e28b5090e3145c438502d8a32151a810c29716513f162d98b28963f1d9c2e387c7126e410449d8f8705c648e41d589dd167649c45a89623169e0584aad8b1f1f6b238caf84fab8dea41527d4c2e307560e3a6fec48f1bf93e263a78b289f0f16945944f7da86a59621d0c771221505f617d817d07413de635b84ef0e01126636c8259058e0f641d69063141649cc48384989e531d5c171966a9e4b01ec8f94f15849e09541934f138d8a42e2784d68d07d21ab454a822b28f53c0e171897a9dff171c2e68d569ce708c47394efd87b242ec82192389daf00cc06890269d4b011ca37845d22193a4e09e845d0a7e15fa608c13d182122b631c843b115927761d989dc9d071f642fb4e8181ee05920fbc05103ee339273fc63b0eb61d2273ec2eb0645263e11c92a5102e02c4004800b131d237e0ab88de9cf70ccc0914e77818e40a47134e738dda51e422380c307d20b0c136826905ea00c409692329ce3119c262944c9a531b74b344a0b84b21b64163955d050521a60918d2927cd024e04980ac8ff3099c054816f214d1d5623a851086131d5410387f90612282c1fd955110d11e9e3d396029cc7039c2854e6188da142a72fd5f30c593976126837e83df14140f745dd8bba436272dc7e7231e383a72bc3db2a8d07ae3b8944683d307a40f5807e9c8f493486490c29c831f7cb154e3d8fbe579a71cd5bf28cd03f607e94d6866f22fc28a94a9066e151a71bc6d1139538ce1dc83af16c938b607b81629c534dd4183884d1046042a25cc76b08761b7c2e584850a3222bc25c4017802e4e3a6f2c0171bc9388600b914e9c3b005c9ce4b57802e2d5a0bbc01702ed1db600b876c9c33005cb594dbf802e36fa708c0172745383e00b969a9bfb005ca894df5802e520a6f1c017283509c600b8270812f005c04b4de1802e58626ebc0172ac136de00b920a85eb005c17a4dad802e43a26d2c017226d339e00b8ce699eb005c67a4d8f802e47e26c4c01729a9216600b88589b07005ca6d4d3d802e4442672c01729490bc600b82f098e3005ca534c55802e445a61fc01723152d8e00b949696b3005c8b64adb802e511256bc01724692b4e00b914682ff005c0bf4acf802e4c0a565c01725912b1e00b90ce9583005c82b4abb802e490a55bc01723752ad600b91ae9563005c8df4aad802e46da552c01721b52a8600b8e10953b005c7194a99802e45da480c0171201248e00b892291ff005c47f492b802e24aa54ac01721c52a4600b90c69243005c4904a8b802e41ea018c017006101fe00b807e950b3eb47d584af1dad09ee75c827b1f052a0685490c92a8d29f631b875505c22452319c1e90c6529e685792ec94eb005c239913494df04ec08e4a698bce4bba530c7752c2527ae02589ea879b118c1e64a5b8f4e477a52bc0cf16b129561e58d888ff30eb43fc4a4f8f4643521cbc767072d29263008ce494231afc508495f885a257a05fc5f9017d23ee27188fa948b11d46fa43b18d765972184c3b10611220e1ee8882882f1a8420b49198bde2462085c1370215290607a937e947b11646f14659849219623ddc48d0f7528e611b9420946b17ccb134a318a3a568a516c75d2a2128a63ae91ea944b1d749654a218eba4b72191c75d0645286e2f696948e5b1cb439787310e560c7250ac76525c928461d5948e941f1d748364a0b85c65782446c1731119281635c92ea93f70f6ca5649f780724f3a4f9c01708ee094c8bb49efa79a1834814410b81e6042a4f5c0d71c31024607391e7101e0b74048870893d3127c4a549e7826e03cc2a0896f26b90f3630483cc93c33d6c1fc8fd093bb1fcc82082e3258a1a0c1c749d98ece56b24e9c48b28cd272e3ac87be939327242d491709393292c2d98a9e938b018c00e83d10159270e349869909a926f655985b314d926e61458216936b1b341ae49b18a7e3bba4d6cf25095e3ca24d4c60f1ed926962d28a6c93431994835427983e609e2193c75d064d266e13e9150932f005c61f49898a824fba4c2c0c91c3925d60648d8292df2064450946a92db08f4a104427881e11642134969848e0554189837e92c711bc3c6842b082a0c724afc15708de163c3c69415063a1474215495782b618742c7878d282a152418e47ff86ee498a329c6530ffe12e24a7c0c30dea0f8c8e840bf802e1bd43bf844b0cbe57e405f822d21c646ec097856e814709fc051494b819e4fca499c6db11c653fa47dc47b0db612e2439cd270da70b8c3aa83b104b21b4c43983f70619133600b8583012e04c42f19535099923e647c8f5f07ee3d4247cc4032c15108e23084228cb3) (q (ReplayFast.packedGroup 6 0x184c6d44f3b8dea55f4a334ecf9d9e3cec11f8f409a6f34dc928933d1add480685e91fba17e251a7eeccb51946173464b4f658d261a6c15d484f909e3d927b6cfef1fba0ffc7b651f983aa07441f48866859f0b44167807ea3e730845888cb5195a2ddc1ec830ca3df31442d78c62a3d74b0c37e51df8d661ae441251d78332459a8e8d3dd10cd3be62398ef8a39309ec9b651c188ee163a492d259124a02b2863d0c72d325a5a8dfc19122cd46f606680d91db946ee239962ea36f03440698fc29df303842854b299ede2ca47ba4ead827e04e477c484f8946126c7564315862a093c42751b595ae41ba8d8ceb109463dba8d7c15d0b1d46ae06480cf1d4d450e82f91428fa31dc43e851a781f63bb23e8c6f30fa1465603a837e882b1054292518f9e5a25d476e4fcda27224347e64ecda2fe4f2a4c2d18313092ac639787450e862ac25a8cecd16a1135641b816485fb4a6426a4201941a2abc2d78a8e83ff07fc17e8201057914ae033852aa2cf44bc8b3518d81ca14aa8c5c6f3292146263ac83cf01f9271607289c50a55460e78385371f7145ee19c88f2a22b44540b25177858e49f23c3c7710f0e511a8bac66b00fd450e2398510811f023c056506782e620227c3d06b1f0e0c9a7a1c3f71e853f8613189209f432b5c840486781f2219a7a3ce1110113b160238ec48f0f1f7c3798f470f0e52aa7a3c7d90bea202206fc25301bd3bde99d90669deb3e847a34eaf9dea3aba151c6950d4e0a8a674c28705261aba63ecc7d19d231f42718cac82833bdc0a0445388d2114a7eac253210d33ee36c8cfa9f9b1bcc8a14f5d980613ac5ec4ef59dea3f541fa8fcc9e9f02a41e9427584ea03ea77dc19d0522067a755c6b50d725752311c3430c461d221a5ceab06953bd61fc83ff1fc13b160258ec48283050477a813b1df53abe7ae8f4f07e23d52755c0d51d550d2e75580d901a23aba0ffc1ff06960bf2885d1e721b647ba7d6c0d7008e04e4a0f94089f433eb47e684011f413d1e7a3910b1e9d3b3606a8ecc9e7b0eb45b64b5196a23b3277bc13f1ded3b3e11e82411e792d4606c8ece843b2d4410e86410e913eb61ff84031f593aa69f3924b1d5145c627784eb13f145be06980c71dd9453e01a93669fbf3f7c1fc90009e33035c8a74141828204fc09b8f18a1c33b048708eec814b029404e80831dcd037e02680de93d33cb475b89e91f71005600a80aca2db014403f48c9919239da8b3cf491f620ffc7d251618fd21dc49e1515b9f9214f478f436f866a0dba755ceab019e035c75a4eab9d56034c7a35153827239da77bc14502723bda8a8c04d01b601fa8a7c0c91dd93b369008ecd1db13efe3088fbea22311b48884701866623ca37fc7010cfa1bfa8a6c6131f85452e7d28f4907f23eca4c2cf491f86184c76e8f491e0e261479651478db257645f7937aa223039c888514588023dba89bcb3b162213ac584512f858a44ba89ac6ef243144be8d8840107fa3d4288dcfdf08063dba767c0cb1d9d446607b9358a22f053c1a481329d8b0114762480381e60482088c13f10060442888c01528b1443607090b8a2170ff47aa5107820204ca87dc1510b1d39464148e510b1d43b601c91d6a1d3316c1eb8bfc86a30d449ea481b895e4f2c40d8a3ca1c71d7418a8748a1b70a348f350d78d4e0af27c9cf9304723e9286ac3472b29226e44d8426a19f05446f150cba046521c34b9009805e4c624c7c339131d279e22d84ad13cd3af680484a309363af2804d009094a3b02864cedd095e3ef2863d697096612b47744ebfa3aa53ea759cea7095e3afa15fc23f04823dea13dc2bf1d6609ea85cc46d0a2142be2c190d6a15b0ed412c86c32cda0e3a853c75d0c7a1e0496d509f82b203ac4cb46cf8c761b3c357403b84b200ea84dc5a7285542163078f70a0f71d9c2e387c69c430134710506d81ee118c60850678d4a1a7426a50578c9a514c947505580a23e1c168866900fd4146073904988da142281dc0e1009a05744cb503381da1c5c9d742ad855a11c4326908327a20a12810c0f326993f1629f80f327fd27660ad858e8c9f0b8c1d5875113b107ee31d864f2a3e00ac0fd92569d43081c8d58ea124213e262458a3524da1064b464f8783fe08ca7b2cf63094a3aba73ad04328a92fbe3b487650ece2fba66bcb5d05ca2d9259dc4ef16752f6e231858081bf037c03f4b538eca296a57cc051049201fa524ca49298e10ac57c4b5183f608725a7c4ff09f601fa5a6c6990d26013402984da96871d4c3234b3b89c62c7242fc07110be40ea59ac5e5245631822f2c5e5184213ac60c4873971a2cbc4398c4496533d9475893e91da12c7e7768e271d812c4e0dd819a96071a6c34994c8867b1da419e4af983f6193a121ccd704852926016802f05f9090e1218a491ab11e9e36287a695eb2eb41708b64904b2bd458183e310492bd68198af516521f9458991010b562cea57acb5116521d3c8108b5315f214b457a4af987d22092574c751076655ba4b5c231253520964128b51165216dc589485993ba24da412c85907520f241e78b0315d22be4171902116a60f64412896b16521d5cb3584cd16692be65a18af91f0e2cea57cd02116a621641e48b0307b20f3c5748b43163e559459a485996262ca403685b11685209657a8bdb169e39d45748f8916a2) (ReplayFast.packedGroup 6 0x24ec42286cb1966347c1698261053a0814908866d1ad923261f48c028e1f41043f990ac870f07e4404952d24a61c2c1c3924319c90e1e40485f303f2494ca968d4318c635ec67787670f520f643709547259e24ec49c8d6d1966347c31b875308f61af428a838711d91c2e1d78703987616dc610431586fa23220fcc80918aa07e418a926513510c56404831503f21c0c7ba4707a48a3d620fcc1f91ee220240b981a1033e039c7b98677182907e618a880903f224ac381c7af02e61c1c0d041f982e61ebc79e870f0e8e165c3cc87030e1619b419186af03f2595a7dfd3a91f5f4c347404f5588023efa387c5a10f0a37f2383c7070e1d3d163088fae9e7b2b7caeb83b71e7924ae7aa86110c263fb2302d0030c223d7a18ac605062a20240b981a11ee217cc33b931e862b20240b9819f0c0a0b4c18a478f8c22184c1ff8fda862b1c0c36587af1256165c94c87850f1e19b418a87489e833d141f983f11e813d1647383fd1e893dce38b91669ee3405c7b9860f1edd181640486051ee926a693189a91ee13db63d791088c0b339401581732ab606840cf80ab2486046403d81550a121c547b686051de93db67b692632109490e36595e89eeb490c7ba52658c06181c3028f6aa4c718443099014a4af219c0e8470f8e1e039c04952518eee0d6a80dc48511a256e27bacf750c22406a922c6030c0e3d5a7aacf570c1e3d527accf590c223fca921c6030c0e3dca920c64f170940a60649029249548ce3278b76a457193c5c3520b986a138461450e58d96439238dc6990d421c6a67fccc509c233fa6d0c005094a126c6d051efa3de30828c4cc6107b235e28a4c6e92b31446e37384daa1131e0c8444e8b8f3a3a2a553ca53154e108450650b381be388438d45ed8bda512282bc04d00a6134a16bc47f2ce50b5616a82d700fd3da61e982d985b20b6c03f4f65ac6a59d278bd0051ebe18348004329a9ee0ca275fd0b319993ab63a88b869b5b1e943b291d3223d0ca6194962317a935ae2d88caa98fb16c46154b29812e333250ac3cb16492716a918c2091930dec03f477d8bde516c6d645e582622322194c12f06520f24ab285e486532f54ab2812f0652347464785a71a250ca609783cf07a21df450a8c57194e2cf45ca83d90d8a59d419491331ab624fc86f89c4942b0f441e785170b4a31846588b9b168e0f6423f82e30eae1b1412c8329142a35ac4e2c66319791df66988cc50b6235e22f2c77d138a179468e49c58b5a16cc6aa48c987d24b1a3becd770efa34ba3e9cc5b0b5a31123bec5a51ac917962d48d1286af31845cd8b47061a35aa097c12f06ae18ec31e86f70b0e40d21abc79706ad14aea1592831c4d0d5e37b812f17aa0f442c3901d1e2e037c1ab85f921fa1a64b0a43578dee04bc5ea83d10b0e1dd4295901d138a1eac8c483c91e2e14e4a7b877d0aa6153c1ab819d163e17940e283d90fa63aec7718ead11911df637b812f17aa0f442c387750a5640744e287ab23120f3c1e48f170a7206743be91d51d623afc1ab955f1d7a2ca463e85e506122c42295d01d01d214ac62f4f61984231442d58c3a9df73beca7c477d82e2062c09782c50aae06f43be4b1f963e07fc2758c8297ab5594404477d8efa0ea40eb8eb11ec2431c09883cb19e22f545bf86d9277d3d860eb90c71d6204c46788b1d18620a3c5ea4eb19d623dbc30390189d6318143098f748fa73dbc7b48eb08ef71dec3e94f178dee04bc23992a8963f13bc0ff43579e2e2c7c1ab8f2a9e5f45248104f1ba2aa389a77bc60d03c13b3e54a93c09d8b420c1e5908e92df24144b7882e9cf720f441f882922f24a1c08f4e1da2f2252a53cc0f7269927be06b89ee92c71b6453c442d885a258a1ccc45b073102ce09f80b29b1f04e473d44998d6e126269ecef72415200e09b880296c7093c82b4a31809a38721f2c5f507c926162448a308f371adc37c47058bf24aca36fc6e92b691aa61f48d3c8ca70f2c5b145518dbe194a1ccc0d30f3502ce06780b2843b1d746c741ff99e2138c65a4141996a16dc690412f8f3a490c35481990d52065c3cb96150d261aa457c8705246605040e881310a9a04bc91583cf1ec9050638287970dee1aa42c3932b15f248cc3ba961505321a4c8ea94fb0eb2546c3d585390a92153c2a9855107320f3c10e8f011d8a05045a883e903fe03c44c28f611d9e1fc4414811f1e3526160a089852236184c7974af987a24962354c7052ab220243ba879715f2546c3d591888d3f1a7c35484da9ecb0e640ff4af9a4861e5c92087050b0e1624b0a819d036a037457c8f64a4834904921c7052ab22022920c7050f2e06740ad85872c2a1a4c34d81e515f20af2100c9c9040148e68f193f70add48d6075850ea467073c2a981d48e0b06440b987048e571caca9947058e0a030c38281a90f2e070437b920d1012161c2c496150d261a6ca8a8af905751c160b986f70f2e48cc2fc88090f564754b0a86930d2a1a6434d84d709b61c1422588cc8ceb19d4970523383160644a0380ef0b12161c3cb88092c2a2be4349869b057948ae3d596150d2a1e22913c1c511f1484e7d98f1f06663e928a5c1bd11f323e48a5520d81c25a8a905c6a50d3a135a904c5f909a5481659c91b1964e16ac5884f2fa646100c4ba8f2e9d0302247404eb1a3623b4493f8eb09b53))) (q (ReplayFast.packedGroup 6 0x16661f485989fdb1d9c1ec8fed2a8d0e462e783909fdb309449b4dad8c7236b2436c3d91e51105e35086ad07d2105c43683e922d23fb220bc3e9082e3fb21c8c485072105061348140a10b2e448c2508385d60c9a825c14f256939ce1ed8bb4873b1e041ce48d584424a6a1ced1351ce50e4646a839d072140f626e95b0882f08448b4422f845e105a617cc2d0b5a30ba80bc74f0e9a30f232bc76b2536195c963435f837e0d7a804c73b0f3d2d5e5ab862907c643fc1378feca00f2ce4a498bf49fdb1244247887500613f8e2de83d522093f867fa8f210a7a3fda7eec6b71265309628a8c248aa310ec2a84f099ce63c227edc1cd2b6d0cf617295e506793ab63a78eac91a312144684c258eae30927ecc76f05ca458a7c0c6e905a652d21c8c3d907221f227bbc74f2c853dce4f08fe68487090c7fb4f6b93f60d8c94f4f638d3a0c9426d42c1818e0b027acc23b04823e427abd1ab018e3b42567cacf0b413d5699b8f25232a1442039c07b00e6143a338cc1b0b6a310a0fdd00903f505ae41a816a8cdf19c4337807e9ea711b48454f4b810a02247534f459e7a299479e85b1143d3d0e36487bc9e831ddc3834f3d8b6616d44fe4f3593961fa23aac6b5240d1c5e07687170ea91e4e3c9878b0e913c0e07a9431111d3bd67a08f531e863d2a772d6791f620fd47d94dd7818e33fe740930d249531763d7848b1fc24392537c33314dd3156178908097d714ec22e857e97b745fc9254b6b8f3e1d6c9704b3b8a321214984401b803658ca3dfcb1f19fd1c1e3ae92da8d63412cafa8d32811f039c047468786464b443a38dfd0b4114363618b0a828308b415e40ab815603ba03bc0770e5e1a543df88091c2201de0a0870700ee27142868e37007a272c358869b240a1a1c1638171207a0e941ea82f324021d9c3b48bea8a1b38dc01e850d138b356469085ab196914369028f61075a14340b086870342026c50546879aaa15d665885ab1a3914361ec8393226624fc28684991fba58ca286cd410d0e35520ffc6d90a1a165203bcc550e0e050403b81731c6e272c34c859f0b7a043c2d091930e721d1c289803d0342067c04d92592ab6141c1ab81ff189230ec59a89c5200e3b947b18f350aea25d21abc37511e2420c8d941ff90ce073c1ea81ff1a8a34846b78b4b06ae30120ffd5a103fe0eb4505959d18010d5e31b87530c9107fe3d48b4716662c9c4128af32c6614543b386370ea60b948e940778282043c3838e37007a272c34c81730b4206840cf955b0a46026c03b9259212e04640e78079203a05541ea821f1dea2dacaaf91f306ae0eac0ff8a0b16752dae6308c5d16d63ddc580470787461c1a55ac759245101dea2c932b004a01da383c1410e0e2ad45ed8c5b188a16ac6154bdb956a2f6c2d285a718352f6e6238c390ae6375c94b803d17b5375e0878c5316d238dc57f8207076e3e047ab930f20723d1255acab51ad616942d38c929ad735ac68b4ab59c6e00f455a8dd71e0616ac591cb230932341a781c5a51909375e1ec85c30ece169c3e3893b11c631f42d2898d191d31f62d28b0a956b2ad463e85b1164a12646894c7d87b2321c5878ca70ae60eb41478fe307d22f1a612c2e30756549a5edcc57188e307c57f86d92c3613bc85f8f12956b34e464a849916611e3e3d48f028e0f1e3c3838c7d18891c1e3c78e37156a00f43834ab5875a23ee58c85b1165d1e3e71b8ab5007a1c1c47d878f183a16c461b478f807a1c1cacb8507166a2f6c2b98f6b0f1e3d541bd81732c1206825edcafd1882306c6168c252c3523ee5ed83b711f52f6e57e85b115f52ad6087803d0e0e0eb455a8b230b622c3255ac3ad104a18dc1d583d90f4a1d9c2e387c7127222fc55a8bdb0a2a1d4c877916302360b941c385b115dd2f6e2e383d90ece1f1c49d88e3075a2cac96b8b0a956b2b8c2d88ae0925705cc2d048fb96ce16c45b247078e0e17cc283892a919b23343aa438785d60dd447887772b0d01de03b807b02322ad20a0c80918aa0e1c0a088fb101126a63a792ec91f71fa40b9955b11f61c2c7ad8ff5028e141c7f8846301ae5014020884123021c0c2838ff1166a3fd4ad083d90ece42ec49b87f317b61d3c2db92ed196123ee6a18c631af635dc677915907b2430c49d88b111c626a47fa8ff71fce072c7908cb30a7e23ea4d4ccef1aee32cc283910309c64512392c6b50db249ba381cb1f1af1165e59683ad18850e1e0a087e91ee23dd440485f30a0d05064048c55028107e636e81f78d8649ba0a0c1f910120e1c0fb8141189231943b38c6316021b0c0b9955b186230ec2e886e10e9e4c1a0a0c1f7070e07e4404859702821c0c0b981a1033e49648fc47038b7a17cc1ec86850e0616dc3a78c97162231ec3b395548e072c9c64482a5199a096491145979a8635ec2cb959719dd165e5a483d90dc2551c49d893720821c947ec8cb283ef07e438188090b2e07e44d48dd719ca098c01586cb02e6067c2ce87470e720b4c14e91e503ee4aac84b8f5906b616dc3a7852d179126a6404859719ca098c7b689a88b2f07e42cb87038e06318a2cbcf3d0b2e375e0fc81408b2f0e1c2de8f3d207e058440486cb03f21ebc0cf82d304c2522424785971bae3d642db9233192d3d669158d049baf04546eb4f3d901217cc4d4c1f91a8635ec1ec8cef2a8e) (q (ReplayFast.packedGroup 6 0x1240029335014e041c6d08dcb1911041e002863b154e384434a81910183272c40440a78092447440487992a35023e353874507820cac1d340498e8a0304083808f148a01e4127804929ea063c1914049811e0304522824f00ce128439787370f3e1f9408386a70e8a1a5478a81770092029c86081a48093023c0608a45049208d430081130ad60124192834b0749023e06084a1011e041c35389490d3a18f4320815529ea0dd498e82bc811f041c34e86a7011e06f424b8a310585023e04780c1020e187c1cd43a59cda48a21cdc56b064a082415d8016811f1a9c06084a10d2a023c0d29197053e11d431d863d239a1414a8d81070d3a0e6c1d283d287370e6c903408f818211d431d863d239a14142508695020e1a74353808f03220a749a183a5a30e0c5215dc0050c762804523842114ed041e06086010e6e1a9c34a86410c7e1cbc08382bb0f3e2914b5f87e50fbe187c23a84a100ce01d41278019074a066414f850b08aa04543dd803088ab1d0c35285a3148a092411a84a11b66001401c863d0c7e425c089856b24ea01249fd834b0412049ca078b8f0b263a721d2c6a70e8a1a5414e83230d4e1d141d28005212e2b7c7348df31bb639ac230852f22310aee060810702aa18ec31e847504aa473461f82bb03420d1618c95a685770954250935f02aa1a9c34a8199053a0aea083c0c1020e291412484a10d3a1a9c1a28def05790d16060872f0e6e041c3cf861f0e861a9423a96bf148a01d4285863d0c7e15945344107833a041c1bd837d0182067c1e582bb81ce11d400a4107833a030434e86a7068a1f9c0cf8bbb020e0c946f7856b092e0af2083c3450fce03040cf8bbb0c3e1f943a1874508aa041c24b84db0d3a1a9c0e382ba89b70d143a187450fca1f9c060861f033e1154083849717761a7486b44558d4a030434e845509b6039c2858069266e2a449028f4e868b030407390950e8618043a2863b0d2a18f423a84a104aa47341e39099020e37a422a8e050696073c6d18935068a1c9a1a5ce8900090a8e002841f1c1236544278e07073236aa150c005083e4d047338d9b1b620e6473240c181821cbc39b92110f3e1f9c997801681831cbc39b92110f3e1f7c3f3932f06961a9c3a2863b0d2a19041d282a30646595c52a82a1144a2a4455680c1055e42942808baf1c050a8e6e892110e5e1cdc3cf87e5069618049a182a324224d0c6e886a706961d1439787370f3e1f9c6be89451b663a4430086950c7a190484b81190226009407880ad1bda33547b3846b1bba48a45d28dbd1b3a078441e88291b824ef411b8e1e9ba30d2c0cf42a3a12e37441514dc19c564ef47174dbd9ba608dc6ea42a38d4e1d141d282a31b7a2b7e56f925b24b936f6002841f1c024d046cd8d4f1be5368e0898dd124512e966fc82371bf52e8671182371c6112d67058dbd096a37aa49ac0051c26232e7228ea31b81188e1a28622869738640c78e19242236cc8f986350fce3a44300834b19aa2e8423582730796425c089835926921c9c6d088cb126a37ec11d8dfe926b00140f0883f108245e48c092151749232e0028039204e24d44658ba5a446368a1a5ce19174a18d43f3932f0d2a47cc3f286a7053e0d2c393923707a6045454880bd15590d2e31a8e1923e648443168ba50fce251430091b3069603e42f18132869738d41a58db3000a3a4401c80491b421fec813812722f2232c9118e0b1296368a6e8cddf1ba148a600280392816409c70588cb244547ce0cc8e189b6747cc6d98e0a9c3318d43f3932f002e38640ce4db5809601146da51978c7619049a183cb2cad386631a87e724224cbc3f28bbb0c5a386439391969d23001422f84611d21465e34e86a7232e0aea70cc7450c76190431f920523663b1419383d3015238640968030a3671cdc3a291b2a44714bc8cd52118f3218d2903c3c102ee019c032837e87371cdc3a2817707362602902c6a71f453a7e39b873d00a20aac24b8ab09cdb4dcc9c14e4b8e6e1cf419582af15613736002841f1d3e39b474b8e4b1b9a050c06c8e13229d379e2358457000a107c74f8e6d1d1a37347e28de6a3f3093c1914e359c2638d28f9c149028e37fa71ad33f1c693746705813d1ba1012602480471ba9384e11e82391c2538e637a8e38a3a701a40318510a32f1a7435395e29bb337646ff813b1ba1376609c81451bb13e4e41488ee89f312bc27c4f598ac2219a6dbcf591f25099e013801d004a099c6db519588ce4c7a307cff50c1e3fc2744c45908c23a224c7c0cb131d46163ba8583243945fe3ba87590f7a0ca43cf513f87c609ac89f5175839623e2757cfc31f7a3b747dc881b1e593a1634d8e8483fb07f4a1e4baf975e3aba14cc28905321aba55dc56700a62aea8b4c4650cc642428b0c4b32495456659a83d90e052eee14882532c112ebea57829707b20f6c5d78bba8b1316242c3807e9c370f6c3b48e1b2c2d451633491748f7f185483647038f7e1c0a85fc46728ad1f562fe91610fa9090e2ff824284e317cc24592f50dce441485f874304e21aba5abc18516ad1f5e3b587d6a21302bc8cb50e589c2574a27cc45b09f142fe0268053223507fe28c81fe971f2e3c69c4cd9a17e430a5f4cbe90b9e173466c4be999c6174469c48d18a3223425c7cb31171e524c5f441fb8eb607ea5e9c64917a5) (ReplayFast.packedGroup 6 0x321449489450eba413c4904945990a24841758173079e26d41ae86990b4224d639c83569253167c34c835d124316cc64f46a19402177c0b98c7103ce07540e9859f0d321ab43508929212e0d744908c9e92533beca4c4921924231dc8938ca10dc228046388929079607dc58649298bbe05cc0f381d5034252c492c49218be628040b9926d064e148c78448eb85d6486c4bf91c086a70d4c7ac48d587b232aa39ec2ef0e79233636187b491971d9c48b85cd0a323372427c8e317051f860b081fe8f7704f4079940d12091ec674282bc8f271b0435d8cb68f131d3c3a68d228edb478c73f474b8c5607423a4c7710fc1147e0b8949e8577147c11682ba8e8b1744623474387b239ca39ec20f06451cde1d783d907d2437c43d95711a211cbea5d8bb48e4f0e74865470987b20eac79447078bce122478441fb8f561b340fd46bd8d6e1af469146df9cea34a2187c9a12b6d099e3ba875d0f3e0c3c2824005800a099a14cc00505311abe002904a8d4f001462e46a5800a1e4a34ec00521c51a560028f408c830014674463f800a3db231ec0050e0d18ee0028ab48c57001495a42ad800a0ab2049c005012503f600280fc812300140484285800a0a12311c00512ad168e0028d928ad70014b4f4505800a542a280c00514c1136e00286de8983001487f44b5800a5402250c0052911125e0028a2888ab0014260431d800a0c7220fc00528290e960028708873700149934399800a28821b7c00525710d660028788869700143574343800a1d2219bcb1529762bba194d0df0caa0f5446a4327805200bc2478920864b0bac1ad43178e6640220ffc5cd03fd0b6656789288577415c76740e9868603a2138c7b104e10826104917e8137026c7ab42a3875e40fa150c1312111023e09d808e853f0eb450542098fca46120a0c6ef028105de1a18968824f1ccc52441138ede0cda020c147008103a61229054818304f4752403b8d8600ea047c23b06dd012622e8fc4803303b42398ad2800b1a5406089cb0182006402480e9000a061c95f4005811e001403480190e6e1d0c0d189d9035a5a1a074c01903124afa060c0c1011f0014029804f0032395415d82090d4e014434e936a800b001434a89cb011d001600280c1814e006400bc47703ce2762002c019000a03ac39b872f08ea427c3cf96bf0c561442002c019032a0014397873701821e7c00c87151776094c07481770e7a01243f494bd002e06dc0d98ab0818300640ca8005003203a40ac8e0f11d6094c62f869d0d4e062c1e58e4b1d3e40bc9bc82c2811f3d1c024c1e70031001600c8195000a01243a29197064d001600c9343032a0064353863b0d2a023c14f8da1000a322c5b88b0b0e961b4c0c58bc3246e306a002cdcb0009023e0cb801880933a4400c863d0c8236fc3cc846b1c0a012417f831924360c5c98e8dcc809309543cc80191b7e1a9c34a9095031606540cb829f2c2a0f4c0478de6803301243cb801881330eac4d3401980321a5439787b90226026400c81270c761904060874505420c8c69f84a10226014c0268601000a107c74b8e8d1b4e3af41cc8db88543044c024801f29ae049c93580c109420124089804d1a7a00646e1898b054226644c381270942138474b42a18226049c2508049009a34f44c5863d133e014c2c191211329044e00c81130d2a1cbc3dc8f468227049c39780c104a6128402484771c1a006434a87b90d3a1d1431e863f0c02160c2c6916b2166455c16c918d06460a843b68ade81831e740244099800a18ec7a28aa6803301243cb80990d2a585419280188133049c250863d0c7e0124053916b073600640ab81270b16037c1a586010546063c35386a50132379408980c11b8a1e746ec83591b320ca21cdc00508b2117c7434329800a00e45d0940a82ef47b4b1182dc803300643cb8048820f27f42d68a0880330124053832900320124093834b033a16342c580df0d2a585431e863f014e45ac3ce84a11a7a37143a28327000a18f408382bb1b4227f44fc8a130a6e10ec6e4410782ee3da200cc049024e16342c580df014e006435286191ec646ea00cc1271c1a0d84024858b0c7a0d2c0ce858d01be0b141d4869d0d4e18c469e85bd002e532408383d50f0e33ec29480188697162c2c68291231a00748f34329ad261a54b0a8f46864b063c95f42ab991e57fc661412780921e5c7458048820f001431d8a5d142e108455c40a78b060ca2024c127014e01240839334824f049c02480050c762a9c00b41278092029c09381078c7a18ec08341278e5e1cdc053879f024e012488e8aed23da2022093c0a71bda012488e86a70d2a465c093829f05560f3c40442ab80924cd488e863b0c7a20246d0839a824f012499a911d014e36cc0cc832510120d2c57c8127080625d46d74107ad7e2332060cdb505563772053c0c1020e055405394f506ea18f4320931d12921a7435384a1057903060838049000a18ec34a80c1031e4cd44e583a48183041c024863b0c7a030499a911d03420c644048da123da0e6eb118dc68183041c0248695223a066406041078092041c1cd84552c46474c00b445588aa3d147a34455800a18ec1d2caa71e8d0e6e0838049033e067495f86952a361f8c1ae8bbb0e6e1a743a186a70e7a1cbc7aa8af90c460af21a5c8cb00090c9625a8004820f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249c471902b13f61f1486f8bdf04ae2e0c68d4575932a141668f83a123323432166c23d01aa0b34432928c894f1dd428242118422249c81584a70742348486f86631a35084610884a787b20e84690421187420ebc1528a531a421ed438e871f1d5a1a2c85584a70b7a339410882ef04d2198c1018d1b04421952253c3af054a1ed438e871f2ae6241c75687af054641140b089372ab6410466690ad071e1b84593825729ba0f2c9698d1c871b416c81583af0b9e58ea13ac5f90bc627142f785fb0b7a129c13a8575071a34642d58cac871b56841ec9633127618dc3468759071a1d4c49a95cf13510e363ac86b30c6e568434283d92c6624dc869893b11c61ea424288ed2b9e095c4d485170eb60e342ca49a9a09e2c9a3adc517262e36b43b4904f15e62e0c5a2468d87b258cc49b87f32b421d6c34688a7875e4bb2346c3d92c6624dc3ad86b30c6e434c49d88e30f5233bc24288ed04ae347c28b8595071a1a346d687691ae62e0c601475b8e9a1d4c68f42758bc617bc4e28d5507b216f4b19893b0bf617e42538d5119be56843d488e31162229c35986371a1a328c23d84e30842440c13a88ec894f1d6c2538d5507b258cc49b90410fe626a45c989dd2cea355c8278b38935335546868859136a355a42cc3af1351129e25389b510111a1666685ab18f5129e3ad8381094e33b48c48b9b0d0a35dc42c90f68d0b413c7b28b46894f129c3428a210eb6413a510c3d905c658cc49b89dd1a3e145c3ab8dad0cc635ca342cb870b562dda253d5a1094e2dfc573848507b20eb412c86b924e5129e17183d907561a14b198939126e4104b3a8663164e2d4c5a24275894e09d425d49c58bc617ec2f789c494031adca814935890a33321c3c0c901ae12ea19bc337058e01b44ca8b18866f0b1c0368b1907de1bcc1d094911c2901b61638a0115f60f640368ae107561a14171893512421bdc1c38aef066e1da449c9565161e296c5854387858e280457d83d9126a24844aa86f7012e0fa458484cd1622141c27585c9070e3ffa036c93512421794036494582624b1a036c2c714022bec5778b0b126a248451083a9075e2c5cab2806d128928863ba8b0b07b225547be816114162c3c2d68b17079e01b42d28b109417146c6fe90c49403563416386f7162e5364570929d124e40aca5f8336926b0b1c29c8a01126a2c3c0878b170b5a2c2a500c2c70ece14e457d86d9021e2c5c7558f77161524d61638a011612430c49b87f30a72043c832893494030b1c5008b11161614e40878eab162e1d9c36c85ad0e9e2c3cb21967f15f5280629c82c7021e2c5c2d98b0a926b2c5c94e8ae0870f0b1c49085ef18fa2c3a17ed51d1785043eac682fd070e2214500810f079e00f465385a5134232c2087ca01110a0f3c087929706ba26d434c86c9126a16f4a844935962a0eb449085150ece32dc3a9872905be18dc3248bcf0f8e24dc820839302c2168449a859e940322144e5c3cf007a323a4d0c7e50ec10e1e4908767021e42f449b8939117e24ec47182fd110a0f3c3d2898d252e2c2c28a806d1622171c877811b136a0e1c4128aef0c6e1d4cb124945962216945874885821e24843b388852c462de485e893b11c61d644c6904f15c1221608789210eb20eac794904f2c462c2c4428c8f292a322a442cb0b0cc659d44428c8c85fb043c490876705fa1d64b149623209e309c57d91df058e480217ec10f12421d9c61085c70f8e24e449b88bf1342272c1e78c1b0ae6428421a803d184e25143e3893b11c62114377866318461accaf8801b24022d0c4c68c1909ba0b141028afb01860bf24e5cbad0ece1e945b28af5183614543ab8a7d23fe308c33184449343043c4908c2118361d9c2e387c7127222fc2b990a1086a408c4a2c4450876306451a85a5183d043e49083db07b256345d6810f079e0f445b28afb128a268460c90c323aa24ecb2f8c2293430f4457d83cf16ca0e7422289a11842079c8ea95cb1846534c61349a18dba0f4457d87670b8e1f0c49d88e32c464bc4613494587b225141ec8afb0fca3084866961a92d3306c4a4c5a51841043ea1c806d07b20f6cac68bad07aa248408789458fc6309a087c10f184630843e086f72c361b643598f3512761a6c36888e3291a2bec978844492431a8464f828f0fca0c3618686a12b1a327a445c3c900d90c363508c9f111630744a48ca10d42327c1ec904d23aa0c34586488b8ec22dca33ec36307721d449df84050cfa4bec44546a1851e38f46508921183a1a845e289a10a591a864908c1d051e0fa43508c950b5a3212490c17113960a3c71e8ca103ce1da41ed94d916e61d44b068b0d2a721b8428f8c768e973be4af9874a861b0c3464c428f928a325c4a48ca11242327ca6c8969183a0a3c1f4929b044208c4b388c9a92432484a6c8c1c924316a41478921192925264ca894893431d3c64249499292327a4a2c9a1128a327a4e5d237178925164a28c9693432dcc64b899519421d64b11904f193a2c34a4983b7178a267ca8e8c1c933f1b6416386b907b209648319277120e53c430986fc932b1f640f5496987b60f645e2954d1839255e3ec921e92931dc44a4962d192d25261d085a919290a3e5e28949051e2c324a4c929193e25162d98c8492531d64827428f875a567414786dd193a199464d492182e6) (ReplayFast.packedGroup 6 0x2e7a48f2d0c323f242c9800b01ce11cc09c8601001a13f413c80ad005202049f1861b1f7909e63008f491e5a11cc30c8fc9001a164c00580e70236131413c89891f7a014c54e427984e63cb47a480c9135a3b740ab815d1e0e067c7d281d3056a0a547c882791ef5131679685d51e9100362c98e63095200344c48cff1f7a131476e400d81ee04e40648edd0a4e3ef42a0861b001a1c4a2eac6191f92180427e866708a63ef44c485410192248433a8edc801718647e481390c0214e42c293ef14f2498494089ad106220ac4198edd0016215c41b888701fe17541ec8fb3056a3e445b78a4984aa3e92522d1b7010a027e251927b013d28a62c980852cf511960f3862e844711b430882231d6e0634796824d1f7a117429f8ce1124216dc2d591e3211654942d091d51a75088e308814702223cb40e18a288223051c30880cf03c220fc0888fb9107a20a404282231e3e03dc9f793bd0a723ef4126c4c30d2d088e0a381e1107a45540e480b11db90446230852f27b5015e7e38611028e015c0c68f070a66088c76e80c927c24ecc0888f1f00123f0c0df89ef1f91088e0e181bb1f923c7c29e87ba82233f1c0b88057031a3c1c29981911f6205bc30881db27c2044478f82ff060e06fc7bd862f20fa1ef4a9640579f8e18440a381db1d6e033c0f0883d107e45548bc822300ae3f24317824d1dba020c9f393d7095212dc7dc85071f7a1194330909080af3adc7e381470c22033c0f0883f22f220f44149155037e070c0e28f1f1dba3ecc02b808327ce3e949eb84a91b1e3ee429c853f14631a5c7de40579d6e3f1c0a38611019e078441f881f22f2015c17f8a31037e070c78f8edd0216020c783809d031e0c6c13d4a3184463f1c0a38611019e07840ed862f049a28a673b8edc849b21048c081bb1e3e3a4c7388fbc84473f1c0a38611019e078441f91791f86118ca1680411dba070c0dd915a80af3f1c3088eb7019e076c02b818f1e0e14cc9f08f1f037e18bc108405782da4bdc0d2405582ba11cc02a80c5019e03244d68a8b1d6e3b741268f91031a06440dd81c11ef63c1c7d88f1f1f660c1c8bd405588e605b40b881db1c9e28a478f81bd037e06ec7e48edd0c0e28c441e915500ae3e440588083016a3adc25b80e71f7a0f1c02a8235065a088a02bd1170692015c2804a3183c204fc772818f1e0d28a60ae816d0232288609c8f0713523f2430392e703c2460c41e882920421504a288fbc935307144d449c59ca220f24d6c0d701923f0c7108edc935311cc30c858f014e3b924adc2b51f21255e783818d1d6d0ade06482b71db91b1e236908b1c9e039c23684a101261b1ca3b4935a37a4582498c6072ac519d612982551f4a093c7bd82491f22076c33a8fb9094a3adc498884d1046475c783918328c524c692c827303e624c495b8f06926349640cc82731f620c046a340a5a2de43848b780a4923b26b476348ed860623ca024c5330091099613294e8919b01a494948658b061f9c3dcc1e70bc618ba3bcc2a922cd1c7e2db8a4a8d032a4c54b8a4b2c7e34a232aca65153e16ac50f454b97de4772268c54b0a361524053858309a21a643dc88088aeb128c6a7405b80b60782282d13d0b39088e8aa8851044602c2276c3851c5913a607b833902390ef619c8e1701610da676a83351d910c8e3b887dd288d004e17382e9002501c61de807085031b0c466947505010b36027919e854b046c91842118aea34841528b87042230ec13583e3206e530c7d18b271a3e2f7c756876907b654e433e86e1058a3afa152c21129b230ea108c211059a347a108c32317be0a941088d20859b0b345c3832317be0a9469086551a3a52ec49b904120c21d744d442a586462f7c2748b2720c2220447186551a3a0b1c1b4873b054a5314a908ccc89d30b345c389570a090da63c382cd170e1d74a7b836920e2144c3bc8d050cc63464a23832317be1f6468f874d0d010da6682832317be195468e82a5149a294468d86d707de0f5c3b894472a421e6466692a1087649347e98ffb21560d9c1b4890b0df213b4274915c86470b345c382eb06ea0c8c1f690b111d61f64323c3a110110c8e1668b8706ea195468e82a51a420f64191864724021d9c1508d048c8f195468e82cd170e0b1c1e58b26864734841668b8706ea195468e8323058e2c9c1f482a1252e1fa44754323859a2e1c1758323040a195468e83d90db20a944a392011216241c38e88e120c6191c593913b1a31195632a8d210fba1c7a3add22f243619dc960471f8caa07ac69046558caa0ebc1ec86650cda346c21c8d1884230ec434282111a311a163d988088cab0b345c388d71a3d0b36342871f164e15d469082cd209a347a166c2cd1a3a0eac32a929c8e3f1a1417f871f1a42265468f8ead264224345ef471f859a347424c8c88859b1a144ad82cc8d1b0f4401e42cd9a3e0bfc75686f707560b8c15292c5125a249c498886b20b61fdc3468bdf07ae0d8c990905323ee499c18582cd08091a361d5905b05fe3ab434282a5121a34841ec967511222c9c48e8d1a8d0b0bfc15285751a421a3434283ab07b2347c756889128f91a362ba87e90d0b1f8c2ba8d2107b20eac1528a531a3a1b643428fa925be4be48998bdf127e42f43b38d052aca34342428b288d0b1d6412c89a88cab1b641ec82a5125e)) (q (ReplayFast.packedGroup 6 0x1f4005808901823adc1c28fc903723ecc9098a6f058220ac41784a922f20cc4284942b09be3f0a1c2c00f1e3e01d403e800b2cfa164c7e185d51bad03060078f1f02760d840cb81931f623c1c18188f31e06484c2c9844c800329247de86e71e5a00047a4800f1e3e03dc337882b106e030475b8385036e06e476e8fb30112065c2768fb0870b3ef43738f2d00023d24524800f1e3e03dc33780c11d6e20ac41b8fc90b2615640da8fb3032e03fc1c28fb0818329247de80011e921b9c796800f1e3e04ec0608fc90c37021430d40c1806629247de80011e921b9c796800f1e3e03dc337882f10320d8411a81b703723b7490980c724964f2c06084a91f864c947e3466f801e3c7c09d8a6f023e3ecc2a0844d83723f22000c0011d6e1b9c52481451e5a3ef403c807500ce01f4005844d1dba1c4c7e185090a2212a4a2f8fb90cde4b82226c0011d6e1b9c7968085149205147de844d1e3e186c1fc8fc9039a3eca226ca4903b60d84443400183b629241b080011e3e227c0008f1f149205143738f2d1f7a03243898fc30c7a11347dc47139d9a36a2226ca49028a076c1b0823513ee255a000ca49028a1b9c7968fbd000211344344001949205143738f2d1f7a012c11a807d00161644aad931f1f86453422d80d71b52502c41e88350001113608d804b046a01d403e91d5209a51dc22692591f723b7401c845912ae1c4c81385a710763a02434c00b10111b9e7de8a4906c2293478f813b10d21b9c8df8eb68dcf29241b08fbd149a3c7c09d88691e9205cc02b86e700f201d403e800b019e128c7e18a210a22063c01e880890d33c7c0c481a9035606b475b8edd24263f2425b854110d1294e0ed8a5194920d8447c4a4d94920d84007914a93ef181c8ba8fc892af012c01c84592815227e76e8887838e23e23c0c1cd11f11c4e78f8235001603243898a79273657b49f7882b095245342d2917913ee252c7dc90511d6d1c4e78f800b0a7214fc9538fc68dcf3c7c52483610dce489c7e446e79e92015c524813b06c215043738edd038223e2373c07900fa002c0648931138a39ec4ab45599dba02245248f1f02761562112cf2d010a0892367d4230d8f3ef486484ad036e3f2233ac18d1e5918f6005905126621b9c36345d5895214222acc61b1f91132e0078f1f01ee03cc0888f2c82873c1c22b847308da119c7e38fb92c1e3ef40a1840f096e14ec21e9289113d089679694291f9102de05389d8801f06c40d78edd001e3c1c0a68fb3034e06cc7968fc901ea02240f282251f620e140b188391076208440c8a411f4a02dc25984b71f863ef42338a8b05710896796808901ea002c0f281971d6e031cb3e85931f86059441c883b104220649248ea91f8e12a4afe400f83623ecc0c38f2d035e06cc76e8fc90326065475b8fb10b26031c1c280ff107620649d4400b801e002c7e381470995002e007800b1e3e393c0f38f49028a04fc7d28f0701f2089400781e71e9205147d2800b1e3e04fc78380f921aa425c18c8ee4844b156402ac54d0639003e0058f1f0c02393c2ea8fc702a2079c7a4800f1e5a06fc7e4863103763b740649563107a45540de8225220e02d425484b71f7a114c9f18781083218f402a88f8844b002c78f800f1e5a06f40f38f490baa3f1c0df8fc90c0206ec76e9563107a455406491a31f7a12dc05a400f8c02079c7a4800f2052089476e400f801e08960058f1f0baa3f1c0f38675038e40ec47c400f895217547e386750c323f242c9816103ce3d240058f1f0c023b740ea80892ac612dc41e8fbd106a21442ab84532d160594328832d069e0d1c0078f911b6e089233ac1e71e92002c78f8fc30c62035c6d4883d22aa07249d48edc8bab079c7a4860100163c7c2b8862f037e07248c744cb83ce3d22226c0cf01923adc92c8edc856f071c772400b83ce002a111c5711e0e03cc06b8721107a4fbc9d991550a7214fcb0782231f790a6603e8235089a10348764223a7621a5c76e91bd283904460c38f0680934fdc7dc400d830e3cb2005cf490016003430c81111f8e3ee42f1824d04463ef40248f06801b003431a411180163d2409c86010c323f1c297846102223b7406481e1108246048cd4111801618647e38f490c02393c0e180e11e5a04446708eb70a7214fc0468fbd039a51c423386ef099602540cf8299015902560cc8ee480173d2409c80470c023f2431786310016175476e80e1012a3ee401c82b71e0e055c0c6818f1c423adc11a80cf14ae1294a05883f08b245e47de921520ea09ea15bc0f328c2033c75b819103823b9204ac5d51dba0adc3008675012a3cbc78342b78a7215047de8411282102567a980950272393c0f08a571d6e0644a2c8ee529f60acc15b86ce8ceb175476e813902ae06347108eb7019e295c9fb8fbd0a8219d473d45d582720324498883d107e45548bc82791d6e020c9f393d7096e13160738fb884f304e4498883d105203240c68f0725ce24148c1854101cf4fdc7de400d9e9204e47e186311b5220f441f882922f2207c0068f2d03863b74a168eb7031a06447838fb101e6042c9be937f05fe0c1c1968fa51ef6057472e400d9e9204e47e180d70c0215d49dc8eb72c223b74318811b009a036c0e68fb324260ce47c882471549002e79680f71e9218647e4859300163adc52b80852229) (q (ReplayFast.packedGroup 6 0x6f478f81c51f9209e40068f49008a3cb406e81c51f9206f478f8139126220fc8bc883d22aa015c0648eb7034a020cb3e93e727ae04447e184b71f7211cc7de8555247103760228f2d001a3d2406e8163831e3b9206ecf0701ba20f48aa80451e5a00347a48ee50322389c75b40dd801a3d2409f80451e5a058c78f81bf01b9058e02b80451e5a00347a480af023604e40eb88f91dca05740c889a91d6e3f0ca1681691b510446005818d11be3adc7dc808327ad0306079946480af0114796800d00ad01260068f491e0e04fc0058821105a4a344478a79001e15cc17f83630a720cb47e38fa502ba4cdc2c7404582c200347a480af1c9a392485a8817102a20844168837009208840608f1f039e04e453c800f07aa1dbc0228f07251a223c4388e80808b04447d2800d1e9242d440a917900920ffc7d8825b057e3dec0608f1f102e20b4007832f14f21dbc0b080af039e0f540e885bd01ee04e441b8089019201144ba8e8102c60d8c28c817684b70c7c98d822584e60a549b78eb682ef14e4425800b006e096c3a0838f0aee21fc7e388bf11be150c22c8fb8822300347a490b5102e20b40608f1f14f214e407b813902c202bc0e8804912ea1e740068f491f8e4ef47de86151f86196ca3840c1809200347a490b522aa20f472780c10222072c7e483191f4a05dc1958fc7028e0892195c0f90e5a51cc1a883428633455441e800d1e92051449842258c16558a088c0c1009200340b080af03aa23e41a980f91c9e05dc88b855b26520d0a060c049001a3d2485a881710423c1c09f888f05fe030447c814f27d903060068f49216a3c1c09f88171042223c17f804900020d3c1958fa527763dec847866320d501260068f49216a205441b88171042022405780011f220ae41f783e901823c1c09f80f5111e25d40b1816505fe0eac7d880491e3e072c1958fc91f4a16fc30585c306c63f1c0538bf2809300347a48f07027e205c410888f102a20dc07a816307564a343ab81650a2e20b47268e4926fa0cec02491f4818302bc15c83e91f2200347a490b5102a20dc40b884b011203240888fa501820c4c18c82ff0eba0c6c7d88f7b1a8e089478f80f7075a058a112c00d1e92393c43381cb0a720e6c2808fc91f7a3f1c305814988ba0102088cf91015e0ae40068f49216a455441e8817105a05140a481111e3d052619a800e8223072c06ec9311f9103060aa800106fd012640a8837102e20840068f491c9a3924783813f01ea4a3444793bb02c6059428b83ab08860f5ca75400f8272493a006c0491f9206dc0dc82b900a200046fa800d001e3c7c0608fc70a7e11ac7de40c180923f240dc81b700023f340068539035a3cb476e8089001e3c7c07b800b08e611a47e18fbd1e764f2c2ff88150b221352006c00f1e3e01247e481ad1e5a03dc0068fc711de20bc40c882b103e06dc76e8e2701823ada006c0491f9206b40dc81b70002056c19880dd01d6003206ec0491f9206b40db8331000203740298df481bb01247e481b71f8646f40078f1f035a3cb407b81b91f663b740058e4f1f7a3abc363845b044a25bc4178f0714de257c7d24049801e3c7c00080491f8e056c0888f2d02923b7402680dd1c42378c03f8fc31f7a11bc2a08fb927be224c46e86ce829301247e3800f1e3e00040a485411f7a014c2348df4829302bc08880491f8e0524198c47308de11a47574149800237d4088800f1e3e3cb407b80491f8e002c0298fbd096e0894417866f1f4a05248d74225903222849f393cb147a3adc7e1863d1f71052600780530b7a1cac0888f2d001655642c98a2f151e2d343db89c8822304440d48edd02923f0c25991bd00923f1c0ad800f1e3e0004005813701e6279c7de805308d2378c2648eb727ce205c416811f0a72417a0a4c1ab035201247e3815b000203ac239800c80930524796818703c601220a4c00f1e3e14f42de80f711de20ac40f88370182089475b41438a7a18248364049835606a476e800f1e3e000478380f3079a3f0c0758143001b45b415c40018002003c1c2400194a200347838a4900023f1c0a480491e5a06ac0de81c503823d2478f8fc91dba14f430580c905834684810400d80020124796800d00af015c7a4400d80920032000c0491e5a29240008eb7031206441b091668003000452482c10aae3c7c1c2813b06610e1678f80491e5a29241b081ab030e062c9098f0711da3ec2198c0010582153c7e485571e3e01247968a4906c201e47a480cf14a6070476e808313de3f0c8b3818f14410b0600592a68183064c9248f0680930004524807500fa002c0608f49028a0b0475b83311f920e147388fc30c1a353c24f8048870b3d24042800b1dba27bc7e185090952181c814433185823adc52480c11e920514000807500fa002c19885091f8645342ba42c1858229240608f49028a00041b0823500fa002c198931f1f86035c6d488430f02001ca0f804886633d2425484c3099e3f0c76e8b5117b636a2160ca4901823d240a28161000201f47e486070b260b0419884a92052030c76e433180162a245468ca3046a01f498f8cdf1f86139426f940a8583556c28240c19492003c2658f1f01823b740db81b51f6629bc415881f106e089475b819703263ec45208f06844b132c0b08224818329240078f1f0276132c1b0823500ea) (ReplayFast.packedGroup 6 0x3ba40038ea702ee3b0c4018303105e3b8414580011dae11640c8d3851dcd05de17f95a682d30ffc7704163811e013c764813b060a0c047618ee1032a06640c78ed11d4e46ac7658f4b27de29e4940882b0b4e3872047c08f05fe013c76480531dd21504779853f1de214e41b080650042019c034858f2b4e18747618ed1060a0c0c9918ed313723b820a1d28f1dcd023e0a18163009e3b240288ed5028605a443b808e82d3014c7748eed08b60144027836912863b242a08ef30a7e3bc476a823b0276001c4f590271da218744e084f11365058e77680531dd2013c028836106aa3b242a08ef31daa08ec09d8777011e0d6c43b82eb128227ac0dc8ed08293569c761414380a63ba40278ec90a7e3bc403480650a7215047298ef28223014476a81f3009e3b241b481111d86569c17f93b5108e21445b74111860a039e91e8802816714fc02b404588ea08d422e80b3047208dc76f80011da603b41e38ec90a7e011429a925f1dcd011623a80ed078e3b240798ed1008a4672059c45d1da204fc04d8033000e08ec3fd8849016614d4773925f1da60c149da864325c102ce003809b1da204fc01987fb112a45e4813882328c620048a78ed300120bfc127809d04e62d8c10f8ee70c86109a04ac23b066a273a02dc53500af1e747784049860e042a022c6010c2a1c5c7764011a272114a007c49b0e7d0036958924a801720cc41488cf107a016c2bf40018016011476e80011f8639c402b8fc700223c7c0228edd00923cb40e18fc90a7a00347a4860b001e3adc06781491f7901260228edd00023f0c070800d1e92003c75b80571f8e004478f800b1ce23ef429f8e590c163f2426395928003003c000917900ae3f1c0088f1f008a3b740068f4900923cb44f487bf028614e429f8fc927623ef2024c0571f8e118c0068f490c2a003c75b80cf00223c7c0228edd03863f2429e8040801f015c7e3800d1e92003c7e186150091003e0228edd001e015c7e380111e3e14fc7de800b1ce1012600780451dba015c7e380111e3e14f47e481cd03863cb40068f49012a088a007c0571f8e00347a480111e3e04e40248829107a003c0228edd009220bc45080db001618f47388fb91f7a28f425495928093004478f800d01663d22000c0111e3e00347a4882b00020124059c90514f219d4783404980223c7c41f80571f8e00347a48139008a3b74005853f1f7a39c4007cfc301ae5062000c83f001a3d2475b80cf0002015c7e3800d1e92004478f8139008a3b740f088f90c1607347e44001801a3d2475b80cf105620fc02b8fc700223c7c09c80451dba00040f0860b1f92070c0e68f2d1f663b940078085065a0f5c985804880af00347a4805701664532024ce2d009220e2059c00d008a3b740008e2102ae05747d288f91e0e011476e800b038207347968fc91ce2004478f800d1e9200047de8541120a48ec418882b05fe0c0c182885722f23ec47bd82252636085c7c881f116dd015e0088f1f008a3b7400080571f8638840ab815d1e0e3e9405983bf26fa3ecc19a895a8167004478f8f0701e63e940068f49105620a440f883d26fe3ec405980cf1d6e18f40c88f2d23064a32059c0111e3e00343908f4880af00347a480111e3e04e406b80571e0e0b040088f1f00ae3c1c0068f4901ae011476e80e703823ecc1fc8fa502ba02cc7e48139001615047de81e108d22712073c0b31f92004478f80571e0e00347a480d700163cb443793b913124fbc7de853908d246bc1b18fa4816700347a480451dba07347d983f90f3a3e9202bc00d1e92035c0088f1f0272011476e800b1c9e015c7e481c3039a3ecc1fc8fa512be078441f9179012a27a202bc0451dba00347a480571e5a07040b1405782ae00347a480111e3e04e400580571d6e39646a78539093e237c7dc405780223c7c0228edd001a3d2400080db22a2378c2378fbd1f7215049ef84d914f100460228edd0002015c783814b0166004402ec47722a100460228edd03923f240dd8f2d001a071c02b8f0701663d240a580011c423f0c3068593135a3ecc0058e4f1d6e15d42518a4500ba05144a580111f4a202c403881112be225c41a88bd11b23ee407f84f30b760fd4212838b096212ac52740b3808a3b740e48fc903763cb40068f491f8e051c30580b301ce3f0c23181111d6e353c020849f0a761312088cfc701ce3f0c23180b3008a3b740e48fc9001a3d2430580571e0e013400580410a7247440cc807681cf02cc0228edd03923f240068f490c16015c783814b009a0004070807f08ae119c7de80dd8a760102059c0451dba07247e4800d1e92182c02b8f0702960134000800b018a035c03f8fc308da3ee4297821080af011476e81c91f9200347a4800b0212015c06b80cf1f863adc31e80b31f8e583c3058210816700347a4800102a226b202bc057008a3b740068f49027e07247e481c70002078447c860b0c1a053c7e38e211f85015e0068f49027e04240228edd03923f240dd8f2d107e210440f9181251a015c7e3960f0c162fac0734057808a3b740dd8f2d001a3d2440f928d0212002c0a88057014e163c237918280af00347a48045056e3b72022c057008a3cb40068f49019203740de81c51e3e3f24088818f03223c1c75b860725ce02cc8c184a9096e029c5184111801a3d240228f2d01ba)))) (q (q (ReplayFast.packedGroup 6 0x289cb49945b145e16ac4fc4267809a014c269804f0ace28ac2e39171202907c63f1875904ce07c413f945b209e25744b285ab12a909fe0268053009e247403280690b1e3bbc13f828b09d6402c29f904f12c109fe827896683e3099c0318053009e019c13982dd03e209fc2b88567056e0b1c55542b7858e0a2e53f857314b909fe031806704e60b7413381f100a601347779693058e516c13ccaab14ba169454d42678b9217442e78a7328b62a3a0f8c053009a07c47dd425b852e29b2112c3750649088e1ba9250843f014c02886e328f1086637081f6841b1b6caee42098f0e1dc43ec921c817708343bf86ed243211dc86e8249041256ec0a8807f0cca1e4433180bb1c424b8495d869f130a12341b78359031e00c417c87048413437412486ed0bd6087c3cb879d043238849f582091011087e2a68f0c84331cc4268420d88ee4374124877f0dda48642c28b4f017601fa0f8cedb095e3f020edce3f296d065e1eb8812832b14941a14191a9e6476a0b1c39502c5063e3ae8ad7068505de8e9905682d34274a17416387de1f520a4c5fd21e5050e3ab864a816f1e3c49c40b3816602dca9640058d961ebc00286a6816704440a183ab01662dea0a1c111016e54b461481218b62310a088c0b72a5a16d471940e78db611ec27184ba816f0ea42ef81e72a1e05cc0d0819f0a4622a408c94d700f618bc31687e71cc502ce2d88b8a814b38cc5bd40a3934e0ebc4c1409b8dae13aca97856c811f220449d872280b7000481c8f3e80af029c1334055a3b611c43cb92e280930fac4b5404588fe07fa00ac0f902664f5402a400780a63ba40038ee1002a065c753818b1d96013c76481951d8604dc30d8ef300a23b54022833902ed01160298ee9000e3b840cb8ea703163b2c0278ec9032a3b0c09b861b1de601a494585331de2187405b4015800e3b840478edf1b763b440228015068a3b0a022c0672356035478c80010522024200ac04f1d9203cc01a8139002a0cb494588f3023a0bfc04d882e802b023c76f80531dd2013c764806500ce0dfc17f80b32475001e02483af009200540038ed1008a062402b949b13b5015e02483bb002a001c7688045031247a44a84049800e3b4402280150ec2062402491e913e101261d680071da201140c98ec3009e3b2400a876100a23b5401180691c5225e47698215157a10bc50f8ee70842299200ac0071da201140c481931d860ea40478edf00a23b540278ec900ca008403380151c523b4c10b899d209a012402b891b13e1015e91f91cb06823972024c0071da201140c98ec300a23b540278ec9002a38a476980670042085c82683b9134e261c2db8990802b0114032806300ce01a400a4045808a569c75380071da201144668ee7094a061c7658f4b011e3b7c0288ed505fe0c6c0518ed2808b3a9c7618045004601a42178ec3009e3b240288ed5009219347694045809e3b240288ed51d4e012476980071da2018c0108067008a0bfc02b827304fa0864000866d05b901160278ec900a23b540248ed3008a267202bc0531dd23b9c22c804f1d9204dc753810b103a208c413889d101a233c05280571de214fc29a857c80af014c774840f08b2013c764808f1dbe4c9425480b30879012613f8e28808b3b9c0278ec9026e03cc0478edf00a63ba4321805b11360432003c3a903b6011400395a70349001e02280071da6019c0108217051a10040004007808a013c764813900a63ba40288ed500ca019c01b8237000e3b9c02b95a71d8638a40248273104644444f58eec80af014476a8045009e3b24753827f1c520522003c0511daa08dc0278ec90272014c774800708b2015c75391ab04fe37c202bc0571d860114ad3405780a23b540278ec900ca018c0338069022101160288ed5009e3b24032806300ce01a40738ec3008a46ac06a800100ae3b4c088ce29002b09cc00a4057803a436a022c2ff009e3b240738ec30216208c44c880d103e00d409c81db011e3b7c0298ee90046001c0888ed302421fec9478ee7008a190c02d8426808b014476a82390002023c76f80531dd2008403382191a7e09cc75380a5008a015a090c0531dd2008c22c814282230bfc0278ec901ce3b0c0858823109a00d409c80531dd2014476a806500ce001c11b81f3175608344f590271d4e190c776845928ba3b9a073c0e700a23b540478edf06363b4c11b8761009e3b2409c80531dd2008c034842b1e8a255c77340e7811e3b7c18d8ed30eba0bfc0298ee900a23b540278ec900ca018c00e802300ce01a48d580d51e32063400093ab0ec23b2c77380f7002a442c7a28aa704e6351c423882914f24ef42a08ef10c323bca04dc08f1dbe014476a802101361e7411b8ef11da614d40c8409b80a63ba40278ec9026e023c76f8007204e117402b408f80a2013c7648369011e058c04d80e71d85026e0b48ea70066023c0298ee900460484768809b031e1164773928f08623b4c3218110831f023c028804f1daa3b2409d809501ee0ffc765818f1dc10486753808f00a2013c1b48ec90276014c7748195030e3b847658f4b0c3603dc7798121105620dc276817783723b8a0b4c193033205a476841638042019c17f81631da6085c0bb8295051a3b840e0c3fd000105de03382ff0042058c7698217011e014402783691daa08ec764813b00a6) (q (ReplayFast.packedGroup 6 0x13c791804303e2569c78841f1819a04dc39a85b509f101860b181070dee006c032805300a2010c00f8023009a013c0348007064a1b24abc87a103e204644ce842f1e020cac79190011f2e3ff47888f851ff2033422d80f3026e07cc11b840f100201843fd84f90fde229424a8421093a022c21f954f15890cae19287a10d92014c02688750982577c4eb83d914850c96026805303b228fa0b1c163020e006c029804d000e09fc43a8b0309821e841959615043f0f644f84163820e006c19287a1009a001c029827f218e16f4254832f03ce177cacf816102e23e040b18257043e278c2d789d4843f1e8c1ec8a87154625f41eb848526261b0c4e888d32a1a087c568432f8bfe2c0c5ab89bd07b25a42192c04d00a6431c2f1944b009a001c029827f218e17bc43a8b0309820c9455983d913c90c9619285a915450c962d483d913c509fe80084af1ff90896028804f0449041e00d8053009a041c2de84d3218e512452183251466170c2e3827e864b16f4a248a4310ca28ac2e682c1145d041e083832507de0caeb118adc864b0fbc083801b1f020fa41f1866d12fa27444fa8ba915890c36026800700a601447cc84af1f350ade37487b083e355e4010802320d21d7c1e894c6820f014c33283d5009a07c4aef866d0916588c32a82b7020d0be62d689fc856f16bc34041f183e20adcb1182f8856f07c4b118a3f10ca07c4332962315062b341ea82b7127644c492642cd859a2a7a0f8c01b04f2219433283d5056e24ec89881f10b6e29645138e47148d07c61868a13249a27e200dc1f104f2006a15bd11f21ee28da13ccf3d141a09de2db8210841b0bcc4c041d990ea577a0b1c051009a1ba4161401b856e058c3ec801b03b207c45558ad90046008400e801f041a5a143708759142e11ec82789710d8a169c54d891313da0f6412c83ad24e508362f98278803707640f887d900361d6413b8a33041a138c506427780a601344e18f35009a014c55983cf07920f444f2896724121264442420d956616f4519904f141a11ec031801d00ce259c16e80ad04ed006e3ec83250035076e4d28aa28037006c3ac806300a601440268067209e0b7471c401b8eb207642de801b148627e40ed904f12b1076e36c84991e26275c483951d205643c44db401b83b2076c1958929041a1adc0ec85bd07b2006a106c6db066e255435c9063120e0832195c7590b7a0cbc827847b00c6007403382dd015a0caa197c10f0bde27f42d28a08865709dcac6895084ef1adc3d286db00a60144026804f2c3e0b1c48489071c7e3c7476c8f8f1d6a40ac81880c7010658cc13b83bd07aa2a142278f0483b71b6c3ac806300a60074026806714461adc23d904f05ba02b44be81db2c3e0b1c4fa89091c8638fc75a83c9206209dc54241db8f5211ec35b86db00c6019c16e897d2c3e096416381da864b07643ec84ef22e2288c2fc810e82c70adc0f881d915aa2abc192968f159a17d454f832b02c617ec51f8a83097215cc532432b89de287a192c1f10fd10ade0f887e305f107c60ec81f104b61f943f382b715aa0c6618285df15350ade15b85df0ca90b362d58a64856f1ad42de911f126e1fcc49d88e322621b74328802300ce01a437d898d059a4934a818319056e539c33d42b792ba25842ec82b686334a744c342cd858a4a740298051009a0b3418c8e3913150c66011831929ce256218cc2c500a601440268e38859b194499642b78e9e16b48f0896484b71f7c12d41f183b2099c3f28acd03e22962145d063120e26320f8c5ad0bbe2a5a0ecc2b70fbe013402984d303b228cc0f88f4483b30adc029804f059a0c6414585c50f0e159c0ec8a7085170adc1668319064a0a2c275878700a6402c0268eeb009e24742b38eef027a14fc53895ed02e63cda145c06500a601340348a9b1436163c1458eee864b1f7415b4319951e07660b981d8859b0adc16685c10b9653dc53942cd80a6013416687971ddd0c162d68a5c859b07c415b8305059a014c0f8804f0ae2159c2d48a82860b0b340268053009e247418284eb0f0e26c48054305859a16a4a248ad4859b464455741d987de076215bc1f1059a0adc2c88200856f07c4166830500a6013c15b94690b5e1a8215bc1f1059a0adc12d85cb090a013402790c3126e434c0f3931503a10c1615b8485009a013c56e8305057e2a0c3f38ad503ce1f840e8430594ca169455743018cca2b32166c1f1059a2a7c16082f99e8a2aba166c2cd05f2516c52542f9859a07c417c82110582292a17cc2b70c020194029804d009e01a45368a470b1e1724777891d13fa14fc83942cd8b660b342db8a0c859b07c415b8053009a013c1608aa303ce07440b0817113c60b34a348a70859b174415142c1809a013c0f395ea857f014c0279468856f013402984d3003e00740108023148628fc15b8a33057e28bc16087e72d090b06026805309a6289c026805309a6559451587670e9e1b6435a964313ae4234882895907aa54e215fc04d00a6134c2d68a26856f013402984d3147e16cc513427f9456516c51741f18fca07c43f1804d00a6134c13f87d9148509fe02987d915662b64275826715a209fc805843b150e1e5c166427f8b8a170454395651545099e3b9913483e31f94026805309a6013c0f88a2714661f8c51d827f0ace099c2b98a2a84ff) (ReplayFast.packedGroup 6 0x2543a88ae905c605dc4e3408b809e019c003804f02f60764001806300d2076c4d7850900a2253a030c06300d21994045806083b70ee43a880070ed20f6c3ed867d03e2076cb0b963d0daa1b842de85c300c228dc54b8ac9088a2d3413841db86c60b841dc8751127224dc4358df70fe6499c18592311d1e411c2d9887d03b507c61ed867d06c60b843b483b90ea21b7486f84392a72386c49c886b1bee499c1858e8f0b66076e11e81f30415076602689e5133227043a883b907b61f6c33e8aab058a44fa0bdc77702f65a441f0820c82f7000c0b1804f0042001c033817b1552193c2d48a7b12322a5a0bdc007009e019c1718751070202540bbc7652b59058e031805300a201a4a3c866501171bb42874067933216cc4c8404f8116013c374800300c601a437a850e809f013c001806300ce461c6cf800300c601a41698510809f0984027406180a60144901404f809e001c03089f112f227341d6959d0dba07c2030c04f000e099c0b18061135e25340fc89c682c727944b381f9155101863568257009e00840038163126e41040308951075e428a0b1c3db0ed2437c3e385a92b062a5a030c0072082596c0b1404fa3d200860308021009e05ec100404f809e00840b1d69113e1013e010800300c601a4027851100db098416986e9230d013e02780618042006a027c00707b200840b0804f00c2259caab821080c3001c0b08021009e0f6402980510b52018401d86d50dba480c0b98a9680c305cc4b2404f87b22abc4bc83ad0726267c8998ad5127e437c18040218042013c3f2800300da018c034862f03161ef47a1806080db1894036404f8042014c027816302ee51a4541417782ee16b415f8a4682ef014c0279469058229c20b1c17100420b04003876702c2079ca6883d502c6173428c87c7126e434c2ca847f143e0a8c4ea4163953e028e38f8a088043058400385bd0bce05cc0b885e302c600840bb83d905462a7c0518a3e82ef278c59d89d682c70714001861f16065852051c8d12a8d00864ef82a31505006e001962323a5001e00d825b0036008400387e3137a2b72010c01b0fbe1f74001806300d2143c0bb86f10f9a02b200dc0212bce006a04ac0a3012a0eac4f841079f2a0cd47e840ad80a2013403382b905860984a6740958772028a011c5af05f1006e032801f004601a4536801b0ec2475482689ab023210bc562899d12fa081cb11897d00c6019c4c98ad881171ddc112401b80362b72036c06300d2588cb0a8061969a142a010c0211b9e0184001806300d2143c0368a3f2d1e2b340298051009e1b9445c89cd150610ec7cc8f2706720fbc7fe406d8006018c03496230a1d0186001806300d20184b478f3d1552000c26e806300d229cc6e7850f1466022c2b89449097201b2045c0531e7a29ccb478aa91b9e28cc21d804f1e4e000c3b584dd202214f48098551090a01b62fa8a8e80c317dc45c850e808704ec04a40219566288c2d88a6c8037288c2db8a6c800f474c001c053009a006c0218061004201b40018ab30116290c86384eb000e17bc029900d150e10ec1338ad08117018400d80430042000c0ec826100da2acc0268053138612d40ed40038006001e036801b015a413410040038036000c03680ad209a09e450f400380da006c021802100a60134056800713a61adc36c806500c6014c0338069146613bc04582c50dfa241c81594bb136e000c811911f146d022e36c8051009a41dc15c8a3707aa35c486f4007815a09cc00d804300421adc026800700a6431c186847b09c616f474a808b020e440a045c6d90f4a242448390312056022c0fa94bb2c66447c11383d910a6097a083c01b0086014c02690c70b7a008435b8051058a0ae41ea82372c6502b600d804300420134003806300a6014400e806705ba02b400082c71c72256407d816280db006c030804300da0134029821705f2282408389f90bbe431a10bc01b0086018403682170b5e1c7a10bc5df058107c61338acc80db01b4010804d00a601440f8904d143e1adc10b82c520ee38e415c8acd147e0f5486f8237926624ea10bc6d900a6013410b8a3f218e440c2de89072056585c88f89cd20462b3210bc107059901b60108063003a008c033806905ba02b40ec8001058e01b44bc91d5085e3af20f8c1d9209a2b720ecc06300ce0b744be82c70001058e029804d1d663b02083c5db20ad00860838ad500c6014c0288021009a019c0038761209a47544d182dd12e2085c55c82071f163e342578e391475041e0838aab142e16c452e410782c628ec82b85db020d058e029804d0632431a083c30515350186021801b02c638f403090d9020e17ec3c38053009e06e42fe8f231ffa389480141078f0e3dc408341638036010c0308053009a001c1f7827e820f28cc2fe905680c30f543d6806300a2013403382b910ea2c0c37988fd0695010e083816300861e84029804d03b2290c43a8b0309820f644eb404382c6041c37b801b00a6008c0268069000e40047fe845b00863c440f8849b08563fe2021c04305fe041c00d900100a63ff422d804d000e03340278f2300c2058c37b810b1046228c27b85b509e9010e083801b200201840b186f70cda010a0f8c0cd09ea22d445b915522f2492ca158f33031a3aea021c99d1f0a01447cb8237006e014c7fe804d000e))) (q (ReplayFast.packedGroup 6 0xcc458586c3065e324c36e83db0a950cbe19783e518350cc664781f7190a06045b88323065e306c3658b56865f193c1d08c92864706045b882f317860b843a887a303ee32141928c8d00e214648ff892d208e2c2cb068c1b0c9e0bb464942f383022dc43a883b9064a32340fb8c850ed60c8c64986dd061a306c17983df2a8601c42e69307245a1432191cc8f07d61e820c0c3231836272c648830d19260e840c0432b821e324a191d065030353640fb8c1b05da324c0c0810f19210bb61918c8e83ef323c0fb886511ae202446b8c910eba17b42538c9305da0c3460d4327878623da0fbc1f729ee324a0fbcb71064a323464787650dba0c9ca5f81f6864f2f0c1ed832703ef306c18681f71922322c34686d316150c9e13583e32c1a530c585922519210c66a6c8c1a861b0f64186893721be323418c83258cca323a18cc3d9061a24dc86f8c8d12120ebc36c86b5297621ec5e1825717050c361d783d920821fcc4ee891f215a21f45b881611616322c0c894e723b6104c2d0830c862b0a2c58586d907b2242448387f32056437c85d96332976323438e87671786248418a8319114e324218cc6d11b2d0c5610890f90b9231d2145c6d9051507de0fb8661191907de1ec86dd21be24dc18c8c9113ba07dc18a4319926e410446b8b712cea1a34585431596e24b3c5854281876a0964140430d80e206042d78b7085570fa40f384fd0bce025ca6090fd02da0be20f6c3cb16550606038818103da0aac2d78c8e85571c9418641ed80e216bc13085a904220f641d787b303da0a8c2e682ab190a3df41828bc283db0f2c03885af07b20ebc3d98593011e0aac47186b50db2258c969874d1915060603885a904220ebc18a81810fce10cc16984db1f6207b41be912e862b0f2c038818183020c362d78b0a830301c42d482110fce21941d782190302249c815905b2c7617340f395cb1991060643e85af0cda322a038c30d1a2a0c9c0388e3d1a2d01c61868d15062a344c35a8181075201c461c86d9063224bc49388e3205627ec39b8bdc86330c3468a83151a2606040388c390db250cc5c281f714290c5618a8927061a34540c083a90cda5a8218ac7491a2e21946818315164a0c3468a8181075201c461c905b28aa0c645ee4315862a0c8c68b4315861a34540c080711872219468183cb24810c360388c39132a345c1ec8181079e0f445c28b2525aa44cc49f90df1a22199418a4181830234541868e3716490c360c08d15061a345c3ec9438861b01c461c830d062b0cac689430d830200f468a418180e230e4342831503022c941928bdd0e92345c18681f6864b01c461c866d1a1e0ec43a48d1683030c540388c3903022f741978d1707622ba468792cf17090606342832f1a2e0c945c2831500e230e41d783d905a60984ac88d0f0872060468843158d0a01c461c83af06620cbc68b833b17ba0c9418a8b8486770cc468986b500e230e41d7832f1a2e098436c83b115d227ec6878b85120e4b4a198cd1300e230e459287251a2e0cbe71e8684864f0c9c108432b8932321a038c3a304d63e8c1e483c1170a0f145928bdd05c20d8c68a875123c224b443580711a1e19b43318d1310f2344218cc7b30c9e0ebc18c8b84864f18043424325864a2c94a5c8c390c9e0c146814325a08e249c82d9675297e30e218ccd15061a0c540fb8b24862b527461c83d9062a343c35d887d08720ec449789271a222f74471902b04620e741f4830d05d609843e4912921ce570c5f443158796476ca738429190e1b0496795911a260b1415c9201145a1da45ee430d8dba1b84688839d19950c2e2f080ba824704e48d081228177112c05d418f85ca0e3a001c003031d00160018004860b000c26643018006282a17cc0030e0d0bd6001832685e3000c62a40198006006216ec003213d0b66001914485af000c2c442d580060b62167c0032b490b36001831480ef000c03b42c180061a1a15fc00305a90ae600182ce84f3000c7d0427180064632133c003236907a600181e884bf000c5a7425b8006396a11bc0031e11089e0018a74817f000c05f4225800627ca10fc003132d08760018c14842f000c707420d800637f2105c0031be908060019648812f000c04b41f5800637820f9c00305e907c6001876283b7000c6d241d98006339a0bfc00319e905ee001821c82ef000c354416380063392056c00305e1028e0018c708133000c61f40958006194a045c00315b501fe0018ad280db000c0bf406980061142033c003159501960018ac680c7000c560406180062ada029c003154101460018a98809f000c480404d8006248a018c00311fd008e0018a948043000c018401f800601fa00ec6d923d5006e35995ee800f124c1d24003800e008400e80070bbe000c32a80230145000e00180070c42187c00d401d83ce572200dc0210006019400f801d0ec2413408c94590339001e00d800300c601a4033804f02c62b340308509000e287c0298051009a26ec51a806d13e2087c54f82d712f10186027800300c601a428783e90dea02b2027c00300c2019c00389cd009e269c0108acd0dba022c4f88095075250ea04ac051009a4efc16283e30571022e033804f134e001c001806300a201a404c959d25f24efc4bc8257058a01b4ade850e80cf013c003800302f60184045838100ce) (q (ReplayFast.packedGroup 6 0x4fdc7f5414d9e623c3c07a92490b2650c2071c1b1035e3b840a6804b1fee219c0f3819303ca3ae4b3e8ff10a5612947f4846d2172007c28482bf045254f2006c1e7001a11cc5ac81b104aa3f9c7e8822501a900360d38f3101c6155c7f5853900963fdc7f8845b035e3b84066881b001a04267f48103881a500a071c14d00963fdc0d38103026606bc9ee8ee101c63c3c46f8fe902123ae4a2f93e9095212dc7f882431fd611cc28241098206012c0d3814d026606bc07181931e1d038e7708f3101ea0424071817d27ba3cc412182f527c63fac07180891fee50a4afe883b1fe220649e541098212068a0bed2a703e904d60258ff7095212dcb458fea820704140d38f3100963fdc0d781b1025a05f47708fe70b3a164c3a185d706d23fc2025c1b3009503769fb953a80973d6c0258103237203740e58fe7029e0fec0348fb08097012c7ad80dd037e3cc40e48ee112ea04fc787818b10cd040e0e58fe70f3a2782021cfd1047e010a025cf5b026a14e42a9855f0ac23fd47f581470096117411e8f0f006a093c7e882ad050e040c2bd88c706d64d8a021c0431f050ab630091b905271c5c8b3428796d654ea127c23d1e1e154c7fa855f1fd611747ad8539026a06fc0e58f311fce010407a83fb23723ec41a3953b27fd08f62b0855b1cde03e418e80dc826b03240e48ee081bb072c7b940d587ee0002060c60b08ba0372046c0c10186496436585271fd60a1c000808d20fa3e0c11e80db1cc23be428380d51fd1030692c8261050e036c737829d08aa0a4c06040d59fea18040f38f5b01aa051c4ab40c1850e000406d8475049e564c10591510c023d6c09a80d5080607847e8883f02ba05540a7881f1e1e54ec0608f20852711b473084a10c9a4f42143d2591cde0a1c1498455206508ee7908f5b1fa205141b1811c80873f44737823b04823e541568fb0806f04ec023823f006e081430e818703263cc475c80f7074a010c3fd8f9522f209148e443a581a6031c7f8944f1dc10ce60da81a91fce3cc419c84e910aa25b21c5c18702ce50e44044385a7ce3b821b7c45d08c23fac2088fe885131bdc792405184960142049c6a30512024a1b4c4730c4e27621a4c7750b1d0d1e128846d01da0f1a122c24500a10ac69c2802f251d0abe06b8ef683170d1c1a4929b212d003625b800c81433d3405040e785a6141c494960d01ce0dbc3f4818b05620abc2da8c6e855f24a416982730b6a362c67e86e10b9213841ec901920021f2415482af0372071449b8f9b1dda0da47b78f3920820a3485a83851f1a205c7d4884b1a8d0ac64948cc3030316cc0c0418b8316583449482d3058a0ac412e839b198e32041ec85c921ca1f2449d838391c61bfa158c25d1851062e0c5960d125216c4338418b92520e9448483b109de3a5474c86b704e60ac480083b508f640c41c1838b1fe23ce4148818b06d2070c75843b587b216d468043b18b6a0e6a1d2c2c51ef10ac62778e9b125209cc16282af05620da414886411fe211e41d289092bb60ebc1cd43a589de3a5435b87a90b6a0e6c81883891e7206240e28eb087371b6436d8d00870b09cc1c4838b1fe2400414882af06d10dbe1d08929101109762d982ec81cf0b4c073836f19620e141b782d307362e6c1e589290a0e1fa412e439b85a60dbc658960d18c233b407387551252141c962892720560e143f4825d1af24624ad09637218635546a09617014e559c6004385874216bc6aa436f858a0b4cb0680e706de30841ca892f11c60e121cac85905d90e163aa94c518f50dbe13b80e7ac1a24a41698507058a32cc6bb8c632ad233bc88186b70f521b6c23d890906de3a54073903107520e0c12e83ef20010dbe32387e881cf0b1449482d31aee440c48388ab2c1a318c1398ff105220da405782af01ce40042de83d921b235ea12ed60d12520b4c162825d1fe21c2c6598d7718c635ec67791030db20f6448390012056585c464425d85a609cc1628b350e064564ab495a10eaa0ebc43d8fe704ba0aa41578f951dc203ec0668eb901620a3440b8f831096214c51c93bf1a8d0da68d38ec0830b0db40ee840680cb061403241f38dde08c481196650586112405e81f286b342ec7f187c286ab502c0a3813922250d4e2c1862c86a3429c8119665073a1064a42409f810a034c04f434f8a4600821a5d3ef1c350d161ec8259075a554a1a0c2d304c255d2198c2d304c20fa4aba908f2b850cbe1978d3286570cc41958c9306820d14615434199260d0449486d316310d162d28cb511160d062d68cc6866316ac198433b8bc20cea198c643065e0cc219dc30b25f90cc62d78d32865f5634494887286572df42d58b8c864b096417184211b223a8442f88e907ee5542090c32b064a2654090432b864a38f40f587d918c50c962da8e3d0f660e848f743238b4e019e2d58210804b00a401280a900cd0c660878cb4862b170c2e78c7a861b169c17642fd821e3312176c30d05e632440c082ed19261b6448383152056306cb0b82fc861b0bcc648818105da324c4c68759209e2c2a179c18105da324c36c830d18360bcc5b8929d124e40acb0b94bf17850bce1768c93061a0c62176c2ed132a3242176ce3d042216a41d0807083ef05cc48c418183ee060464882ed065506060c08b7103ee32141928c8d07721d441798bc30646) (ReplayFast.packedGroup 6 0xb67378009006611bc0c38153069250e41c581930a92500c016841329ae168434e8225053609ec95e40338012053400680331fee3fd429c80091e42061c5148f30806700347908ff5027a14e400480151d7200cc04e86010c423fc4231857b118e45e4020805c813b00cc00a8eb91fea14e4004809d0c1e0174236800d1e4204f407b88ef105645e4a278ee1213657b204ec5390012003479081ad0bf23cc4670906d08ae11747f8820b246a3fac333909080e7061c004405d830e3cc2019c0151d7200cc0068f211fea04f429c800902a6011c0c38f3101ee017430085790c1e03ac236801f074a08d47c987f080bb00347908009030e3cc407b8ff50a7223bc41988cf1d2617e48b48fea8083021431093f51fe100560c98008801f118422c8ff50a9e3faa005c24d1fd10026004800d1e423d6c09c800f1fea0054798800b0c0203049f781e10a7214fc4208feb230218d412692231fd1002e7ad800f002a3cc40068f211fea04e430882110a5e3fa4020800b14f101067fa800d1e4214e429f89bf1fd5005600a943920cd00567ad86010012003479081c31dc206348a98eb8801f003c7f4846f02ae00540d0879d04e2459a007cf5b001e0304300800d1e42010429c93ef1e6200560c680148083002400786191fe2126c22f8f5b018218040ab800d1e4204e400a818d1e624ee439f8fad046a012c7f584af00ba3b8200ac009001e18647f88f5b0182180475c81a1001a3c8409c81e1107e45e4a1681c31dc1003e0ab91c11eb6003c7f880d7002a0034790853927de3cc40c68eb909460102007c157001239bc239858f069215240398157001d00560ab80091eb639bc3098ff108e6163c1a48549002a01ce20f831c802b055c7ad86131fe2003e034916680133d6c7fb86071eb63fdc004801528722f540074041801a3c8409c81e127de39ec798818d1d71003e0ab800d1e4204e42c788df08ae11a42398fe91fd63fc4256800e80133d6c060800d1e423fdc09c81e1107a20fc4149179008215047f58073277204747988009031a18c475c93d728a23fa2039c015008214e47fb800d1e4215047f5804b865a0034790879d20f2041a020c00d1e423d6c09c80c103c220fc8bc883d1052005473793ef02464d3479880f10012063475c93d71fd210b47e88d8f066a3f9c3bc8f94802b18bc0068fe11fea3d6c7fb800d1e4204e4062800b1fe223bc53c80091e62063475c8a57019e20fc73d804122f212941b7809d1fd24a3c38b827a801b00540068867009602c2006c0f91e1e00347ad804b1fea051c07180b500e6036c77095630fda4eca07cc00d010703047ad404b81c602d4025858b0421012e3ce800d1eb63f440a284031f6205440068f5b00963fdc03480df04e23fc47708eb9010627ba071c00d1eb6012c3038ff6816b00347ad804b1fee181c00a80b51fea054407191c081eb14dc7f440e3816a3fd40068f5b018205442c5879d1fa2051420181e11f6220f406f827122aa038c75c40c181ae02347f840b5801a3d6c0a38571002a01cc0258ff7016a54ec4df8feb08ba14ec5f588c5113a10f420693fc816b219c058d21b212d0056737801501623fac2b1855d018202d4a9d909701f21d7418e879e816b012c7fb800d1eb600547fa860b016a0842071c073070903060be80b18a7201cc00a8ff508ba00347ad814700963fdc305857f118a227421e840d147a4ff47f44015801a3d6c0258ff7002a181c058401582620052058c00d1eb603047f8808d01823fc40a88073001a3d6c05880b50aae3fac79890291dc2388411a80e112ae3fa410b910c816300347ad81bb1dc2032405840c18a72155c7f58073001a3d6c0258ff7055e20f444e942702124fc205ac0b50096003431840b5801a012c317800d1eb6023430080b18a7204c4058801582a200347ad8e6f028a04fc7e880151e1d02c6039800d1eb6012c7fb81e1107a455446d85d30b263cc40dd80b51dc101ce0258ff7018202c403985571fd612dc77080db8376036a039c00d00e6012c31740b180e618040068f5b01823c3c09f84a900963fdc07181bb1dc2032425b8feb0d2e558c7f4883d22aa518400480b081c7030406dc00d033d01ce0608f0f095200347ad804b1fee038c09a80731e62066c07a81011fe2035c25684b327663fac770869701b654ec95390ce82033c3c0469051263e4ecc239953a80e7038c254804b1fee06f408081bb02e63b8412184b327ba43d47f88073026504d6071800d1eb6012c7fb860d0c163fc47fa847321f5038e06084a9001a3d6c0258ff70262038c306860b1fe23fd4239931f026a2c4c77040e3826204ac06084a900963fdc10880e30aae04d47f58ee1095a3fc407082172419038e3ba84a92a7645a47fb8feb0aca12b428e93ab1fe1023606780c91d72023477040c581ae118c02040c1829603e40068f5b00963fdc73790970eba038c7fa921b10ce1dd43cf831d0aba3fac25680c11fe2031410f40e3a12e052c254800d00963fdc73780e31fd612b425b8ff11dc2071c7108f7306e20052071c55727c65a2c20c8694801b069c798804b1fee164c0068ff50c06038c0b381e7026206c45fa8fe70ef635641ee943718a105360c98eb881c7069c798800d1fea012c7fb81af1dc20224071814c831754ec7a9846d217214249fb911a82fb))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc4b74035802a002c300800f1fea003479080091e1e130c7fb8fe10c163d6c075818b250900b6005800f1fea0024787800d005a3c8200ac00f1fea002c00a8ff70c123fc4070860b1eb600347f08f2100123c3c0798137006a011c477882b105e207c0209027007254ec086403988da00e2020c00f1fea003479080091e1e03cc09b8579021900b62bb857925090056005800f002a3fac01681b7237100e611a804302b2007a016c00f1fea0034790853f01c2131c300800f00123c3c0068f21250a4124a9d40158016180400784cf036e46e407084670a11002e0078ff5002a3fac22e80091e1e002c0068f2101e6304200ac00f0012002c06e8011801a3c8400492851e1d002e0078ff5001a3c840048f0f01e604dc02385391fc214fc7f58011021a208c00a93c9275a002c7f84015801a3c840048f0f01e604dc008810d104e233c0078ff500be1602008c00f1fea0034790853f1fd614e400489bf2a75003e0068f2100123c3c09b800f0c0200547ad80c10022078441e883f1052207c9be810b06ca00e2008c00f002a3d6c0608601001a3c840048f0f01e604dc01a804703c2502c41e802d10523fc448286191fee1504a3080111fd500b600780151eb60304300800d1e420024787813708b63fac0f0883d105224149be8539009500560f3800f801a3c840168ff700a23cc400a800f1fe2002478780f3026e01047ad810d250a4a2c40e854122aa20a47f584690f3a3f4453783351fce3e540da8245126a3b82028c0091e1e0034790800f1fe200540168ff700823d6c0d58fe725160ccc01c404181e6035c30693b2805b00540048f0f001a3c84016928b06ce00e63ce8fd0806f3c6c75c402d805a00dc00a800f1fe2003479080091e1e03cc09b80471002116c8e18fea806f003c7f880cd006706dc770402d801e3fc47ad80d7002a003479080091e1e03cc023960108b6117c7f58fe90a9e26fa00ac0091e1e005423780f4802b003c7f8800d1e42002478780f3026e00544ec8539023e20bc3ce923b05fe003479080091e1e04dc0238fd1234a014400080d90482507c1588fe8802b003c7f8800d1e42002478780f3026e3d6c6d4883d107e20a440f8905021614e48d7823a801f003c004819f001e3cc40068f2100123c3c09b80151fce06d40dc8ee11fee164caf6853906d1005623980eb02b6007c0068f2100123c3c09b80150032014c54582cd1cba00047ca8f83131e0ce47704015801a3c840048f0f1fa21c048d2824b01a9003e0169439001e0054992402d801e14e40068f2100123c3c0798137023e20a441e882f10323d6ca1c8473005a3ae47138ee10386295c7fb402da63e00562f58808801f003c01e9142801f003c0d68473235e0a4a007cff7001a3c8400a8feb0a82003a00ac36900123c3c0068f211eb6181c00a808d27c100560048f0f0a6e00469fb8fe8801f3fdc0048f0f001a3c841b48f5b0c0e4a146a181730b5a34d2004c00900ba003479080f7002a003c0168fe8801f00447f8800f0012003479080331fea23bc9de8fe1049a3faa019c62711bd00b600481931d72021400a800d1e4203dc0088ff1001e00cc403883502ca164c7fb802d00223fc4004862103263ae425280eb001e054c0068f21008e04f49de84610a5e3fac23384c3003e0e9414c4033894a00240068f2127ae50ac02c80d11dc2047408f8fb1006606dc7f0403380223fc4004800d1e4211cc00c8245020d00560088ff1001e002400a802d86d23fd200ac82b106e0034790813d002a3b840168fe908c220cc46780111fe214bc01984671fd614fc2be4033905620dc0068f21027a0054770802d1fd211842978037007220bc00480111fe203ac0a98047003e00cc11a9026806f00447f88009001a3c84300862122323fda019c837001205340068f2101ee02141d281650b263fda016c00d1e4203dc0088ff1001211b40c98eb9010a05942c98ff70c42513a00ac0092b8e031c0a6401180663b8406680731e62003479080111fee164c2598cfe802300cc77080cd00e63cc4044802d001e00240068f210c3a237c7f48011002a3ae49eb92791d01004600480331dc21644008941702990046004802d0c3a00cc770800f095212bc2ff8feb03720042019c009036e003479080731e6203dc0048ff70b26064c04f8eb8805b00547fa84631d72034c25184dd0c1e01cc79893f3102222f427984a9001a3c84405882d01ee003c9de8feb0d2e3fa429782ec801f00240c3802d1fd2003c7fa8461001a3c8479880331fee010401b91188083003c7fa80330c063fda019cf31005a3fa40078ff508c20034790813d0a72002401986010a5e15ec00a88c71d7245e40204033801a3c8479880f7001e00b47f48539001200cc7f5803703263ae40428ff508c2003479088ef26ae20ac307917908ce0e949eb4037801e3fd4016852f1fd100ce798802d1fd2003c7fa852f001a003c0168fe9081e3c8407b8ff50a7200240c98eb9094a23bc9a58422801f161c00481871e6200b47f480390a72003479080471cde064c75c84a500663fdc30e8623001e0e947e8803727e604ec7c1880b0e82014412080008067021407b8593278900b629c80090066061c798802d0c4e18747f88ff7013a15547f584ad28462374449810328490276004803308de00b430e800d2471) (ReplayFast.packedGroup 6 0x351412c8101002a2e7c17196231af2084436d86b90da635bc3318d75063218e40a1847b0d21005649483cf01f226d417580148203016c4948b4b180a4184b1188811af2238cb0f831881d71ea436d8259021903261d095970192334c2d88c82819355941d0805b0192342c2d8828e8193559448989290742565c02d80c90202052cb1187030b620bf40888b1916fa32ec50892cd01d5052e08089290742565cb11805b0e06198c0a588b111c6053407588fa829b33144878d86829715cc2e288c10fae16c46604101819217144898929074229ac53382ed188a2cbc43987a904b21b343af866d1a62051c45694af020234b2064d565122624a41d083cf01f20d744da803d0d3224ac2898747002a03240a58a6b14ce34c46228b2f295e051a0a5c63712521d4c2d8811117a62c62064cd810192209455f8c6b15860f5c0a3c259075a1ea436d84eb058e551435c89091222410442e8fcf0fee0e4c1c7828308f6120c243840905d20b9c3f5894a82770544315405d8a2a1d4c02e406580ca552209cc6d71ae904de3a190e8826b16d40c0412f825e559a029d1d500a5037e1b0800a80a704d44ca805b00a600041638d81196e0f64b3a8345226633cc49f90df197a0e74acb80bf019234dcb1e4053826a0b1409b80c90eee26540298d81196e037c1a2836119e6473c1ce903480a704d413982ff132a014c65d85b110e504de1b18196826b265409a86b9058e47546118c6b09de1b6437e89072056586c62595650b4e314a09ad1d518cd048e3ab8dac823f0f74a2a904311c9047631c86dd0f4d04460878c2a81bf0f6440940b7866e000202dc7e500b61dc4b0a86930bd21f3a04cc5cf0039016eb14805b134202dc04c87e5018e043a05bc9a100b658a43f287b3005216acb0a86bd2b1a0cbc34d86d101be01f43b385190b9a02dc5b38c4115fa30f436c949329a656245d88445109e24ea05bc0b71712348c595878f10fe59d205bc3d9093258cc41280b715c5037e3f280c680fb2c8c61b407580fa01d4285405b8fca440406f888b18b658a46af87e512521d840f38b411732081c18496231ace0b1c02d40df91161f943b080df2c4658a43f291010fca50e41d487e5018e043c494807107b2047424c8d5b02222e5208ec3d915ca3ca45984111864a525465340dfac522684b1180df0fca440206fc7e516d2314c62b89291b2e2bfc349869b29a6524c1638445176a0004334823107d2407406f82c2821b587c7e7890882131d9c2e8801c820f1264087410387b23632080c0390e4d03e61ae81732b6503d63ba830081e30dd410783cb058103be370839081d71b6caa240e38b2e0ebc1dd8afc81c305bc78540dd86c20ea41ff8ef481b73bd447383f507f63e7206cc29705d90356100859e81a72ed45db85c3177d034624880208193034460580c901a5034606896231811034e5ff80d100523022068c0d1181a034c4ca8c0a81a7034c0688c0d0bd203245ff40d381a243cc60640d181a6034406a8bb916be302c06c943281a32f840698c0b0e9e0344493885923c22ee4a4e882481a7034c5e540d58db203545ff80c9181624a441280d1058e241caed8bca81ab035449b87f316be4a744458c0a81ab2d7c4458c0b01aa0f5481b8825208e036649380d18db240ac06a83d507b22ee40688bf70efa0d643b38bec81a340ac06a83d9177209ac1ea94c301a2302a06ac6d921be42ec603876717da55945fb9637017e2f5a069c929104a1264ac68bb881a316bc5e540cf82c20a8a064c5b317c1031e2c187b8818b007c10e91f880a3014487e40c19e220c1c7c2403980725994811826904da0bdc6c440bb8a2a243c21d8573115d02d63b6915e816316b42d782ec815716dc2d78070814f0554a7a4099865632ea026c5df0c6100a6014858d0b160afc3f3802903ce1e7447c83e90052079c3ce87e72c4619e4026863122ce163410b88f9039a03bc0cc80ab0cca44fc15b8f8707a502461ff8008805300a4048837706f202643f381e70c6902463f380a70c6a13f481988f907d200a63f384650bce1ba4b1187e70bbe079c31a81ef0a0600a4819821722ce23e40e583e3039a057c0cc811707a60c3c1a04029ac4610cc166866504aa4764058819f033a00a405a809107a6496489f40b5894202a42494029833e067402086e9005200bc98e945905a6578cae140b182e2070c0e2914922820f4c6c140a78cee19e40f4409f84fe3b8a04ec0d901a23b02049c3dd0dbd02363b491fb2175022622580bb28d902162d682f281070f4c56f800880e7521432f405f8a42107202ec7a91fb101663b4964080a70eb44cf4051812e0be2025c0c927c1011e1ee8f7c80870e0484240118ed20042020c69b012500e61f481f2806f0bac1a840258796009201ac7b3022100ce0f3851e805b1ad43c940158eee0d5a008c3dd0679003e04b8236801b089418b400b8eea029c3cf40098012020c007800d00223f84019800f1fea003479080110a7e3fac7f08009019a032c7f88fb10c42130c1a64009801e002c30780391fd600b400a8ee1001618040068f2100123c3c079803500823d6ca32881d232a00da020c00b0c0200b401c8feb08ce4f4a01cc00f1fea0034790853f0023004401ac00f1fea00242998f0e805b0054770800f1fea003479080091e1e12a401680351fd6)) (q (ReplayFast.packedGroup 6 0xc7600a920a863300543584317802a55a2187c01515bd0c3600a952c861700547ae4309802a3aaa183c0151dfd0c0600a94e485fb005495e42fb802a495217cc0151a950bde00a91a885e700545b042e9802a2e42173c01516a90b5600a87e8858700546b642c1802a287215fc01514c50aee00a8c0e856f00545de42b1802a2fea157c01517e10ab600a8c348547005466d429b802a2e0214cc0151aed0a4e00a8d56851f00546274287802a2db2141c01518b109fe00a8d3a84f700545d34271802a34ca137c015180509b600a8b9c84ab00546b9424f802a35ea126c01517b1092600a8c16848b00546314243802a350a120c015196508fe00a8cee847b005467c423b802a31ca11bc0151a9908d600a8c12844b00546bf421f802a33f210ec0151a01082600a8cc6840f00546c54201802a2d6a0fdc01512ed07d600a897283e7005463741ef802a35a20f4c0151ac9078600a8d84839300541e941c5802a2e5a0dec01515d506d600a8ba28357005464041a7802a330a0d1c0151951066e00a8bd0833300545bd4197802a30a20c5c015197d060600a8a1882fb005458b4167802a2cfa0b2c015166d057e00a8b2082b700545a44159802a2c120abc0151ab9054e00a8cb882a30054634414d802a2f920a5c0151a49050e00a8d2e827300546954127802a3422088c0151715043e00a8b2c821b00546214107802a3342080c01514bd00c6018826f05aa0e9c247849105f60082066cee3019a4002071c37501c60f2c91040d18836148c06840e381c60c7c51691c101c60c7c3ad87dd0d9601dc38a8193242d038e1ba83cb1cf9037600a952a81b70054a71408981120c2c86e812b0c5a092412f40c98c5e089c31840b595e2005457b85b715dd020e19d90dd0896178415d407d802a038a033c0150105016e00a8808807b061c2d04015802a019c038803d002a016c4948b390b622c3a033c03d1252016c8d8803f8b4a0c3201ec03d002a016c038832305d9004e23e8481002500f6b11958d007e00f400a80671a72315c03e80151d06359c1d68097017e2fe44818d6080fb0054653801519c60d144ca8d6680cf00fcac68067007a01f42d8801500b60a3c60f8e83051632aa03ec03f2b1a019c00a85b11406281c60f8c79075a051c03e88d480cf005402d8ca318a2355424c89951ab101861f490e7045601840b780bd20b1014e86690de807f00fc02d8322807f016c01f80530b4a2ddc61083cf11ae32c405a8bc920c244cc49f94bb00cd02d612c805b075a23c41ba82050412281465a885b07b21b643e2407d8fb224a419b8209121a002400083cf238d014e2d2803d00b60a3c01f8b7702e2076201fd58d0b4a00fc02d8053195a19b4658828b00cf265465a40538da600fe02d8948807b00f4033803f0b4a00f4033830d007f00fc00a87d91ad500fe4ca8053002a1d845cc80151abe32ac4948b4100b60bfc103803f1ace13bc1638001224640e47c6403f802a24a45a083b705fe357c01f8c5b064a21ca029c929002a190c03e8381016a03244ca8b410cda014a064c7d905c61ea44948015168232ac3f18d670192198c6b1814300e102d629c807d070202d449480150fc61f646b38b4119562e641638259075a0f3c06d8bfd11e20814502886312223de206dc3ad04b20b1c892888111c63de205ac6cd125200543d5957917321dc433981fb121a049c05a40c9858e242c7bc407dab1a005462d8121183d019e01e806700fa00542d3807080fb14e408740678a7216c4087403d8a7224a400a805b0422019c4ca807d0192037401f803d07520c6406d8101167235441928c50820314e402d8211132a16ac18c40dd8a72040429c8929002a016c18c85ab1672355424c80dd2a3a3142064c01500b635641958d6e80fb2654033805b042214e48ea807d019214e402d8b9f0203036c08740c980b6084433686cd0eb214e4494801506325604331841501920404083958d18c9041e00a805b0b56037431d8c508203016cac68c6081bb24a400a805b0b56401a06dc01500b616ac5c940c987561d5c29c805b002a566c49487a905c621b45a58d750c721dac4028d790d72032203ec929002a1e140fd4067932a016c03e80151ab214e403383188193016c4948b4b058e238c33181390df501f602d85390632084403e85ab002a24a459c8499064e314203ec05b0a720c641e7803d0422016c00a85ab1aa9007677a80db01ba0fe42018fa6802b032402d9565051e005400e89131252588c2d8807c81f3559449040c9802a14e40878015003a171c3b380c9221e24ec47192d6819300740648539002a043c07c89292c4616c41a28b2a81f3005429c810f003a588c07c89130b62310207cc0150ece00742e38539221e24ec47192d7021d032629c8015021e244c4949623003a565c06485b11636041c66740c98b6230b200ed565125200543e0959700b6588cad0801d019203e418c85bd07b21f2449d8101168e3f7458e410180b6559400a87c10632588c00e9597068a0402064d56500b6588c00e821112520054acb80c9163a04060838cec819324a402d80c915ce3fb459940c980b60f640838b9b2cce350200ec05b2aca24a448980152b2e30c45808c4918c217443b386b9058e2cd400e4015932a0324489805b18ca1ea402d80c92b2e33c449495651696) (q (ReplayFast.packedGroup 6 0xf740b99681015a050c10f82252a8e017449c40a78b9a17440f49681043d01fe1ee88e50ede0f7449b8c25028501ee71e8299028616c40d3406182e60752027c111009707142d58198805f08d491b81f2804f09141ec824e80330bac15081310f06439c030824706e6075c2b785690172378a003c0f300323d7c1ff8fd704a2001c0018173004e06340aa831b1d7652cc07d8f5f038606ec80280c901aa3c8c52b8293107e0c8c0ba40279e2203cc00c8f5f07fe3f5c12883a9034a0394013807f078e400c3028f230a661eec025853d1dc6070c802402782e6001c07980191ebe0ffc7eb825105fe01ec0138f23037e032402d4027827e042c91d881f107e36a4800847308ce400c29f8ffc80330ccc00c81ad02c500660c381711e22001c1d4802f004e09e4133879d041e03748014007800e05c405e40079ebe0ffc7eb8007014e013a003c0f31ebe0ffc7eb82511cf20ea4017802b073e02cc003807b266e4ab43bb8019061a18142c380ec80331ddc128807b255a162c317822b06bd001e1d4839f01660c3c131802b004e00bc0798f5f07fe3f5c1288e7901f2001c00c815d06fe4ab43bb90af01db1e540ca40078c6a03b4167862f0bce06940038e6281f30ea41cf830d0c0a0ea41cf830d01e63d7c1ff8fd704a239e400c815d1e2e4ab42b591ae817b0c3c1398189035203ec75d404f9e2203cc1d480f9017a0c0c125821b1fae03fc339804e81ff0ea40798171061e03e405e828d034903e60b880b30006071400a85ab022103ce00080f91d7609f407983a91dca3d7c3ce900301fe401407d81af03523c8c799853d027a266c8b28e3a81ff3aec0db80fb81f63b8a07cc0f307523b947af879d20060004001819303123c44799853324922074413915511b203e480281b72a0a3b8a07cc6030b2616e2079c1c11fad03a6018802900b500c60b883e30061039e27784eb035503567ba82271d61034609581d2802b00541d58072818b1ab4ad440c18006002205ec0c1001102b62ef80d52a1d02ae59785b7163102562f894ec81030b6c636400380060ea41d1403d84ba2dda00fc5ab00e5000e00183af003d00d60588070803f02ac0394003845e048401a83a900060fd41f983f1003e00f4ab2808101f223c2040c3d50bbe079c1a7403d803e0b5400082d102e603d401e82cd08ea01b643080e6807b28940bd8f51001a00f2026c5a311d5007e3d7804d0f32289400f404d85a60002001c003075e044a00fc17b0941000e1178121006a0ea400183430f5e1d7404a837502e603d43c586ae80070ebc117803507760ea41a8809506f60df4036817301021d1c39c8521003e083c0688003015202f4807401f8566013423a801f0572598a026c1730b2221840568b3503ce0132056cf391dda03fc07d883b1d82206450790b51edd02060b9950f2afe141c59a80e7000210047b781b90b3901b601a822f06a202543d783bb1e4601b404083130d4902063d7808106221a92040cf1106ea0df41d4906f1f0a0bbc7148f97263a03a4b3182d880db00d411783af012a0ee41d480ad0a421ce43a3859120de3c44107810b01e601b4001881d1e6602040b540ad806a0df41d7822f075201cc0c891931ff202b47af8ee500d2126c80040ad85ba064c75e40958eba0ea4512817b012a3f5c1ff83fd1ebe000400684a7007b420401e801728810256512817b012a05cc1ac859b015a43141789441022e417c23b80c486b317cc0dc80e722cd0d461178121006a0ea41a1c2d50f320256512817b0bbe0252117c3af00fa16dc0394121875e01cc1d78120806b0ebc1dc80350b5e01ca02ec63700b9020e27e8082845b1b84896419793ba24dc1d987232256411201ac03516d1044e0898073032e00a412241978b620432089c0730b6e16d4014821081f3083c051407385da065c2d985ad183e01ccb408c2080e7065c07c85ad183e16cc6108073175a30642ef81632a1e05cc39c81130b3e08bc222411392420d447238c2a81f308b40cb4073832e0d6403980f92d02307a07cc085032d01ce1768c1901f201cc22283511856447c49d91311272065c2d68c1f2aca248421d8113215103e61a880f9185508b62d69565183d01ce60c8073032e08b45b28751065a2bd41a88c2b0dc21da43d18343124217448619307126e19fc48a851505d90d0e0cb9565010a307a07cc5cf01f108b60398351185630643708769032e08b461386b505da1d3c2d6930701f3307c2e880f8845b01cc1a88c2b18321b840cb9617126e1fcc43e8c23259e2bec92382ec80e7065c17685ad183e16cc61080b30ee61d741a88c2b032e1da460c82ed0b5a307c3d7874f0dde1e8cab289210a2a430c49c8663184618dc8b182df06861484039822d01450d763a782ec86a3065c1a887df06b30bb42d98c2086a3065c1a88c1f1c7a25a21abc5a505d90d4612e85dd18410d3e3d7950f2d0205cc39887390a46074c09d8e5f02650d3657f85ad15f90d262db8070868f07bc03885b719550d1607182d486330c6465a8277049d0d0616e879e867b0a640f4833b8b4e069a159c2b3056a02f410180038f5e0d3c001433986021bf206ec53300f902960528b0107760912052c3af01b9005600a80a4866b00548be4333802a1c32197c01507350c9e00a96a4816700540594325802a5712021c0150085) (ReplayFast.packedGroup 6 0x16f40e580c5226e2c7c07ad0cd0f9103167b78eed1e563ce47d790b480f302ac0f6817301ea0fbc06d80f9015607b40b981d105ea0fa43d782c50eba219c10387390b3605e40628079026600ac32c407980f204940a78f870283050401042079efe18aa0c6c0c30dea17cc849957f091628d4862818d0512148c0f9c13303a107b6163810f021307640b340db81b602ac1f7810907d20924830888111c60824b0f821d2d02016602c827083d30cbc10e82590d721ea42428fcf12121bea084c28b01b702ac1f7820101b607a40b3956502ca5a04184817d02be138c08441e98156076408741dba4e2480206dc10f07aa08041f480b5262224e406d804702c207640b3956502ca02b402e882483b316ac0be40db816a0b9436c83a907fa386c08d80d901b616ac19b40d983ce05cc2ef81d124b20682055c3ef07aa036405586d900760fa405a9311126e1fcc0ec81db03c302d41c0807d008e21f40b08825015a00d20ecc3d507de036405586d900760fa405a9311126e1fcc49d88e307021ad442c807d0422011c17e81612ab657c458d40ab858e02aa06cc3ef03b202ac1f781d900060f5406c8001054e0aa41f481e10e9e563c2d985ad05020b7c1728c05068e081410180a283c31c3c48486b517ce4c843a68d270cc641fc69640d987aa1ad407c81af01d60d1c2d780d881d705cc2ef96810b3e0bb4669847901d5076636c83d50076076435a87692401076e98889370fe621620ecc3e90169075eace826e82ff095c0bf41c58b460d120e1c3d90b92065a0e0c2590d7e553a0dfc6b70ed20f6c20092008377066c1b18198805b57040164083810600b2074c0e900590206040802c81c7038c0164029805200b20d7c6f7064d06b6155802c83530cc40164005800a00b20d3c8650059069637b8274832b1bdcaf941919f0200b20c6c6f7217d062637b8416830f1c6c016417f8c7e00b20bac6f7062d05ae37b8ef882bb1bdc7ea41558dee421a0a1c6f7299d04fe12d802c827b1bdc38c41318dee1912095c21700590486a3f802c82274b3c016410bab8600b207fc4a1005903ee336802c81f31bdc16a40f18cca00b2076c7dd005903963f3802c81bb1ba401640d58d9600b2064c677005902f637b901c81770b4c01640b989fa00b2053d0cd262102561f383e52316016a03fc5cf203500be1d5802e80bf000c44840599f960cd2020c6ab00810136247805e805f0f6c7b5402d805a02c4017403183ce0d4a016c095006201fc02c8095014e0134016802f02e6341c62080b925b234c405687890a5902e61d0802d042234c416a85c70012047c0f6407f814e0254016802f1a0e31045c4864f00fd013602680a7aaca0252026c04d012b00b4038404d805a2f8c026802d00ff0e84698404d8f8201fc04a82d507d20134aa18066812b00b4595802f02fe310410c9681199d01fe0168d070f8201fc16a802d005e09940518c410c9e05cc0788b8880ff00b4683802f000600241328c410c9e0f2c5c4407b82e603d203ac3ed128900b601785b300590166001802e805b01ec71e8059005e1d3c0018075005a1ed4493902b00fe5a040b9956502fe02548618c3307b2528c4488cf6812b00bc0018c4d07b22244a518d4880ff00bc001874f0f6a249c815807f012a16b41828d38812b00bc2d690c319c501fe01780030e9e1ed4493905b012e01fca5c80950b5a1d9c62b96430dba0e746b04095805e16b469c407f805e079c2d68b3d006653f462b816111e900b601786c100f601d471e805900fe5594a87817f124247c40168191184e1c245bc407fabfe00ba03ace3d00ea00bcb408fca80eb0a5c71e805900fe079c2ef81730c5e18c4239807502ed01660f380950f5e177cb4081732aca543c398873900b20a5c317874b0c610166017874f0b6e2f3c63f852d00b2309c0ed8b14812b00bc2d6802f0e9e359c5fc852d18ae0254b068b3c812b00bc2968c5700b200cc671407f9ace16ac662407b805e16dc65840618eea125c0ec85132c6100be01780608033178c0f383e9003100beab2802f00c307a40a185ab034d00be0b9807b046a00bc10380611c820a62030c06103c201fc10f8143046e17143b580bb034d01fe19d81e900f608d40178095040d018619d81e900f608d401782070dd654a2017c23700fe171c01787c10c020b54030807b046a029c0f485f307d24012053c33b00ff01ec11a83e9053258e4030c02f046e1d9c03d8235043e1b842e887cb017224ec49c8937116222fc82080bd03e601fc1f480a7097e02bc064829903ce073c030811b205a07a2064c2370ece087c2e8802f0dc21f2c49c88bf00fe41740a140bd80f648dc11a402f80f60f6401740b9844208dc03d8235150208c40f040a780f608d411b868f1f5209ec17581430a2a151c08d822280ff01ec11a8237086a10ec81181e080c3177c030407b80f601fc10383e507ce462c19e407f80f609ac1f180a7046e01fc0f485cd0f821dbc16a83db0f8e401449c85ff1bee253c1108e8f2c9609ea053c23700fe07a42e6807b0ede079c0b8803307c647a4875821f04f60b7c39d86e11cae12141b183db127624e44588df72d120cfc110811b039e02bc25f8435087653840f0407f806201ee0d3807b053216c40a1407b834e01ec11b8207014e07cc03f827b017207a42d581428173)))) (q (q (ReplayFast.packedGroup 6 0x20e0be8061124202440d185cd00fe01cc019819b07b20eb41f4802303320724b338fe50bce06aa011c03303360fa403089210122068c28c85cd05d64b1c2cc929b12fe04b4114823103161b7432b843b0356179c06186f504be008c26b407f806652fc0cd406180660c140cd4033865a1da41ed807f124255940d1808303ce00cc0d585cf00c256e2019c07f1242020c0f383db0ed242ec49d88e3014600cc03982e50172010493884dd2bb1028e03f81a71241020e36c86dd0dc2062c04181aa80ff0f6c04881a300fe05c406082e500e501fe0518091034617340f3832d07b61da40d586e100fe56e2051c09103461734b1e89372082028c0be9061006601ca051c32d0122068c2e6963d01461b6406580bd0331032e196836305c20f6ca5d8e1b023602440f381a30b9a01fc2f38953018305840b8839700e501fe03089210a3224dc49d913103360f6c3b487a5035601fc0148161017a066453e81530cc649340c540bd926e41040cd80bd02fa418403983c1006247f205ec2ed126e410449d88e31272066c1ed87690796526c03982e501720174892927102a6095c9694061927237dc49d88b103360f6c3b4858300c206641708e8f2462088408d80bd035612142f1862d207a159a05ec5830bc243747cf818b05da144c0914061834e160c3ba893b11c624dc03081ab0bc218b426e84fb2a8a4b8c0be91db06025762030c1a705da145c2c1904121a6066c1ed8769090a018403982e5017241842f1872902fa14c41e58ff281730ea41c08003075a00540be80b9017a085433995910572045c1be8320817b066ca5d893712721da417282ed02a618dc3a9805d262e01ee490807b034502e61c0801507b2000c1d488f1040a0854180815305da2d0c474902b11760ca485e818b0ece00e449040ad9fb6042a055c65d01f1029e07381748147039405c85e70c6604fa04ec0f9001102661768127020e336450040918bbe00ae0f3956502c609a401580912d021ebc0b9950f03a6074439887470e720ad410180990146046407e862d013a18ba051d4a1063e036204cc173033a067c14a94f881231ebc05181732a1e1cc43a387390122029c31680990275029e051802b2d020264099809d832a039204cc79911190246318862f08e604ec1f4817704561ffa046c1070ae60a8a045c437097901e603982e319ad01be05d95b680d716d413b405f8006258a02cc14b021a1e3c08840578062019a01ac4fb09fe0b32006c27300ce52fc005c273058e000405e91c500ce0f8c31483a302e243ac39980bd00160034099815d039d001e03380311c7a079c065803500ae001c02190011ebe01641d48ee5012204c47eb405980ce00c402b804300b20a2c0878165016a059c2e682e5200a59ac30c8531200500d603380350e9e017c001809925da249c815872f2b1252ec5d9405f8006017c2d6813680bf1d3c2d683470db255bc01d80b4800f032c033803103ce137431a858d0ae238f4300805700863d7c003805f04020d1c16381e92982179c883957680bf035c02186d9051607d40fd8165016a059c3b385cd11960b94441845b11860d5416481da800f019c0188043075239e47af875d1dca02440038fd706f61e343578155039d015e11d8159056e0ba405340418bc60d4a01ac03500822bf462294af014e2ec2020c00300821c9401a80b513f6249c0f04041808252bc01ac0350bbe543c0b9859f0a460622020cb2f00061ad40758034806301e403583ef07aa1d741f183e9006203e4020805f0eba000c06080570e9e2ec457e806f0015015e00180c10fb6258c02b80d280bf000c5838c4500121d3c06f844080830f8c1f7803107d201e403583d5008231142d98c6480831ad436c800300be1d3c5d88afd058e0232018c3e907c601e403583ef07aa00c4055809d008205cc05690170006017e36c86b523ba1f6c3b38bb280830fbc03583e300f200c4055809d07aa01041a68c2f00be173c3a2405f8db203d2020c03103ce0fa42f380c30dea036c27d84ff00be254c433819d033e203c49280412bf219ac3318143027a0af202fc0c307c602741f486b507aa05b40b780f70d3e4fac0c18489011653340f88711202e017c22240f781ee19ac2238143028103de26e809d0d6a0f548a340db8bce1e5c31640ab80d60fbc03c803107d202ac065c1e70bbe028cb4081730c5e18c4015819502d607ca055c06b07de01e41f183e900e61f4c2d78aff219a1cba04cc5ad18b500c61f183d50062026405f8073088a1b5c35a86f9120e40ac2db90df18890266018956507c6160c3dc834d0d6a02ac163871d0e9e31140388099185902aea2186d9013b06bc622403189ba178c018407980d60fbc1ea807907c60fa40ac80a7056d007e00f828280f30f8c11d406b87de0f5405580db07d201e404e806b049e13bc104406b89ba032c035886100b501ae36c806b0615032e0ad84ef02f9027606586d9013a02d4988893b11c60c2437e40cb8402092483083831101027636c86b90dfa418c483407987de036c07c80ab07d207b42c88173031a501c0928f3900f249640e3809d1d823cac07b917680f30fbc06d80f901560fa40f68173031a501c0928f390b2201e40d88eed1e56032c7df4125963e0a2c89b407981b60fbc05580f907d20f540f68173031a501c197859100f2) (q (ReplayFast.packedGroup 6 0x41c0a4827107b200fc10881e70bce006c483902b2b12437c09380890271006e001847f0d6e179c0f3814904e200ac08687a90036553c01c813912760224ac481268037000c35b85e703ce0f2c0a482710db2095c969814b0186008c00d8127008a058492b819e8037179c0f38089008204e426e801a8073000c35b86d92a9e55b409c814b0dda05a48ed4035805a00ac086801d020e0524138828b021d0076016802b021a0afc080801d021e01f401a8071012208440a383d9002100d6015810d04b21ae416382bf0202121496f82711c7a08440a3809b07ae04e4024814c803b00b400e8009029a09c4a5d893b11c62804001401d895200b400e80710b460264008401d8db600b4015810d0b22121401a801d04e20f64b1b893b06ea0bac015810d0f5254640a5956d071207fca8b8126803b0f2c3d68e3d07da0e6403a837511e21f4496380ab020a533437981b3050a007201ac009005a0f2c1ba88f100560434138809d01de079c070816107d2068486d801c805b02c401683490005008e1f481e70bce008ca7e402ba93a00aa019c73b0e8e08342d0403180d6000a016c003012201aa015c031241d008eabb947b02da008c028402580c600d439e4023845204a412f40158b56000a008c009000600442d882708023000c004824f012207bc2d5827080130e8471e805a8007000c0048209002253dc4904011801200441208003041200542fa8060802b002400882410006082400a814903561714a0380a70f0e40542b982ec802b0024001820901da002400181eb0411004600480031c7a0822007c1730be60e747c4400b87960092004c00300120bb400585b31969002e004800301225b02004c3a11c7a09740428ca2800700240748009297e002c00782ed000602441ed80328007003c1ea8009206e0044005800305da1d3c976892f11c61ad41628946801f003c17640118f8203e405b400f801e16f4005874f001200540328010802b16b400540118012002c00187db297e2f1a007c00b0e9e017a004c00f001201cc00587c1002216f4015801512421d9c2e685d111aa31e400181ad06ba550200ac00f060a0022008c015001e0244039800b0f82004463c88d5000608640cb90f7161e2dd449b87f310fa0bb465288590225004600483e9001e079c039800b019e5302007c07307b2002400789210022168c02d4011801601cc008819700790046016800f124201cc0058023195e437c49b89dd00222dda011c0390011004600485a31946025c18a400f8012004401185bd0b9a171c63d8ca302e655fc17a8523001d008e005800905da1d9c3e3893b108a01cc0cb8023007616cc5bb403b85da002c1758375079654642d988f1195a0814868402380160bb403987670f8e24dc38785b31621004600580732a8e24dc3f98395001601cc3708009007617440cb853904ba2ddc0718b1080130024039800b00222ba40118b77005b09740054023801201cc005801115d200540488b74802b02140054011801201e40398b5d00161d441d9864f07b22484a408765179a00445e481a72aca4a745e38927071a02fc5e040118016193c49081c30b522f042f58bc68013002c3e08023002a00b45e480030b5202740048bc70f5e1e645128011016a01ee0bd80fe805b0054039800b00060f6401682ed0e9e258c2de802b006716b45e3402d8016008c00180e50011005603980150015008e039800b0796004405a801586ba14b2008c07300220f7400582e52b1e0bb2008c00b00e61c940fc80f11799002e019819b00220ea4040807300160f2c03d811f02f9002e01182410066066c00883a9010201cc44188b313f622241ed82e50ed21a2c6fb800b058206040cc81bb039200bc00a8e8f030a101413080bb03be088411c87fd01e200b4ade818b015e06ac36e85c909ce022a040c00b01d10046008808302fa5274005808302fa0044019819b07b61da4039811302a601ec3e38939004a248402e82ec804b098406a80bb053a084c8f2802501021dd416b80f10466042c01681cd038e2aea03dc0230482170c2e3807a8107002c019819b014201cc1d6959d0dba020a050c01100460904832806186ae068a008c199002205f403080158016040c04140118066066c0cc81bb0016008c12083db05820604139960d00e6005401789fb0022077c0ee88890442037413080bb080a56f4056808104721ff40d5845709ce17242848fee8017008c3e0800b013a02e4030c3a300e5002e019819b297624dc82089391bee24ec47180230f8203e436c824107b61da41d480610332002c1708e8f277e05f411082c5078a01cc13095bd24e257c40d5406187960f040be906100e500ce01187c100c203e401994bf07d201cc00a806707b202741398261014612a40618fab1dc60a440508eba8147501c0539000810703c40c54061a97e01cc1ec8033033203ec078815303161b4cb38817d04420fa4085403380460bac120877706ea00cc0be80610b46550c490807305da171c3b383d9075a023c3e388e3127222fc877898d023603c41ad818b00ff0884b3840618046016a019c02300b60f2c3e085a3038a46b40718009017201ca011c03303360fa4041826100c2248404881a303ce01fc03987670046066400a82e307b20304a7e81ab0dc208b449d802911c649c4a468e470315) (ReplayFast.packedGroup 6 0x90c13782550c72007c835824f0dba00040748245018600940528006804b0374037401f8422145400080e9048a005407d82c30ea619240ad80d5017609841e5829c8033002400080e9004e093c00a83e901e24a6c03f8254802b0024108800101d20c3400c8031049e0914013826d04861d5c7f687670a2a309411f8937003e03c40078014803f0024127800104de03c412a86391a5219244ff830702fe056a00dc0090631006600080e90422006c078809703ee007c01280191ec100962d68b928033084400080e9003603c404b81f7003e1d3c186801905c60f64a4089dd0eca24dc6a9963719d5007e004824f048a009c1368255047e0a4c17187570c721d94a9f95b880370004074830d00360074122826f04da0bccab2800904221d5c3b4800101d2009c122954b0525007613b80028037000400cc0fb001235bc1959565068d00160b985f3000900561838d2904a9003600080e8800f075c0ad40018076001cb068019001a00e400d802d007a0f6400e8015007200b41218767217a24ec471800d001203e400086d9000e0a4c00186b70dfa1374036401d87b2024400a827f00061d9c35b92008033006401c801b005a008c00f802d003600e400c8023009600ac0f38039034a0d4c0038025032a01a426e8583018e1dd4016801b0032008c36c800d00aa549419c8fb7120e40aca5d85e5003900960158039034a001c3fc83cb03ce1dd42c1802506a500ae01c802d0036006401180150525008e048851b204a09b43ba820c8033001c01c8009003600b417f80192972008c04880b3048a009c04e8f29025e090a011c007003252e401c801b005a008c14182930e120c1413f4023802a006a00cc0190db200340038039003600b4b06826f01220ac428b81e70eae0bfc17482b705e61c241d582af0e52178c020876509ba0aec044824d2c6e173c24280ef127624fc29488b10fee0db425d89750811006636c800d29760f6c1b193bf127e1fdc20581bf0005003601d80090046024417b8019000e5834006801b005a00ac15b8283050e52ec3b482e10a2e1d5c49c91ff12f61114331815080570034016802b00460244027402b805a00640118091003600ac01780368057006c1d58709005a006400682f3004602441658039080600ac01bc015056100ae36c834b008d008e00c80072c1a003416580390012006c016824f048a09bc136830d0db20bcc1b1802f008e1c241a54019800e583413082c50072002401683e91f56006407c8027014500660168011000e098416283e9255e3eacb06800d003600b400c80230e120ab4723844480470a6c72381b4803300b4048801b060a008a006c02d005600440068939297600e400c82e904de437c04882bb006e0ac405f9637049900660168009000e0b1401583cb00720fa400c80f9004e03cc04e4019800e098416283e91f5600b4008800d12721b64048803f00321d9c17387c2807f024400d802d0032008e00a827e801b238400383cb058a00e400d802d2b22000c01185ab0019008e001901f0035007600e82b0801b0b0c0488156800f002400d802d000e03e404881090012001c00d81af0072003401f94bf004500fe35c82c70db20f64831829f075a096424c8889120e49cc20284092a8a021c0a280d72825008e004801b000e00b401180f8801b00b40038009003606bc07c809103ce003402090cd006f1b64a5d8044801b002400380f90122006c0d786d9005a137430f800d2a8a241c81594bb006e00fc022c2b1122e0aba01fc02d0012006c0d786d901f2024426e9545120e40ac83194bf0506245c147403789ba1b64aa28907205652ec831803707c60fa415b403783ce56bc18282b702e200ac06881d5023253e2006c007001203e400d802d01220422003c039005a00ec006838107b2019c02b8e79006e00fca5d800704dd00fe01c802d007e43340ad403f8702001e0638006806f0f6436c801b005a00dc0228019007e0be485d8091005a43340b34045807200b40ad805304a900fe1ec86d900320be485d893b11c626340ec400d805a00e400d800d007b0914011c091003d003601594bf07c642dc01182df001a1d5c0ad80b5012252ec3b483db2b16059a01dc02d002100e600d80358b62000a011c2872c1a00340de401d8b9e093200dc01b005a044400e8107006a049c01c82110046043400882e307561d9c86183d9127649c47da4023805a006c00e8039012a583401140398222041c01a8127012201c417d86db1c7a09c43b38917127200e402c8e470cc604e201ac035021a02541388039ac1a52fc0879493029900d601a94f704e100d61d586db07b200d410885c92b9a023c49b88e320823ea434195f0806b0f641d585390c0202440f38071090a173c077963702c224e46fb80352a0e053201ac3d90756023c4588769005e48c41c393ee803b00b400d8111029209c436c801d03ce179c01a8127011204e43b28039021e583408683ab05c60f6477e868b02c237dc061809703a20a940a64039a926040c0a694bf021900d6016801d012201c40a48271000601140b082fb0db2245c2e68939117e24ec47187670bce079c01a811b0a8a15c431684dd0f3500d62f381e712a5008e07c801b005a0034087401d8422565c01f8070803700b400e81070036565c038401b806a00b4015810d003a))) (q (ReplayFast.packedGroup 4 0x7340b985910042000cafe80c5063a13840af8027a2e60932005c0010022565c00a85ef01e20be40b985bd000e1644475801d064a3ccc49e87f5004e15c43ce905f08a63f5c005802907fe000cafe8fdf063a13840af824d012608f2014c5bd0c2e3d7c26e81b703660334771809f19fe3c8a013d597002a17bc475801d004e001c0f28604804f565c00a85ef000e23ac00e9003011a000c27095932001008e2d8801e8043000400280d501ba064405d80ad08ea4c7c07881fd25d1007e0868139021e07040a5400b802e002c02d4017800200a2005c0910002002cab283cb02e6005c00f81930241005e08a81170796005c46f858f0f3a0684234873d01520134010400b80460f2c000800b003e07940f1812a80170f2c917800a80470f2c0b980330f3a420200ec2e900460072004c0090689008e0048042803f002403b401d801208ea00cd22105d6420c762835a802b016c000800702e65594951859f0e621ce400a80c91d62061c129820a802b001cb0e83411ee9001e004800101d2005417f80070bca002c00e826f014a056c127824500460964a2a8293110203c412a811d0005001e0188009000203a4127802704860064137801f2a8e08fc0788006803f00040748245002a084449c893700ba410416190610226056a003c0090032) (q (ReplayFast.packedGroup 3 0x3c400788b10272243c083400580020034059801b000e171c008801d003224ec49c8937116237dc820810d02220534830818f2d12043c3448221000a00948848106803341ec0034011806a001a005c001001604d4003400b80b6000407480012b2e002c0338011002a06a4ad58190802b000407d40118016019cacb80210029002e0009597002a17bc003801101e20be400583d5064a24dc820801924360084001802701f611ec0118010804f00440af8027055900660009597002a002c0e585ef0f3a417c014877701f604ac08b801880530004acb80150bde417c008800701e20be400583d5064a24dc82081b90396) (ReplayFast.packedGroup 2 0x1700b6559402d800300d60044093800520ca0004002801b0022002c2c880070012043c00a82bf021a04041ec8019126e4104078964f0726004c00f4007803600440058799003a006449b904100021ebc086814d20c2043c1e58a2500f50016000800d0166006c00385c70022001408683d9011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38216 : (runProg 6 (evenMask 217) (s38216,get4 s38216 0) p38216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h87 h96 h102 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R Z7786 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4480 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1620 32),Z5490,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2454,Z6310,Z2454,Z2454⟩⟩,⟨⟨Z175,Z3594,Z175,Z175⟩,⟨Z1098,Z4614,Z1098,Z1098⟩,⟨(R u53 Z1881 53),(R Z5661 u102 102),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2723 53),Z6618,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3805,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,Z5108,Z1299,Z1299⟩,⟨Z2066,Z5752,Z2066,Z2066⟩,⟨(R (R Z2885 u52 52) u64 64),Z7087,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4258,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨(R Z2268 u60 60),Z5859,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3040 121),Z7526,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4510 u102 102),Z917,Z917⟩,⟨Z1729,(R Z5525 u102 102),Z1729,Z1729⟩,⟨Z2489,Z6390,Z2489,Z2489⟩⟩,⟨⟨Z251,Z3645,Z251,Z251⟩,⟨Z1126,Z4646,Z1126,Z1126⟩,⟨(R u46 Z1938 46),(R Z5679 u102 102),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 Z2744 117),(R Z6688 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z517,Z3861,Z517,Z517⟩,⟨Z1335,Z5146,Z1335,Z1335⟩,⟨(R u121 Z2126 121),(R Z5773 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z7256 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4298,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1496,Z5407,Z1496,Z1496⟩,⟨(R Z2346 u110 110),Z6006,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3105,Z7637,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3471,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4550,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1793,(R Z5547 u106 106),Z1793,Z1793⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6470,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u87 Z323 87),Z3721,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1180 87),Z4690,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2007,(R Z5701 u102 102),Z2007,Z2007⟩,⟨(R u53 Z2761 53),(R Z6873 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3910,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1368,Z5171,Z1368,Z1368⟩,⟨Z2207,Z5798,Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z7423,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4344,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u78 Z1532 78),(R Z5443 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2403,Z6122,Z2403,Z2403⟩,⟨Z3211,Z7675,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4582 u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1833 4),Z5568,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2693 116),Z6534,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u68 Z367 68),Z3756,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R Z5076 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,Z5727,Z2032,Z2032⟩,⟨(R u53 Z2820 53),(R Z7000 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,⟨Z1394,Z5325,Z1394,Z1394⟩,⟨Z2234,Z5828,Z2234,Z2234⟩,⟨(R u121 Z2979 121),Z7461,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4390,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u79 Z1591 79),(R Z5467 u106 106),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2432,Z6210,Z2432,Z2432⟩,⟨Z3298,Z7735,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R Z7807 u64 64),(R u1 Z12 1)⟩,⟨Z885,(R Z4484 u102 102),Z885,Z885⟩,⟨(R (R u32 Z1630 32) u64 64),Z5495,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2459,Z6326,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z186 1),Z3614,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,Z4621,Z1110,Z1110⟩,⟨(R u117 Z1909 117),(R (R Z5665 u102 102) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),Z6634,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,Z3827,Z440,Z440⟩,⟨Z1310,(R Z5127 u102 102),Z1310,Z1310⟩,⟨(R Z2078 u102 102),(R Z5759 u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2895,Z7120,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z680 78),Z4270,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1455,(R Z5378 u106 106),Z1455,Z1455⟩,⟨(R u124 Z2278 124),Z5868,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7545 u64 64),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z948 87),Z4518,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1741,(R Z5530 u102 102),Z1741,Z1741⟩,⟨Z2499,Z6418,Z2499,Z2499⟩⟩,⟨⟨(R u78 Z262 78),Z3677,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1160 87),Z4656,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1977,(R Z5685 u102 102),Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z6767,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z525 79),Z3874,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1339,(R Z5151 u106 106),Z1339,Z1339⟩,⟨(R u46 Z2141 46),(R Z5779 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2929 57),Z7280,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4310,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1500,Z5414,Z1500,Z1500⟩,⟨(R u46 Z2351 46),(R Z6028 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7644,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3489,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4558 u106 106),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1805,Z5552,Z1805,Z1805⟩,⟨Z2585,(R Z6489 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z339 4),Z3727,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),Z4696,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2013,(R Z5708 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2781 117),(R Z6916 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4128,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1375,Z5176,Z1375,Z1375⟩,⟨Z2216,Z5807,Z2216,Z2216⟩,⟨(R u121 Z2945 121),(R Z7433 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4354,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u78 Z1536 78),(R Z5447 u102 102),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2409,Z6142,Z2409,Z2409⟩,⟨(R Z3235 u64 64),(R Z7686 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3563,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4586 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1853 68),Z5575,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6550,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3775,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),Z5082,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2036,Z5732,Z2036,Z2036⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7021 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4166,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1400 32),Z5332,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2238,Z5837,Z2238,Z2238⟩,⟨(R u57 Z3012 57),(R Z7473 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4402,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5473,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u79 Z2437 79),(R Z6232 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3314 u96 96),(R Z7747 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3380,(R Z7826 u64 64),(R u1 Z16 1)⟩,⟨Z899,(R Z4494 u102 102),Z899,Z899⟩,⟨(R u65 Z1689 65),Z5502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2467 46),(R Z6348 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3619,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,Z4626,Z1116,Z1116⟩,⟨(R u117 Z1917 117),(R (R Z5670 u102 102) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6654,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3832,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1316,(R Z5131 u102 102),Z1316,Z1316⟩,⟨(R Z2082 u102 102),(R Z5763 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2901,(R Z7144 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z686 78),(R Z4276 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1470,Z5388,Z1470,Z1470⟩,⟨Z2295,Z5962,Z2295,Z2295⟩,⟨(R u124 (R u116 Z3092 116) 124),(R Z7577 u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z961 87),Z4526,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5535,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2504 u110 110),(R Z6446 u64 64),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3684,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1164 87),Z4670,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1985,(R Z5689 u102 102),Z1985,Z1985⟩,⟨Z2753,(R Z6792 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z538 79),Z3879,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1346,Z5157,Z1346,Z1346⟩,⟨(R u46 Z2148 46),(R Z5785 u106 106),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u121 Z2933 121),(R Z7361 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4322 u102 102),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1505,(R Z5421 u106 106),Z1505,Z1505⟩,⟨(R u46 Z2359 46),Z6062,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4563 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z5559,Z1815,Z1815⟩,⟨Z2613,Z6494,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3735,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1211 87),Z4708,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2024,(R Z5715 u106 106),Z2024,Z2024⟩,⟨(R u117 Z2788 117),(R Z6945 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4136,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1386,Z5181,Z1386,Z1386⟩,⟨Z2221,Z5817,Z2221,Z2221⟩,⟨(R u57 Z2953 57),(R Z7443 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z753 79),Z4368,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u78 Z1546 78),(R Z5452 u102 102),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2418,Z6174,Z2418,Z2418⟩,⟨Z3259,(R Z7696 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z4592,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5583,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2705 116),Z6570,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z387,Z3782,Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z5092 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2045,Z5737,Z2045,Z2045⟩,⟨(R u117 Z2846 117),(R Z7030 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4176,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1422,(R (R Z5353 u102 102) u106 106),Z1422,Z1422⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7480,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z811,Z4416,Z811,Z811⟩,⟨(R u32 Z1607 32),Z5479,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2441,Z6250,Z2441,Z2441⟩,⟨Z3323,(R Z7758 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R Z7841 u64 64),(R u65 Z22 65)⟩,⟨Z913,(R Z4505 u102 102),Z913,Z913⟩,⟨(R u65 Z1700 65),(R Z5521 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6362,Z2485,Z2485⟩⟩,⟨⟨Z225,Z3637,Z225,Z225⟩,⟨Z1122,Z4634,Z1122,Z1122⟩,⟨Z1928,(R Z5674 u102 102),Z1928,Z1928⟩,⟨(R u117 Z2740 117),(R Z6671 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3839,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1326,(R Z5137 u102 102),Z1326,Z1326⟩,⟨(R u57 Z2095 57),(R Z5768 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2905,Z7191,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z695 78),Z4288,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1474,Z5396,Z1474,Z1474⟩,⟨Z2334,Z5986,Z2334,Z2334⟩,⟨(R u124 (R u116 Z3096 116) 124),(R Z7617 u64 64),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3445,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z4538,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1773,(R Z5543 u106 106),Z1773,Z1773⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6458,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3691,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1176 87),Z4680,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1998,(R Z5696 u102 102),Z1998,Z1998⟩,⟨(R u53 Z2757 53),(R Z6847 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3883,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1358,Z5165,Z1358,Z1358⟩,⟨Z2189,Z5792,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R Z7387 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4330 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 Z1513 32),Z5425,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z6098 u64 64),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨Z3206,(R Z7666 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3521,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4572 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z5564,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2648 116),Z6510,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u4 Z353 4),Z3749,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,Z4720,Z1221,Z1221⟩,⟨Z2028,Z5721,Z2028,Z2028⟩,⟨(R u53 Z2808 53),Z6976,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4148,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1390,Z5189,Z1390,Z1390⟩,⟨Z2225,Z5822,Z2225,Z2225⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7450,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4382 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1557 32),Z5462,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2428,Z6190,Z2428,Z2428⟩,⟨(R u124 Z3291 124),Z7707,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3586,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,Z4602,Z1087,Z1087⟩,⟨Z1871,(R Z5655 u102 102),Z1871,Z1871⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6600 u64 64),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5101,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2056,Z5745,Z2056,Z2056⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7052 u64 64),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4184,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u124 Z1430 124),(R Z5359 u102 102),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2253,Z5849,Z2253,Z2253⟩,⟨(R u121 Z3036 121),Z7504,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4472 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1612 32),Z5484,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2445 79),Z6294,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3341,(R Z7775 u64 64),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R Z7790 u64 64),(R u1 Z5 1)⟩,⟨Z859,(R Z4481 u102 102),Z859,Z859⟩,⟨(R u32 Z1623 32),Z5492,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 Z2455 46),Z6314,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3595,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,Z4616,Z1100,Z1100⟩,⟨(R u53 Z1883 53),(R Z5662 u102 102),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2725 53),(R Z6626 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,Z5109,Z1300,Z1300⟩,⟨Z2073,(R Z5753 u106 106),Z2073,Z2073⟩,⟨(R u116 Z2890 116),Z7090,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u79 Z640 79),Z4260,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1449,Z5372,Z1449,Z1449⟩,⟨(R u124 Z2274 124),Z5862,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3041 121),(R Z7530 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u23 23),(R Z4512 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1734,(R Z5526 u102 102),Z1734,Z1734⟩,⟨Z2490,(R Z6398 u64 64),Z2490,Z2490⟩⟩,⟨⟨(R Z253 u14 14),Z3647,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1127,Z4648,Z1127,Z1127⟩,⟨(R u46 Z1939 46),(R Z5680 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2745 117),(R Z6706 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3866,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,(R Z5148 u106 106),Z1336,Z1336⟩,⟨(R u121 Z2128 121),(R Z5775 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),(R Z7264 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4300,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1497,Z5410,Z1497,Z1497⟩,⟨Z2347,Z6010,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7640,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3472,Z88,Z88⟩,⟨(R u68 Z999 68),Z4552,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,(R Z5549 u106 106),Z1796,Z1796⟩,⟨Z2560,Z6471,Z2560,Z2560⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3722,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1181 87),Z4691,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2008,(R Z5703 u102 102),Z2008,Z2008⟩,⟨(R u53 Z2762 53),(R Z6900 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3914,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1369,Z5172,Z1369,Z1369⟩,⟨Z2210,Z5800,Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z7424,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4346,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1533,(R (R Z5444 u102 102) u106 106),Z1533,Z1533⟩,⟨Z2404,Z6126,Z2404,Z2404⟩,⟨(R Z3232 u64 64),(R Z7677 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R Z4583 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z5570,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6538,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3757,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R Z5078 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,Z5728,Z2033,Z2033⟩,⟨(R u117 Z2833 117),(R Z7008 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4158,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),Z5326,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2235,Z5831,Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z7462,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4392,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5469 u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u79 Z2434 79),Z6214,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u124 Z3301 124),Z7736,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,Z7820,(R u1 Z13 1)⟩,⟨Z887,(R Z4486 u102 102),Z887,Z887⟩,⟨(R (R u32 Z1631 32) u64 64),Z5497,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2461,Z6330,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z187 1),Z3615,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1113,Z4622,Z1113,Z1113⟩,⟨(R u117 Z1911 117),(R (R Z5666 u102 102) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),Z6642,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3828,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,(R (R Z5128 u102 102) u106 106),Z1311,Z1311⟩,⟨(R Z2079 u102 102),(R Z5760 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u116 Z2896 116),Z7123,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u78 Z681 78),Z4272,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1461,(R Z5380 u106 106),Z1461,Z1461⟩,⟨(R u124 Z2285 124),Z5871,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z7551 u64 64),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z954 87),Z4520,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5531 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2500,Z6422,Z2500,Z2500⟩⟩,⟨⟨(R u78 Z268 78),Z3680,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1161 87),Z4660,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1979,(R Z5686 u102 102),Z1979,Z1979⟩,⟨(R u117 Z2750 117),Z6781,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3875,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1340,(R Z5153 u106 106),Z1340,Z1340⟩,⟨(R u46 Z2143 46),(R Z5781 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2930 121),(R Z7282 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4312,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1501 32),Z5417,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2353 46),Z6042,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7645,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3491,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4560 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,Z5553,Z1808,Z1808⟩,⟨(R u116 Z2599 116),(R Z6490 u64 64),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u4 Z340 4),Z3729,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),Z4702,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2014,(R Z5709 u106 106),Z2014,Z2014⟩,⟨(R u117 Z2783 117),(R Z6931 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4130,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1378,Z5177,Z1378,Z1378⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨Z2946,Z7434,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z750 79),Z4362,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u78 Z1543 78),(R Z5448 u102 102),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2412,Z6150,Z2412,Z2412⟩,⟨Z3237,Z7688,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4587 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5576,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6558,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3776,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1265 121),Z5086,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2038,Z5733,Z2038,Z2038⟩,⟨(R u117 Z2843 117),Z7024,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z624 u14 14),Z4168,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u32 Z1405 32),Z5333,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2239,Z5839,Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z7474,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z793 79),Z4406,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u87 Z1597 87),Z5474,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2438,Z6234,Z2438,Z2438⟩,⟨Z3317,(R Z7753 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R Z7831 u64 64),(R u1 Z18 1)⟩,⟨Z901,(R Z4496 u102 102),Z901,Z901⟩,⟨(R u65 Z1692 65),Z5504,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2469 46),Z6350,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3620,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1118,Z4628,Z1118,Z1118⟩,⟨(R Z1919 u102 102),(R (R Z5671 u102 102) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2737 117),Z6662,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,⟨Z1317,(R Z5132 u102 102),Z1317,Z1317⟩,⟨Z2083,(R Z5764 u106 106),Z2083,Z2083⟩,⟨(R u116 Z2902 116),Z7146,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u78 Z689 78),Z4278,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1471,Z5390,Z1471,Z1471⟩,⟨(R u46 Z2299 46),Z5966,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7587 u64 64),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3430,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,Z4528,Z967,Z967⟩,⟨(R (R Z1764 u102 102) u106 106),Z5538,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2505,(R Z6448 u64 64),Z2505,Z2505⟩⟩,⟨⟨(R Z303 u15 15),Z3686,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1169 87),Z4672,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1986,(R Z5691 u102 102),Z1986,Z1986⟩,⟨(R u53 Z2754 53),(R Z6805 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z543,Z3880,Z543,Z543⟩,⟨Z1347,Z5158,Z1347,Z1347⟩,⟨(R u46 Z2149 46),(R Z5788 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2934 121),(R Z7369 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4324 u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1507,Z5422,Z1507,Z1507⟩,⟨(R u46 Z2360 46),Z6070,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3158,(R Z7659 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3501,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4564 u106 106),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1816,Z5560,Z1816,Z1816⟩,⟨(R Z2634 u52 52),Z6498,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3738,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1212 87),Z4714,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2025,(R Z5716 u106 106),Z2025,Z2025⟩,⟨(R Z2805 u102 102),(R Z6958 u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4142 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1387,Z5182,Z1387,Z1387⟩,⟨Z2222,Z5818,Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z7444,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4374 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1548 u96 96),(R Z5453 u102 102),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2423 u15 15),Z6178,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3260,Z7698,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,Z4596,Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z5586,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 (R u116 Z2706 116) 124),Z6578,(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3783,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z5095,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z5739,Z2052,Z2052⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7035 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4181,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1423,(R Z5354 u102 102),Z1423,Z1423⟩,⟨Z2243,Z5845,Z2243,Z2243⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7482 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1608 32),Z5480,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u79 Z2442 79),Z6254,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3331,Z7760,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R Z7847 u64 64),(R u65 Z23 65)⟩,⟨Z914,(R Z4506 u102 102),Z914,Z914⟩,⟨(R u65 Z1703 65),(R (R Z5522 u102 102) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2486,Z6364,Z2486,Z2486⟩⟩,⟨⟨Z228,Z3641,Z228,Z228⟩,⟨Z1123,Z4636,Z1123,Z1123⟩,⟨(R u46 Z1935 46),(R Z5675 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2741 117),(R Z6672 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3840,Z493,Z493⟩,⟨Z1328,(R Z5138 u106 106),Z1328,Z1328⟩,⟨(R u121 Z2121 121),(R Z5769 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2909,(R Z7201 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z699 78),Z4290,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1476,Z5399,Z1476,Z1476⟩,⟨(R Z2342 u110 110),Z5990,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3097 124),(R Z7622 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3446,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z4540,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,(R Z5544 u106 106),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6462,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u79 Z316 79),Z3692,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u87 Z1177 87),Z4686,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2001,(R Z5697 u102 102),Z2001,Z2001⟩,⟨(R u53 Z2758 53),(R Z6855 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3884,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1361,Z5166,Z1361,Z1361⟩,⟨Z2194,Z5794,Z2194,Z2194⟩,⟨(R u121 Z2938 121),Z7399,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4336,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1515 32),Z5427,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z6100 u64 64),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R Z3207 u110 110),Z7670,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3527,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R Z4574 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1825 4),Z5565,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2649 116),Z6514,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3750,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1224,Z4730,Z1224,Z1224⟩,⟨Z2029,Z5723,Z2029,Z2029⟩,⟨(R u53 Z2809 53),Z6979,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4150 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1391,Z5192,Z1391,Z1391⟩,⟨Z2228,Z5824,Z2228,Z2228⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7452 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z758,(R Z4384 u106 106),Z758,Z758⟩,⟨(R u32 Z1560 32),Z5463,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2429,Z6194,Z2429,Z2429⟩,⟨Z3292,Z7718,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3589,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1088,Z4604,Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R Z5656 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2715 116),Z6602,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5103 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2061,Z5746,Z2061,Z2061⟩,⟨(R (R Z2881 u52 52) u64 64),Z7071,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4186,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u124 Z1435 124),(R Z5361 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2264,Z5852,Z2264,Z2264⟩,⟨(R u121 Z3037 121),(R Z7511 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4474 u102 102) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1614 32),Z5486,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u79 Z2446 79),Z6298,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3351,Z7777,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z7795 u64 64),(R u1 Z9 1)⟩,⟨Z864,(R Z4482 u102 102),Z864,Z864⟩,⟨(R (R u32 Z1628 32) u64 64),Z5493,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u46 Z2456 46),Z6318,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3596,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,Z4618,Z1103,Z1103⟩,⟨(R u53 Z1885 53),(R (R Z5663 u102 102) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2726 53),(R Z6628 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3823,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,Z5113,Z1302,Z1302⟩,⟨Z2076,(R Z5754 u106 106),Z2076,Z2076⟩,⟨(R u116 Z2891 116),Z7112,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4266 u102 102),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1450,(R Z5374 u106 106),Z1450,Z1450⟩,⟨Z2275,Z5864,Z2275,Z2275⟩,⟨(R u124 (R u116 Z3083 116) 124),(R Z7538 u64 64),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z4514 u106 106),Z941,Z941⟩,⟨Z1735,(R Z5527 u102 102),Z1735,Z1735⟩,⟨Z2497,(R Z6400 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R Z254 u14 14),Z3651,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1128,Z4650,Z1128,Z1128⟩,⟨(R u46 Z1942 46),(R Z5681 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2747 117),(R Z6708 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z520 79),Z3868,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1337,(R Z5149 u106 106),Z1337,Z1337⟩,⟨(R Z2131 u106 106),(R Z5777 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),Z7275,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4306,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1498,Z5411,Z1498,Z1498⟩,⟨(R u46 Z2349 46),Z6018,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3475,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4554 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,(R Z5550 u106 106),Z1802,Z1802⟩,⟨(R Z2581 u52 52),Z6474,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z334,Z3725,Z334,Z334⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨Z2010,(R Z5704 u102 102),Z2010,Z2010⟩,⟨(R u53 Z2763 53),Z6910,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3935 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1372,Z5173,Z1372,Z1372⟩,⟨Z2212,Z5801,Z2212,Z2212⟩,⟨(R u121 Z2943 121),Z7425,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4350,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u78 Z1534 78),(R Z5445 u102 102),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2406,Z6130,Z2406,Z2406⟩,⟨(R Z3233 u64 64),Z7679,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3547,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4584 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z5571,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6542,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3762,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z5080,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2034,Z5730,Z2034,Z2034⟩,⟨(R u117 Z2834 117),Z7010,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4160,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1396,(R Z5328 u102 102),Z1396,Z1396⟩,⟨Z2236,Z5833,Z2236,Z2236⟩,⟨(R u57 Z3010 57),(R Z7467 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4396,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u87 Z1594 87),(R Z5471 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2435,Z6222,Z2435,Z2435⟩,⟨(R u124 Z3302 124),Z7738,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,(R Z7822 u64 64),(R u1 Z14 1)⟩,⟨Z888,(R Z4488 u102 102),Z888,Z888⟩,⟨Z1659,Z5498,Z1659,Z1659⟩,⟨Z2463,Z6338,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z202 65),Z3616,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1114,Z4623,Z1114,Z1114⟩,⟨(R u117 Z1913 117),(R (R Z5667 u102 102) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2734 53),(R Z6650 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3829,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1313,(R Z5129 u102 102),Z1313,Z1313⟩,⟨(R Z2080 u102 102),(R Z5761 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u116 Z2897 116),Z7132,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4274 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1464,(R Z5381 u106 106),Z1464,Z1464⟩,⟨(R u124 Z2287 124),Z5954,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3088 124),(R Z7556 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z956 87),Z4522,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1761 u102 102),(R Z5532 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2502 u110 110),Z6426,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R Z277 u102 102),Z3682,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1162 87),Z4666,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1982,(R Z5687 u102 102),Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z6785,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z531 79),Z3876,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1341,(R Z5155 u106 106),Z1341,Z1341⟩,⟨Z2145,(R Z5782 u106 106),Z2145,Z2145⟩,⟨(R u121 Z2931 121),(R Z7342 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4314,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1502 32),(R Z5419 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2354 46),Z6054,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7646,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3493,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4561 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,Z5555,Z1813,Z1813⟩,⟨(R u116 Z2602 116),(R Z6491 u64 64),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3730,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1205 u23 23),Z4704,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2016,(R Z5710 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2784 117),Z6934,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4132,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨Z2219,Z5812,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7435,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z751 79),Z4364,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1544,(R Z5449 u102 102),Z1544,Z1544⟩,⟨Z2413,(R Z6166 u64 64),Z2413,Z2413⟩,⟨Z3247,Z7691,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3568,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4588 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1857 68),Z5579,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6566 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3778,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z5087,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2040,Z5734,Z2040,Z2040⟩,⟨(R u117 Z2844 117),(R Z7026 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4170,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1406 32),Z5338,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2240,Z5841,Z2240,Z2240⟩,⟨(R u57 Z3014 57),Z7476,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4408,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u79 Z1598 79),Z5475,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2439,Z6238,Z2439,Z2439⟩,⟨Z3318,Z7754,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z7834,(R u65 Z20 65)⟩,⟨Z908,(R Z4498 u102 102),Z908,Z908⟩,⟨(R u65 Z1694 65),Z5505,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6354,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3633,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1119,Z4630,Z1119,Z1119⟩,⟨Z1925,(R Z5672 u102 102),Z1925,Z1925⟩,⟨(R u117 Z2738 117),(R Z6669 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3835,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R Z5134 u102 102),Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R Z5766 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2903 116),(R Z7151 u64 64),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u78 Z690 78),Z4280,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1472,Z5393,Z1472,Z1472⟩,⟨Z2321,Z5970,Z2321,Z2321⟩,⟨(R u124 Z3094 124),(R Z7596 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3441,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z4530,Z970,Z970⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R Z2506 u110 110),Z6450,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3689,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1172 87),Z4674,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1988,(R Z5692 u102 102),Z1988,Z1988⟩,⟨(R u53 Z2755 53),Z6823,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z546,Z3881,Z546,Z546⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2151,Z5789,Z2151,Z2151⟩,⟨(R u121 Z2935 121),Z7371,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4326,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1509,Z5423,Z1509,Z1509⟩,⟨(R u46 Z2362 46),Z6074,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3180 u64 64),Z7661,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3503,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4566 u106 106),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1817,Z5561,Z1817,Z1817⟩,⟨(R Z2635 u52 52),Z6502,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z351 4),Z3739,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1215 87),Z4716,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2026,Z5717,Z2026,Z2026⟩,⟨Z2806,(R Z6970 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),(R Z4144 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1388,Z5185,Z1388,Z1388⟩,⟨Z2223,Z5819,Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z7447,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4376 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨(R Z2424 u15 15),Z6182,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3261,Z7699,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3581,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1079,Z4598,Z1079,Z1079⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5653 u102 102) u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z6597 u64 64),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3784,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5096,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2053,Z5742,Z2053,Z2053⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7038,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4182,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1424 124),(R Z5355 u102 102),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2246,Z5846,Z2246,Z2246⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7487 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u1 Z823 1),Z4420,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1609 32),Z5481,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u79 Z2443 79),Z6262,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3337,(R Z7762 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,(R Z4507 u102 102),Z915,Z915⟩,⟨Z1706,(R Z5523 u102 102),Z1706,Z1706⟩,⟨Z2487,Z6370,Z2487,Z2487⟩⟩,⟨⟨(R Z249 u14 14),Z3642,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1124,Z4642,Z1124,Z1124⟩,⟨Z1936,(R Z5676 u102 102),Z1936,Z1936⟩,⟨(R u117 Z2742 117),Z6678,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3841,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1330,Z5141,Z1330,Z1330⟩,⟨(R u121 Z2123 121),(R Z5770 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7232,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4294,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1487,Z5401,Z1487,Z1487⟩,⟨(R Z2344 u110 110),Z5998,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 (R u116 Z3098 116) 124),Z7633,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3469,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4546,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,(R Z5545 u106 106),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6466,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3696,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1178 87),Z4688,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2002,(R Z5698 u102 102),Z2002,Z2002⟩,⟨(R u53 Z2759 53),(R Z6862 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3885,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1363,Z5168,Z1363,Z1363⟩,⟨Z2196,Z5795,Z2196,Z2196⟩,⟨(R u121 Z2939 121),Z7400,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4338,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1518,Z5429,Z1518,Z1518⟩,⟨Z2401,Z6110,Z2401,Z2401⟩,⟨(R Z3208 u110 110),(R Z7672 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3528,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R Z4576 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1827 4),Z5566,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,(R Z6530 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z365 68),Z3753,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),Z4732,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2030,Z5724,Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4152 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1392,(R Z5315 u102 102),Z1392,Z1392⟩,⟨Z2230,Z5826,Z2230,Z2230⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7455,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u32 Z777 32),Z4386,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1566,(R Z5465 u106 106),Z1566,Z1566⟩,⟨Z2430,Z6202,Z2430,Z2430⟩,⟨(R u124 Z3295 124),Z7720,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3591,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,Z4606,Z1090,Z1090⟩,⟨(R u53 Z1877 53),(R Z5657 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2721 53),Z6606,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R Z5105 u106 106),Z1282,Z1282⟩,⟨Z2064,Z5748,Z2064,Z2064⟩,⟨(R Z2883 u64 64),Z7083,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4188,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u124 Z1436 124),(R Z5362 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2266 u60 60),Z5856,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3038 121),Z7514,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4476 u102 102) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1617 32),Z5487,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u79 Z2447 79),Z6302,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3352,(R Z7781 u64 64),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3372,Z7803,(R u1 Z11 1)⟩,⟨Z882,(R Z4483 u102 102),Z882,Z882⟩,⟨(R (R u32 Z1629 32) u64 64),Z5494,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u46 Z2458 46),Z6322,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u1 Z182 1),Z3613,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1105,Z4620,Z1105,Z1105⟩,⟨(R u53 Z1887 53),(R (R Z5664 u102 102) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2728 53),Z6630,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z436,Z3826,Z436,Z436⟩,⟨Z1305,Z5114,Z1305,Z1305⟩,⟨(R Z2077 u102 102),(R Z5757 u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2893,(R Z7117 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z679 78),(R Z4268 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1452,(R Z5375 u106 106),Z1452,Z1452⟩,⟨(R u124 Z2276 124),Z5865,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3084 124),Z7541,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u23 23),(R Z4516 u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1736,(R Z5528 u102 102),Z1736,Z1736⟩,⟨Z2498,Z6410,Z2498,Z2498⟩⟩,⟨⟨Z257,Z3675,Z257,Z257⟩,⟨(R u87 Z1157 87),Z4652,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1947,(R Z5683 u102 102),Z1947,Z1947⟩,⟨(R u117 Z2748 117),(R Z6730 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z522,Z3873,Z522,Z522⟩,⟨Z1338,(R Z5150 u106 106),Z1338,Z1338⟩,⟨Z2138,(R Z5778 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2928 57),(R Z7277 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4308,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1499,Z5413,Z1499,Z1499⟩,⟨(R u46 Z2350 46),(R Z6026 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7643,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3488,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4556 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,Z5551,Z1803,Z1803⟩,⟨(R Z2582 u52 52),Z6482,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u4 Z335 4),Z3726,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),Z4694,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2012,(R Z5707 u102 102),Z2012,Z2012⟩,⟨(R u117 Z2780 117),Z6914,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4126,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1373,Z5174,Z1373,Z1373⟩,⟨Z2215,Z5806,Z2215,Z2215⟩,⟨(R u121 Z2944 121),Z7428,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4352,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1535,(R Z5446 u102 102),Z1535,Z1535⟩,⟨Z2407,Z6138,Z2407,Z2407⟩,⟨(R Z3234 u64 64),(R Z7681 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3550,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z4585 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z5573,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2699 116),Z6546,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u68 Z373 68),Z3763,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),Z5081,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2035,Z5731,Z2035,Z2035⟩,⟨(R u117 Z2835 117),(R Z7015 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4164,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),(R Z5330 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2237,Z5834,Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z7468,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4398,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u79 Z1595 79),(R Z5472 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2436 79),(R Z6230 u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u124 Z3307 124),(R Z7740 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z7824,(R u1 Z15 1)⟩,⟨Z895,(R Z4490 u102 102),Z895,Z895⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2465 46),(R Z6346 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3617,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1115,Z4624,Z1115,Z1115⟩,⟨(R u117 Z1914 117),(R (R Z5668 u102 102) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),(R Z6652 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,Z3830,Z464,Z464⟩,⟨Z1315,(R Z5130 u102 102),Z1315,Z1315⟩,⟨Z2081,(R Z5762 u106 106),Z2081,Z2081⟩,⟨Z2899,(R Z7136 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z684 78),(R Z4275 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1469,Z5382,Z1469,Z1469⟩,⟨(R Z2290 u106 106),Z5958,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u116 Z3089 116) 124),Z7572,(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z4524,Z958,Z958⟩,⟨(R Z1762 u106 106),Z5534,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2503 u110 110),Z6430,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z281,Z3683,Z281,Z281⟩,⟨(R u87 Z1163 87),Z4668,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1984,(R Z5688 u102 102),Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z6787,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3877,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1344,(R Z5156 u106 106),Z1344,Z1344⟩,⟨(R u46 Z2147 46),(R Z5784 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2932 121),(R Z7352 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4316,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1504 32),Z5420,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2356 46),Z6058,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7647,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4562 u106 106),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨Z2611,(R Z6492 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z345 4),Z3732,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1209 87),Z4706,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2021,(R Z5713 u106 106),Z2021,Z2021⟩,⟨(R u117 Z2786 117),Z6940,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4134,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1384,Z5179,Z1384,Z1384⟩,⟨Z2220,Z5816,Z2220,Z2220⟩,⟨(R u57 Z2952 57),Z7438,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4366,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u78 Z1545 78),(R Z5450 u102 102),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2415,(R Z6168 u64 64),Z2415,Z2415⟩,⟨Z3258,Z7692,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3570,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z4590,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z5582,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2704 116),(R Z6568 u64 64),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z384,Z3780,Z384,Z384⟩,⟨(R u121 Z1270 121),(R Z5090 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,Z5736,Z2044,Z2044⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7028,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4174,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1418 u60 60),Z5339,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2241,Z5842,Z2241,Z2241⟩,⟨(R u57 Z3015 57),(R Z7478 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4414,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5476,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u79 Z2440 79),Z6246,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3319,Z7756,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7836 u64 64),(R u65 Z21 65)⟩,⟨Z911,(R Z4500 u102 102),Z911,Z911⟩,⟨(R u65 Z1698 65),Z5508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),Z6358,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3635,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1121,Z4632,Z1121,Z1121⟩,⟨(R u46 Z1926 46),(R Z5673 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2739 117),(R Z6670 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3837,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1325,(R Z5136 u102 102),Z1325,Z1325⟩,⟨(R u57 Z2089 57),(R Z5767 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2904 116),(R Z7162 u64 64),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u78 Z692 78),Z4286,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,Z5395,Z1473,Z1473⟩,⟨Z2332,Z5982,Z2332,Z2332⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7604 u64 64),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3443,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z4536,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1771,(R Z5542 u106 106),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6454,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3690,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1175 87),Z4678,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,(R Z5694 u102 102),Z1995,Z1995⟩,⟨(R u53 Z2756 53),(R Z6828 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3882,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1355,Z5163,Z1355,Z1355⟩,⟨(R u46 Z2154 46),Z5790,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2936 121),Z7385,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4328,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 Z1511 32),Z5424,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2365 46),Z6078,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3205 u110 110),Z7664,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3505,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1023,(R Z4570 u106 106),Z1023,Z1023⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨Z2639,Z6506,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z352 4),Z3741,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1218 87),Z4718,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2027,Z5718,Z2027,Z2027⟩,⟨(R u53 Z2807 53),Z6972,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4146,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨Z2224,Z5821,Z2224,Z2224⟩,⟨(R u57 Z2956 57),Z7448,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4380,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1554 32),Z5458,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2425 u15 15),Z6186,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3263,(R Z7704 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3585,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1084,Z4600,Z1084,Z1084⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5654 u102 102),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z6598 u64 64),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5100,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2055,Z5743,Z2055,Z2055⟩,⟨Z2859,Z7042,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),Z4183,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 Z1429 124),(R Z5356 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2247,Z5848,Z2247,Z2247⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7502,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4470 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1611 32),Z5482,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2444,(R Z6292 u64 64),Z2444,Z2444⟩,⟨Z3339,(R Z7767 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,(R Z4508 u102 102),Z916,Z916⟩,⟨Z1712,(R Z5524 u102 102),Z1712,Z1712⟩,⟨Z2488,Z6382,Z2488,Z2488⟩⟩,⟨⟨(R Z250 u14 14),Z3644,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1125,Z4644,Z1125,Z1125⟩,⟨Z1937,(R Z5678 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2743 117),(R Z6686 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3854,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1331,Z5142,Z1331,Z1331⟩,⟨(R u121 Z2125 121),(R Z5772 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),(R Z7237 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4296,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1495,Z5402,Z1495,Z1495⟩,⟨(R Z2345 u110 110),Z6002,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3101 124),Z7634,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3470,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4548,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R Z5546 u106 106),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6469,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u79 Z322 79),Z3719,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1179 87),Z4689,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2003,(R Z5700 u102 102),Z2003,Z2003⟩,⟨(R u53 Z2760 53),(R Z6868 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3886,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1364,Z5170,Z1364,Z1364⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R u121 Z2940 121),(R Z7410 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4340,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1531,Z5430,Z1531,Z1531⟩,⟨Z2402,Z6114,Z2402,Z2402⟩,⟨(R Z3209 u110 110),Z7673,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3530,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1044 u23 23),(R Z4581 u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u4 Z1831 4),Z5567,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,(R Z6532 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z366 68),Z3754,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z5074,Z1235,Z1235⟩,⟨Z2031,Z5725,Z2031,Z2031⟩,⟨(R u53 Z2818 53),(R Z6991 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z595,Z4154,Z595,Z595⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨Z2233,Z5827,Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R Z7460 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u32 Z778 32),Z4388,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u87 Z1590 87),(R Z5466 u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u79 Z2431 79),Z6206,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u124 Z3296 124),(R Z7722 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3593,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,Z4608,Z1093,Z1093⟩,⟨(R u53 Z1879 53),(R Z5659 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),Z6610,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5107,Z1288,Z1288⟩,⟨Z2065,Z5749,Z2065,Z2065⟩,⟨(R (R Z2884 u52 52) u64 64),Z7084,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u79 Z638 79),Z4254,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1441 u96 96),Z5366,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2267 u60 60),Z5858,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3039 121),(R Z7521 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4478 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1618 32),Z5488,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2448,Z6306,Z2448,Z2448⟩,⟨Z3353,Z7784,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38216 ok38216)
