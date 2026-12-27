import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s31134 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 1144037459110920250) (lf 3154485291) (lf 3154485291)) (node (lf 121510599237781) (lf 1022431477910601798) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911023) (lf 990874387568001046) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646737) (lf 1008918475643289676) (lf 1646737) (lf 1646737)) (node (lf 135252212596886) (lf 136353669906516) (lf 135252212596886) (lf 135252212596886)) (node (lf 9150593986187843240136) (lf 76969572433932) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16577781975) (lf 7674737332057157451802) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 16644087928) (lf 12013756563) (lf 12013756563)) (node (lf 1035945575462789254) (lf 78071969857550) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15101321425) (lf 122055320403982) (lf 15101321425) (lf 15101321425)) (node (lf 3162383) (lf 8560036937906308562980) (lf 3162383) (lf 3162383))) (node (node (lf 1288063580436119574) (lf 126455514972206) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 12322920481182758551622) (lf 124809065988128) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 136904835915945) (lf 738671706910261268) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227973) (lf 990910671452045360) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 8412670172889455689804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104419557713788998) (lf 124809469689944) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974947) (lf 8117450180428713984022) (lf 974947) (lf 974947))) (node (node (lf 13624369291) (lf 1089614) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124557991190806554) (lf 125358956118106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066907) (lf 7969876222341210996748) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712016089) (lf 122056796831776) (lf 16712016089) (lf 16712016089))) (node (node (lf 118209782161559) (lf 12214255660) (lf 118209782161559) (lf 118209782161559)) (node (lf 15638012103) (lf 1022425976996937748) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280612) (lf 1044913185855242254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326241) (lf 7674737337554715590692) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 1117009263874179124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192721) (lf 124805710217254) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007727) (lf 990873288056487956) (lf 1007727) (lf 1007727)) (node (lf 3293521) (lf 122059078811704) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1351813) (lf 125353251864620) (lf 1351813) (lf 1351813)) (node (lf 11215841098488869093392) (lf 126457528238156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068487) (lf 6051198665889813790732) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 84666153697306) (lf 2056403) (lf 2056403))) (node (node (lf 96216999387275) (lf 1008926169741606919) (lf 96216999387275) (lf 96216999387275)) (node (lf 14161600707) (lf 139653278580836) (lf 14161600707) (lf 14161600707)) (node (lf 15101305051) (lf 666610814337318926) (lf 15101305051) (lf 15101305051)) (node (lf 1148555360443678942) (lf 107756703383584) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5972959257) (lf 15435874348) (lf 5972959257) (lf 5972959257)) (node (lf 13758980235) (lf 1022431474689376278) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798918) (lf 7969885230639977381902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359023) (lf 1044926379994841126) (lf 3359023) (lf 3359023))) (node (node (lf 88858040197222780681601030) (lf 16107044916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 114357464334384) (lf 1728595) (lf 1728595)) (node (lf 1859787) (lf 693636810148102166) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 122059749982270) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335889) (lf 918834388467810358) (lf 335889) (lf 335889)) (node (lf 11363716797751741530132) (lf 16643981390) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103971162662587912732344344) (lf 693631311650439180) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 882790193923751962) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731956877) (lf 1035953267681312868) (lf 9731956877) (lf 9731956877)) (node (lf 7822338331541218279556) (lf 124803965501452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139653010940118) (lf 8559964868217642598414) (lf 139653010940118) (lf 139653010940118)) (node (lf 3482023) (lf 990899676335603744) (lf 3482023) (lf 3482023))) (node (node (lf 1810587) (lf 918829986730311726) (lf 1810587) (lf 1810587)) (node (lf 121510062301381) (lf 1022435873004388378) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642343) (lf 8117243013746342936596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 114354578505776) (lf 3506487) (lf 3506487))) (node (node (lf 1384489) (lf 9150620988537844842550) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 114355853721662) (lf 14698569875) (lf 14698569875)) (node (lf 131957302001868) (lf 122055857274902) (lf 131957302001868) (lf 131957302001868)) (node (lf 3424613) (lf 8117504250012521594950) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 11745452195) (lf 15435874362) (lf 11745452195) (lf 11745452195)) (node (lf 121510330671253) (lf 138003609075782) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129454063665) (lf 936831191234314262) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7379454317793767374980) (lf 1026932871938015239) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339772813353) (lf 8486529212276024311894) (lf 31339772813353) (lf 31339772813353)) (node (lf 9150593986187843141784) (lf 990868890009862156) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 999913476820959258) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (node (lf 5436416071) (lf 1022435872199081998) (lf 5436416071) (lf 5436416071)) (node (lf 15101272273) (lf 738668408375377934) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 990882084149395492) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 1008906378532012084) (lf 6509830161) (lf 6509830161)) (node (lf 1712209) (lf 127558583386144) (lf 1712209) (lf 1712209)) (node (lf 136904835899593) (lf 81368021598228) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211591) (lf 1044956066809086000) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 9150548943038434689100) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110882003) (lf 138003609256028) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 7969885235038023893014) (lf 811059) (lf 811059))) (node (node (lf 9887797105876965343236) (lf 1008922871206674439) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228341807) (lf 139652607492186) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 999907978323214348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007675) (lf 891803990382395424) (lf 1007675) (lf 1007675))) (node (node (lf 7896026202252887867526) (lf 112155421147180) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14564335817) (lf 124809469132820) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644037) (lf 990869989521555470) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227941) (lf 8117504231320823922724) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 1080987063388209204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 132505178579145) (lf 1022425978204897318) (lf 132505178579145) (lf 132505178579145)) (node (lf 811051) (lf 999907978860085268) (lf 811051) (lf 811051)) (node (lf 3473749) (lf 122059749982264) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 1089580) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 675616912067182604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 972862187813208090) (lf 1728691) (lf 1728691))) (node (node (lf 95667109314694) (lf 14630821978) (lf 95667109314694) (lf 95667109314694)) (node (lf 55530505183301) (lf 136355548954736) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890928845) (lf 5682272792713718054926) (lf 123709890928845) (lf 123709890928845)) (node (lf 2089201) (lf 14898626592) (lf 2089201) (lf 2089201))) (node (node (lf 14563877013) (lf 95661404356654) (lf 14563877013) (lf 14563877013)) (node (lf 51132458688525) (lf 124809469149206) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805324288199) (lf 8117504219226196017166) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522863) (lf 122056931262502) (lf 3522863) (lf 3522863))) (node (node (lf 100616656707747) (lf 12214288438) (lf 100616656707747) (lf 100616656707747)) (node (lf 6107619411) (lf 16846143536) (lf 6107619411) (lf 6107619411)) (node (lf 1663147) (lf 8117261029244364079126) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 1044953867785797694) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598057) (lf 112159112134714) (lf 598057) (lf 598057)) (node (lf 34638441930775) (lf 8412724220483030745172) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509781) (lf 738667307118886924) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800679) (lf 1044919782925008922) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 15301910628) (lf 1204243) (lf 1204243)) (node (lf 8412670172896167501956) (lf 1022435872064864268) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332555800609) (lf 693632412101591054) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 122059078811680) (lf 3178761) (lf 3178761))) (node (node (lf 1810573) (lf 1035923578652573742) (lf 1810573) (lf 1810573)) (node (lf 121510062301325) (lf 1044959918455324698) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642341) (lf 999883789603913748) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 127550328651824) (lf 3227961) (lf 3227961))) (node (node (lf 7046766631) (lf 139650191573046) (lf 7046766631) (lf 7046766631)) (node (lf 51133264076869) (lf 120952923586622) (lf 51133264076869) (lf 51133264076869)) (node (lf 7584211023) (lf 7674584207470803320854) (lf 7584211023) (lf 7584211023)) (node (lf 3408231) (lf 8560262136579375169606) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1144050653250650170) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117540287063797563540) (lf 990906273875329104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 891795194289569814) (lf 16175194345) (lf 16175194345))) (node (node (lf 9597722763) (lf 1080976068271767559) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119897) (lf 8855473100950141190230) (lf 66524279119897) (lf 66524279119897)) (node (lf 12765696388745191374874) (lf 936825693676175372) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872496543863466164312) (lf 999920073890824218) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182981059645284720644) (lf 819750793317302316) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 5973286981) (lf 1022399588717477908) (lf 5973286981) (lf 5973286981)) (node (lf 811043) (lf 7305658328797149446158) (lf 811043) (lf 811043)) (node (lf 3293463) (lf 990882084149461028) (lf 3293463) (lf 3293463))) (node (node (lf 3422871587) (lf 139646432919604) (lf 3422871587) (lf 3422871587)) (node (lf 62127843434569) (lf 124805576065060) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855486620552901755048) (lf 122055723188244) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457357) (lf 118753161887800) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130853629149326) (lf 8412724216084984234060) (lf 130853629149326) (lf 130853629149326)) (node (lf 135804653084887) (lf 5534662810227242549260) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007267) (lf 8117504223624242528278) (lf 2007267) (lf 2007267))) (node (node (lf 13758472331) (lf 14228168788) (lf 13758472331) (lf 13758472331)) (node (lf 69823216672815) (lf 131956428636256) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555817045) (lf 999913475881435148) (lf 53332555817045) (lf 53332555817045)) (node (lf 1720444884832141422) (lf 4161142816) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1677910037) (lf 13690830892) (lf 1677910037) (lf 1677910037)) (node (lf 5302231115) (lf 124804636344342) (lf 5302231115) (lf 5302231115)) (node (lf 134705543946405) (lf 891790796243058702) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211559) (lf 8560262117887677497380) (lf 3211559) (lf 3211559))) (node (node (lf 92370051022980) (lf 1117018059967332404) (lf 92370051022980) (lf 92370051022980)) (node (lf 132506252353737) (lf 138003608813606) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941731) (lf 8560226080294565445652) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 1044956066809086008) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 11678031918) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 1117010363385823310) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 675616914080448524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 738675005445144602) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288473615) (lf 1035951066443415559) (lf 3288473615) (lf 3288473615)) (node (lf 97926681115941660810297348) (lf 1022398488668962828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008927827197329612) (lf 675618012652552206) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 2040033) (lf 114354578505760) (lf 2040033) (lf 2040033))) (node (node (lf 14698111123) (lf 11677368366) (lf 14698111123) (lf 14698111123)) (node (lf 51132458639373) (lf 124804904779802) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394278) (lf 999920073085517838) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 8560226090190170095654) (lf 3309873) (lf 3309873))) (node (node (lf 127005338427555) (lf 116560447045686) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107586579) (lf 124807857881144) (lf 6107586579) (lf 6107586579)) (node (lf 7584194637) (lf 82466593570838) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 475141) (lf 1384583) (lf 1384583)) (node (lf 93696104730989123407855654) (lf 8855464092651374805076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 882782497342226444) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 1044919782925074458) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 15435874311) (lf 5570224147) (lf 5570224147)) (node (lf 56630687948871) (lf 1044959917515800588) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944727638820388896) (lf 738668406630514702) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293449) (lf 122059749982240) (lf 3293449) (lf 3293449))) (node (node (lf 4228128795) (lf 9371900848231422787630) (lf 4228128795) (lf 4228128795)) (node (lf 8707854109071898132676) (lf 16844718112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500738601) (lf 81368021467156) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391803) (lf 936857579513495600) (lf 3391803) (lf 3391803))) (node (node (lf 3825606697) (lf 13690830906) (lf 3825606697) (lf 3825606697)) (node (lf 102762974726248130400632900) (lf 138004279394366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927727) (lf 7305658333195195957270) (lf 7449927727) (lf 7449927727)) (node (lf 3309929) (lf 8560262142076933308496) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 34637904994343) (lf 1117004865827618892) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002018649834291348) (lf 124809469624400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175177937) (lf 122055857520662) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403045515) (lf 13691314252) (lf 10403045515) (lf 10403045515)) (node (lf 11585104751532957909034) (lf 131955757547606) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350227) (lf 936825693676224524) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130777) (lf 90163711868960) (lf 16712130777) (lf 16712130777))) (node (node (lf 954846693886673028) (lf 116553870114860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7047159881) (lf 124804502257684) (lf 7047159881) (lf 7047159881)) (node (lf 1859747) (lf 891790796242944014) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 990882084149510180) (lf 3178785) (lf 3178785))) (node (node (lf 12013838499) (lf 13690830900) (lf 12013838499) (lf 12013838499)) (node (lf 62127843418185) (lf 1022431475628900388) (lf 62127843418185) (lf 62127843418185)) (node (lf 893027) (lf 972858889278521364) (lf 893027) (lf 893027)) (node (lf 3440975) (lf 936856480001851448) (lf 3440975) (lf 3440975)))) (node (node (node (lf 303109) (lf 1089543) (lf 303109) (lf 303109)) (node (lf 62125695688749) (lf 9150611993433217990732) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 7305550241306580729868) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 999920073622388758) (lf 2023651) (lf 2023651))) (node (node (lf 5301739535) (lf 1117010364392734806) (lf 5301739535) (lf 5301739535)) (node (lf 5570601027) (lf 9150621013826612281444) (lf 5570601027) (lf 5570601027)) (node (lf 1567305453124927572) (lf 8560262104693537964044) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 14093884496544902529086) (lf 120952453464096) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797333) (lf 14362001452) (lf 2214797333) (lf 2214797333)) (node (lf 6107521091) (lf 137998776008726) (lf 6107521091) (lf 6107521091)) (node (lf 9003056068993060733092) (lf 122055320649742) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 990883183661023270) (lf 3375405) (lf 3375405))) (node (node (lf 125355601207428) (lf 1117019159478976564) (lf 125355601207428) (lf 125355601207428)) (node (lf 1080978823225868432) (lf 124807723647024) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1958115) (lf 1044957169273602068) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 972886377069330494) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204807) (lf 1089588) (lf 204807) (lf 204807)) (node (lf 100067571941522) (lf 1117018059967332430) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769431) (lf 8117243009348296425484) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 7674593216869081333786) (lf 16712114405) (lf 16712114405))) (node (node (lf 5435957261) (lf 15033475168) (lf 5435957261) (lf 5435957261)) (node (lf 125908377182403) (lf 1022407284762116108) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144037465621479638) (lf 7674521152677973508110) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195139) (lf 127550328651808) (lf 3195139) (lf 3195139))) (node (node (lf 1269909) (lf 100067235512366) (lf 1269909) (lf 1269909)) (node (lf 100344827939107644646129676) (lf 124804905025562) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 675621310113693716) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 114354578456624) (lf 3359031) (lf 3359031))) (node (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 16846143544) (lf 14295916691) (lf 14295916691)) (node (lf 7315497005) (lf 891795194289324054) (lf 7315497005) (lf 7315497005)) (node (lf 3490145) (lf 8117540277710028996676) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384581) (lf 139646432919559) (lf 1384581) (lf 1384581)) (node (lf 100617327796375) (lf 9150621005030519259220) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043033) (lf 1044912086343483404) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 990876586591371290) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 16107044871) (lf 14161191059) (lf 14161191059)) (node (lf 127008023044291) (lf 124804099473422) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944727638820388896) (lf 891790796242812942) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244301) (lf 1044953867785797664) (lf 3244301) (lf 3244301))) (node (node (lf 1812127759) (lf 123156980039726) (lf 1812127759) (lf 1812127759)) (node (lf 8707854107422429315212) (lf 124807723647008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404901) (lf 990873288056242196) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 972891874627551280) (lf 3522875) (lf 3522875))) (node (node (lf 15637749927) (lf 14227767354) (lf 15637749927) (lf 15637749927)) (node (lf 119311307530389) (lf 1022438074846249028) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194343) (lf 82467130572822) (lf 16175194343) (lf 16175194343)) (node (lf 3506539) (lf 999920078051573848) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 1117018059967332410) (lf 3959791659) (lf 3959791659)) (node (lf 134704738771141) (lf 1022435875957178438) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718383) (lf 122055857405974) (lf 17114718383) (lf 17114718383))) (node (node (lf 1384601) (lf 1008918473160097799) (lf 1384601) (lf 1384601)) (node (lf 1107986125593821334) (lf 139652204838996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8265118743802991411352) (lf 76969975087116) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16577781943) (lf 8560181047596826542106) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 16643981319) (lf 14161240211) (lf 14161240211)) (node (lf 1035945575395639430) (lf 1022424877082640398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890961617) (lf 1044913185855111182) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178773) (lf 90163711967268) (lf 3178773) (lf 3178773))) (node (node (lf 1288063580436119566) (lf 131953073193006) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 12322920481182758551566) (lf 124809334456352) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 136905372803301) (lf 7674584206371291693076) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260741) (lf 122060286918704) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 8486457149184428113996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419557713788950) (lf 138003609223256) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974931) (lf 999906879482658838) (lf 974931) (lf 974931))) (node (node (lf 7453250302387237781643) (lf 1105998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638576148527) (lf 126458467762266) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 8117450174931155845132) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933528) (lf 1044925280483049504) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118209782145171) (lf 1144014369366392876) (lf 118209782145171) (lf 118209782145171)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076771388835266596) (lf 78069486780430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457315) (lf 999907979933827108) (lf 3457315) (lf 3457315))) (node (node (lf 1351717) (lf 14227767348) (lf 1351717) (lf 1351717)) (node (lf 101553310987325458780586000) (lf 124805710282790) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909387) (lf 122055723302932) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 1044943972181000248) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1613957) (lf 125351036813319) (lf 1613957) (lf 1613957)) (node (lf 91882494582086001678942224) (lf 9150666036628746534988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 666609713886167052) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 84666556350490) (lf 2056371) (lf 2056371))) (node (node (lf 783705509597364358) (lf 1008926172358901850) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8338874188302428700867) (lf 131956831289446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 121510733455565) (lf 7674512145478718750734) (lf 121510733455565) (lf 121510733455565)) (node (lf 17114800369) (lf 114354578456608) (lf 17114800369) (lf 17114800369))) (node (node (lf 5973155865) (lf 16107044908) (lf 5973155865) (lf 5973155865)) (node (lf 14698504387) (lf 1130517865746268182) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 999907978457432078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 882796790993633318) (lf 3408175) (lf 3408175))) (node (node (lf 88859811084653856798556166) (lf 16643981364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 124809065988144) (lf 5839167571) (lf 5839167571)) (node (lf 1859755) (lf 7231817313704694988822) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 1044949469739221054) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598033) (lf 100064484245558) (lf 598033) (lf 598033)) (node (lf 11363716796102272647188) (lf 17046683726) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103972048106303450790821912) (lf 693631312589963276) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 936833390257504282) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940559) (lf 1080989262411497479) (lf 14026940559) (lf 14026940559)) (node (lf 8412634141899923931268) (lf 1022424876948422668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139652943790294) (lf 693632410088325134) (lf 139652943790294) (lf 139652943790294)) (node (lf 3514795) (lf 1044942872669356064) (lf 3514795) (lf 3514795))) (node (node (lf 1220749) (lf 8265060175009817395246) (lf 1220749) (lf 1220749)) (node (lf 130306155323589) (lf 1022438072027676698) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454243913) (lf 999881590580625428) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522871) (lf 118753161887792) (lf 3522871) (lf 3522871))) (node (node (lf 2751782949) (lf 126456051843126) (lf 2751782949) (lf 2751782949)) (node (lf 1744981) (lf 124808529051710) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 1044917583901622294) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 999913479773749318) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 11745452171) (lf 16107044922) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206549) (lf 1044959921408114758) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510992464) (lf 990874387568066582) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1138699) (lf 1026932874287022156) (lf 1138699) (lf 1138699)) (node (lf 31339772813337) (lf 8855464093750886432854) (lf 31339772813337) (lf 31339772813337)) (node (lf 9150593986187708924056) (lf 122055186317324) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528440295481) (lf 8560226083593100328986) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836929063844724740) (lf 17046683655) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5973286983) (lf 1022438071222370318) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976714764496) (lf 7305649321597894688782) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293461) (lf 1044925280483147812) (lf 3293461) (lf 3293461))) (node (node (lf 1297089471455625232) (lf 12214255668) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 53331750412365) (lf 138004279394336) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835899561) (lf 882786895388868628) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342663) (lf 127558247841840) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 96218677297294) (lf 117661435084876) (lf 96218677297294) (lf 96218677297294)) (node (lf 119311441748167) (lf 1044959922884509788) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 8117459187627968741398) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 1008922873824018516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823216705583) (lf 8486529217773582450784) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224362949183415074970) (lf 8560181039900245147660) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 990883183660941344) (lf 2089211) (lf 2089211))) (node (node (lf 963870386017198214) (lf 1008918473160097836) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 15638077641) (lf 138003608666132) (lf 15638077641) (lf 15638077641)) (node (lf 134705812644005) (lf 122055320600590) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260709) (lf 999913477492047908) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 15033172020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132506252353741) (lf 1022431475763118118) (lf 132506252353741) (lf 132506252353741)) (node (lf 614443) (lf 8560181044298291658772) (lf 614443) (lf 614443)) (node (lf 3490133) (lf 1044949469739221048) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 1105964) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 963886874261880910) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 6051207673089068548108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 990876586591125530) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187857) (lf 14630469639) (lf 1187857) (lf 1187857)) (node (lf 55531042086981) (lf 139654083887216) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 675618011578810382) (lf 15101305045) (lf 15101305045)) (node (lf 2089185) (lf 127550328602656) (lf 2089185) (lf 2089185))) (node (node (lf 1269787) (lf 954858784151732270) (lf 1269787) (lf 1269787)) (node (lf 51132727140421) (lf 138003608682518) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608413863) (lf 999913476015652878) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 999907980068044838) (lf 3211569) (lf 3211569))) (node (node (lf 100617059377319) (lf 1144014369366425654) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839151171) (lf 127558583386160) (lf 5839151171) (lf 5839151171)) (node (lf 9224444023323630321834) (lf 999883789738131478) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 122060555386942) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869320014184452) (lf 8926117946) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 65425170178103) (lf 8486511196778003169364) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311441764553) (lf 76969035431948) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800663) (lf 84666556547098) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1117019159478976517) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 1022438071088152588) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 7969687072256372719630) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 1044943972181000224) (lf 3211529) (lf 3211529))) (node (node (lf 120956615032972) (lf 11677581358) (lf 120956615032972) (lf 120956615032972)) (node (lf 130306155323533) (lf 124805575901216) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227529) (lf 738671705165398036) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 936856480001851440) (lf 3277113) (lf 3277113))) (node (node (lf 3288670245) (lf 112155421147194) (lf 3288670245) (lf 3288670245)) (node (lf 51133264076821) (lf 15235530814) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584210991) (lf 8117306065240637866006) (lf 7584210991) (lf 7584210991)) (node (lf 3424615) (lf 8560280150977884684358) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 11068532859376786292772) (lf 17046683706) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 1022438075651555408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194321) (lf 936831191234363414) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403029131) (lf 1117004866834595916) (lf 10403029131) (lf 10403029131)) (node (lf 11511025036863824265240) (lf 9150621006130030886998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388745191309338) (lf 990868890009927692) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 13872496543863466164280) (lf 8560280126788628873242) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117108257235091) (lf 95661404307500) (lf 117108257235091) (lf 117108257235091)) (node (lf 7047028805) (lf 1022401787740766228) (lf 7047028805) (lf 7047028805)) (node (lf 1876195) (lf 8117315068041846112270) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 1044925280483213348) (lf 3408159) (lf 3408159))) (node (node (lf 87650737709102135901454371) (lf 112155421147188) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 62128917192783) (lf 124805576114212) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150634525732254580904) (lf 1044916484390125588) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490125) (lf 120952453578808) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 130853629116558) (lf 123158993305676) (lf 130853629116558) (lf 130853629116558)) (node (lf 122610110881943) (lf 639588115048153100) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 999913476552523798) (lf 2007251) (lf 2007251))) (node (node (lf 13758505101) (lf 14228185172) (lf 13758505101) (lf 13758505101)) (node (lf 8523341879) (lf 136354475212896) (lf 8523341879) (lf 8523341879)) (node (lf 53332555817037) (lf 8560226075896518934540) (lf 53332555817037) (lf 53332555817037)) (node (lf 14093884496544902529086) (lf 107756703318048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797335) (lf 123151745400876) (lf 2214797335) (lf 2214797335)) (node (lf 6107537483) (lf 1022407285433204758) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229124) (lf 936826793187852302) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 8560280132286187012132) (lf 3227943) (lf 3227943))) (node (node (lf 1026913085091496068) (lf 15301640244) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 132506252353681) (lf 1044959919260631078) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056429) (lf 999917874464882708) (lf 2056429) (lf 2056429)) (node (lf 3473751) (lf 127558247841848) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1368199) (lf 11678048302) (lf 1368199) (lf 1368199)) (node (lf 3959840787) (lf 14362001486) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 7231799293808627335180) (lf 1777753) (lf 1777753)) (node (lf 7852564565) (lf 7674584209669826576410) (lf 7852564565) (lf 7852564565))) (node (node (lf 5435957263) (lf 1035951068658057312) (lf 5435957263) (lf 5435957263)) (node (lf 97926681115943860034904068) (lf 1022399588180606988) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025195735) (lf 675618013189423118) (lf 123710025195735) (lf 123710025195735)) (node (lf 1974497) (lf 118753161887776) (lf 1974497) (lf 1974497))) (node (node (lf 14698111115) (lf 1144009971319865390) (lf 14698111115) (lf 14698111115)) (node (lf 100344827939109294114947140) (lf 1022407285701640218) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8781695141208057757862) (lf 8560280120191559106574) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 999917875672842278) (lf 3375413) (lf 3375413))) (node (node (lf 127005875298467) (lf 8412679167994082541622) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430150867) (lf 124808529051704) (lf 14430150867) (lf 14430150867)) (node (lf 7584194605) (lf 82467130441750) (lf 7584194605) (lf 7584194605)) (node (lf 3375457) (lf 8560181070686570725444) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646727) (lf 1089594) (lf 1646727) (lf 1646727)) (node (lf 93696104730989123407855638) (lf 9150611997831264501844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 936825693675978764) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 882790193923866650) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 1022398488803180558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401323098144) (lf 78068547059726) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326217) (lf 1044949469739221024) (lf 3326217) (lf 3326217))) (node (node (lf 2214780943) (lf 117659421818926) (lf 2214780943) (lf 2214780943)) (node (lf 8117504253868195217548) (lf 15234170912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 882786895388737556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 990900775847247920) (lf 3440955) (lf 3440955))) (node (node (lf 7046832169) (lf 123151745400890) (lf 7046832169) (lf 7046832169)) (node (lf 102762974726248130400632852) (lf 1022425980218163268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735119) (lf 7674593214670058078230) (lf 8523735119) (lf 8523735119)) (node (lf 3359083) (lf 999920077514702928) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 13690847308) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 138003609157712) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 1044917583901868054) (lf 16175145169) (lf 16175145169))) (node (node (lf 11476787339) (lf 119855827861582) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909018) (lf 136353804124246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350219) (lf 972854491232059404) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905775456473) (lf 90164114522144) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237015) (lf 136347495333932) (lf 1237015) (lf 1237015)) (node (lf 13490512069) (lf 124804502323220) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 936826793187737614) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 122056797044772) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 123151745400884) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 1022435873675477028) (lf 62128917192781) (lf 62128917192781)) (node (lf 893003) (lf 990873288056438804) (lf 893003) (lf 893003)) (node (lf 3457359) (lf 972885277557686328) (lf 3457359) (lf 3457359)))) (node (node (node (lf 565253) (lf 112159112134700) (lf 565253) (lf 565253)) (node (lf 62125695688745) (lf 125358016593996) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 7674485122781442850828) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 8560280124589605617686) (lf 2023635) (lf 2023635))) (node (node (lf 5301723147) (lf 14362386518) (lf 5301723147) (lf 5301723147)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 1567305453124927564) (lf 5534689832924518449166) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 17114783983) (lf 14898561056) (lf 17114783983) (lf 17114783983))) (node (node (lf 3825410069) (lf 14630469676) (lf 3825410069) (lf 3825410069)) (node (lf 6107521035) (lf 124804636540950) (lf 6107521035) (lf 6107521035)) (node (lf 9003074083391570215076) (lf 1044913185855356942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 1044926379994775590) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 15435874356) (lf 1368103) (lf 1368103)) (node (lf 1080987069898653840) (lf 124807857881136) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056431) (lf 693636808134836246) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 122059078811710) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335879) (lf 425991) (lf 335879) (lf 335879)) (node (lf 31339638579221) (lf 15301640270) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 999881590043754508) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114389) (lf 999890387076431898) (lf 16712114389) (lf 16712114389))) (node (node (lf 3288604689) (lf 15033171975) (lf 3288604689) (lf 3288604689)) (node (lf 117111747322053) (lf 1022408384273760268) (lf 117111747322053) (lf 117111747322053)) (node (lf 123160269373654) (lf 7969669057857863204878) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227907) (lf 891820483057057824) (lf 3227907) (lf 3227907))) (node (node (lf 14832328853) (lf 954858784151781422) (lf 14832328853) (lf 14832328853)) (node (lf 114912724082885) (lf 1022424877887946778) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243941) (lf 675621311724306452) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 120952453529648) (lf 3408183) (lf 3408183))) (node (node (lf 8486322021408760414342) (lf 9371954895824997842998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698602707) (lf 127558583386168) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 936831191234117654) (lf 16175177957) (lf 16175177957)) (node (lf 3514795) (lf 999917877686108228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 112159112151116) (lf 1646725) (lf 1646725)) (node (lf 135801968320663) (lf 126458065109076) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 738667308863750156) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114783975) (lf 122056125956122) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (node (lf 963880284776317062) (lf 1022407284896333838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321437) (lf 936826793187606542) (lf 15101321437) (lf 15101321437)) (node (lf 3260685) (lf 122060555386912) (lf 3260685) (lf 3260685))) (node (node (lf 4228079639) (lf 8486529190285791756334) (lf 4228079639) (lf 4228079639)) (node (lf 8707854109071898083468) (lf 124807857881120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835916005) (lf 122055723057172) (lf 136904835916005) (lf 136904835916005)) (node (lf 3350935) (lf 990906273405468720) (lf 3350935) (lf 3350935))) (node (node (lf 15637749925) (lf 14362001466) (lf 15637749925) (lf 15637749925)) (node (lf 117112149942421) (lf 124809469526084) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114734831) (lf 82467533226006) (lf 17114734831) (lf 17114734831)) (node (lf 3539307) (lf 8560280160873489334360) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 3959808043) (lf 15301640250) (lf 3959808043) (lf 3959808043)) (node (lf 119311307415701) (lf 1022438074980466758) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144046262788341934) (lf 1044917583901753366) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1646745) (lf 1008918475777507404) (lf 1646745) (lf 1646745)) (node (lf 135252212498582) (lf 119861129461846) (lf 135252212498582) (lf 135252212498582)) (node (lf 9150593986187843240088) (lf 882782497342357516) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16577650871) (lf 7969930273233320935450) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 1022425976594284558) (lf 1646665) (lf 1646665)) (node (lf 15101305049) (lf 738668407435853838) (lf 15101305049) (lf 15101305049)) (node (lf 3195157) (lf 90164114620452) (lf 3195157) (lf 3195157))) (node (node (lf 1288063580033433614) (lf 136351119769646) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 12322920481182758518798) (lf 15235530784) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132506789388489) (lf 8560027921910960783380) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 1044953867785797680) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 9150539935839179931724) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419557713690646) (lf 1044959922616074328) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 974899) (lf 8560172038198548529174) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 963886877550231636) (lf 1155085) (lf 1155085)) (node (lf 4228341815) (lf 131956025983066) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 999906878811570188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040507) (lf 91262686642208) (lf 1040507) (lf 1040507))) (node (node (lf 819738705199775878) (lf 475180) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14564270277) (lf 1022435872601735188) (lf 14564270277) (lf 14564270277)) (node (lf 130307766132933) (lf 891790796243009550) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 8560181053094384680996) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 14362001460) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901283135817486237712) (lf 124805710331942) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 909355) (lf 1044916484390240276) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 972891874627551288) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 131948911886343) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795094032) (lf 131955086458956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859795) (lf 882790193923620890) (lf 1859795) (lf 1859795))) (node (node (lf 79174434898054) (lf 1035947770123173978) (lf 79174434898054) (lf 79174434898054)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 999880490666328078) (lf 14832853205) (lf 14832853205)) (node (lf 2089209) (lf 118753161838624) (lf 2089209) (lf 2089209))) (node (node (lf 10268893333) (lf 16643981356) (lf 10268893333) (lf 10268893333)) (node (lf 14698504331) (lf 1022435872735952918) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 8560181040999756775438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 936839987327385638) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 17046683700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107603027) (lf 124809334456368) (lf 6107603027) (lf 6107603027)) (node (lf 2056395) (lf 7674539171474529533974) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 990910671452045374) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335897) (lf 12214902838) (lf 335897) (lf 335897)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 7674539165976971395084) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 972862187813339162) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 1117018059967332359) (lf 14026940557) (lf 14026940557)) (node (lf 8412670170696942895236) (lf 1022425976460066828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 693632411162066958) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 936857579513495584) (lf 3547567) (lf 3547567))) (node (node (lf 14832279693) (lf 112161863598126) (lf 14832279693) (lf 14832279693)) (node (lf 114912724033677) (lf 124809469181978) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454243881) (lf 8559964871516177481748) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178809) (lf 120952453578800) (lf 3178809) (lf 3178809))) (node (node (lf 3288670247) (lf 131953610063926) (lf 3288670247) (lf 3288670247)) (node (lf 51133264076883) (lf 118753900298302) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584211047) (lf 738672806019235862) (lf 7584211047) (lf 7584211047)) (node (lf 3506533) (lf 8560226107782356140102) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 95668988559498) (lf 1144046255204073530) (lf 95668988559498) (lf 95668988559498)) (node (lf 134704470204565) (lf 972891875365814352) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992432) (lf 1044917583901818902) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1006739467) (lf 1035940073407561804) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136309) (lf 9150611998930776129622) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 76969975152652) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 999917874867535898) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981044251920580612) (lf 17046757502) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7047028807) (lf 124809469083662) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 7674584203072756809742) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 90164114685988) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 136347495383092) (lf 1335331) (lf 1335331)) (node (lf 62127843434573) (lf 1022408385884373028) (lf 62127843434573) (lf 62127843434573)) (node (lf 9150666052579048063176) (lf 936830091722620948) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375437) (lf 107756703432760) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 130853629149350) (lf 8412697194487219961932) (lf 130853629149350) (lf 130853629149350)) (node (lf 119311441748119) (lf 127558584352872) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395718072385586) (lf 999907978994302998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797121270128132100) (lf 1117009264881107028) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523341883) (lf 125359358771296) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 7969930265536739541004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 122056931065888) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 1026932871938015276) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15638143177) (lf 1044959918052671508) (lf 15638143177) (lf 15638143177)) (node (lf 128108474179749) (lf 1044913185855307790) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 8560226089090658467876) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044227608580) (lf 1035953265466703924) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 123709085556881) (lf 1022435873809694758) (lf 123709085556881) (lf 123709085556881)) (node (lf 109412288176133264657432618) (lf 8117504222524730900500) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359063) (lf 990910671452045368) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 918829990421299246) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 1117009263874179150) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 675616913140924428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 122056125710362) (lf 8121131109) (lf 8121131109))) (node (node (lf 1140973581) (lf 14630838362) (lf 1140973581) (lf 1140973581)) (node (lf 97926090784102505085681668) (lf 139654620758136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 6051207674188580175886) (lf 15101305037) (lf 15101305037)) (node (lf 16712081633) (lf 107756703432736) (lf 16712081633) (lf 16712081633))) (node (node (lf 6107389979) (lf 1026916379263402030) (lf 6107389979) (lf 6107389979)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 8117540248023215046670) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 8560181054193896308774) (lf 3244337) (lf 3244337))) (node (node (lf 127005875314855) (lf 112162400469046) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839151123) (lf 15234220088) (lf 5839151123) (lf 5839151123)) (node (lf 1941613) (lf 8559982887014198624278) (lf 1941613) (lf 1941613)) (node (lf 3195229) (lf 1044956066809086014) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1187975) (lf 123151745236997) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043093) (lf 76969572302860) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523800631) (lf 936833390257569818) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 15435874309) (lf 1812111379) (lf 1812111379)) (node (lf 56630151028807) (lf 124809469067276) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332287299617) (lf 999883789201260558) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 972891874627551264) (lf 3227913) (lf 3227913))) (node (node (lf 2214813719) (lf 1144009971320078382) (lf 2214813719) (lf 2214813719)) (node (lf 121509793800333) (lf 124805710135328) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227497) (lf 81367081943060) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 990899676335603760) (lf 3309881) (lf 3309881))) (node (node (lf 3825541157) (lf 1008918473160097850) (lf 3825541157) (lf 3825541157)) (node (lf 48933972254741) (lf 16846143550) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735143) (lf 999889287296352278) (lf 8523735143) (lf 8523735143)) (node (lf 3457383) (lf 8117540284307098763344) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1008918473160114252) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9002984002601856041108) (lf 990906275485941840) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177961) (lf 972859988790198294) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476770955) (lf 13690830853) (lf 11476770955) (lf 11476770955)) (node (lf 11511308765289750265880) (lf 126458199326806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 1044912086343680012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466033208) (lf 1044957169676255258) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14295408787) (lf 11677319212) (lf 14295408787) (lf 14295408787)) (node (lf 5973352521) (lf 124804502126612) (lf 5973352521) (lf 5973352521)) (node (lf 1892579) (lf 78069084061710) (lf 1892579) (lf 1892579)) (node (lf 3490079) (lf 936838887815757860) (lf 3490079) (lf 3490079))) (node (node (lf 11208532131) (lf 1008918473160097844) (lf 11208532131) (lf 11208532131)) (node (lf 62127843434513) (lf 1022424878559035428) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150666052579047833768) (lf 882786895388934164) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359055) (lf 14898675768) (lf 3359055) (lf 3359055)))) (node (node (node (lf 106501) (lf 3539327) (lf 106501) (lf 106501)) (node (lf 26941189365801) (lf 8486529206778466173004) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415303) (lf 639588116121894924) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 8560226081394077073430) (lf 2007219) (lf 2007219))) (node (node (lf 918813498284261508) (lf 1026938371845161046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 51133398294605) (lf 8117540246923703418892) (lf 51133398294605) (lf 51133398294605)) (node (lf 1720444884832141374) (lf 114354578391072) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3825410071) (lf 639020) (lf 3825410071) (lf 3825410071)) (node (lf 5302214723) (lf 1022408384944848918) (lf 5302214723) (lf 5302214723)) (node (lf 9003074085041039229092) (lf 972855590743687182) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 91263223595046) (lf 3260711) (lf 3260711))) (node (node (lf 1026913085091496068) (lf 1144039658134208564) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1080987069898653896) (lf 15234170928) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1941707) (lf 8560262109091584475156) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 122058944577598) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 116553870114823) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 14630469710) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 7305586270103599759372) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564533) (lf 999889287564787738) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214731789) (lf 1080987064797626464) (lf 2214731789) (lf 2214731789)) (node (lf 117111747289283) (lf 1022401787203895308) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862875) (lf 675618013592076302) (lf 140202833862875) (lf 140202833862875)) (node (lf 139654621692128) (lf 120952453578784) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 119857170497674) (lf 819750793585803310) (lf 119857170497674) (lf 119857170497674)) (node (lf 100344827885064449117683724) (lf 124804904910874) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076843046387410583718) (lf 1044957168870948878) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 4161208368) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 124809065988152) (lf 14698586323) (lf 14698586323)) (node (lf 7315693645) (lf 82467533094934) (lf 7315693645) (lf 7315693645)) (node (lf 3440993) (lf 999913479639531588) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187973) (lf 475143) (lf 1187973) (lf 1187973)) (node (lf 93696104703966975552176150) (lf 125358553464916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509721) (lf 990868890009731084) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130791) (lf 936833390257618970) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (node (lf 98531217821732469624815622) (lf 1022399588314824718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401323032608) (lf 78069083930638) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178765) (lf 990910671452045344) (lf 3178765) (lf 3178765))) (node (node (lf 4228128791) (lf 119858445107246) (lf 4228128791) (lf 4228128791)) (node (lf 8707800064226900869260) (lf 15234220064) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642281) (lf 936830091722489876) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473723) (lf 122059078811696) (lf 3473723) (lf 3473723))) (node (node (lf 7046897705) (lf 131948912164922) (lf 7046897705) (lf 7046897705)) (node (lf 121510599237843) (lf 1022431477776384068) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523735087) (lf 8117315072439892623382) (lf 8523735087) (lf 8523735087)) (node (lf 3391851) (lf 8560280156475442823248) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 7896161338824648720460) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106587207) (lf 1044959922079203408) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919587536) (lf 7305793441184017317910) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624270987) (lf 123154362794062) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957843482) (lf 139652339056726) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 122055186432012) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712114409) (lf 882795691481792544) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838921751) (lf 426028) (lf 5838921751) (lf 5838921751)) (node (lf 14027399367) (lf 124804502372372) (lf 14027399367) (lf 14027399367)) (node (lf 57731139018789) (lf 990869989521489934) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 1044925280483262500) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 131948912164916) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418129) (lf 1022438072698765348) (lf 62127843418129) (lf 62127843418129)) (node (lf 892971) (lf 1044916484390191124) (lf 892971) (lf 892971)) (node (lf 3490127) (lf 990899676335603768) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1155205) (lf 112155286667271) (lf 1155205) (lf 1155205)) (node (lf 62125695672361) (lf 8855473095452583051340) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631447) (lf 5534689831825006821388) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 1044957169407819798) (lf 2023603) (lf 2023603))) (node (node (lf 5301985295) (lf 14362402902) (lf 5301985295) (lf 5301985295)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 123709890978005) (lf 6051198666989325418510) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114783967) (lf 127550328537120) (lf 17114783967) (lf 17114783967))) (node (node (lf 5972893717) (lf 15033172012) (lf 5972893717) (lf 5972893717)) (node (lf 13758980291) (lf 1022424877619511318) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 7305793436785970806798) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 936839987327336486) (lf 3457325) (lf 3457325))) (node (node (lf 56628540137507) (lf 1144040757645852724) (lf 56628540137507) (lf 56628540137507)) (node (lf 1080987069898621072) (lf 114355853721648) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958091) (lf 693636809208578070) (lf 1958091) (lf 1958091)) (node (lf 3293529) (lf 972891874627551294) (lf 3293529) (lf 3293529)))) (node (node (node (lf 598023) (lf 1105972) (lf 598023) (lf 598023)) (node (lf 31339638464533) (lf 15435874382) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865689) (lf 8559964867118130970636) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547861) (lf 84666153828378) (lf 16443547861) (lf 16443547861))) (node (node (lf 5436088337) (lf 15033491552) (lf 5436088337) (lf 5436088337)) (node (lf 125908377215173) (lf 124803965386764) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144037465621479638) (lf 8117243010447808053262) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293443) (lf 936856480001851424) (lf 3293443) (lf 3293443))) (node (node (lf 1269901) (lf 11677417518) (lf 1269901) (lf 1269901)) (node (lf 121510062301387) (lf 1022425977399590938) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755045) (lf 675621312126959636) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 14898626608) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707362447494) (lf 9150611981338590085174) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14430134467) (lf 124807723647038) (lf 14430134467) (lf 14430134467)) (node (lf 16175177933) (lf 972859988789952534) (lf 16175177933) (lf 16175177933)) (node (lf 3375461) (lf 8560262135479863541828) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253521) (lf 954875280114745420) (lf 1253521) (lf 1253521)) (node (lf 100617260679318) (lf 9150666041026793046100) (lf 100617260679318) (lf 100617260679318)) (node (lf 136903762026697) (lf 7231862344203410636812) (lf 136903762026697) (lf 136903762026697)) (node (lf 17114783959) (lf 1044919782925123610) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 1144046255204073479) (lf 12013723795) (lf 12013723795)) (node (lf 1035937878814244998) (lf 124804099604494) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123710025179345) (lf 972855590743441422) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293453) (lf 1044956066809085984) (lf 3293453) (lf 3293453))) (node (node (lf 4228079631) (lf 125356003328046) (lf 4228079631) (lf 4228079631)) (node (lf 44535523106831) (lf 124808529051680) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803303) (lf 1044916484389994516) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 122059749982256) (lf 3547567) (lf 3547567))) (node (node (lf 127554691580068) (lf 14630469690) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510599237829) (lf 138003609059396) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194287) (lf 882787994900496406) (lf 16175194287) (lf 16175194287)) (node (lf 3285391) (lf 1044957174105440348) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 3959775243) (lf 1144039658134208570) (lf 3959775243) (lf 3959775243)) (node (lf 134704738771093) (lf 124809469542470) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 82467533291542) (lf 1974385) (lf 1974385))) (node (node (lf 1646761) (lf 1026932874152804428) (lf 1646761) (lf 1646761)) (node (lf 1107986125593821334) (lf 123159664394326) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9150562459341049888920) (lf 936825693676109836) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372063017957162926262) (lf 8117504225823265783834) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 15101305041) (lf 738668407972724750) (lf 15101305041) (lf 15101305041)) (node (lf 3227925) (lf 936838887815643172) (lf 3227925) (lf 3227925))) (node (node (lf 6509830169) (lf 139649654702126) (lf 6509830169) (lf 6509830169)) (node (lf 12322920480632667160590) (lf 16846143520) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132506789388457) (lf 81367618945044) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162439) (lf 122060555386928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 116561923440716) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419007622332438) (lf 124809469722716) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811091) (lf 7674737329858134196246) (lf 811091) (lf 811091))) (node (node (lf 9887652990688889487364) (lf 1008922873689800788) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 69823216705591) (lf 136354072559706) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 8560172032700990390284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007707) (lf 91263626166304) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 139646432919596) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15638012101) (lf 1022438071625023508) (lf 15638012101) (lf 15638012101)) (node (lf 130307766132901) (lf 936826793187803150) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 7969930278730879074340) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 14630469684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101553901350691461164236816) (lf 1022424878693253158) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811083) (lf 8117450179329202356244) (lf 811083) (lf 811083)) (node (lf 3424597) (lf 990906273405468728) (lf 3424597) (lf 3424597)))) (node (node (node (lf 122887) (lf 360453) (lf 122887) (lf 122887)) (node (lf 11216124826914660876304) (lf 136353133035596) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 5682272791614206427148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 936833390257373210) (lf 1859763) (lf 1859763))) (node (node (lf 95667176464518) (lf 14630469637) (lf 95667176464518) (lf 95667176464518)) (node (lf 55530236715075) (lf 139653412798566) (lf 55530236715075) (lf 55530236715075)) (node (lf 14832853197) (lf 8559955861018387841038) (lf 14832853197) (lf 14832853197)) (node (lf 17114734817) (lf 120952453529632) (lf 17114734817) (lf 17114734817))) (node (node (lf 14563877015) (lf 17046683692) (lf 14563877015) (lf 14563877015)) (node (lf 1679437) (lf 1022438071759241238) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 7969930266636251168782) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506479) (lf 990883183661137958) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120685952419553286) (lf 1008906378532044854) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933395) (lf 15235530800) (lf 5704933395) (lf 5704933395)) (node (lf 2056363) (lf 7969687076654419230742) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 122060286918718) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598041) (lf 12214919222) (lf 598041) (lf 598041)) (node (lf 34638441930791) (lf 119860995244116) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297449857048) (lf 8559982881516640485388) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147447) (lf 990876586591256602) (lf 8121147447) (lf 8121147447))) (node (node (lf 114358941237388) (lf 15301640197) (lf 114358941237388) (lf 114358941237388)) (node (lf 8412670172895966150788) (lf 1022431474018287628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332555800657) (lf 693632411698937870) (lf 53332555800657) (lf 53332555800657)) (node (lf 3383707) (lf 972886377069330464) (lf 3383707) (lf 3383707))) (node (node (lf 1810581) (lf 1008901980485697582) (lf 1810581) (lf 1810581)) (node (lf 130306960662733) (lf 138003608715290) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500755017) (lf 7674539170375017906196) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211577) (lf 14898675760) (lf 3211577) (lf 3211577))) (node (node (lf 3825541159) (lf 136351656640566) (lf 3825541159) (lf 3825541159)) (node (lf 48933972369429) (lf 124809065988158) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523751535) (lf 738672806421889046) (lf 8523751535) (lf 8523751535)) (node (lf 3359079) (lf 999917877820325958) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 16643981370) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 1022435876628267088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 882787994900611094) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812045835) (lf 1035940073541779532) (lf 1812045835) (lf 1812045835)) (node (lf 66524279119913) (lf 125358687682646) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765696388745191374922) (lf 882782497342423052) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 66527500640313) (lf 8560262112390119358490) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840614172431630340) (lf 95661001654316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5436416069) (lf 1044959917650018318) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 8560027918612425900046) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 936838887815708708) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 475188) (lf 2617548835) (lf 2617548835)) (node (lf 53331750412361) (lf 124805575999524) (lf 53331750412361) (lf 53331750412361)) (node (lf 9150666052579048063144) (lf 990873288056373268) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391821) (lf 114354578505784) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 1071952929991475342) (lf 119860458373196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 138004280361064) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 7969930271034297679894) (lf 2023669) (lf 2023669))) (node (node (lf 9887797121270329483268) (lf 14227767301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228309039) (lf 126458870415456) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 8117504218126684389388) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 3758489632) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1117004865827602476) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 1022401787874983958) (lf 1663051) (lf 1663051)) (node (lf 130307497435301) (lf 882783596854099982) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162407) (lf 999917875538624548) (lf 3162407) (lf 3162407))) (node (node (lf 125905424130211) (lf 1080989262411497524) (lf 125905424130211) (lf 125905424130211)) (node (lf 132505178579089) (lf 1022438072832983078) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958125) (lf 999913476418306068) (lf 1958125) (lf 1958125)) (node (lf 3408215) (lf 122060286918712) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1171591) (lf 1008901980485435399) (lf 1171591) (lf 1171591)) (node (lf 3557187603) (lf 14227767374) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 675616913677795340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131093) (lf 1044919782924877850) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214731791) (lf 1026943869403299936) (lf 2214731791) (lf 2214731791)) (node (lf 97926681079912863791333380) (lf 1022395190134030348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 6124994650483552600078) (lf 14832804045) (lf 14832804045)) (node (lf 2040049) (lf 108856349278240) (lf 2040049) (lf 2040049))) (node (node (lf 50031738707979) (lf 1116988373152989230) (lf 50031738707979) (lf 50031738707979)) (node (lf 51132727140365) (lf 1130531059885998102) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266394310) (lf 999917874062229518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260721) (lf 999913477626265638) (lf 3260721) (lf 3260721))) (node (node (lf 100617059360931) (lf 12214452278) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107586627) (lf 124807723647032) (lf 6107586627) (lf 6107586627)) (node (lf 7584194661) (lf 738672804677025814) (lf 7584194661) (lf 7584194661)) (node (lf 3244381) (lf 127558247841854) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1253511) (lf 123151745236999) (lf 1253511) (lf 1253511)) (node (lf 34638307581975) (lf 8486529211176512684116) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 76969974956044) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798679) (lf 122056125906970) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 15436128358) (lf 1812127763) (lf 1812127763)) (node (lf 56630687899719) (lf 138003608600588) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401323098192) (lf 8559982882616152113166) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260681) (lf 990906273405468704) (lf 3260681) (lf 3260681))) (node (node (lf 2214813711) (lf 116559910174766) (lf 2214813711) (lf 2214813711)) (node (lf 130305886822541) (lf 15234105376) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 81367618813972) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 1044942872669356080) (lf 3359035) (lf 3359035))) (node (node (lf 7046766629) (lf 1026932871938015290) (lf 7046766629) (lf 7046766629)) (node (lf 51132995510293) (lf 127558583386174) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927759) (lf 8560027923010472411158) (lf 7449927759) (lf 7449927759)) (node (lf 3506535) (lf 999917878491414608) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1026932871938031692) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 122059750137936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 990874387568115734) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624254603) (lf 13691297868) (lf 13624254603) (lf 13624254603)) (node (lf 11511308765289616048152) (lf 9150666042126304673878) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 882782497342472204) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712130793) (lf 90163174998048) (lf 16712130793) (lf 16712130793))) (node (node (lf 14295441557) (lf 1144009971319816236) (lf 14295441557) (lf 14295441557)) (node (lf 7047094345) (lf 1022407285298987028) (lf 7047094345) (lf 7047094345)) (node (lf 1859779) (lf 78069486714894) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 972867685371592740) (lf 3522847) (lf 3522847))) (node (node (lf 11476967587) (lf 1080976068271767604) (lf 11476967587) (lf 11476967587)) (node (lf 53331750395977) (lf 1022425978070679588) (lf 53331750395977) (lf 53331750395977)) (node (lf 9150666052578913616040) (lf 936830091722686484) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408207) (lf 127550328651832) (lf 3408207) (lf 3408207)))) (node (node (node (lf 172037) (lf 1105925) (lf 172037) (lf 172037)) (node (lf 26941189365777) (lf 8855464088253328293964) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441649815) (lf 639588117061419020) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 999917874599100438) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 1035945571099918422) (lf 1171471) (lf 1171471)) (node (lf 4765294659) (lf 8855473108646722584676) (lf 4765294659) (lf 4765294659)) (node (lf 53332555767885) (lf 999917873928011788) (lf 53332555767885) (lf 53332555767885)) (node (lf 1720444884832075838) (lf 118753161773088) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5972893719) (lf 14227767340) (lf 5972893719) (lf 5972893719)) (node (lf 6107553867) (lf 124804636475414) (lf 6107553867) (lf 6107553867)) (node (lf 8707908163813707907236) (lf 990869989521604622) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 891803990382477350) (lf 3309863) (lf 3309863))) (node (node (lf 125355399856260) (lf 1080990361923141684) (lf 125355399856260) (lf 125355399856260)) (node (lf 1008921229187940496) (lf 15234220080) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1941675) (lf 8560280123490093989908) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 936857579513495614) (lf 3211609) (lf 3211609)))) (node (node (node (lf 139271) (lf 425989) (lf 139271) (lf 139271)) (node (lf 12282388627) (lf 15033172046) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 7674521151578461880332) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852433461) (lf 8560027925209495666714) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288473613) (lf 1080987063388209159) (lf 3288473613) (lf 3288473613)) (node (lf 125907840311491) (lf 124803965255692) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612375) (lf 7305586271203111387150) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 14898675744) (lf 3162371) (lf 3162371))) (node (node (lf 10403094669) (lf 7822239238048180518958) (lf 10403094669) (lf 10403094669)) (node (lf 100344827939109294114947084) (lf 124804904976410) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870067985174806694) (lf 5682272796012252938260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 107756703383600) (lf 3473717) (lf 3473717))) (node (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14295916739) (lf 124809334456376) (lf 14295916739) (lf 14295916739)) (node (lf 7315693613) (lf 882787994900365334) (lf 7315693613) (lf 7315693613)) (node (lf 3473761) (lf 8560226106682844512324) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1253509) (lf 1105978) (lf 1253509) (lf 1253509)) (node (lf 93696104730988573316399126) (lf 8855473099850629562452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043081) (lf 122055186186252) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 972862187813453850) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 16107217008) (lf 12013707411) (lf 12013707411)) (node (lf 127008023060679) (lf 1022401787338113038) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401054597152) (lf 78069486583822) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 122060286918688) (lf 3195149) (lf 3195149))) (node (node (lf 4228128783) (lf 8855446057362144362542) (lf 4228128783) (lf 4228128783)) (node (lf 8707854109071898132620) (lf 16844832800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205353373736) (lf 972858889278324756) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506491) (lf 1044943972181000240) (lf 3506491) (lf 3506491))) (node (node (lf 11342766245) (lf 639034) (lf 11342766245) (lf 11342766245)) (node (lf 119311307530437) (lf 1022435875822960708) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449731119) (lf 999890386807996438) (lf 7449731119) (lf 7449731119)) (node (lf 3457387) (lf 1044957173300133968) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 8265096220299510841420) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 1022438076188426328) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 7674728322658879438870) (lf 958563) (lf 958563))) (node (node (lf 11476885643) (lf 638981) (lf 11476885643) (lf 11476885643)) (node (lf 11585104749883086422042) (lf 123159932829786) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 7674728317161321299980) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114393) (lf 936838887815544864) (lf 16712114393) (lf 16712114393))) (node (node (lf 84023517546404981246148614) (lf 100059450884140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14564270279) (lf 1022424877485293588) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076773038304280644) (lf 122055320535054) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 7674728330355460833316) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 639028) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192777) (lf 1044959919126413348) (lf 62128917192777) (lf 62128917192777)) (node (lf 909411) (lf 936830091722735636) (lf 909411) (lf 909411)) (node (lf 3244369) (lf 936857579513495608) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 123151745122311) (lf 1220741) (lf 1220741)) (node (lf 62125695672337) (lf 9150621000632472748108) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 666609712812425228) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 84665616826394) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723237347941498886) (lf 1008926169741606917) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 123709890977997) (lf 666610813397794830) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114718431) (lf 4161208352) (lf 17114718431) (lf 17114718431))) (node (node (lf 3825475609) (lf 15301640236) (lf 3825475609) (lf 3825475609)) (node (lf 14698520779) (lf 1022425977131155478) (lf 14698520779) (lf 14698520779)) (node (lf 57731273252903) (lf 8560172033800502018062) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 990883183661088806) (lf 3506477) (lf 3506477))) (node (node (lf 56628540203047) (lf 1117024657037197364) (lf 56628540203047) (lf 56628540203047)) (node (lf 8855446076609772716176) (lf 124808529051696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958059) (lf 693636809745448982) (lf 1958059) (lf 1958059)) (node (lf 3342681) (lf 990906273405468734) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598021) (lf 139646432870407) (lf 598021) (lf 598021)) (node (lf 11363716797751741530148) (lf 16107044942) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66526963769417) (lf 693631310576697356) (lf 66526963769417) (lf 66526963769417)) (node (lf 136355885383892) (lf 84666556481562) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 5436219409) (lf 1144037459110920199) (lf 5436219409) (lf 5436219409)) (node (lf 125908377247941) (lf 124803965452300) (lf 125908377247941) (lf 125908377247941)) (node (lf 139653010940122) (lf 999881590177972238) (lf 139653010940122) (lf 139653010940122)) (node (lf 3416479) (lf 972885277557686304) (lf 3416479) (lf 3416479))) (node (node (lf 14832328845) (lf 1144009971319914542) (lf 14832328845) (lf 14832328845)) (node (lf 114912724082829) (lf 1022431474957811738) (lf 114912724082829) (lf 114912724082829)) (node (lf 57731273498697) (lf 7674521155976508391444) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473719) (lf 127550328602672) (lf 3473719) (lf 3473719))) (node (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 124807857881150) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 990874387567869974) (lf 15906676941) (lf 15906676941)) (node (lf 3391845) (lf 7969930297422576746566) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384593) (lf 963882479369502796) (lf 1384593) (lf 1384593)) (node (lf 135252212596902) (lf 131955623329876) (lf 135252212596902) (lf 135252212596902)) (node (lf 136903762026649) (lf 7674584201973245181964) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114783927) (lf 8560172040397571784730) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 16643981317) (lf 14161207443) (lf 14161207443)) (node (lf 8486466154191170060422) (lf 124804099670030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321433) (lf 990869989521358862) (lf 15101321433) (lf 15101321433)) (node (lf 3326221) (lf 127558247841824) (lf 3326221) (lf 3326221))) (node (node (lf 4228046863) (lf 9371972905825460846638) (lf 4228046863) (lf 4228046863)) (node (lf 43435743043599) (lf 138002668584992) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404841) (lf 738671706507608084) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 1044949469739221040) (lf 3195205) (lf 3195205))) (node (node (lf 1400875) (lf 15033172026) (lf 1400875) (lf 1400875)) (node (lf 134705007239381) (lf 1044959921273897028) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718439) (lf 936831191234248726) (lf 17114718439) (lf 17114718439)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p31134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c29c45558a2a15522a9c5150aa5154628a85508a9f14542a741b1808206c20dcc041037106d602081b4836f01040db42e380860b8a170c04305c10b9e02182e685cb010c17242e980860ba229bc5130a6d14ee289853aa26b013c89a50bb8d5a42ea010c0410041431635690c48fe7014c3f950078086401a3fac7f50b591b5e36b80149cd339a475e816f1a4144e604e85caa26f192c08290038b86400a3dbc13d00761eda801c5c10146422a3cec5ed0a851ae635285f307061ae4801879ca26b038c8985133857e0bf2898c09d0189446e28a81d5223544be35386a913f944b62eb81a5042544ae02a8448a25314342878abaa24f0cc41c58382a24b196c1ea864aa2473a846bd825d1d91008603880210369448628785f10ce206fc2a1511f8276419a88ec7570e7b201c39e5015840a405288dc57d0cea441a3cdc8070f35446600c8017094605523dbc3ed0f6d445e12c864aa22b1aa410282a30531444e101907ca223097c3f1c7e3100e1d5a887c7e110361cea886c7450ee940ce819862c8e8320ac3a0510b83c62eca87ed0fd00d5442603590fd015d441e2fc8550a04f12dc81347c18f8220ac3e984ee8fd71fac40d8798a20b11b42235103900e1f8a376c8130dda01aa873d0e700d543ae03590eb034d1c36411870c9017209c405862c8ddf1bbc03547b7a20204343db8705904a1c12880c31108cd43fe03580a721fb43b437547b98f72204c87dc71d031543e687c90fb146612d453650fb896212cc51350f9953e28bc25b8a66a0bb1da43a646f7a0ba1bda87bc3b3011143d6126825113151d7640d875ca1e71954406c81b101a18b2878c8130f711c064118700a1df0a8c4f450818cde10848408540a1db209437b50eb8e4e1baa377c6ef021a1ff4384506580d641943dd50e7a1ce1bb2874c315028213b423383a70f72439e409879e8e53204c39450e58bfa08c2871c1350286108a870c29d21b6125a86fc3db05820bea20cc1eb034d10462088633083143763538251029a408424890db8ef21df43e550d98d520a9c3ec502ba0561f02861c67321851ec640d87b0a1af17a41c685ad0fea0e0286ac7db0f39434e3be87788fdb201c3f6507d8d520a9c83e50d189fe0ed2414c82b10521ac2867c6070da943361e4848ea1971aa40a684928f2b20ac3ca50838a1e420a864c6690bda1ac2863c1d5045943162e086450955430e08e8276a1830bc42a050bf88860a1a85ec327011142ee19f83d5098612aa85cd06500d542de38e876990261da285ac1fb0b291fd63fa88270f2d1ef63de876d8fa21db2859c3c9084542c62f386b08fef1fdc2d650af8bfa08b2856c38d0c1d42ae84885caa1530b7c1b8509da13a1ec2853c6350c92104a852c82b0f811ade35286b6a14717cc35b50a1a0561e5284fc0bd1a711f6633686b48dc71b8c3ec448581f604b2240c4550845113e240808509090f661eb83d900611126227863b08911ace2fa86a50cda0ac4359509d903620ba84dc6a50cd217b435945458a1e151284cc4690a15425e0fc81f70a691fce28a851903b11b9e37387f30b591f263e490032069425637187c8a127209c3e1509186820cf4018508f8d620eee1dd87c2a11b4214417508b8a2e146401850898cd61ac23c8c8070f213c360fa81ef1e19421e80287fe8ee30f1425a848e8e93179c370c6a50d651b7e2ef85ca86ff143c3b887750dbe1b843a187e90fee08942a2837f0b591b963728748a10b206c3f5500ba01616b2841c2f10a8942063f688070f6541ce35c9073044141fe2d687c7100e1fda83ec251053141ee1028251054141e60a38124a0ef0f0c21046b18d4a1ac23a2c8070e8941d635282050556089435c90738e8a201c41850718192031c012807d024d41be0eb860103b541b60798118a0d7014c0eb8601207541a633c86a2a0cf0a54035876b20cb1ff4377506384ae192c07f8280a0c30aec17e41b3808207dc0d9505f8e0a4176412871a81f30f6c25340f781f203dc325505b824a1a1409350018d06400282cc31d0771414e31e8649088d10a621484310c953b9e8298ee706123bb282bd0571d5e07d475e505783e207cc7655055a0aa3be418b8eeca0ab0c6418a8ef2a0a70c2c18a8ee4a0a314542a685ca836706540d9504b80aa412a827cecf061a3b62824d0491dc60c3c7794edb9db60c241838edc9db73b941878edaa09b2dec1848b7ca0970afc17d5049862e0c4c76e504783e20a4a822c4a30b95410e19f85caa0830c741de503f89fe186c1df503d80aa0c840444727904a1c9a81dc1f700a606540ed478790461e1a81cc2a1030a1c4e3b888270e2540de15480bd030540d6352866d05661ae2819c80d10361dca818c07d090540be33b8477088d1dbe415876e839309540e4827ea05b407c277502b90561f4a1ddc6df10590ed61da8081077540a61c584f4a027143432a85d72025409e22a84ee8a67144c29950258d0a192a811c6ad067e12aa810c14d0541407e80287d2a03b04740c0501b8a260b7c29d5019905a405e4138770a02b093414c5013834a148a808c38b09dd403e1938594a01b1a942fa82010d6616b4416900b904e1fd2804c251053d401e15d831b0cb2196c1725005905620a2801c6e31065400628a860103aa155a7ffc67f0d81163e19882f1070116362c680870b1d) (ReplayFast.packedGroup 6 0x123a8f3c0910061479630186c08ce317b4338882f2069478e2f99034a3c304748efc457084547760a2812490331f2c84a90d31066201c2d290348f93053440c84910b4a1f228edc66d0f8a425440688330b3e40d2338c50f0ce22032839c5f720e547660a682a10b56432a8ebc7e10d29475605e85f70445474e0b681711c29474612890c2a39f021c041848aa39b02f42fb9126a3970bac21251c9823a19cc240c3c30901471e08e86732165471619b80bd0bee0e0a8e1c147025547062cf86b0a37f197418d82e2a37b104c20891bb8cba0b8a8dcc469236f0f4c20951b585aa103a82ed05d048d46ce33e86c0a36338dc0b98d4ea2eb0f0c8ba51af8e0a1ba28d6c07d091546ae2ef82e4a353080c126829ea34f1a543f08772a34b0cfc26384aaa347080c14f47a7833a096212dc7a70fc220341f9825b0d29439e18b81f5074b439c1d251a1a12a20cc35a519f81360322892c33f2249462e33a918aa33b406435a519b82e213ca84ed09d08451ea6802848f0b461ac23c1c2cb0baa194c1e183f10f521e9488187830a3e10848ccc559232f0bac2a7518b8af6462a8cad095092113f619f85df05be456427e8370a317153c2aa85af0c02425c8c581d6a327114c348519187aa103a8c7c6010a9d46360cc81b08bc317842e5518b832a14d28c4c2bb05f5451e26183d522b2451c16f832d0912052420b51878baa115432983c3096e0b2c1f883530f221ea28c2c7b50c59460e2ff867b0aae153c8c0c1f90b2d45fe1e9840e8183082c0608230a2fb03ec82d517ba126123a8afc65d22bd45e616691778ef601aa8bac457084145ce40886910f5b1eb440a51718ab21a428b7c6a5055a0934370916d901620b28b5c099018545a6326855d0d251fbe19b83c90fd21fbc84990d50f6a125c1c38179084d3ee6714817f1f71459e11882330412076a8b2c7510dd5458e126829aa2c30264064515f8b5e14ca8a3c5df228d457616f84cf081d456e3758751048945661ea84c305be103a8abc11f0e1a1b728aac65d0a65454e26482df07a611a432e840ea153177c8545151813203123fdc4b306661fea8a7c4c3229b0f54252514b849a0a828a4c5df0cba451e16f85328b1f0e2c2c7514581c6031a8a1c79b0f8d450622d84b109dd44fe2178488a24b12fc252510983e2419a874c3c521c30cdc24750dd81f6049286bc64f08b61a42866c6eb0ea2091a860c4d307b61292840c4590d2141ee10282a08f331e6483ac7b1084141ce10087f6a0e30aec17f503fa12a123a81cc13f20cd408636b86dca02b115c348477186661dc21bfc5f706fd402601a910890571aa487048278662435a412c6a520e5208e35490389037143c8404819854a4372409c0dd21d1204633790c0901f17d483a4809865240fa403c6a92041163e2f7858e8f3b143c3ce48058d5a44923fec6a920291fee35390cc883300e420c47f980a241c23f3c2a320f51f6635287d88ee31a9c3b8429d8d520a7228fc50d0a3d042e01b810a8a83143c2a041a9807206a20d5c0390355069e01c81a6859f00ec16742cd80760b32168c03b05a102ae01a80aa815b00d405640a7806a029a054c035015102be01a80ae823f012408f410f806e043a05fc047017d070e02581c2838b012c0e241c180960702088c03702210b4e01d82d2835b00e40d641c78096071a086c03702191f7e354900885eb013417a42f3809a0bca35ac6a50d69150e28785428f1f209c3c747db904e1f7a379c82b0de51eb641587e68f0720ac3d6475990561d623c0c7fd0f051cd63fe87348e571ff439546fb8ffa1bea3a7c7fd0e9d1b6e40986da8efb204c3c0473390261cca387c8130e1d1c1e40987068ec71df43b147178efa1c5a3dac7db0f691eae3ed87aa8f271f6c3c947158fb61c523fbc8070fed064e40381928fe3201c40247e1903620623aac81b0ea91e9e40d87a68f0b206c3f0477b8ef61e123dfc77b0f7d1e8e3bd87a28f171dec3c547d18fa21fc23a8c7d10ea11cde3e887368e5b1f4439646d9904a1b623e6c8250f991dfe412877e8daf208c36b472f90461cba316c8110c591c8e407862c8de7202431645ad8ff616b2378c7f90b59064e391819280d71bcc03546eb8de201aa374c6eb00d51b76374806a802b1b7400a46db8db6005236cc6d900291de63bc877d106a1b8289ec2ad029a0a6c31586a5053a16ac31285a50dc21f0e41688270f86125a851c6a521450a66354829885431aa4150429b8d520a6a14fc6a9053d124e3538492892f1a9c24b448f8d4e123a248c6a70921125635384948a43143429045238a1a148a899c055226544c60279130a0f3014483c51078a2a441a86fc05521bd416e028905aa0d707dc835506f80a641ba84bc513212d41b601f906ca0c30154830448580a2121289dc5f3211103e635680f883af014c0eb41d980a607620edc05303b5077e02981de85ff015417f430380aa0c0a17ec05505f90bee02a82fa8603015418046c18d561b027ffc6ab1ffd077602981dc89531ab425444a78d5a129a256c6ad0959129635684a489571ab425541a18a320682161c5170585032602780c88aaf14542ab412780a2049a094c051025104b6028812c8257014409540c7809e031a061c04f0185031602780c4816b00f405a4119807e0462092c051024914d628985348a73)) (q (ReplayFast.packedGroup 6 0x35c40758dd5086e4622009c0131ae24924766830f1da2038c67b808d00fe084403181ad059202ac37c86fd0dea1ca43a8925b001e495c20c41ad802635c49248ecd061e3b440718cf7042201a412192570359090e046806324c5004e9248ecd061e3b440718cf7011a0844031926300fe4924766830f1da2038c67b8013001e03a41838ecf0422151c76981ab00d20c140d4851b05920464121853d0a964974753424380fe164c2368300802702341838ecf0422151c769806300d20c1405386f90dfa1bd4394875124b606a40c68013031e3a9c2a581d9042e090c9288607060211b42ca525183560c1408c906d005a375417f841b24a1496e1838ecf00c6017c02e8069060a146c16386d7031a063c753854b03b2164410b860704854926108806300d20c1492480090016023467b80e31da20c2476782bb24b649a617282e10a360d1c0d487290df202ba92dc5471da6019c03183e3080a0ff46b88ed5021a0d3c38486fb015d492610885471da6019c031924907c610146b880a70df2496638392570221492692485471da606ac18282e505d20aec803cecf06123b441d69006a493084428d926924b649641d692491da1496e108851b24d20c1417082bb1d9e496c1848cf701c63b42935c2790c9549a603180690e4a003c93252678e5a1bf292dc51b0422018c034925b24cb06a4931c72924c31be4053525b814a02dc07382110a8e3b4c00787250a1249662a38ed303560c14803c6a109151c962a38ed300ce018c1f184051ae21c4605392170219151e18a8ed10e4a038c67b8711062a3b4439280e518de038c67b8eb100fe0c44766830b1d9e0aec18c8ed9060a2dd45bb834706b60d8c17e853d0a8e152c2e58ea7200e49740c6818f1d3614b40da500784223a6c296819703691c968038dd506223b341858ecf0576015418a8ed106323b640d5830516ea2ddc85e81f903f63a9c74d8ebf1d62063c1368725068e0d941ad836318de084492c8cf705fa151c92ad2550b95496603180690436023492c81c08e4b0aec92d471186323b641888ecd06163b3c15d830505c614b474d851b062a3b4403482fd0e2214f42a580e51d4e31bc758818f04361c9292fc0ed02191c9610881c30e4a06a292ec06300d2086c04681c324b302ac398d0ed0e61401e1858ecf060a0c4476682bb1dae11ee22182fa83570c1423d8ed3062a3b4403e83191db2492c23d8ed306223b341858ecf062a3b4418c8ed900fa020c18281ab24b2401c15d82fb07a6104c1b0925b8e220b8a803c2bb0a52401c17183ab0b2d496608b81aa8e230bf42bc83b8835711ec76983111d9a0c2c76782bb062a3b4418c8ed900ce018c034830505c20b941a383650a3614b417d82fd18de3a6c20d853d0a963a9c0c781ab1ae205146ea8ebf04da0714398873721da1c4408f8009015106ae23d8ed306163b3c18c8ed9060a0c4476682bb05fa152c753818f062a3b441b08ed507d606ac92bc25d1d7d495604d80c48357019c03481ab24a60442392c72f0e49494e396870aa4a3019c02f805d0e1a1b5c08f818f04ca076c753524d857641c42bd82e488f7493403e8305249e3b449288ecd06260c1c76c8ecf0602494c23d924aa4a7494c03e92550a120ef292ac3ab0afa113a929c07d24a54946926924f1da201f4182925124a714241db5251a4a200bc0a38dd5029235c40758ebf0106019c16b92530df21c1c085825d036a3a6a929d24d249e3b441b28c6f24a20d1c014807d00c602a404680c519ed4946182924d2312413c9278ed1028e37540a48d7101d63afc033806300d249441a3836518de494c172851b0a5a3a6c12e810b0e121bec39580a9001606aa929d24d249e3b441829189209e020c16f847f0c36165a928c07d076e11ec170524f860a0c241878ecf23123b32926d24d1d9a11bc20d81471baa05246b880eb1d7e019c0348305249e3b4418483171d9e3b6415d906105ca152c28d852d1d4e3a6c136818f04ba047c0d5872d0e21493e23a807d060a0ef430d9247209d493623a807d060a0c4c1878ed91da2492e30d83bca4930c1418483151d9e3b4c15d82fb248f10bc76b52458122038406252438c8e18e414152418c4218a491fc6e120320a6285ec043217948f629682e8a477024405a523987b6112a91bc7b5103d48d61e483c314cd48ce3328459084148c63798814a45f03440678eb4a45b03740698cf2838f07940e3522b862a30721d2c1e3074948a66018bad0a7e30923e8c4c709b915de37587d10aed489e75c8f8109da3dea838c31b20e148963f0882ea447063c0d35037899e104a389c2a9040a40dc389829ca4430bac1c2521f87860fca90ec5f50dc1486e0bc8cf6a43307bc85c499d8baa267290bc6fb0e11484e85c9212a42b198435a52138f76118a143c1d5050d484607d8126a41f188c2d1848ea41b092c139520b840247528ffc7cb212a434c41991fe904b17d44125209834a1954290520785661f62902c5ab0541480e80b8806a4030ad435a51ff855a1adc35a85a50c4a0a828fec2b50bea1ada8fdc663101947e612a81d8a3ef0aa41028806a3eb053414f51f3834a097a8f8c3c5092126761658522932f265c1c5899ca3df0cdc2fb8386a3db17fc2ab481984a20a9440c51eb837e430a372c0bd0662089437285aca31719648c551e98b4e) (ReplayFast.packedGroup 6 0x4b7619182e2a5b7139c5be52c7807e4b1a96ccb9f165a09745ed52d78b020ef296ac32305c94b4e035877b05a51d2e416901705351b6636c874aa5a3076c116436981ca0da2967d16504814b3607283b6a5972dcc5b5825d16294b266038c21083e2d22963c0f50126422a962c5130a2a02140418590a5871f2c869829aa583054c0a88030a57f179c33086e0a57b419423047bd852a1ef423150478dd61db482352bb8b5e16dc11852b9828e10dc09448e58d1e147447252b785760b9295ac7810f754ace8038124888b10fc222864aa563401c096526ba0b649ac092506d828a41b2957c195036148ce1e49232a55b14ec0fd853292c30e6c1c98960a557177c16b853a8a3f193428f524f88b6198492784f2a5530f2424b51d7a3ae20ba953c66d0dc120a64148814a54b0cfc25252a3882a0db420952a1902a1a52408c50f10214a7e3e090e0a53b40ac8a0529b89ae1b0294cd2850c1545ce2f4850f0ac245ca94bc3db088d43ee37690faa52b0cc41c052938ad21a42948c82f0fc21a4280dc65d20354a3e26980f8a24b134c892528d81ae090405390ed0e95496e92d8690a5171a443d68540a5131b842d2829887cf1d543f0880d04c20f9c34a52878d264a163f08802a5071a042a75281a44a1b8293fd1030f8d1f963c987e4a4fb07ec0dc527b864e0b8a93cc57b0d4544ee178913b106249de3cd8380a4eb1ec43ea84eea4e70bc440d52718bce1744937c39b0c1549b61018298a4d315648a45265832a075a931c33f06860b8a80ec2b3203949763ed88008a3f15a428f525b8fb6205a92cc5df06e20de429980e50b16162404452578ab6147a928c63b0d45493e80f86b0a49b09240a582a0a4930b7c20b524787b6469291ed0870c15453e49e8937096224ea827c25d034d401e07f80fd0c953b3e10481d10c0208b2398c7310db9090e0a3824286f716bc2de837486e70dec2da83729d4f042c5bbc29310131db438547b981aa00d409c81110e121bec85c8733800202a2398c72f0382085c061472b81aa00d402480eb0ddd01a62db85c906ed0186034806500c21ee42304725809a012471647238bfe1b02388c2cd0ef61bfa36bc5950d37020c244458180fa12221b4c369077d152607283bc8a8f0c841804435867e453a215c62f0c76104a1d9c5af0b7a0dda1d6c55b15250d7e043807f07790a1618686ec84fb1a0c30081d50aa106ae1af836b0b95018e029814501e602240e5812480bf0a1431e827c80470fdc201864a80173ac402f8ecf06123b440058c6f060e3b341b280e50046151c76988091dad017e031830500be3b4418790611d9902ae3f6872280bf06ac2a38ed3060a017c055800b18de008c2a386a11da5018e02f800b18de008c01e85471da606ac1828063090e49342c08ecd207a0c3c0728ed080bf151c769805f1da2491c92741ad81c248ea02fc00b18de008c07285471da60c1402f84692495017e0058c6f004606ac01e80e5207a151c76983050602160428484888047151c76983051db2413c18b83131da23b34072836505760b848c48469076d002e182800b1db2413c18981ad1d99002e02f800b1d3601042a38ed303560c140fd83b31d9a48f41d680230576401c04443b380be151c76986a1060e3b3c2a38ed303560c140318486875b14b417241c58202192a02fc05f03890b1e075810c838b413c76c83131d9a0c140d6d18900c7151c9238ed280bf002c74d81fb00be19740dc405f80163a6c0fd85471da606ac1828b7516ee017c7678309060e3b4476683f70a5a018c34d85970b261a0424483ab07660b8c01190bc80bf151c769830500be152421a830080bf002c74d81fb0a8e3b4c5ba8b7700be3b341fb852d00c7192c0cc81b480bf002c74d81fb0356010481e830f1da2038c67b81b1011a002c74d85471da6018c034830516ea2ddc017818d032a0664753864b04360fd42158ed505fe0d4429e80a90e62070a009c52d0b2d002e3888ecd060e3b3c0d682110026002c6b883ad03f23a9c0c785471da606ac031805f00ba01a418286d708023b541a880af0df21ca439981a9058e04540ac8e43011e1b6c0778dd5086e04a413281c50a7a0c0236bc7111d9a002c6b8821100c61c943888ecd035a0844009800b1ae20eb40fc8ea7031e06ac02f805d00d21be437a872903520b1c08c80e901ea1b5c0478e428e4b029c057808f06a2390c0ad8ed48e2306b41088013001635c41d681f91d4e063c2a38ed303561014388802d02311c460318069060a49a21d6c03f0a8e3b4c0d58305207a02247678053060e3a9c766818f080a0eb2005c21100ce018c388800b001e029c37c870724ae042a388c21124ae1066033806300d2069c396870b0dfa042c00480a6875b018c0348305009e008c67b82e5011a146c93242c980ce018c005800f0e21090e21b8126835b08442a38ed300ce018c03483051db2413c1898ecd057606b41f184051ae2090c37c80a7015e00240058347021a0b8c384851b0e5606a2121c5471da60c4c76684051ae20f8c0339258835b413c76c83131d9a0aec18b8ed10346151c76981ab060a0b9417085df0a6a1964055c5090915004e10881a30a8e3b4c0d5830500263b64827831706263b4476682bb01560b9417085df075a14d432c848a8157038c67b808d0a8e3b4c18284050e4a))) (q (q (ReplayFast.packedGroup 6 0x425e84b81d8a7ef1a9c1e2880aa01f425c29a900f0a754e8632793a0a7eb14ec95681b0a2f742241e4917b10594fce0ea827ea7e30754341827ea7df156430641a18412073c0d053ed84fa400419090df209612aa9f5c4c109534f9496084a709520f849f4c34500614f9e0e981a0a7cb0f7c1a184a4a6131aa498453e3840244b2863c601218d4f860a686b70d6a16942d1862310554e8e800937104f944962fa80bd27461b8287bc3db22490ec61d890f6a4db09349364a6f8ad229ba9e3c28d0cce1a4a372c5f70dc91c3e098870ea69b04e49a647bd82861ef292cc65924b1457632e915ca37f0f4c8df45bf862216fa21ec1ed08794d461839350a447078c9114ea782763a9a8b9c66f22e5478633991e0a3b71a948ed46718d4a19c2413c5d1104d1de63368778a6770c649e3524182664cea395c1330e5544ee2f9913a8daf0cb436b44fd8b3e4902031c03f00c5132626484fca28f19748a353d98cfa4f629e1c31927854f0609d93c0a68f04ec9a3516982720432827c1ed209d14463319168832714440c9440d83f610321b5c0e106d54d7e0a2935e802707ec009534b864e4d2a28fc5cf0a3d20462f7881088f70c7423d522f81a648ba916c0df2459456632e91588f3b19a43ce47e78d521f9a932c1f724c94ade18d92b6a5c70c9497147238cf61c8a835c19520d5418618d90608ef30a9c3bc907ca7bf0cfc26384a8a7bb436c14f4387817a17dc15a86e110621d143cd82250b560e1a9edc32d09154f662ff87230886155a85fd00103aa42fa9ebc6010aa54ad627392b4a7ab0b849c682e4a6f3197429c440d864e4de21fdc3fb081a192a9e9c6810aa94f4602481370dd94f3e32c8534a79b082c1149138a797014c01881d302494f260719150a78f07d49e2c1430dd94f0e0a1868f08cd106601d877d0dda001c16642c9859210629e0c25d02211bde37b818aa77f181c1dc53bda30616329ddc52d24f94ee633b8450a76f038c06140a18142027c2e553b587fa4dba9d9c65d03894ec601781b4a75f038c1db53ad8bba172a8dfc42b082610448df844ca56b0c3c1f4834b0b7f4ad4166435386620d4a2c0c31d05f908ce0408580845708cc2df822a844717ac11153ab906a1ada80ec4a909560f6c2704717a03a1c5c41a9034a35746ac1bb53a98a2e144c17253a3a746060a92bc5cf24ad4e9e07f921109554e961ed84d709494e8e38a88329f733ee46a053a18cde115c8b9539f9a9e3fbc1be8fe6a73b17e42a7481b85e2157440d42c782620b1a9cdd05b01fe192a9ccc443024d4e5e06e90faa72b43b49b441c58bb614d2081c10303894e4e1a79391811a4e4280dc5df20354e4606680a8a71f0454245538d8bbe14d29c5c18f03814e2618f8088a70f013487d53858c0e0ed29bdc02d26f54e0e34f8699200d4e06047936aa6ff097414b537d81c603129bdc43705f54de62968592a56b4ad423053778a960c8417e537586e243e29b9c32705c94dc619082faa6df0aec18d82e0a6db0c94241536b81b20d340545369811e02a29b3c4c526cb0f542555363a00e049a9b0c71b03154d7e0798126a6bb0f542534285809a0a129adc19904b14d6600b801d01114d5e4048110a6ab0d440545353857a0b8a9a8c04d056e45e204bc13924bd025604a80970b954d3e21992668e1f03ac387811f04ca09629a6c03703161c6c38e87050dda000c086534b8a5a0b8a9a4c1f7255d1bbe01b86eea4cf051c908523b87a611421b5c36b24751e261948509077d1dfe166877f0f11488e056926724454d1e076825d02154d1604180850a9616529a1c3210a9644ca009c32700254d060a38433024d4cfe375843d8eda0a4a07fc43d01fe049a99ec0fb20f14cee0f68269052540c60409030a6730ef41db93378bba0de28c4c31b23114cd60ec802701854cce01d831121714cc620f8b4ca65f1f6c3f4532d95ce13b4574532b97ce13b45f153298132422a993cb6109da2d7a921c05100a6490a94fc3c5253d4c962768bd4a647033c58353218c122df298ecb1514e704f45c04a6f8ac229ba521c34d01b202ba4d7c515135e29cc1658a431363156c51f49af8ad2157451e82cb14ed26b62898515135a26c42b089aea6374c6c5ff830f1839442e98e910b173d4c7e0a0813916494c4e0709312952f0354546c08f014d26fe0a4840109150eb62898515152e0eb454649b9937e26e298ec1ef03d22e3298dc31706262fd2875c18f21d54c66374870502214c5e204836d05cd2a2e5448a8d0ac22a2a98acc1d09da3092989c09101852ece9898bcb03ca2eca989c1f303d22e82970c31f25c14c465c2930f983213b4610530d964a13b4591530b81da1eda984c7f70eea0a7a983cc13152318245e24a898a2614545448a930ad22a4253ccb1d07da2f72539c5130a2a29f4511ca730ab629e2510ca251446157451049bf8ab626fa982cbd70d1e307a981c76f0ea54c065e98bcf069a2b7a97fcb5716a6097458952fd8a3a2de297dc30d20114be60268049167d4bde06d90cca5eb2dcc2748bd6a5e718e432285150a2e0bf422652dba5e22e0c96d8b80a5e34bc427684eb183d4bc660984e9181d4bbe2d58494a5db144c28c92eb83f606d2974c39b05962fd2973cb7907da2e02972c3c909214b8e289851707fa0b92970c5150a2e10bc17f52df86c2) (ReplayFast.packedGroup 6 0x46641c0437fa46e27641bf82a513fd276e15282ad13b5271e15989c686ff0dfc4ff5185a48a4f241bb498986560eda1bfd18506fe2ad4a76893d14ae478c416901724da26aa372c1bf0dc90dfea7689890d521a241f186c9156253cc2638a330ba20dfc557872309ae53c21bfc6670d52143c2b09231150e0f6ca53929b09ae25e42de8a57040a06fc1bf94df0fcd53ce354868907c6533ca78ca87089e115a4c4d23704a209344c452efa5de0a828c2d4ed0cce193c54f918513fd53be1018806a9db48dc4ec54eb8d52080ca14c331285147860df9462a30b0a9412886a9078a0534a74849717cb16ac2d39033100d115e12884570786199c32782a523c22f948c254e9854a09440a68d9aa9cf198485854e58bce42228f4c6a70d6220bc8f4882ca463193c1e19230a9c70aa43fe510f8b9e08e4904910f225953860d292090fc6098aa6fc14b09594c0e1268203034a0a7c9818262a9bb0ab493644218bf21a0c21054db849a198491fc2ab0bea081491f54d9901a1f1424754d78b9208c2a6ac29f29a71dbc3ee54d1829a1aa48fb8d9b0ee650fc24b54cfa53616f49d254cd905a405c936546b866e51aa91bd4cd246e2ad415689fea99b27fc4d59237156a1984a66882d202e49b449e5075a0ea20baa66c6b51569532e26392a4a993176c29954c7839e09faa62c64913520d0c25654c385ae0b0a22ec64f08ba0a4434a53e9a7ca4fa425254c182a60d1425654bf839e08b2a5ac5f30d611e762ae879c8dcf143c37354958aba48222a2c5ed0a8951c60419470955715a4555504783e2411aa15c33f27491086332845707861ec43f084212332405291bd42b0c9e52f4364868907c6113c49e89ff13562a1ca5a8a570d5209341e184570cca48dc4bc82a917ca40cc93652378cca115c1e1827d292a156491b842087cb1f8432786630ac247ec1f28690a97b0f6c26b929b0b7a52aaa5dd14529730aa405e8d34a46f48dc80a54b78b9e1fdaa15d42b296e1a241f1844f225e193c54f89ff135625e454383c5049a0aa48fb84570cca2f9481954b7a856136ca1c54b59562295c54393a1155d52c63b791f4a8571b24a588a9f127a27fc5588a5712f2080c154814d047250aaa58d4b50d121b24301867f04fe017c31a825527b208b411585b704160314040807f0b2a06c429a893d1562174ca5854b58d92075454f893d13fe26ac5588a57155e080c12685d30bd2053419b850f261152ce10182a904724752a58d12f153e24f44ff8ab114ae44a410185e9066e41fca1254af9466295c1c68ab09337266c4ca544f89ae50e24d4c255289d266e4d4838d133552b633e864aa95712940b084aca9530f6c26b84aca94f180c94dc67d253552967588dfb02e6345a847d08f0ee1528e0a691ff092147a6406909323d13bd68628ef5095552863419106a5131dcc417928889fb16a427e549f82ba0ddaa4ec3250915526e19f84c7274952662bc861ca92f0cfc26391a5218a3bd61ef83e11dea172a8f8d0db23e1525617582f120022abaa49cd371c2e05cc76a44b5829a12d2a48c4eb1ef1523e0348230a53b0e4c94e948ca88f4f6c1969446a91b12c4874548b8bfe153a918c66524624052174c32505d152263f887d6a90f010c020853aa90b19f4223502ba0561dc2a41c06d0061477e1e191de897f0eac2ee84bf29030cfc1bb547f8af209f28fdc50f23f551f62e0864aa8f70f0ca1e54798712142a91cc4730cee48e2a3bc55b140d068612a81a1039e065c2de822ca8eb177c1ba5473807a00fc0b55471824e0a02928c63324a12f9e18b86ec94f329e45f3546f8cea153aa36c5df279d51ae2fb87f6a8d3014c02a8556a8cf021c0ec43e78cce092c1f35465832a0a0aa31c5e50ac2198c2a15461a2a208c2a2fc39d01aa183c2d18356a8bb177c299545b8ac2198c34954598bbe14daa12c14d284950f6287943c802b1cdc00a545784aa068288bc02d005e445a77ac20b041200c23d5c38d06a518b61f68ef487e30fc43d5862ca8ab0f6c325545389a64a5a373c5ef0dcd514601782d727e9513e12b8030a02b193c80a54098c9e50229fbc64f27ed51362f49442996b3fb41a68cb4a02b199480a544b99220d2c6475449810a511e0418596a88b173c2b4860aa8870e34305451f8a3e497692e860aa8831dcc24a943f8b4e2032a1ec66f1019507e08d8450a7ef143c33193f69f3717fc33d85509b371aa43e287cb101a434c2d482a087cf193c1f344b5896a507a3f7c2f10fde20426cacf9b1b2a366aa1dc7230b1950e63018ffea3bf19948ef5437805a0552a1ac10302a950ce0598372a86306c429b4c939f4e0d3464950438bba410aa17c681220d0d661988358a85b115c54e542ba3aa50948498742a85317643fb4f9b9b360fac1f78f9a9b2b36541f48d98a84f05b47035425878a0cdc24b50ad8bd242b2a11cac9157a157456154218ad22b12a0fc3c506661252a0ec27328371d6440a54198b9e15a428f925d0c19505e37987dca82b0c9417254138bd61832a08c57b281f19d42a842bd857a0b82a06c4c1251d502e29a853906360aec2ef82e0a813199422b8694a80f15640d18534a80b052408c540380aa0be401854018ab62b1a7d6c147024d0a1e34182869b373eb46cd83ed1f394ffe82993fda0f211429fdc02901894fe695685950a65)) (q (ReplayFast.packedGroup 6 0x42dc1494825840a2092ab1cfcb02ee35421c3c2eb070d55862fc86011305487e22a921eaabf080c3ef546b840a51aa6cdcd9b092d557641891fca83f434c41a90a2a7fb18cc31793fd088d09de13b82eb283d556e22a8a9aaab3179c35b4223840208e411155578ab62042411c11d10451fbe33787ee94ef29dc3b855558bfa410aaa9c32103f6165a9f9c6350c5e4fcaaa8c5fd0c3929f6219844e94ef450c8e2496d8bd217ac4b64a7194e229f42ae8a76944729bc511554f8ac2156c55f518787160cc48c3527f8ee249fc4ce554d863e0bfaaa5c6770d4548f62f3923d216155260509434aa8f485c1635545804a049aaa1c0fb2a8302640aa553f8d92137a813c38b204d54f633086b0aa77156490455398cba14d20cfc19f04b154de1258657101554d62ee89f0a1d7078c87555338256049433b90068a2304f40768510aa6310d4289914708524562870c3c921c154be3f88774aa5b03ac377552986661fda89ec2ad227952562eb9494aa4f513c9d154518bbe5142821c6ad2085451e2649146a933176ca4c44c98cba1322a45c66b2a052676329899c8a8b19a42a2523989a648e29f3c25527cd48262eb92088e63012c398425b8ca2096aa2fc07f0b2d507619984b306ad44462eb9209034a44428d3c5d5234d50260648d4aa7bb4734977d0d50eed436619483b68b5319eca4544f9aa12251a22bc7c50f96203486985a9053d089611283e30d1213e4365844f08ae0dfc22d82250c9e199c12889a5054a0a3434a8817102a405c3ac926d21b209ca22bc6a908ad1eb604293dc8e83036ca2f44f9844a06a454e82a5023a50244e242f78bd2298a112c2f7044a13e425794ce89f30bdc364822505ee135c1ed94cb0cfa479432786670d960dfc22d92ef0e820e6c2e892b30e46199c12889bb13020a341518695102e205440f90170eb21b8c3f384f904e51d0611282f709ae0f6ca65867d12ca0a9410287ad148217fc3a052ef8cce29144c189c1051a1a5440e879b239a297a3a0c45b148a286c3d687411481469e165835285ef0bdc369837f08b6193c0d48667138a251c14682a5234e49b2949c07d076d46b604091ac86a70e2c1a95285896e292217bc2f70d121b525f4c7f124410f962b49293250a488217bc2a5044a43dc26983db0982430407c8151065e4bbc32781a90cce094435482651492298c4e285d10bd20e341468be907ca2b1c34082f708a64cf434a8451103a0bac93b42f78d02142c223844b05ee04949eec07d07712fa626984c1218203e40a5832f128e080c5f49308a5df06a456552b38bca1584a9352218bd20e4c30551e18bca182a3a3c20327b90896a0e86c90449166e19887f4844b5074977867d0cce2a94365837f23c225d415182050bd61eb45518a55072602f4112855921ae20743cd87f10706166c30542258bfe1544a4581bb05d608941c290d50e8d4786a0e92ef0d960dfc22d91e1154a19f433382510d52479452a85e907260a9449d85d307ca2a8c91095292505488617b8443085e38547de83bd01c63b4c0b98d3487cb15841f288030c154786959837f283a4bbca968aa48e8317ac1c980bd0e8213bc0dd87d70aae1e6c9104741817a13bc11287410fa51eb6333856123c21eb486b552da83a4bbc22d864f0cce54b43ea87e10d2a0a344d3552daa0a2952959c6cb2839414e355867d0c961144829814725654bbe97784b12a571b2c1bf55298ab2549e94c90d6a5df0f14327866725dd50760d4941d15514bbe15292eeaa4b07cc946511584a24452a0ec64f0352199ca0e8a628533081414c50ad8ba242b2a0ec3c5283951162f483932889548e15d82e2a40b405c8499204aa431164532551f8726183aa8ec39b0ba2183aa8dc5e70c15546649884b7126d545e2e88930a4df179c93755158726291294ac38b2529544e1988a54a93317e4a4c44f982da13e28c9c65d22920b7c2ac9193081d5446262935caa1f08e44be5205a40a125a264c4c9086953be12894eeaa1b0ccc25990caaa1716f41bc53c78ca24f1aa84c6a90406174c3fb52938c9a4a4a50bc3930736285a4c9c39b13254f861928416a513080c48a50d9823a24e240cc11d15090f9e162841684c3206424941a9a1b20a9c128866725121f843ae8755247e0f9c48e828d0ca24f1c130825f04e609c40f481a90e160b1a0d4c18f0351444e22c84eea1b3444c869883521b144f689e901927c1541e86988350eee42541e486e10b46125a3bcc44b0d024182396c5fd045d14468d7810e8387158440841a98e6e1cb40e1851103510f9e1f3891d04061de42f9899eaa0b0e4c277550184065402a81c5f30dc153f62fa94fcaa03179c3bc54ff8d0218042a854fd8be625aa2a9c5f90aa5478e153926d21a620d48f18a54a9f746242a943f18a1a0b2c1f854798d22182c2299478a41708e490554f981620d041bb54f38bbe4244a798030a813199c146824b281153de340844aa9eb051409454f385ae0dc28f7c0bd23dd4836146920ca507180494154f18bf21a042bc854ea883094415052ef84a21a9c0a694e928824bbaa0ed4e928495026a0e94088a3f15a428f54eda806155aa66c5af07660de419183bc8dcb0abc28786e489fb533495f43e7851a0a9c12886610d524a2427e83e6a9bf15742eb94e0a46f080c3bc49f3871a27ca918c3310c16) (q (ReplayFast.packedGroup 6 0x283601f960c940f15742ad8ac8937b28440b6816f15e9077e81781df137a0abc152895f2c3a145450489910a26281c4938b8d034a0a345068b58940f0a945034ba584224a325c9c26f16752e364938513140e14640db8ba513212d665c88b9f04ce57345c649bda05e27a24bfc5130a2a1b44369858c83bf40bc0ef89e892a758045d0455f8222013418691ae83bf25fc4a981df205e587c5e68bb716b22e4c786803916ea04fc06d85130a2a26f44da885f0abd587e817961d8b72170c28a903b04592846598817915f12836508855b14192fbe01f85190a2e026407a803096b316e42e1822d2b9a2fba4bfc1df0a2614640db897f176e57a45c98f0d02c605645708b592c370844b0cc08f251925fe5f785c30b72254c81795cd0459254eaeb81df0a26254c4bf8b92ac0309b459b497fac0225faae6c5150a3207e40ed455fab9a157c8ad5617966a2d3429f8b3e974b06945c841df8a2a1464817821703be2e9428a81bf158d28363678a0caaeb55d45415613ac263002b08d61116f548ae9158319062e303a915d22b18495856186830b18494b7e289851725bd584e60e853f175558465b6853f1711583e81b82e2ac1b56ec836560b8a2a145c17e560997e614745cb5607a18a43e2b02cae315d20fb456852e7a5ce2c52b01d2fd17115716ae28bc2ac03069448b54d3a412534c93655ff97322b641a68b94abfb2b8c1a78bf4a5474a8c17155fb8a26145c9d482e7099a56d2afccb4d02da2da2a41cad716de08445b54b2f8a32145c03a948295ef2cbc57b817316a157de0fc81d896ab2d4c5aa821115a957d61969592abb3020403f9592a05f27144a395d7205e144c56095d924122dac3ee876f2baa284aaf9cbc5173a084457555f1976a2e441088adeabdf07b40f88b8eabdb0b1420a55eb82ce103aaf4cb93179a097458e55e78c7218c430d86a2abcb07c406d8246abc72e8c29f8bd0abc30d9417155df980a13ac60055dd8a2a145c21b82feab971014ade502fa05e144c5608515158e15743678acca5fb4bf45b5540189662aa2817c5130a2a2b2c81792e9a8022b02817d02f138a18e4323851304fe06ccaec8b9ea05f18e4323827f2b96570496285150a2616349218acb0b8219142d8863103f21a843688591217a2b0455a832b205e105454192e92aee2922817d06d205e4d7aaedc239130d576656081a5128d575e2898519036d573628985152b995756126926d040605c414f55d384ba3a9a817d5c10a2a144c2c6803f022e191431881f90b2240f485e902f081e131426f46f78dee02a2ae8c03903da43eaacbc5c10b62565aadfc5190a2e56faae7c25d173557364da855b13790a4e06d8292ab9718e43238280ab9330045f9834d15c9571e0708088ab8b2c641f68bb895232a4461555c383f21fcaae0c5130a2a020403f8590ab7f4b0486255bd864a4ea2addc159022a058c8015307a60e30aa990cb8926422dbaadcc24d0caa080c0d2912d223a097aadbcb9d0a3a2fe2adac5c10c8a144c2d885170c620c8c192837708260b9a8b4c00922d14ca607d9328ab67092c13855b1a35a443e19483bca11b080488743b186520ec42454545a19242342a255af86fe2acaad6c02f03a60bf2453c37f114d4a8633084b10c9e42dc3d492a0ab5742dc34a502593524092952c3db254956a68648a08a8d3198494893ff8be654f29bdc5ff0cf651a22bec57d28dd4ae618f937b25714d76028805508a118f631e93fe897b12f49ae55a78d0a095432542778cd206fc35982b1106220bc3f6875d04ee1512ad2c2ad2402406483d43398672125a892c2b52249568e33c8804a3bb03cc8ee538980aa4e228d3c4b7234d0fc632984b707e15686272838b076a3fbaa54d4a90b7a4a6a411c251104541f64169017105e1d54418873d2206175c101824d0caa0694904907d0426097cab782630a460c4c0f9911e844317c4110559fa7ce14ac2a851d1854a4742a83c16f1a711b861e49507240a0a8441685a50dc1567633586e0a10719bc841559b8cfa4792a3ec6ad28fa12b2255d0c50d5a129c2558343068a13844d4867f0c95566611c90aca96f1434a5b559781620de2acac627092d564e28a85130b251bc628685d506621bc215fc5570aa20afc9b8511585b219740d893f526f216d42ed859506420b0a886c65d0a2619fc35585b704160f6432593f505b226a2110c2a3222a06fc8868220ab2308446f350838bde420aac7c3370925563616c93f4ab17024c01851a1a342124aa2ac6ad28a9562615686e0aaa7155caa98550ab0f33f40bf8ddc903717bc40d46db8e0e1b6c02c810aab07560c4ea558593ca08945055583844a27ea394c1eb04821d3439486ed000a069aa35c6a928d556061e4814d092d51ae0a6833728d61dd43e3957faafe47da2cdc50d0baa166c893557f8c56125a945c66505e217bc945557d81ca4102840c6652101510e2f49442a0e71434839557b830e062499f5579832e0832abbc37102d20dd28bac66522e955d6509822513d1430626090c0aae7074ca17556baad62822ab8c9fd0352275a945c55d2515510e2b49442aadf085406b8212aadb27dc0d489ceaad706a44f147a9a14a1ea2ab4c9e50352282aab3d48d2acb0eeca5a48258556209285bc45b06fd41ce2eb9072870f17e4a17854f03760e1a149c13f0316) (ReplayFast.packedGroup 6 0x2e9221ec0430c8a144c2d885170c624ea4171841329f204548454137aa7e0ef2089cb4d061a2cfa087cb6116d21a3c5ab40bf8a2a26b44dc8a070ad226da056c0bf001e191428985170c622be405693730226043c96f8bdd0825043e00780bf15f2044c58a8b73015a0c9c08795930d422cf45e7813725da2daa09bc25d1239043e5b98b6f03e22df406f8b15027600dc28b851326e60f8c19382e3009e010c2e085b10a3207e40fd8b6d16d64b2c025813717024b8c1bb8091006203a408787090e1642e421e904d04da5774598413780962dbc06f8b15006e114c18a8b3d179e43aa089c5130a2e02b419382e326e6013c02185c10b621464ae584091702119c5be8377062a0384048803101e6044c59890bd25da04dc0f081f916d62dcc5b68b6f007209b40c780df0e61119e28b8513015a572c5c0832705c60d1c28a8b8d0c36418456b859116f62dcc5b78bcf03c20134185814317e902b6233832327522e3496f95d70c8a18c4a4180ad17de104a056cb8d2bae520c5c495cb015a2dca233c4672b962fdc5c04a7387c60b9a233cb7d08ce2b5c06c8b1517120c5caeb8b6b03de00e402780430b7216c4990861d290621145399329166204c428985170e0240241f18bf9868e0b9a539c84515ae2c545a88a8d0df205ac37692e314e5119e58a846702762dca233cb7d08ce29be06f8b6e8f3f1914323815d0209119e5fc804f0a2e14640218091006203a458a8b8916fa0c5caeb8b6b03de144c2338a6f05cd119e5c495d716d607bc01c8b7d062e2fe485c87bb0dda1e7c02785170a32010c048803101d22c541a3836d08ce56f4537c3e30ddd119e5c18b15062e191428985150c622e0420984e707d60e9c537846697f3191428985170c6201340248b7b16620c6c95b95dd25452fde5b98b890c7218c4229868f0d4616e42d893210c3a2b225fac0d7201102b6289851706460b8c1a393a907c62e3456b92df0c8a18c45c084130632050c347847b16a242ec04780ad0df243c49e1846309ca106c26d8b8497e71bec3dd4befab96144c28b82e3068e4ea41f18ad700862fbc38486fb015e035c5b74bef962a013c1638b31265205aa5eecb8d06462f3c56b8b6f01ae144c28b82e3068e4ea41f195cb162a2dcc09d80af0df21c1c08892ed25952f3e289851925d6520a4dcc515137226b205fc00f179e02fa28fc5cf0a3d2f3e28a906116f60df45be8b850a26145c19182e3068e2e3456b93910df21c1c9d483e325be19143188bcf162a104c0b582c7269e2cc25e7d0f1171a2b5c066803506464ea41f180430a261464ae58b8106162f3c598841f27a204dc0f08463036a1a245b5959303de2e225e7c0b700a256ea05fc00f0a2a02fc8308b7a8747418460040bf801e0e8c05f4a598a26145c1f183eb05ce304c1a3836d27222b9a380c1312a591bd618593c4817f144c28b8b7d06462e341718ad7068e00d404680cd01521be437a8701017e085c52c95c316da086c5b74a59808e2e241868a591702572c58a8b73027607d43764a59808e4cec5b943a3801e0e8c5c18bb917124b8c5c086390a2618c45e78b730d461a3c52c4bcf801e0e8c5c192e317722e2431c85150c6229742ae86a314c12ee62898517064e4dcc5dbc4cf05c52dd660f841f168d0e8e184800f16ea0e8a5d3c0430a26146428b8073010e0c9c1928031036a2da45b080e916a604f41f581ef0ddd1bfe32285130a2e18c417382e3064a104a1d1cb5102ba12bc06983890b82144c2d8851706ee2b5c171808d069e02a419286ff17021e8c27383a296eb05f45ba4b958a2a41825c6c5130a2e0c8caf041a780a203ec0d34b798d42163259ec6450a26145c318832725464dca58fc31f2bb91d3e517814d13e1003e0078b1f02ce003c58f874f01e6051459e86450c62103c08c4b5b8c721914028805508992cf659e8bfb08661d3a5accaaf14f612c45514b3d801e2c7c9af874f967a1d3c5bc4b03809e479a57ec14915c70ca4244474f801e2c7c0b6817316b611ec581473581e6422a393c13504da2bf414a87350ed51c0e30d858c88f7013c5f7446588c242dc232400f801e40bc5e7400f88f62f3c09d800f167a03acb0e810b176e03ac0248bf5179e04ec01b85150a2e1c0c384870d21720c1498d830917e60bfc20d811f04ca09b4ae68ba6801f11ec5fa8bcf027600dc028874f16b21c245c6800f1606011c37490ed2bae2e5412e934702162d6c07481a715c64e44afe8bf8834f146428b803d2b15003e28985192c1a2d643848bb908f62fd45c6874f00a22f3c09d803704ba4d1c0858b5b0006003c99486e9007a1c9c5718211034d2d6623d8bb708f62fd43a78bcf027600dc31c85b90b6218c485c804d17e62d6418f832117ee2ffc351868f177218743048ac896b300dc23d8bf50e9e2f3c09d90b9009a582c5f9474f860a0c541848b5917ed11ee5ee8b5b01da2f3c817813b006e145cb0e810b0e121d3c5bc8bb901b63a9c132816d02de2fec59e8b0308f6451407180c517e6085c012804d048a049483c90b90c0e4b14b0a561d979e144c28c961c97bb2f745bc561d84ba58360db8b94a05f07c45dc4bdda05e2f72b00c8170d2140be0bb902ea35f07cc142502fa7922c0a5fcc16117f12ede5fa8b8d81ba2de25acd5dd17e52bf60f3826d0381284606780db15f9))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc5cd410b806a1ba438285130a32145c9d482e7010e0d1c0548009021606d4ae74283815a003c01092df262a0df4986930f09ca035401a86390c621a8c4a9922b0086191428a84ed17a61a3c0fa86fd093a1c2c600804d050a01ac37c87bf08c60f8c22a8a5927522c1c039808726520a0c22696131525118e231841b09b51c2e056800f0a26145483892b708860f8c3958b408dfb02b4007802125be035428a9327074603b404780350a26145c02682850dde1be41f18bf901510df605680d5006a254c007802125be144c28b840905ce4adc1a3815b264e023c05486f906fa0a1460184ed18010df61be81f526490eb62898515075a564a37bc3af2b8111ee0f9843d83e22f6a1d6d5e70b210e960549391011e2c2423d8b6086fb07d45e9406380a21cd2030c65529c10086056800f0086191428985150a2e18c4010832726e60b8c1f18413022e0d1c9768061171a055c05989a1087a564c2c8903d00a2013c02280530d12181c4ee83ad00c6303c5cd8c0316122eb4184803906fa0e92031c81316be05b45a040618042191428b800f0a264dcc97686310826045408b80ad0fe627bc03086fd17862f145c7814109d21bdcae6806303c62e82031c3271786145c289937307c61454ae6812517424bcc59b804b20e2018c5dd46f7801e0c9c289851705c602b44f79373022a0d1c0218519248600c404586f68dfb01840568021001e0c9c2d885130a2e0b8c2e0837713de19149b992ed0c62104c08a8347022e010c28c89ad0e1601440928031011602a437c86fd21da1da43a8871b12a6099497689b70c36099428985150b1a1a240c5829525e926de2898515173608445ea95e5052a181c344858c8e17003c01083270a26145c171937325da26b403080ad13de1fcc1a383e30a2a4bcc4ee90710e162d145cd8211015e1bf43a88bd52bca0904303817302da085cae08b0922d62d824d6d5ef03d62e42385d2f90e1608445ce8b33172e13a4031470ba5f24024057830b21da301438d84e903150186056802115d22bac274806080c70c2c4d6406195ba4bb456c81eb0fe602b40a0800f13de14548308ae5009a0c2c87d4021815a003c0308b8d13de02b44a9800f008601845c686450c620c8c9d48413022e045401081250e16145c28c80510062022c28982e3068e0f8c056806308f62c3c5848b0b159e4d7c18c84e90152106c5f9846080c7003c02180510646191431893a908262e3431c86472006038c8a2806304fd1c2e007806106464ea432286310826008402880b714190086007806106464ea432286310826045408b85130a3200840db80ad019e1454007832325e641c44f089dd25f24ea41f18b8d0fe61c2c5788ae915d62b4c5728ad909d2107c0f792bc8e17003c5c687f3015a033c289851706460b8c1a380430b7214649c886f90dda0784885870b00a600c406080888043003c0308323275219143188413022a045c0ac80ad001e2e3419193a907c6191431884130a2a4bcc83889e11372010c28989d3136e008480149d3815a035401a8515001e0c8c979907125f2144c28b82e3068e2e340218519009e038c0188089011607844e949b9959e2b4c23d89b893df036c06a8adc93a727744e949e1ac2a300c18c8c0a93bb05040998b4493a71ba487680a915a626e60b68ad4936f1fcc97c8b0f16122c2c57d8acf15ea2c1418c814109d207bc06a89ad883e4af2398c04d00962ea2233cb751809018600789a10e62018423349a1810e01c421e47318a2614640da4467815a0eb44a9922b25e2003c2338b0f15fe2bec0fa803921f601340228b05063610f2233c467015a0eb44a9922b25e2003c2e085130b62145c0238731134226b45b08b6916a607d401c90b90f76058c9e1837714e526b60ac84669343011c5e98bd717b62d5c5c881ef02ae00e43748adf21da4e4a4a9c14111d704fc5ea47f3807200d456c473182de02b2385c1e10fe6442a233c0ad075a48ac00786450a2616c428c86310dfe104ca7c93a9010e06d4233804702de1c2c5b18ba716251c2e2d8800f0dfe1704a4f44678c62191420986390d462c3c5848b0b15fe2bcc57d83eb0d1e09744d043ad81ba4c8a030c00f009e10f403092452b690b6e535855d14d1018600785c10a2616c428b806105ce058c1bb42838c72191c28a851905b5018623d800f009e10f40438b95015a18e432385150a32018414182db8502076a141c519010e144c0da92f1221657e42dc85b10c3a18e432382830c8a113431886a32456144c16d8467075a2a242ae89d288cf18e432382830c621a8c289851508ce2b244f0855b13b90b6e31c86310d4602fc97c8645089a145416d8731027e254c385828d01b623ac87d492d984a4cc4605473197462e4c5e6470ba452585c20f826917bd119e08784670d1e2f4420f8b3a88cf05b45a242db817e0eb4544828d2bc5018623d804f0a2e14640078043022a00c4048808b087a021c16d83e3172a56fc8ee935f0836099428c8513036a18e431886a3245602b497885b90c8e16c428a827f03b2187410b80610e6226b43858467140e24b451689ef029a2d524d6c6390c621a8c9828a9115911cc65738bbf173207cc5d2470b81ba0d3c5728ae915be2b64026814303ea1a3c01c906688cf144c28a8a3d147e15a451a4061984a2f2c5788b9f00c2) (ReplayFast.packedGroup 6 0x12c6fb8b4b16924f3406246ffa09e494c9a346fd8c120c5c8ad46f7a0da0fe4203864a852707c414945938d1e1ef221ec1a702c6069c21e815d004226f45a8443d834e1e7c01e85190a2e2c0a1d1c0170189069e0d380d700422dba179c31f05f9069e0108ad6822719b412886e0815b145428b858080cb0adc179402193de4914508400f801e02b401089ef171a1bda010c0ad001e0084ae592e3034e16c437f85c106ee019409c95bd07c6144c28c83a30226078439a86fd0df21c1c08881b50b264b621d1c1a700ca003c01092e32b961bfc1a395bd07c602b41d1841f15da4b8457243a3815a003c01095cb25c6069c2d886ff0b820ddc3858173001e008419283a3180e57745a443a3a5c22cfc9a78b5c822702b400780212b964b8c0d3843d0b621bfc2e0837700ca04e401b83472b7a0f8c02682eb0dd20c341d1841f0dfa1be438382c70b262da4616934f02251bf6056800f004256f41f192e32b961bfc1a380650b6217041bb83a3083e4e4437e85938a26145439844638a26145438143a38a2614543988af0834f0e8c27280ad00ca04e40078021064a2e342c98147087a1d9c0d384eb177e3064219848917a61a240f88721052d069e00780212b7a0f8c03280ad171a164c0d38463012e1c2497183a3064a5774aef804d028e014409c80370086304c184816f21722c2c0f095c68b27003c5c683a3015a019409c803700424b8c2c987090ea2304c5e28b470092309c97095df061242e40f88bd68ea3003c5c683a3015a13ac5a0817517c51c86289851904ba06dc5cc45938746019400780212b7a0f8c056859309d60b1c5a0459380ca003c01095bd07c64b8c1638b46887b003c01095bd07c601940568705012e0e8c97195cb0dfe0d1c20682c7087a2e3423181a7168213ac5a344638746003c01092e3015a2d7c2758b62887b008456a8ad3269e2bb21d1c0ad00ca04e401b800f00424b8cae586ff068e56f41f183a3171a27bc21e84630b261c6c38e840d15ba46bc5724593815a003c1d18b8d13de1c8221ec0ad001e0e8c5c689ef00ca04e421e859326c11cc630d8b788b2702b400780212b964b8c4f7806502721bfc1a395bd07c61c14206811115be09749768ad8887b02b400780212b964b8c1d18b8d13de019409c86ff068e56f41f18af126c21036876870522d202a21d1c00f00424b8cae586ff0b8216c41bb86f7081a0e8c60e8bcb087a164a1d1c3a30e621cd60fa81f317690e8e0078515062e0c341d147318dee003c01080652b7a0f8c9a680ac8b27164c0268309015a019409c800f004256f41f183a50e022da40d38b4c8b27008460592e11859103637b80ad00ca04e401b800f004256f41f183250a261454350840d0b2607840fc90610e621cd438386ed0ea20c245e993c117311d46032800f004256f41f18b9727822f4239ac71d0dee02b4390c0650272062a37bc0ad01ba036c5df43a781b6062a032c00f0a2a4184007802125c6572c37f8347015a2c6406d8b210dee2c8c1848b2709d61cd41d387a30e421e843a885b10b820ddc0c58065026609145888217034e2c4c0b7931315e51cd600780212b962c6428985150c0e18245bc8b2c8def02b400780212b962c6406d92e30dfe0d1c2898519171a2b4439a8b2d163604fc37b818b0e3643b4057821125d62c5a37bc00f0042572c97186ff0dee0c94272924a8e6b003c01095cb1636003c01095cb163207cc5c68ad1006a02b497180db0dfe0d1c09f82850df24e449b48af327922c4a385c021001e1454385906127922d72385cb0525c22c3237ecb6927922c3a231cb95001d107e06a8097242e4da2204c30921710df618690b885cf0444085c70526c10086010800f1772042a141d3950dd1042e007802125be48ac05685130a2e254c141810b06fa309460e8af1262a037498b836d165a0b9c171803707c60c6c605804d257a1ba44968705034e025c5b4437d801e0084141810b015a254c96f922b0a26145c1be83e30812118c5ea8bd315be2c6c27680dd06da00dc171831b17a2013495e86e9083e1c1459d8097034e2d5a231c021001e0df420483e30506042c31c86310d4602b44a992df2456132c23186fd181e2c9457480dd02be1bbc0768b608dfb1a3c55984ed02d22b9a231c00f0a26145c322837d0c620084204903705c60c6c96f86390d4602b40268c03180213b423143a581da1bba1bec00f00420a0c08586390c621a8c05692df0a26145c173836d15d22b9c56f868f09da133455942838a2614640f0828303ea07bc0da8b9085070784289851917b607b40da8b9e82170a0c05680d512a6003c01092df2456042c1be83e308124d34596437d815a035401a800f0a264adc9c38c0a8217003c01092df02160a0c05680d5006a254c915837d270e2f42085c283015a035401a86390c621a8c4a9800f0042144c28b810b08c62c9420482e7256e0d1c60182850df20e92231c68f1566003c289851708c61334173410b850602b405286390c621a8c4a9800f00424b7c915810706fa042c3478ab32bf6118e2658ab28217042c601437d8a26145c18d8bb7256d0a0e0568953001e008496f922b0a261454987931506fa4c341418bd503ea042c6019071256e110c1f1872b1689042e0fa80ad01aa00d400785130a32013414286e90df21c1408583e32782)) (q (ReplayFast.packedGroup 6 0x441242cc2f124652146040807f0b29213633285e905e21584424c5410fd60e02422c05f23f20a02421c65b0825210606a936890770c3c18b8fd2902700dc01a8c3e87cb173c332845907c91efe2f487f10f360e34918479f866217a41c0421d843a086c7a347679a3a344c10c8d368e570e6c3fd90a50fa6444a1dcc5d3040208e4109407b84960a343d140778072486203ac39b13e5010e014834129f24b541bc404180760d341879178807b3ac4679821f1d4900666908f69043e3cea00bc7bf11ee1cac3628901114201d403d87bf0e561b2c1de86c5002e006403b80410086204c01e85590ad20ee44268881110e0e4c9bc848b10fa42dc41d82391ef10ee6409803d0ad215643b388e8807b005c44b88590ca2228403a807b0f7e1cac36583bd003200f4021837b10a223641c9922110061ffc3f08795210222ec94d91c51191005e450879f10921cac3df8017071a0e2c36588d4802f01d43df801900f60d1c1dc8017018600f442288410422210c61d48458bb2080403a87bf0bee0cc403d834707722f045de900b1002183c47b4843807a321c10e8c9890831efc03a807b068e0ee400b80190186010405e8d0c907b08e49f1483982ee05fc6e847f384ba3a5a3dfc6c90e571cac4844221840a08823d1c65523e51cc619b907f29191cae3d188f70f3e1cac11c88488e571e7c3df89010cc21cac39887fe8e5720e43d188f70f3e17d430687f30e5520e63d188f71027174c42447f38c1a15643b38897215a22823dfc7a311ee1e7c2fa86d10fe61ffc3df88e90cb2010402194870a7217349f747f38f3e40148fe47bf8b9e2364307839311411ef61a78f6a8f471e7c42c86cf1202198443987a1849a48fa3cfc01910a11d9e020804328b11d1e33086948afb17e42be4731a00a4802316c24b007d00ce6bd8daf09da36ca00cc8730e622194316885910721a2400c80330082010c42486d10d9e236447b85d30ece1e7c418907d0fe223a429c87470ab249bc44b479f8c5a1b3c47b8019055a55623b3c8490c5a216441c8689003200cc32c93f311d223bc83e86690bda56223a8c8310fe2546a398c7510e6218b23a8c8492a0200623a3c0410086177c29d47358bce1832398c6cf11ed1c0602487008c5b2124480887310b20064316882d202e5372395c8e90ad223da392c28d0496097a381c04922ad18b69ff88a08b23404480f93fe8747188c858401b8bb614ea00cc01b0032242201fc50d21e5006600c86cb11b100662c883a3007e010c20880770032005c03d84e50d8a479424484d702aa51ca30bc17102de34ca2c8c4cf098a12bc46488970666212442c8873049a13560a68747219505e60bc8de08923192420b43a3807e010c1b7c62f0c76105a1b5ce4324363752197c1ef06261caa00dc01b0d8a242218dc14d2586124217fcee10c5a35e203cc13f1b31006e48488b100f201dc03d890105fe1b2c24590b700ee0064092801702aa01d48a8831b00360cbc435822510c5006e00d807b05fa0bec86f867b08950cbe03a803f008601ec6d98fdb273e0fbc1db84c71ff10c6e00c801702aa01d401e804300f6135488c849d114e42dc99c8373065e21a4112886085ff006400b815500ee01d401e801b008601eca1c944f2a4e135488c9211093a0c6c24382ff114e42dc99c8373065e21fc43d888d05e23ee2197c03d008612dc65a8fd880f301e448042e185e241da03cc6c911ee22c4a9588b100ea00f400d804300f201ec272836b0f8a0b842ca859707464004a93904111920f143b884b1091e225c197947485c322c41b587d500ee01ec272848b08b600fc02182e10ad236d47ee8e8f07de466c7e442e18082010c1d1827d05c217342e9853710810b8603c807b11de23a433192b305c20e6c44b436b91621f841b7836b07472194112887286df198c2b090d686d7193c1b5855904fa23ba1b5d439210223bc80081d500be110c45d431b80ea0e8a170c0410086177ca4385370cb21652070c04b0e4a37dc070836b18b60b842ee85df03660dbc6f68e3d1c06084442288430e42147471983631c450b86070872505c2176c381831b1c66012c6fb80e105c2176c0d98ded06d61cc462d431b809637dc07082e10bb606cc6f6836b18b61c9418e86172a46380c71e8e230422147442142e1808e337c39282e11c66038c82c42e186d6316c39285911c7a1c84448831b05c116462c8836b18b6038429285271c4637b4398c34d107a084470142e186d6316c3928891069a0d3c7118e3905760b8426583fd11ae38dc2768de08b230dac62d804b1bee1c940d9836f1bda38f439088e31122147418d95231c450dbe0fc83210a9616421b5c04719be038402b805d00b606b41b5816902c60dbc7198e391bc2358c71184eb07de4d3218dc31d063638cc1a68e228e07388c2a6c31b2a4503860238cdf009637dc3928b4b16921c0c04080e31c66038411382291c32172c9a191331c7a187413e87230e42279415988fc81c3011c66f870301c638cc0708c5b1c0601fc0258df70e4a1cc40ee92650a9a152c6f68e3d0c3a084439088448e63011c66f870300fe02040258df70e4a2d2c3988047233e337a398d5ad03b24144385c09d01911c0e0238cdf009637dc3928b4b0e061c2a390c6091c051c2e0618029004e026c04e905128ce0bf2381c04719be) (ReplayFast.packedGroup 6 0xf144ee4c899da634d40b98e1491cf0f144734a1995920e6c1c98a1898fb1a042264c758ad2534a3dbcdc11c8605cc674417982f205f40b8817b199505e61b5816f02da3352008ce4d02f23402004c7b707da002400887109873342c68c82111871316eaa380a698b304ec3774c53861e01025ffc4590f8243825c9c4b117252fee57491e897f30b540184bf78bde49ca089c14d02252fd61e9846b08292fce0cb81b097df18d4324840e97c707d401b813b050904f609e8141028635ba5eec02501852f3e63882111d39027e04c809f046114b629693b126952f36195924a92971804a08417982de05e248cc9190472252a5e1c50d049a1aa433794170a812f0678c8f9304ba36825dec50f0cde11541e18ba185e2202c3d790769223009c5d042a3854624425ddc19d03b52ee676e835118e52ede09d813f1ab12eb6795825d1f512ea67378d6904ba39525d3cf15193208447b04ba3833a155a4a4ce731cea0d3463149138736244a487c9492346243a488c911124d088611c82209743009412c4b9f8fa613ca5cad0192ab12e4e0a691f123e927b6175918a93d7014c0fc8088936b40b4aac4977833206da3f2d1a705961f924b4c2032881259e10182a0926717ac2f485e512d1194e329865713691ae605e86b8923f25dc1c6896692270e3449947e38f461f8c809407580ea27b41c989ea9223244c158891e85472444151495f807600e401a8c7c92ab257c159895497234d241164b8f8ab6534a5c6c1ed223d2dee75f8e9b04ba35c25bcc02d005e0962491c0870106120a48bcda504ba3e5a2bbc51d062615da151c9230546245a488c2ab054e24425bac3330966124a5b7c343068a00c20ebc0c9018e009c03f81d694ef0e3453b4b6183e243ea5aec64b081e0b1400745418ab6482220ec665210a1f848fd8541083a1a425abd29921012d4e32795aa968b40ac8a04b41851a199c34a481d903a4f1a59eca0724ba495a59bc1b3164640ea599c5d10736478201fc24d007d2c8e2bc94c896334f842094b1784222a5a36dc0ed2ba5001600380050006000436d9260962700d406b90b8962313a40a085be961b03649b448278a1e0bc44134b0981ba1a54348889721cd20de2f48393106d2ba62d1859f29b11c469b5834d0e210a7610195090eea0a720cac053032a12a24fac5130cb2192a473d1950c49227e31286b50d6e425490746fd83e61bf244ac149080a4db23ecc2ab2439189641986b510661adc2f985a50c4a20ccaac87d90eee201c4fa431d863a4eba3ecc8330d6e225447388330be61f6444f4895912a20cc84d87d913c5225641990a311ce20cc84d8a5d22362252473c833115f485435b85f314c1227ea7e911b139d2256a7e86b6908f050c99f457fa12e017a0f1c095016907360e6857f29410056025801503c520de27794890c151e4e11c94128e7f1a9ca94436586ca02c45744589806a00ec6538c8f0d1e32821acc035007200dc41b887110ae211c101824d1612085439d873f0f0a1d543c9852304c6239c32b88af0b1222541ac889e9613174c36788f48b1300d401d803722920b7c267858b0b12328c6d380b3022e02223d6c7ad0a152c1e08e909d206903de07b9404960b19dca2948ff8da223fa291c0390076195429147e58fca404a581c263223a08521acc03500760d623ccc66f05e217bc19b83c90f320e0200bc0172b75018e00b806295ff005cadf43b1802e0ec257dc01722192be600b938895eb005c81244ab802e12aa579c01729d92ba600b94f29353005c4d44ae5802e4fa256ec01729892b4e00b8ef4959f005ca4b4a93802e4faa548c017280512a600b84a89513005c9e54a73802e4b02535c01724b129a600b913694b3005c84843d9802e0f6251fc017211500c600b80308113005c04447bd947e1ef47bd834d1ed91ef61a887bc947f3224643834b190928b61a68c58942307940f88f3c87cf19141f3800e941b1aaca56478984661e224f9c50d0caa092c40549ef8c8a18ec3208633256127861ef83db0605208e152882293bb139495049d3868e568236dc0370db51d062e887408813013420449b9855e47aa206c0d508191bd602686f48e4f079c39346e18cd61b8231ec6490c7926de2e79442935f193494549a18cba54c2030c5d700c1219602688648f3f0e343cf472b89661caa1d6c32b07590afe2de82be8fdf1464ad343cf8bde1fba032c30700c9078e0f1938a86730f3c19c496d8bce25b2453c3d3114d038602480e092a7072c115492d85525342484c6632565240632894de91fb16f4a6648f78caa4442477c655260523a634190be91c700ec9a848d9935e003a3d5c5d10f5501061a684190df202a4000800d0081102606e8408919b0d3442048b3919a12c445948d787a611b442148bb9176243246ac17702fe376a464cc751dde0d3477048b180aa014445848bb9146217443b82ad214620b480b926d109522c61ed88a0914f0154028846d114319dc2264897828204fc34a489198a60d3c70f488d80aa01441ed93b8910f05dc0ba8cde9103354471c81731df521fe029805100bd21f66a581731c6521ee2738ef08dff063c37f440b881641b2439c00f15c20d345f1486b802e418c8554869a26a031c06283bd076e026c2fe93ac90cb0c3403b4283806a0a0a431c2b7060e0b42430c3d30cee))) (q (q (ReplayFast.packedGroup 6 0x46268dff1c0a0b4c6fe4c859e323322630c13f0f7a321401d841922f21be40068c610152321a630c13f008239bc6304c85990a0a0c7304f4198d63acc6e890491c2a3ad2399c6f90e653cd61c48f1907421c0479a8c4c9e773c7c7884f358e0201046fe46378c6e3bae1848eea9e5702840184dd5871203646ea4e7f92ee06dc28c864a9c4b38940b68e7e9e3f07849578cb49e330c3c18b8f6e9e2307b40fa8f0a9deb0c3c87d4ee183d63c4a754cd6d0c1235f272ec3890c6e18246ea4d9d9bf205d47aa4d879b0e18246ce43a581ba37e47818f5f1cba01240f78317074937c675786091d95258e0f689629bdf415c6ba8e9f12c709744b1432f9c12365c7d58f991e1e0cbc6484d83827e360a6f5c91102a9361601c851d06264b4a6c1cde91b0631fc78f8f2d009203ac06a831303ea1bba088c25d02210236376808d0df24d526bfd0490e02376a6b0c04d009637c2667c04b008e333a696cf1103de3ec2687cc490082375a683c1ed03ea3a8a665c0491995334e12e8917199b05d47064c3d808e1bb437c81731ac24e4c61e4c4f989e36740f78d7e989f07b40fa8d8498970c5c614407780ee0c5c627825d1c1a05cc69640779896016c66680771c1a07bc6f24077858e1c240b98d2d00ee341a666c1ed03ea313e6f781731a1d312e01b8701189609747058cd3189e4e4c02390fc98971c0401b8c4b199a37ac1a78047081a1ba2752cd2302ea334a74eceb51cc605b46ff4e6f98d605b46264d679ace33440ba8d169cab13b47c142d3869a4dac02086f90ada1df41694ccb808e332a721c04719b138e601b931880f304f403c4dc79b8e05d473b4e379ada3a9475e81e91ba9285e3038a171c4728645594e1f804e00ac0aa4131827604e40988dd2961b36347bf8f6b1eb22c346ff4e15826a0102659c5750ada159455c4c9f9966327c5868c569bdb032c067804f0111362e9ac80b49887079c75243a19b1a364c6218d870742362a664cf7f06263daa61dc0d31d6a3acc8248eaf1ada415c635813b00812c360fa8b0c986b05dc62843a1827e07d41898040873b05e43db817702ea33221cac3a1073a0e5450a40d381a6035406e8c8681a731ac06c8eb4819b30d467980cd18d5033e06780d3187537066e08cfa81a703640698c32987731cc0668cfa819f035406e80cf1875375675a8ebd1ba20c5c3804d519a9613ac6a84dc191aa3b426dacdb109d636da6d3c1731a3d356e09f81331ab5346e7c38cbb89d63df25ecc6ab0256049c33f9062955748bc9168d1a943315845554a17943215a450b48cd919a52447c048cd89da13a47bd486597b2233465d4111822221943844d67907205cc6fd4c3581aa033c61a48278406209a04ad37b0bfe02540184d5f864e0aec2a6857b05f9349e3ff860a812b0254050816a998716cc2e2837697fb3c3c648821117f924a66ba8d5f02e6330a489c91312560e4c4944bfd9b2e32446938bfd1c112ede09a8bb692c704ec9ab829692c335d46b381711b3d08be1059139045d247e3038961123e258a6d2c0d119f536862ca937b011136661848fe89af310bc1604d659c6a05d47e14d5d9c7605d47e64d5798ae37a458b8dc48abf00dc0f980db0272157a690cd2109d613b47fd4d219fea13a47f84d139b3e05d46af4cc181b6037c77948419afa21046b240af842202ba62dc04719ad0b2663c80d7059130be06880d7186530a66b28173198d047e075811e85933a8c6f18c7903d60844164870098370c3438042c1a3120bec160841697fb023462d4be782e638f25ecc17302ee35725e4c17519c12dde0b981771c350df6026837c969704e4088905f074d0b9e09c82e6965731246388b0d86261c02577cd5702e235724dfd383024d23360ba8cc0908305d46d2470782762ddc08846379afa1c046f142af8cb214ca0b2c139012e0e9438480070f020b320adc707170e0abc35684e518362cac06e84ed09d6308c614831f0292056c31b840102ca26fc5b384d109062bbc3508347086e30bc5ec884101c204fc5f386f88e0f2f645a58b87027200dc15784e51836037427684eb184630a418f816902c22bbc5b380ed119a1be4383810d07c6113c24186a1028e30bc0708be6919b23345868bfd068e4ed25a5cb87055e306c27684eb184630a421b8b4b02c205b45b34bb1863e10dc37ec14709110abe6898d2109ca2e1c60d84eb055e30a231bc037006a2cac0b28aee855f306c5e48bd918120c2402680dd0d5a190431b81f1027e2ec422881471af2122c26886890d420d1c61782af1656056c0b28b6705062bba157c13f03e2037401b911f0dfa0abc5f64d7981ba0f8c20083fd16562ff41d2804116ce057c5774bb1827e07c46048309009a03745d883e308022cac38086ef169603a47d64bb183e23024184804d0c6e16ec22784830d121a8436780830292153c6178b2b0c1200dc88f915b158609940df821703ba2ec2689cd210b8a16ec35686ab0b661394192832d0c3a1b5423e8d131ad355dc2684d21970e306c2768c229a3300ec8bc4d138d5a17142d99375185134360a68b6699bf16c42e0837499ab01340258ea8996b32d466a81f303ca3d0266accb51e6a07a47af4cb583ce07d40f88f3a994f04fcae84be783ea2f9a651c1ed26fd32867ae8fa90c123eca583c66b160d323e22c91c693bb) (ReplayFast.packedGroup 6 0x40c35f85e1014238342448083185216a41be83e31896375466383f70c96102430482d5044d210631b8f3d0d7a100c1fe8405185216a41be83e318963754663816b0d560b14007810307ee192c19284ff0d8a3544494811105aa285a2f0c6070d560c9431b86bf0b6e0df42f082d507c63cf42028c4b1baa331c1fe816b0d7a100c162800f02060fdc32584ff0d8a30a44948cd31082135caa08deb04ca2e8a420c5a9046612240419151257621047c98bbb196921066258d650b52375466392bb1f262eec6b0884100ee0b9c1cf8e3899a724a42d48c4b1baa331c620816b0812182426b95411c86344a494cc4b1baa331c6a88929022130a6201832507fa10146bc4929989605ac204892909ae55040734ba397463594614807705ce13ac5fecb771aa52e8e0f9860917fa344c383825d200605d46f4437d88060c941fe84050c6e35e416c901b07c63cf42028c4b1baa331c1fe816b0c6e1af420186ab058a003c08183f70c96310419284ff0d8a0b1c204846f09ae38346f59541003a0994073808903c224a4088837d1a25102627f8233091201bc5d142c7989637546638c411aa2359416381f11dc10b1e204871f0e12062c6da84eb058e38ea204c6071b4a10244cd8dab19a63c926a8cf6902ea38125d1cba303ea07cc0f78f029747312c6ea8cc7188205ac49481111a26136c8a88a73033a37cc1becbfd1aa21c1c384825d06fa3c82088cd8d1ee23c1c0888f58925318248a88d66908b0cb42cb93bd01063f7204acba30129089e62082c5001e0b8c9a98f790b96211402f822712523594721ccb315721c047218e090e0a3542706c4d702a937e66a581771f8135fe62790491afe2aaa31bc6cb0c6d364e303858d1bf132066ea8cc71b2632022f0c2c5001e4d4c2f04df9986a32cc6f78f5e9bab37547d84c819eae01046404def986a3cea6eac133027e37e43048e0c9b27331c1698c6088330d4420c4d51858e4f046f44cc781b6034a627c0d301be035c6394c4b9baa415c55582c90c1231cc7618ddb01ae37bc2b98700987b313c6258c3d198d33066598ab90dd918de7f48f6b02c2181c79e86371fd23dac0ac8cc106de1b042d785bd06f20ed2660c6070d8a18dc19483f718364b5a643cf5f1e1609746c94c41806e00e401a8c4097cf05d46d142c99d463b2c75e8d7d04ba0b225a5c3e3209233047a086091dba31cc6ed80d7190d18de3628fe91ed605643918f3d0c6e0dbc1b991e522c22f9c7e9463787c63cf43038fe90d8a1c8c2c68f6b02b23fec1fb83251836407c11990710912020c097902b05c60ecc7ff9151019e0dac0ee8cb50c6e219450a81771fa6354403b8b4aa05700a4a1b4f6b9e7a1b14303903d099e0ff41da86070e46163481587219ed6369c390902ea07b1c8c79e86c50c0e05ac202903d06522bf433e923b0d8244cc1da85af06f140f63918f3d02d610141b986070d8a1634815904d207a3daa826c6070b1a346c711902e9e83415c0698f411d5d40f6304902f9d2a05b471e502b9982409675d86091de133068248ebd1dc631e46f18cc1190d407e93194aaa023580ca41893e811b02347574fe98d963fa27fdcffb1ecd400e09880cf16f601dc78a4fe98c0e1b147f5840507fa3fa27f5c7230cba4de429d86d70b5e46ca7f4c6070d8a1c8c32e8f3d02d63fa49bc841707a61b5a7f4c6070e46406c32e83f7183608cc3c486d70a6a3fac7f4916120063f347fb50038c123f4a7fdcfcf0c123f027faced90c123b427f5c6070e461b5c3c4823307c637547f4916114293fa68a892ba9bab415c5558eb51baa31aa7a2cd031e8a378a7eec31f227d3f669b384da9e8b05fc76c483b861220ea55cc56b0ae6158c55c4f3382ea3822696cd2d03da07d47994f3d82ba3cf2721c6e90e02390a1f3c63107cd3cfe1ea84da9e7b49140bc4df39be63e3c709826d1e8937ce79e8e0904ce37ca79ec26904de3cf21cec26904de3cfa0bcc39d02f1124631a849097cf181c2c68075123e285c1548ed917ce34ea7e9c87d1de13f3648f8fc98472244a7dccf7905f9341e303858d1a0e32cc7654fb1826604fc7044f938cfe21127c0c105147d3de628b91169edb025c1638dc49ed73a240b68e329d833b046b78f47861e1c0272ecdd10c12378a6ddceb90c123bf2667ce5d15551bbe0248cce81db1bbc38080ed1b75397682490571aff39746bf4cd999b223547094ef581ba0c5c87d4ea98076037477a4d618092358271bce2702da3a026d2c4eb0c1210247f54ce381b603747bf436b8e46180ca1c916682f30dac0bc8ce302fe36ea555cea91ae918de31b8da5155518de31b8e369b4f05b40ba8e7a983719f43918da68f6f306c3db8f469ab704e46ad47b782f205dc3db4f4799b218246704da7a0c2114260dc16d02ea1eda50acda71c050e461cf8391142918de31b8ee51bb635d460d8ef29e3316bc3604e6f84d21b6a730c1eb03e23a6231bc6090c6d37f69ad864a9b4b037c6d247339d2e07b4757441988321ccc0064c3583e607ac0f88f1f1e2530c661a8c309993315c3048c5c990f415c3038c87026a37c41da8ec2990f0f8c38080490c0e010400683b51aea1004777400d80761bb437c835126aa00348bc4c4d8196036c06f80d7077a31ca046cc6b1d66374475e8eb9199633cc01a813506260232169cc850092)) (q (ReplayFast.packedGroup 6 0x1b04124827923ca3c6413285bd0bc60fe42ac93bd10a22f3480d83950a3e182c400901706aa052c0ae80ed0d761c065d68dae8daf36347ac825d1e0d1aee173890f0bc308e448e43558c1620043c7816b014a3a243a783550a6b0ccca89451f872a3f34085814b044d0e562e9951682173f341ca851f1d76364468d81390216025a28fc91f00ea3f341548e5e87f3181c39182c507c614d40fe808901960fe405983770712178435d86d70b9e147c32a8b3d15891b5ea87893e8d77321c31bd54f28422aea2f0c9c30a3e26ca20bc417047224fc2b4891a882f25342b4894e87f332d4303872305c60ed4014902b01920fe44b08bad082d15fe761825d1d3d12467b08eb502e2398a20bc2e70e0e3e7c761855f1f550b9e7bd8d8d1d6a32ec17343f9942e3f3473443a1899e0de41b880b307790dae50489fb13ee1e644fe40c3809a012c0238d10800b0014355836b0d7a030c20383f9022a0b1e9a48e7f00be144c6fe40c386d6181c16384cf21a20fd41ff86ab1e7a001435e84170d7e0f8c0b093491cfe03b402f85130c9606648c6891127ea01fc0f081fb0b6e35fc1168d5b01861edc2f042c78d561b1479e800506d61af420b816b058e13fc1d081b709ae387a163c49107ce13fc355865d058d105e162840507fa0fdc201800f02d6192c081935b2692017a1b5c6cb082e0dac0ac8f6a86d7105c0a4840706d6001430386c50e4618349a485330b5e16dc360867d0466122404381b1004e08b40ac857e882f1b2c20b45e19e6a2c3220bc723000a1b1420b83a108d619f491d82fd005e06da1d0c3a1010e06e220bc6070d8a0dac00287230c1a105c0b085e08c1b0cb485a45e1a692197429985af0b6e1b04116867d0466031c0bc457f818605e220bc65d0e460dbc20b86c107a616bc36b8532880300dc01d803518890dae00286c507ee0c9460d836b0d960e86244808303710dae36584051e7a001436283fd0e460fdc60d816b074219fc81d82c5001e14bc35586bb01420c94119848901060dac0d88197045a030a1b5c6c507ee306c192848901060014303801305be10047fd836b1fa601d4154891e880314243c443a18a5e1c8c162800f08061aac36080230206180c0cc857f04b10776898925481db331c62740d3957220ec7f283071fad01de2758d36808305d40b98d32800b18dc27f8607000a034c03b86070d8a18dc27f800521a2406c42280410b52133c1a383290d7e1af479e83e3188205ac9e480ed09220a041d08c4d1ab6219420081e1196a459c0ee44018b5210040ba81730e022ae469d44018b5210342008ab916ee3382206c04d18b51006374840d18610e866208d07059204c46658c2f19821be41d080af272233c21d0cb2b187d03b6267816b07ce0ca4355840306c6040c05083bd1c1a08ca03bc6070c6e13fc00290d1099e3cf403b80d382b2443c071817880ef05ac9e48094808310bc1199040800b18dc35e84ff1e7a1b1435583e30c0e001419688450a36144c32e901b00ee10041fa83fd02c2192c0698c4d00820e8407689611c6e3db438486fb0f02355c4318175081305b473940ed9aea3b447618e9f1bb6391c0f88e6e80830cb430380ed00820e862178fdd268a017c2f040419ab61024577860d07420102306c309061e3872020d34d073601040b881651c1d01066e18041188d10260ba816d18c6394473981eb18a50e860f881eb1bc903b6076839f061e0e645e7892a81db04c41d080490c1a07c407684091ae1183674c81eb1d8104c60988d59026a35ba204c40902f60e866e981f11a1d034e74e80d307c60e941d045e196f20bea1d0ceaf1d2e37447598d6d03da3d1a03bc6070d8a18dc27f8005108a406c32e8513065a1afc35e8f3d0d560f8c03b83f9080a052408a81590c96257c29d8fdd0b6a0b0c1d08c4d0bc218341bec37d1b8a05c4709484184ca1e9c6f9460d85a63b6c7728edd1dde31cc7618ddb056e0d440f8813522f117862db8179009e3f3411689eb033a0304018440998be390472281f100810e8674e83a1074b0e940b8816d1bf50e9672f81751b790e860698eaf1d2e31ac6e88eb31db607b470a40778c0e1b1431b84ff000a211432e85130d7e1af479e86ab00ee1244163c41708523cfa04acd670129089e1978075123e09342f582050c1a54bc14f40959d6237440bf8cf280ef2114289865d0d5605ac08182d90a4a008c0508c291c1a025436b40058c6e13fc79e83e3044e01dc267840102c22d2c6638dd5000a35446b28c350bc20c7c217904b1fb100166ea8005161a0e8479a81f5074901de11393791e7a257c31b84ff0d8a0f8c1b98b4b198e375403b814902b23f742d48d93058e10242f08e8b02da38d22f0c83b1c4a010462e816d18cd10263048ab905a61bb437c8d5706fb05d40b68e7485a701340248e26858f375466382d3190a31846408f5880ef3cf431b84ff044e0dcc5a58dd5198e257c36283e302d60df40028d651baa331c163842f04664544197807718790cbe303899b0726264a002c1f30c120cbc6898d83193e258c12e8211000a15cc71c437d9baa331c5868d511e6a07d46ce42278c6e1afc35e84ff1e7a1aac1f182c5080a0ff4201800f02d6040c2f080a11852383411382c72902136a113c8410d8a18dc27f83251e7a0ff4202816b0d7a100c35582c5001e) (q (ReplayFast.packedGroup 6 0x453c4ad823914291c8641c8d1c8e1b2ff47a240118e42004208fc03720ce0a543b2870d023e38d41868e26972b11e45ca41299a86355466281291a55331e7dd8da31f2a04a47e74bc99e8a2ddc5e44b9580a254cc2168af485372e5414d4cc18c0e321a4adc95b12dd32fe95283b49977036c06e8f7a975b3de45d64a17809a285a2e2c5b30b8a0de20fed5bd1325065e0cd819703f932c6186915687bb505495b83dd08a122ce45988dc994b3fcc7c386091ff9327e35093da811b415c0464c8781c6443a642c55105f9320e30380050da921ae78f886a97c73edc6cf8f8f17c63f0a640cc6f00164022639cc490422373a635cc6f04223a6a633c22b231e459c837906b031e00bc9ea4c6399064e4468b49719c5a38f429f8df684d309a41338df492b725e4258897492af255c4b8923712b5318670581731a513176120856b22c9316e69f830d1a79313e65f8d1504ba3412626d4d715a52ee692e85209363197492440cf8216033a399ce610e651e263c489b08e931d24843873491932ee44644b7f96fe3a1a1a7d44b069e0d447cc4c4b989632941a58cb098970d3c1a88fd4988b16dc1164c3fa692463413f4bd1a04a3bfa5dccbd1177130f606e80db1cc530ee71f8e4f0c12391a36dce4d1d923b5c6bd8ead1d42099c36d4c359be23b0a618cd8f0c1236da617c6091c792e2e6c88db90c1236ba5bfce670c123a4a5b7c69f0da9218e5b793648723415c5558c29006e218c1cc839096e32dfc5b88609171530a67728ec315563bcc1868c1b806e447a5fcc5cf0ba624fa1cecf65073a380251cc0e322d526c64d88a3896970cb49fc858c942b285475d40cd969603325efc50307692f6649f855b12812f461a7834b18e114a61b985df0a525204aa4452f97e614bc2e548d59f7e23546a44bcf82ea33425ddc4b312e92ec65bb8d3a975b0b8c9ea4ba3867e136a57bc6310c8e191453449bd937a2bda5a5c0db185d2cfe202816306e5063e2d7950a802b063c00a492d896624ea3b3c3c912591226039806f09111d3e922816a8d773ae46ef8cff1d563b1c10d8726877f0ca41df43ff9e521d3c6d6431b83f6463210fc3c90635087610e8767043e3d921fac6bb07fe0fd41fe8cdf0c951aee1f386ba967b1c845864b2b9bbe05fc67f47b78f6e39f40b68e1a961b2c34590ced11bb605ec7234b0d9cba2bbc3048ff502f6393a577ceb102f638fa4a7c005129d2ae6ade837094b30dcc0148341235528d624e84d081470d040514a17809238aa1b8c5b10b820dc24c9c5b10b820de24bdca5917f2044210fc21f1e71258e32386451f01253e36286cb089d253607994f4925301cc0378482923f43e4983440d8092103248dcaab108a333c1f78ee31d66182476e42bd864a0af248bc04d00923762487c04d00963d32243c08100fa121a2b1c56b0ac625ea435cdef186a3c0c0f78f5e90c7415c6f88e5d0092447a422cdbb1ddd1dae21e92f9001e42e447188450ed62f7c5cb8bd1167e0974920469b810e1a6a422c00f16422c6c41dc13f11c51fce6ef8ed502f6392a3dbc17102ea373210ec21d0ecd1e3e328880b2c011e262b48561146904c66ad81308e03355c6ed431f863e0c0235dc02306e5183612a886a8a3f080c9844439832e06da203c84528750dbe1b78fc287ef009c04d92d086df3eac1348e34853b053414e4355922e3c72173c9d90726273a171ce7f26b627d2113c3f71ef20b8a094c30d223d044601883d90585042e09c810a807b4bfc0b895e8800b00140a3803d09fe10cc3628233269e4d7c9a080ff09b6009426291a5016a05aa085c13f1b0d00f6002860702221b1436582e707a610e401e8407080a1aac39186c10252457c73f403d807a001408886c50d960b9c21c81470c0e1c8c36081290b5e45540db81b90056072409240cf827204fc6cb403d800a044436286cb05ce10e48f283d300a21aac1f18607058a0ff4201800f0046401c9a48e7f0332463416f82d900fe07841af8031018e00f4067810b1bf1033e01e814b012637e406782271f9a0c5c6c88d1b269900f6778891f1f9a00f2173c1470912021c0d8802b024d04a6350860c82230d543628005028e181c39181110b1a19747f5853b099611a42d78fff0d8204a408a836e82230d5436280050c0e4de4365811108d610e436085af0b7a0e841da82e71fee1c8c31b42e78d82180c9bc87230a3d04460028111022a3eb2088c60705ce132c26783b505ce00141ff8147022218e433e8bd882230d5417384cf09961b140028bb123ca1aec197937907c605a40b081111f863bcc20bc1711d1504460768417022230ec09c8d8c8d770b9c1aa86c523ca1c8c9bc84cb099e147c31b87808a3f247c50b8fc91f150b9e1aa860706de1b042d785bd0d960b9c19483a107690b9e28f86cb06aa0dbc36086030b7a16bc9bc86c507c60dc419782e702ba1aec24842e781da0b9c35dc4171fed147e365835506de1b0430185bd0b5e4de439186c5000a0f8c30386bb08d60e841da87010a3e1e067d58f2d04ba36c2380c607076a285c380474f84ba3e9a35dc36f0d8216f42d78147091208cc194837124ce05acaa280b48aff15fc6ba4227872a3f3411343f99ada1fcc75743558c0e00143628723058a003c201832507ee0ff4202814700a20f8c5ec8469086e10e450694cf20a6) (ReplayFast.packedGroup 6 0x5d43048e74823f00440b38433026210bc051816901da058434f8689083610a45868179074a1edc304811f04ca21046f989110056075c06292830319063e5a78b430c122ce2094c30d0505028e362801102c2059c303847706d21a7c23c868917be0ef41af8c8706ce0d741b084c700da032c299840110d606e40518179085a10dc0c782650246137c200812924d606761518b868253137c06186db025205dc663418f89be19dca9985bb0a9e063a051c69f08f208ac0bc842d086e0b0c941819d0246515c93580310b8e028a0ced5330b76459a0c7c19d031e088415881fd17e2094413442219426251c1108ac683fb19dc34482770d6625044dd8a0911e241f455d419d93be25644f4898b124227244f182ab171d063e4c0895d130e24542f292368183181cad8401987b6408a008c6070022006428a85130b82163436a8c83274a56c455c891e80eb321c2a480a30769006600886070032533c36a40198022320c8d686070daa19f4355801904b205640ae91511c3e030419693db288e020c0a38595036202542ff87230a5210bc87c88d51f9a0cbc03a900117820a9417340c18cfa181c06084330d8223f40fe40c1812a063c0ce90f9291e03020c7c6bf0c0603040c74259a35a096492280c502d60094a0242598cfa05e421981470d82122c2d785bd064a55dc0fed0f9031d07764d48280833b1c3446a40f9a35a1aac53e86bf03ba05e206cce8902e23f0200cc0110c0e320cad8401188da006435086c5117600449838ab9011b2bfc87c401180321b1445d869f0d4211b433b84770d12106c00886ad07b6515407b808d108a03645bf815d02a207f4219842f058e31046ae80f904ca210412c8609033a0e7207ccd5d019e32ec07c8c31062e18247848f731eb601345c6470d8e1a182404a4011803211e4236867708ee004206cc17102da32942198e168163036462940438162010a3b2c64904fd1ca61048afa80f304e403c40af81ae02ba153c4b111cd044e15381128e4f04ec6514721854a53ba387c5d30f251aee35689a08c8707c4788452d83f614b219ec33d298519062398b04826f038c09b463d87ae44522d9c0390e510e1e34083868a2300dc28845638bde2122141c0d5050512ee3568ad287231ab4567429b8d022bca07cccbb023e3dea046c67708ee11b423c801900220234922815d01f210cc0bc408d8d8a1a7c33b801908f211b464f847700221ab41ed80f728aa22ec344841b01da05ac0a5810303fa10bc21982c7011a0a6c48d8917175a09941c8429b849212ec14d8562897704c407682490536210408f429b89d601d414d8ab4823f0b4c6b28d1303e6047c120cf331f1d023633b94550d5a05ac0818477117607f421784331882128c0a980ed07b61234236868929020dcc2ef8bad04ca023461a8aab20ae245c88f8c29062e3baa046c46d08ee19dc0b5810306e62eb43f78265068e04c407688bb0d12106c04680c9042e090425d85639ec205d46ff4241848212ee275818b0e361f3425d424198820b4c6b28d1303e6047c3878f0f04223242046c347188204c433b816b02061a2420d8095011a190412081e10472190a0fec3db0d5a129425493e50b7a1fbc0ce8c850c79063603f81da80231b1464f84df194a327c362869f09be22ec87c81fd248a02cc0ae818d011200444a9953305462dc20feccc314b203dca1a816a803311b423b860703fa0062206cbeb16ca05c45c241fd876a15240fe42a397da05c45b3418d8182256c7b382a9056a284a00cc4770c0e0ed46438549077a0d7c0368019031a32fa134ca090ab6281211dce99042231b20c6c42f08661034356867707b6408c0ac833f285603341a3847908da11dc344841b193e1a7c09884290206054c1638c41011a34b438685b3031a09943f78af529860a8c11c893f0c8615ac32090671d8d06366968c410262103406686770d12319c12c8bad031a0674a2e93d3043a1aec2b18c610dd6419c3b6826917820a5a046cc41026203341a3846d08ee1a2420d808d04ca1fbc57a94c3012a0a8c11c823b0c860ad415489268c87103464088650e4205cc07586431a611c866288e1125f6386a151cc410262103406682a30c82415c7a2870f18e605fc619821119e11c3e62e893e8c8310340bb817519ae3a94670830d22110a8e098840d019a0a8c1208c6b190109061518c41081a2194120864102e603ac61c8643996234ea320d59118a10a8e78681eb1e390906120874d0ed21c3c14a8e06811b103406683470cee1a246338259175a25b40c6819d28ba21ac9e982a3294a023441c8bce85471904151823912aa0ab44c346418262190411c8941127e32042ad8bb08c8324544ab864118d60fbc43246419f1a383c3938f428b671c84a52429b855a0a6a1eec2b5055a255200cc607076a0d7c23b83bd0a92321c00c40c1a29e08e44ad401988f211b423b8c9f0d3e1b1426f80190b6616ec2e386410c86171411880c120da05ac8158e1f03624f52060c67708da114414083dd20c24f3c932941080331b1426f869f08f211b464f86770c0e03dc060842d086e4e0c93593d3045618140b595490bbe00640c7d5631df5006611584df229e256c5ac82391ece006415a82a928ed030636284df0d3e11e42368c9f0cee11dc0b581032056387c0aa81b127aa063c060888109be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42842c742e18cde0b825cbc7a9173d2e5610186a90dcd289622a8a24971f13bc34883890ab255425c6d02d21912e1e155828505312dfe5f4877496e30e2ca8a4b3d8ab22cf2599c56116652d063288b4096cf096c4174b5d8ac210744018b32969f173c5dc4b4b8cc2423a5a4ca9b051a2752316c6730c592d0e32d86a2967b4524597474b8e96522a12cc50f04b12ce654d958314c92cbe31b9422882b18ec20a4b2b931606a44e14b21950206a44e84b0d92b206a44c24b058352248257dd56d14c11e3e126878e857f074c15f4af38bbe2bca22bc457092d2bce16f865d27e92b7e2b492088f7f17443df4add85e2158a370c24d0dc1115e3548456949b18e452640ab878602aa535c6750cb249e2406c67304a2203250ac2df14d5033e32180cf1e2607ac7af495792ae285476b4a5196ca05b45a44a4b9496116c52841dd90fe077256dce8502e23ef256cc6310c8a57b40074ad586424d144f540cf83e6033a569c00f058a337a568cad108b6556a568d5211501293631886470c8a2d72512ca4d08b2292a50eca251439256e042895a94530df45904a1d943a116c5144a0194023924769817b1bb9161e31886390d4516162c385850111296652c8cf4942307ac0f88a1126923c3a4edc9db1da6276c724817d19f92b3e02680471a85255e50a89569577104419191bc9237246c36a48d591aa561a55cce8d09d23a42555caab02e2541a555ce7b02ee33b250aca151b4e372a512c45908aa289252cce4102fa3afa50fc04d008e33e250ac17102da3862500d1d31b8d276e4ed8e7702de34d24edc17102ee33aa4e3cd391c3205cc76b49a1849a147a1d0c3a11656524a4cec9db138e28024b6cdd521f5256e03e83bc925b24b46a649579c9a05ec6f049558c12239a496cd4909da33fa493c92d12612336155907a8d3b2334913869d1d69247e19f83b48d3b139c75b46978d3a1a5c325491b87aa210a3a8c7512ab12446040945e921f0ab449248fd8ac2282243dc1d500bd20d643d883509ce13a476848f1861a3f7a473cd211de63bf42738ef891ab05d40bb8cda91574a14541488582ae104243dc8351f7a13ac7694869855a0acc4e44849844a278a422ca7b1482267455d4841aaea2b3241cc4e1086920d67e28fbf09da3b52414c2ad056a25723f9c66110521a4a3b4d27b25ba18720f1c1e30ed100fe354803e8b2312dc22d85908f9b3b5c7e384e91f951f0e32d91908f6f0824aaa47698ed23bea1d7c3af075202223c9c0852525039630980e48aef07bc2bb47699fe613b47fc470d87aa129e27084a68e03196c8da41e383c621ec77b41e389d213ac7f740e58c3203940f146ff866e1f0ca8146db93ee0e2c4f846b39b463e5412e8f1a82ff34040bf8de0881b184c206469f89d63f2a2e1c2ad283e49b22ddc00f1b0a238c5cb4533930e43bc50945298bbe4fd2248c00f06a20d2c5734479855a11da216c4b1085911de9369019242910b61e28bfa8853038c434441798b60c4c1838d44881b18642e544079c3e40ac07d8f2a880b2eec4b243fd865a0ca430e439f873e1fca1d0c3a102ea05cc69b43a19c2e05dc66e439f873e05d40b68e78873f37240b88e16873b38cc0ba8fc086d32f9c6b140d581b603546454361954e55c4554435d82920c94202848a86b30ca49d74309801e0c4c1838c0a85cf003c5768b8516522d9460c82c7869a107a161c24d0d922702158c6610ca2481c14691d6854f194432789a2854722ac46782cb11090a1686993aa84ef31ac75842598d4a19a48b690c8831b12c494f410b8f521f4a082c6c50d9e0044057cacb141627044a180af24da434c41a90a314bd03e6101824d172502be1568a0a814723243c4407595be2b545688ad90dfe2b6a008c01102c2028c03a86070c6214542d8801125c603e499080212636003c01d86390b72170432286470c7e144c0578433085e4be46ea816910d639fc37686f90f6e0e940c686090e0103e63508b4a815f1b04a3e86d508da35a203ac01102c202bc05186470c0e00443228167020a01d2057c0a30866103203ac3290b860ef403a8b2e814700440b080af1906181c05780110daa028c203832d27b6042c04185df0b2a03e43914221899e2f7a0fecab306fe287a0c7c14d054d04a63c382f4823f181c1af40af8d42028e0518011015e0ca43038bdf2b620d9c1ae8361074102be0518c83014602bc303801102171b542688161295102be05180110c0e1b5433e80af0866051c36085af0b7a55dc1fe949c815f00440b480a30022181c36a81671906058405740cf83de07d465a81b31e0502be0988b3d085e135c58684d1074a1edc0c683470c1207cc7138cc91b8a0b4c09440a38022058408f819d023e0044051816901da05840b3869f08f211b433b8689095e063c028842d086e54cc9c1926b0c9609941ac828309a202bc5e88cb5021607f448780cf0e3a062c1cf9067194107f630483171eba419c026804b1e6d033e3b486ed052a0c247d140af996a11e4a998265086e03b4344849103fa0d1c21b842d0cee033c12c82210df209dc9b480af1cfe394a141d4c115b909de21b842d068e0cf4054808b172908865f18221082d09666328171193108861428fe283fb3354614418f823e004405181611679047e00880a302c210cc08f8b71031e06361d287b702da) (ReplayFast.packedGroup 6 0x29c00782c50a261464281816902c2069c16380ad180606dc4359011021e0d1c263832f2a7e146428981b7001200f40b880bf16d10cbe00782c5163a2b84af48a790f71043e4358c0315d60ed436481df065e002401e8171055a043c4c6432f801e0b1458e95e914f2216c71c42c782d2069c575816115b2003c16285b90b82144c2d88519181e18741ba81b710d60b1c1974503814e002456c8463181e2a3424e816925da03b457589ad0a060b1e16386fb26550b1e00495af1152326a053c5070a0a059c0534075948601d2053c16115d605a42658c0f09ca003c16285130a3229bc0db897f0da626b48088483058e062c00095c52c0a1c6c87680a9014e0844aff4503a5961442163c00f06be30745968af1058e2da21afc0090a261454511835e8907003c01d802121f50eb620d92bc86bf0024289851514e10a8e4d18999059626ca14bc5132be624fa10dcbc5175e086c5854165964a003a09cc00f060e0c3c60040098272003c1628297054604e4368829702c6002408281650652052424180178652003c16285c126720d6403680168547058c4c94297801204e40b283290da204141f389290906051c14b800f058a264c0ae959712c50a5e00481050da204e41f38929011a059409c85150a2e0024082954d0d12003c01d8b83180a2f14010804d060e2f5c09f910904ca470c5a3816d02e62d8c9e48b0a82cb059409c86d1001e0b141b8800905460a5c0b1849114de145428b81052a9a144c28c835f07c628cc43581b712624044af8883b2bbd0d7e0ac9606852f003c1628371020a0f9c494808c82cb0a8c0078a6f0272145428b8009020a5534344803b0a2614645c18c05260e30ac0268bd7027e15dc0db8b9c8273059c09c410588e6041209cc5c10c8a0594a55816902c2002409c8503020a1a84194800f058a144c28c86cf036e40441da84cf0906051c09b4221985a2e145e38c070abe2ca20b2c16902c2002409c8503020a0ca414b86c3190e08840b2429782d205841948503052e059426284dc852f140c3e883588273003c16285c10b6255dc0b4816114de0a8c28a851700121414082954d0a26146443581b7202204e40268c0b2b92582444441398272003c162931b0d1200ec375876d007a0a5c64f8bd3176a18245ed4139827204fc58d42a38d4200220b2c6390c7e120c494814715ed0026004815902c900262c386d100120a8c36883ad00122b640b286d114690a8e1af92da8013059436881610b0e0d7c56c800f058a144c607837102ba0a8c046800882cb059436883ac82cb1c9c0b286d10c7e293400782c506e230840b547278da2059496d863f149a003c1628371218a1a240b18ad2826f26f409b8a5082cb059c0b2451195b22e0458a8b51194614420b2c6d1075a0592288c8550a2105962c3816925da0592197cb7d25960cba37dc171264d0596475800f14de26b43938cb102ca2df465180b082cb003c1628165261a4c9c5b29301069a4d1c5df87090df62c5a393ca6f181e1b4446d8c9882cb26b46078689001e4c349938b6502ca0fb45ea934710121c9a652c05119493086862906d21f22fa65c18b6302da2d1a5b2cb9b09da2e625afcc2b09d23092576c07300da0eda20fc00f165230845b28aed07da107a592c3e907de2c92569d0f917d128d69888a3502be2b4a546c00f058a17042d88d689487003c5468a4316bd32c69968ad694df00845378b7c994b013c4de4c039806003a64dc00f00761ba487d90ed16fa2d449c08ad699332bac344800f007642e487d87bb1702328c88049ad935a3262475cc9b11d62e02607c00f061e0c446074aeba63e4c72004c689001e307c6098b2700122baa651c00f058a4b9a64fc00f00761bac3b68297176a57c486643ad8b0e0d7eaf3835f0759326e0a1814116e53266af78bb4966b012c0248b34988707c462142db95660dfc16d4c818a7e22da634c03518d116ce10885b2919f2acc467855d11a52cee2dc85b119012cc603980712b25245e48b8b73026a2cc248bc133027e2cea169c4e91f4907b6026804905a6245c2768e2883cf07d40f381ed1e0125de18a897696432c844fc4c8188663202525c68f052d28965128a4a99230f642094c8b8d5a4112385c70b0b9532162ed93f49907320c0bd81751c81320e6e981711b7d2bbe1d28aef1ba132061fe86fc96ef34ec5bb8ed898db082c8634c03860e0c446014c6787aa46f2630c25d0b6531762ee948098b746f4193841098a70c5c18a8d98986700444a744158c5e105236fcbf30dbe06e2618c3d324762be42254c298cc24a0434a499b99363d8c1088f16888336247aa825d1e0910ee220843b13352d0e33b846d1685152e2a595f68eff0adc183877f05e92c364c38b0d12b92ff62c2914897f70f4c2264bf18c5e18cc2254beb80520bf25f4c00f164e2d8c9858c1e97cf514401881af835e4e325f1c037007235aa5dcc0e3208123960268047177235046858d3d11ca351247fc58911fd2b5656a854b10a12f7e5ef8eed06223b725efc315061e3b7a09eceed0d1e3bca09dceb70d1e3af203cc079027a3b1409d813f1aed25de18583111fa114a64bb81990a512f3e0fd81b09777561453f4bb9809a011c6924bb1862a4af24cdc3211f710cbe197899a932f0f54209432f89ca0cbc4cb4bad834a175c10a4b9fa04e)) (q (ReplayFast.packedGroup 6 0x2e6c914851d11c100f600b800d00ea00840368073007a003c16285c1034e018c99c849080c70034037806d00e201cc6c54017801a01d400481df002e106c2444021801200345988051009e2d340b98b0e802f002459880550612014421e8053008a00f4007803b168e2ebc6028c2b026607a415b853f02521b72006c075007a002400782c500c600341b883292b2e28fc00b8149271d005e01e800d001e0b14acb806306e20ca44c9807500120f9c245814702ba258a006c021001a01d4032808d00c600f400b83e6801b019400685590b7216c401084910c3a043a010c03d00ea0194046816307cd0036032806300ea00f4004800f0a32145c05383e307ce01ac1948afd015a2e2401081150062022c9668af106a202a437c877d00ce30b4970843317960c2497c847b0019019e007806702660b345a682b7163e302a056c07500d602fc4c4406b80c600f405383e702920f8c03280750012003c28c8517015a2e245be80bf065a01ac4f5830f069629bc0f081fb16da2dcc5b5804b022a00c4045816315ae520c0069223052224ba056c03d07ce0f8c00782c50a2a146428b80ad2636307408a80310116058c5788711056e0bcc60540ad804200f41f3814907c6003c05f832d00d627ac0f081fb02c6124407584eb18322eac5e98ae725c2012c09f80ac81d7002400785131566220c518892b132a57c414881a51d522e62056c1390019029e032806300ea00248d691cf00d62e2405390d91839029e004800f069613ac0fe4065807a01941f38163007a018c03283e70292029c61585130a3206dc01e800f058a56dc14b40a7807a2e0c0108009001e00ec28985150b1a02fc196806b178a181c4f581e103f62f5c5d7813f0096029c866915b2be6085c989821a814f00f40078307061e30140568c1280cb00f45c1802100c601d4004800f0a26145422791ad239e106c0358c2b05b6029c0448af9065230146098c27009a0adc53e8b47026603ac026800f007a30ac189803b071601943c386dd03de2ecc9a48b9c81d700f46158b83004214640d8800f062600f401d82c52b6e2e7416781ef22ed029e007803d00d630ac189803b0a2a14640978149028e2c9c5eb8b4701d607d4381826504da076c5d7406b801257d2031c075007a002400782c50c7e144c28a8a4d03f20b6c035899300c6029c2588165258e431400485130a2a2a9c5ac855d1541029e03180750a2a18fc01e8a4d0a2607e40538aff16b2157453a40a780122a02031c00f058a00f40358993068e01d400485150c7e293428981f905b64b6c5c18c1f004205040568c05014e0fb459392c72b2e018c5f440a7807a003c47181f3178901ae03a863f007a2934035808d807a0232035c1f9014e00f403a80090a26307c007806b216e0b2c55f406b801e00f403a80090a2a18fc526851303f20b6c96d8b83183e02b460282b7009a0504010831300762f140f9806b0f161dec16882210836484c2ae82f4844307e401e80750012145431f8a4d0a260b6c5688c1e814f00f403a80090a2a18fc526851305b64b6c60f80ad001e18e432280a7143a0fb4226906d164d07e60fc863f007a293403a800f18562e246128b5f07d229b20fcc00908c600f496d807500122acc1bf863f007a293453641df96b60024598805500a6014401e851518562ebc60284671901069e00485130a2a224c447855d1115043e00485150a261e2451b8a07147901d64bf8075185a1b4c087407589fe1b4c03a40a78012144c28a8a2080eb01d428080090a2a144c2c6810f185901d603a80090a2a144c2c6863f007a293400782c506e2043c6128c1d07d2029a087c0090a261454597407580ea140401e8c2680eb00f400485150a261634615863f149a1b2c0ef8b83183e0504007831100ea1394162837111b2069c5a3810f00920bac2418cb303d2151455b41a78c7e00f4526906c821f00f400485150a26163461586390c8a11342338a8a80eb002428a85130b1a18fc01e8a4d00ea05941af810f0a0230b2087c0090a2a144c2c6863f007a293403a816506be003c1628371183a029e1a58a2680eb002428a85130b1a18fc01e8a4d001e307c6158b2707da0d7a01ec03d014e0024037806d00e601d424584cf076e16c42dc8009007a2cc405380750c3a0024037807309161b5400288fa80eb00f4053810f00ea1b2409bc06d00e60ef203ac0a7007a01d45ad8137093a136209bcca50079043e01e80a700122cc40b382c680eb0024598805500a218e432285130a2a4d7424492c9117222d445b855d185900f60b3810f00ea029c00782c50b72144c2d881a70c3a05a40b095d7202204dc1f180ad007a088209bc075014e069caeb8169021e003c1628513202205842e08645295616c42dc861d001213441a383a9026e107c8e781470761069e00486390b721b0436a410f8012118c03a80a70b821914a55816902c22a341f182e6817f0024aec407582ce144c28c81b700ea029c05f816902c2002400782c50c7216e432286470c7e144c2d886312022043c1fe861d167629a41ac84c7026d043e00486d51866058401e89c080eb029c00480bf25c2003c01d86390c8a191c31f85130a2a18c4196858d2b262cec0f091cf03f607e421e8917166a0f8c0b48161099e29a41ac81390dd243b403a948316aa1dac0b88872817f) (ReplayFast.packedGroup 6 0x14c34b405188b201c41c4813711461e6402988f2809f042c277401f803e1b1c357801d09c1007e00e837f0c8a01bc0388ae3009e01440f7401d80de01540288073003a1124289801f0a26237402a8051003a112422986c700e20e242458553114e23cc4598b8c8917144c02a8051003a1124363806f00e6122c349923a8a27144c038401f8afa192a00ec01d0d8e1abc26f8877055a007c482885d08ee212a00fc1051161007635c801f003a134c0aa46b980e2144c36386af0d72491c26f45138a12140428946dda05a1ac22a9c06d00aa01cc2a9457d80e201b40398435076d154e2be83bc80a70154029861b0aa51b1e48686cb0d9204da361c07100da01cc41c83b68d732bb40384697918a0bc444d4137826e01c2137c053009e08aa038c6c30dba1ae446e868900de01b4029805100e201cc47d86d526f6368447986c70ac23d4471a8fc304de1a5a35cc8770d921ae448646dd920a1b1445d46c78726228a361c6d1120a1b2c48688770d7306a434bc87f10cd1a4e342890510ce06a443b468d855a428a325c88d0915191e2ef94808c8b191445684591149191685b8455117118fe2f4951e8c7b0f6c356867713e90abe2ef82ae8c73198494892be8a2f145c50446318ba62422306c6510c9a26ca2eac65728f5172e2f48331071a0e0a283c5f3017a141a1d1c7c710620e8c247413f88922fc41e9877922fd036e09f80db16c101066e0804119b115de0a6950d21b625a2299c081010a021c2bb41df83be14ca2e2d0db2a1917062738a288b773ac468b816f1cbd16e62ac84532a950a1e86381d520021804767820b05f20a6c4d48123050d16c632e803105b232122d0c31502861baa1aec35d020a22522c3c32b13d50c8e191836c856f13b47d7400f856e003a172c52524f610d41724577824a30c22afc67b0aad14be5588459159114a690287ae884709cc34684228a3b04742194519829a0cdcabf437f86fe2aca28bc5610ab6280a1bfc37f14d91456130850a8a2701448954511861204b2283c3830f365572282c6770689140e16f84cf22fd0d062e8944c838b15e4883934903890cf61e9865d13620b7c2ef9149255a045c8bf832d011210bc059833d0b8a0de41a08358896b115425884b48443088428544fb878a2e5a27cd19f080913ce33b865b07a60b6a268c661242a489486b40ab8a1e19bc0558810879f15841e744b5a12a1b8c3da92e509e605b4859449187260632244c7af084d120e3359089079241d21b1c82f240d0d6e1b1835b05cd11ee282822088cf18d413f444d93ae2a9c11289fc84c3088436382610996113442042618982132c26684af08ce299c513833304c1119e26084cd08ce275c4e687710f96434c4e4898b29ba2482233c4cd095e119c1e28489078a11ec24144898f9227c2241c7c9131d11ee1e286570496476c3b844678982269c4fe91e312750fb67e38fb507da368a226c6cd04410e662ac944c84431b2c26084cb099a12bc11084fb0a0e2aa455288cb118e28bc53384e50da22a9c327844d106220bc3c887f10fc227f415686610ba2179c76b8fc10e82225c1cc90fb0aea1d240f887f288c7269c27e893a889b2aa433094b514a9111619886b88443132c26684af044211141e2844d294627c2226c445078a528c3b88a0b212a20cca7386d1141d11164fc8a27087b0ab4a51814d0666188c8d0422189f6132c26684af15962a0c5248a130666053425a86d104421f1c3e288410f6210f43428445158e298c53b87bf0c02261a222c50f0bca13e221eca83153a043c8ef8ef702ea3f1a219c667241909864fc89d1029a0982214c5d50bb224fa20fc3d3290910363378adc852b07c482e829480130024645440780121b7a202c0090e150ff600487b687f70024aaa43f780121a5a1f3c0090819039600480e487bb002420343d780124d8a1d8c0090a5d0dd6004860c86e300244df422f801208ba07bc00901ed0db6004842886d30024506436580121bda1afc0092b450d660048af4868b0024a2a40a180120282197c00920850ca600493cc864b00241fd41038012040a188c00927350c3e0048444861300248034307801249aa011c009004506ae00481aa85eb002440242f38012418a173c0090b950b6e004864a85a340d44f342cf840a452a166d0e90776428a165d56521d10b1e2f385ed15850a5e096812b004a01f4062428397762b22136c0fb22fa4a5c0934227aad62b1a110cacd148e0ccc24991ff141d086e7228e47069a317a0fecc491bb60d346eb41f99b860d3462341efa3623bda0f4c27d1411077e35783dc836b16f41a28a890aa1069e0f992ce82cb273c4cf828d14c105261b48d7a82731984349412982522aac726817d1a0104a65558ed6821f2b34a168a8281d717d45c340bf8c920a0a056c6350a51029e1eb8700811b18ec3b24075864a089a035d2bb1899008601091e880cf0fdc8b3406583e21c1a031c4391721011632a8bc2807b0db41b240218b422ba200bc02f0c7900562028978801f0fa4588400d80720052004c009001e0b1428985150a320034038805300aa2cc400b9611171223840da92fc802f0034028843d00122cc4037805500a60114038807300ea144c28a85190042233c00b84e9007a0d1c5d981b100c6122c1f181870b75018e0048b3100aa014c00785130a2a))) (q (q (ReplayFast.packedGroup 6 0x32743b280410dba02c2051c6070b1a028c77f444989a6214c26093e50a12134c1ed94f70892160428a48538c0e13043d6c4d321ee4a3c99e87ad21b9212e6a584ed1a9d20ee3428344827b04f4761481187562572363c251054a0f245f29581079253a2196ca590d8e39ac0b78d2284430cb41958220848330d46ce82410c1233347cb480d990639aca138ebe901305dc0b88ce4900b3d9c68f81771d751fd636982208fe7181c8c0406f80de3aea3f5d0c71411008632886610d4a0f14a9e8b670c4e18a401047d1820e23ba3e4c2a50a391f061268adf04065352310c4b1059618840a746158f821fea179c67b0d5640040ea827d00be119ca2482f32731036606c8ef08c23184430a82e68f5320c43cd9294885b176480643f3878a12c43d488150f4a193c85b822513ba435c21683f303ea09341298ea68f730f4c1b447b78c0e256a194c20b045e0ca4118478f84aa531a3c5c987017a298a3c3c43518cd1df66178e028ef7269c4eb828d154d1de655a940114911dae5908840803f1aac00f405580aa3b5a204cecd0812383a36ec1790eca05641f786dc8ecb383c69781731d99152661b8c5102e631ba274d14905be177c85483790656152213bc27709d2266a038c07112591d0623f86ba8e634d242a840ad87a6197416f901b015a0da22c2d0cb21b647d2254c89f105a405c31290950b0911fe19f84a908fe45622a8c55726e21542394c3310d5208148e685f70fe9079e78681e71f2d1c96354880c8aef0a942bb4701899e2cfa366c0870e01154e328872486771b3419d42e5864e0b92201c30b0aa501d620180748e4f1aa43c7442d8d4e10b2035c6ad00d50ec61d881b88e232b0401f8aa88e170acc15289908e0f03f43d3470185ba06c49bc44678c5e119a37ec941124a09f458246fb88d204fa081c10302a91bde026830b01b50d9613c827b06c91b764328d708d8f29640b8817719cd1a2e1e9844b08a211ac17e4653813a12b230fc5f307050bde2f382f68a472f8480544958ab62b72239c4591f790cee239822084d715a40d28b4e84bf0aa419b814d28d6189c30f86210c52366a01fc25f0da600fa12fca83156a271450980f9128d053e3538730807f284c4e28acb029e146c5418653128e09341a382032962080c0d285cf049a1f7439c87530a464824ab78263121615ac2b68109007d053e3638a48807f080c12681a50bae0f1432a86ed0df2053c19d82150e761ce43aa803f0ede097c936868b04d6306a19dc33b0151053e101824d034a175c32a88ef1606053c054433b811e0cec24a46c7950627144a381a524fd12561e28203049a23bc14f87750eee440c84a901307de1252288c6c70a211b6e16290128d8f470c8ee842a80e301c46a384eb19f90a16a6e82ad050913d61c9866924790eae27a83ab0db627ec36486dd08b21b1a36eca0b129e274c4fb46dbab360eae37b83ab0d8f1b1450743ab8d8e1a2427a839b07562d144fe46c789ae1a2435e84f50c0627ec4fb83ab0df61f5c81344f58d9627fa249c38b0b1e428427743ab875627e2219d35f238604b409589ef08261044016808523750eae36583ab13fa27fc2598333141e180c1a389f70db61b1c4fd867d23ca1b241da8a0b0ba2263c37d875f0f8e1f5c24984f5029605b40b8837d02de10cc22185cb13921e5480087ff0db91bee2e887f10f7e1b7647e944c8d8f0d1c36d89f709662ffa1d5c347098a1b2c36384d70d8a27fc4fb8a0f13f61b6c22c898f0dba1b241da8a0b129e0f9441a8a0502ea1974717935f07551bde3648a0a8dbf1fac2c746dd8ca2116427b87d70faa1e6c3f0858f21022d04504855904fa27221d5c9ff0db627ec50783d508262c6437e823321b21b744e483ab22a2010236ec11d051a3822363c6c5098a45342e485b50d96180c8f286c9299e1c8c11689ff13ee283c3178a0b13f628240ca900f08b218348b9463f8ba618fa05dc0bb2a491b0e26590988d7317441cd89088d3f0f0c287866f17411a5e1f58d708d2740fc312464b9f821a7c76b41f783ee017a036c06d1d9119161c584f68bf70e2c2f986dc8b63052c3ef4585a94618ac15691d888f71b4c23d457da102489486440d581aa3aec06b8c768aa70c5418c8fe486e30414183c14706e10b661848306850f0b64018401d803a0a1a19ec01d0679144e00e85b089cf007464844bb803a2f9a255c01d17f912a600e8a14891700742c243af803a0eba1eec01d07b902fe00e80be888b0074431406b803a01aa1bac01d06e9044600e811087b300744bd403d803a00f21dec01d0e510d6600e8358875700742554399803a26a21c8c01d15c90ade00e84ba84df00741c841ef803a2a4a09bc01d0951042e00e8a72811300741ec4031803a00c2039c01d011101c627484e719f501be72a8f7c80db0adc7d440559f8e13b47e040538ff60e6c3e040518ba20e6200fc5fb05cd00761378853003e23ec00e88a30d8e0ad4a4588310e8a482c425401f803a228c36382b50cd6007c03883890756111444c401d803a22f200fc06d00e201cc00f86cf0779007e00e88bd0d8e014400f88c300e20e240368073077a227419b913b00a6234a028c0511209007e00f801d0d8e1abc36140518d8e007c00e86af0d86014422c801d00de01c4571806d00e60ef400e86c70d5e01c402a84d91fce) (ReplayFast.packedGroup 6 0xf24647814d0a5101660af888480af47740bc40558cc219ac54d404b8cae2a02019c86b1389009646692890541001e0f5889e800731cc6e840018096038400180c9004e031c03f81d90e461fe48a2800108a601340038025087e3eec3fa884e804b012c070800303ae032401380c700fe0764391914522c2036413c827b04ca1fe40008453248a111c2a58899006601b2003c04b01c2000c0eb80c9004e031c03f81d90e4645148b080d904f21fe40008453009a13b402a8ee9113200ca001c0030096001ca1c81d50a8a0ab448540078096000c0ea804d1f76001c180830301024fea003c04b000607540268fbb20c22fb4070827904ca0004229924508360c3c003802926ee16049a4806c800f3ed49228c9d0002114c070800700b24df47e08055069a4ad42df8fcb08160fb2001c04b042e491407091dd00063e547b38c9d1b4618649a48f1a800703848ee804b04520004229924500060494042808300fa454406280670e46009402b816b04c206741b6405788a6145406c84ed1339009610b9245113216ca001c0e123ba012c10b800108a64914015802501f6031403f80e303b6145406c8723133a13b49a485b28003012c070804d0002099413c805700ba000c21b831f27e21fe2001c04d1b523e84026804b0006016c753825d08f5017607983650486302202bc0e10096000413d8279248a015c02c805d00b601346118fe7196e217c9af906d02b60f8c192840b1fb610647fc485f809600047d782650006016c6d98ea704ba4d24797461980ae016402e821118c10006025924501c2000402d804d03ae085c30c92b91f0632dc42f8ba51e5d217e9a4804a8c333dd4654928d042211ee9a48f2282b710dc611830e8097012c756815b009a3d2c0709161228a1fe472d86191e9e10dc7a987f509da0a56460814d10dd0686303847a82b7012c7568f4902b603848a8954300fa437490881610341056e0b88e5a80db015c02c8f671f2a3f1c64e8f1b1f9e3fec108868f052900ce07084370fea213c0ad81e300da0c3c205885f0066448c12e84ed1e5d1516025804d1412151443c485f9052217a2d9c05700b2017463b8ebb224616cc75041a59582251c0d289c48fcb2b044a38ab5138a292453187e5150522aeaac9215159122a63d08914914f0e6c1c98a1a9123196438844d9888a1362440cf91062a3e3a20ac63b0c5e57ac20a434b869622021a8c92712790d2e44883510696315a421c0ed27920332295c6830a9d129e568837e88e313144218159094d0af6267833c85373b3c9f890c703aa095c105829a84db418415e826c88a31724015802f27ce14ac0da444b8b7a17243428451089611c489995ad2b3d22962bc95728d2f3b4c34b8ed49147042c8d2470d898a1c3244fc2110ca5227601c8c68909f237c42782ab10dd226eaa280c49133009c0d8457d8c9a15742be407799ee01dc6994897842e52e43fc91611401201e97783808b7354142dc9220862706943c287552412404c3d1826303ea0c4c62c45c58b8a201a36ac889128911ee23d86d4912b3a6c6f381731a11224e14289c29113261450789c3055249b43ba874529662982404c6cb1565071632e81c4889b15e44444403889a299a18bcc53062e100c7f845bb8b76202471f85bb101205f4679488f80fe518236fc6df210522362db90c683430f6c09b81a10949222e16d918d0a7122262fc85db0cba5324a9c9265285e53ea441c6c506fd15062a080a283bb49a45024123805a009409181dc910338c45168e2090ff22ac55a43298bfa176c194449188aa1242329c0d721fd0c5e18b831911e118663fc80c907b6194a12ac25528c9007e8a2913526fa0ed400f820b0d5a0f9a00fd145226a4df41da84df0416186400f48778ff245844ab4873931e270c4d18225131521ae595898e8987130c21a833d228d132626184c890932b144248a088e63197439848678662141a432cb951029218e584914080a712c422a805290bb180c194485589c23bc223fc4df1f951116261847e86bf13141af825704aa111241dc83b29a51d0680d914906361d02429c3930ea10e661cc835e8033141400c8153073120ee0d285d70caa080c12687750ee6440c39e8755202644b4ab787a304c60c4c0f88c1a8f5b143c2f6873e8e63406ca28873083d315642ae81e88ecb1a9480291c10de5010e021803085a73b0c1698fa68df70bcca1c46e1841252fa36ec65124b64822363c6a70d8d154e19393bc869f0d3c6498f9c8a834a3c2698101107513e62ac856109f11426a7f928303a22a4227cc1e912b9115e1e4845689d348441f5d35f02d50bfe3f08755278e501c2a9428385060bfc76f83eb1ae511d633583c308e9132619f84c909d111d632b916e88930ab40a686e08803555c9978540853b080c14e862710550fbe33283c9287e56021f4d03323e90e46328824d0ecd0406324825502020e421ddd58107765672141c2ff07d20fbc6bb40e7aad22b2a051c4c101461b4c3d640a38982134c05192390df61b4c14140a389a643dc27288532472503426090c103de1bec224850b08e211d436582bd0b7a17242da93e50c0e1ab40ac815d080204c407680e7226213e4767822d10a20bf40ca853701a6033c051818b12da1c6c02680490002285c8768e1d26aa3152073c0e7046201cc0ef81e11102)) (q (ReplayFast.packedGroup 6 0x2f452b415b933e25444d5815b13310e7611983718d420dc42c9810509c2499c3088cc11ff62f441ce81750ef91846270861102ff221c0bf4371986604142708957033a0dc2308c4e1138d181e4f884b713f1164e3658c32836706cc2c946058ca2263a2adc9bb0ab626ca2fec32b06d90b6607f82d88897112c32f45f9924224940d489448bbb576c4a345db85f2042a273d1dd18f908be0ea888d200223a417c8635045e0d62143c3d508e102262738089022a0a1c20745c58cb61c34236954a8b830a3418c8b528b7f2fcc9a4858280bb1cb402e42c38c0e0b0a0d3c607034d16ce452805c86530ca402e41c5838a0172226c44d00b9167e9d9805c8aa7181c2a942218c0e08822cbc6070df5132630384c88b2b184402e45938c0e554a25fc4bf00b916363038b6e8b0b181cabe442188420172289c51300b9160e857805c8af7317402e45798c0e5122255c4ab00b9157e3038bb88aaf554402e454b971e01722a2c607167914be9ce805c8a53181c56a448b8916017228ac6071235140e303891e87fb0ff402e43fb87f60172280c607122113ee99b805c89db439402e43e787ce017200dc01b00b9130e3b4805c875f0ebc02e44a98c0e52ba072c0e500b90efe30383be891f181c9de41cd839a0172244cb2300b911ee59b805c888b528402e44418c0e214221fd4c900b910ee30389d2870f0e1c02e4437aa6a0172216d49900b9109ea17805c883353c402e440ba8fe0172197c32f00b9004e303801287f3181c8c143ef8c0e16521f6c57900b90fa62c1805c879b1b3c02e43cb8c3601721ddc61300b90ed62fe805c875317e402e43918bba01721bac5db00b90d96303860486c71b2402e433d8c0e165a18fc6070b190c66369805c86270ea402e430f8c3a0172179c65112a10bbe4a8891515e648244be42e992f225d45ba89648043116c01042c7930a25d44b9872b12c90b0e29285528583170450042a197922dda145c44107f205dc6274289825604b403e8bdc84ff0e4c1c1427b855a0eea13cd3e50f0d09ce15684a8837b07d40de42618cba140a121c4cf0e81007e280801e84531aac42e41238d0a048a080c445098502fe08080be841f09e438341f7888a1aea000c001159d069e1a383b51fe63efc0b8817706620e0c3cb805d0f2a1ffc2e881751c623a1c07d8d4922a201f49cc8fe1009a49146578035269e3fb418581410196458410b8f7b182a3044805820f034e182a0f5c3330bea1adc4169093091e189c311842c83b310ec2a341d78c6a0dd20dad05b036901d603a82e8837b0c642c941b9896213ea0afc4c5299d056e1c58866824b400413e93f310f60c849af82c0822706e4041921103ed017e9d1900103aa4fc4300805e815f19642bd93cf281616bca3740778cba11b4281405d941604941568acb054a279402e80af0552260c52f815f0586270403b8aa5066e1a148f2814d02262ac40ad894282bf01dc5528a0b02262ac453f894301f227020adc2030b0a0a7c25784b30eea2914881833d157a0bcc5979208824b01dc55280af1592297c19b8077154a282c0a681131562017447c89c11286093432880f922c6080c2e28a7f0eea1dcc2c2882b148a0f4c39e87e1095e188c1e89193157a0c4c5d680d7225902be36280ae82271b2c0574077938201dc5658a5f0be6250c1428a0a80ef01743658ab10cfa135c8f2898307b6297c05e94cb29820ed45b8940880db0934354865107dd017602e806d1595017602e898315321b14564866500ee2a9450583911381039e32883c90d4e199440587270f5e15648cb923280ef01744c18a5f017a1b2c54c86c50a5e2ac450588970552113c119910f098a031c03b406d938201744c18a99141619ac3d0405d9532270402e8acb0cd6282c1568943233a537202fd189005e18d462293f480bb270402e89e50d961b14505824d0d522b243288a99156214bc33f878f01ce21ec02f8ac3037601b452f40f38d520f241f440e79382093435486cb156201744f286030cfe1aac073863504f20f5c116822b00fa082c06240e794be01744f2878f1382194454c93f104fe2b0c0dd806d8d3e1b7c4d78a7f148a2bcc55e405d84ca01b456586cb1562282c02e86c5159101b608982b315321abc08e867311ea23e44e0824b024a29fc0798ac3058e426c417882d0eba1ec480b827321860a2c14481bd01ce0f543688ab1141601b4238814b08a61f7c38b8b07084a081c0c483cb079a0bbc81040f39532044c4e082b30d5e19cc0ad8983240203cc417882d07921ec480b8aa50da22ac40368a0b02960b3a0adc11315322704300815b281e252c2ac8abd06c61e14904894282b7270412582b30376430c3ae8362824b092c15986a5023a19cc1e186570ce203cc56189832ac204940dd90c30eb61d74a9b882f0b3e4a9a092c6750ce6252c2ab8abd05d627cc244411385662a6456489c10a3a1d7441788aa81e7092c352811d0ce60994900882f0eba1ec431689b9084e2af44f68ac281cf2a645528113141501b654c84e523921c3453f405d89ca279412882a5153204745dd845900b6039c552805d029642ec52f83b516e213142198e1280bb0474339805d084a01b44c18205104602f452f406d85d60a94301894312d21dcc3ae91d114be06ec178855f1585017615287af202e25a44a1405b854a) (q (ReplayFast.packedGroup 6 0x484015865f08a209b40e48c3f033e14da046c4c10a8243040f783db014648e4225402b8046028c09081ef0056130405f93e521820f6c356833b07ee19040da85808047008c0f78027011a03240bf40238982049c0f78027018a038c285820900561b44243914d0b7a008c05f87a70459008e09381ef004e0314368831900463b3c22040238982049c0f78027018a038c28586d1090e45342de85b5097a10d418c83e30d964f9404082fb0196491404682090d5a1394370822d1d9e065434381590482310432195390046034c0d582c901c225b20d5c7890f7a2324304934d1a25049e0bf808da6be07bc0158127025a3eb40f7802700fa031426093e5010a0bec285827904ca020c36586ad09ca1b4418c93bf299618cc31d808d0f1e06540cd81d306ca0fbc1ad81ab11fe14e40e588e5100a1b540ec829301b615cc20b817706a9076614191231231072e6ca8a231f65067e11083ee82cf269422c89aa81ab17fc0a685e9066e053c8978bf904be059c10180d5092e1f1ca5b86351559059e5fc85ff122a24f448e893f0b2e18d42b4881d124103563158627029a147a050c14d21ea17fc365867d0bd20cdc1308395010e1f1cac7849706a2024e313851e810f1efc31a8a32802b17fc0ea8597077a08b2006c05b00020f4c365867d0846053419b814f225e028400a8603012600140438265001a19741de8369002e0b745fa816722fd005e11681cb041e005c17e8bfa801b085c2f483370c6e44a418f806317f2395c00692211356268449e400d90062004842909320160ce424b820704060f444a0800d28c5021e00280fd010e18dc73e82a51316277c3e08920810f180c1e9867d0d5619747bc836901aa2fec83082fd010e222a06ac309041e035207ec60307a619f4355831f0cba07641b48bfb041e03f406ac19f04590056050805b00021b2c211814f0d5605342f48337002a02f44c089510a1e093448a85d30a3d00561e9814d002a009c0648ce9054a0aa44ac89810fde158432e831f19dd00562f48337002a1e5c1c1827f095225e45798bf904bd00560a69093202e1f6cac78519002a151417740a19c3e40ac000805b0846053419b814f0126028422182fd01020c848a886cd0c6e0a82050ce1f2056053c02d8423066e053400080930cfa1aac0508603000a2fecaa192bb07b9028633e80a1006203ec0028bfa81431b2c06a86ab0d7e028206ac5e9066e173412f897913020e4c2b0860b0ffe2e5448a40938cfa47940ed902b22c21a2c07d815501260354002841e81ab19f48f286cb05d6418417e858101aa14cc6a58fff07260dec25441db87a61b2c33e8005088e0bac06a8ced018e03240408bea81ab02f42c989810726158433185628003016c0a686cb09b6000439183030a8e0c04017902b1d2a1b3431b40018d96136c3918423029a1b2c26d814f000203542c282a91cf503560a694391cf60a944ea83cf13c5000636584db129e016c3189439090a387c00083e302fe49148a895412792035403f844101d2045418b81db194232d462c8b8a8c63053c21186cb09b616148b082a9213d188e8e292ef23ed16164b983cf1301108e2c2814f00b6108c0a686cb14ae267c126893504061f0414f8a5b0eee098484a8b75143505964cf8651139e059433382a50c461d6c40b95b3278e516c0dd85591f362972311c2a5029a405c4b489348b0b001402d442394a6253c0a78257139e1b2c52b84db08b250e47e382a912d5095e0a683c90cca0944363811d054a48143ad87af0845016e36586230a9e053c1bf84a700b6095c94e839314ca1e6453d405b8a9e0dfc311814f0b0a2ce4318929d13a2094402d4635872617a43cd87f1070246649104631949e08944e745858bfe153c2c246238d9629540a78a670a9e2a149d08aa30bfe100c2c2c4db1ffd153e36580c1029e0dfc12b8393253a0a744b791c50f2e424c80b8518853b0dfc0a7912f0c060cdc94e85e9029a19f449b85d304060a7440090932b2a402a14ec5d3253a0e4c2f48337244215642b08a7b003a153c4e882eb100e1c8212bc37f149e267c07c89348183299c33e814f0806295436590b7153e0e4c06091e5053a188c2c281d511d24f6412b8a012a822352311c67d23ca29541c9842f20021616551863112750a7620186030dc2299c0a78c3314aa2a7c1c990b71f7a24ec2e98909154609f48008559179e161413b88368183295454f839312ea0aa405e80c129763ef2060d1ad0182031c699414f94c22a9c507814f0daa25143658ab30bd20cdc33d862323ca136c31a89e7054a0a7231ac6d50cf6283c4a291e50b2e0af44e180f915010a760a6829c829f1b2c3118aa7158a053c54085451566283c4a285d314c20cdc910862d972a1ffa0a7cab3141e179428789450ba6080c0a78a608c47291c553862d0c462b12316c62d14c115962f2850f029a1744199839b16ea1f1c3c887f10e7e5424a0e951d0c1608141038565251918b62f2850f141e2a9c0a68a470d962acc5ba87c729d62512311ca0f0cf617fc53087bf0f8e5434404461d92ae0a5c094409d813a4edc04d83e68c37198433389ca8c331acc891817117510aee215841117f60aec8df461391aa322216dc6990b1a0b6a0bfc17f138d01be037849d0d39027604e93b68a6314c432f4611949226dc531459392f2) (ReplayFast.packedGroup 6 0x125c0498946802b001450980e7153a03044f482a5002a01443ad90170369014650989e9054a47440dd8a6300a21dd40da41bd942627a41528acd0a3a2712028c79b0fe21e7c17582f1158e01449eb41b5928e49b44e24015802a284a060c005153a284c073801514c60cc41c680a10f3e1e543ff86d1159a21343088ac700be2b02050c2eb05e2400456340878f96434c50989c52352251a00ac6a9130e081415485d114c61e2c198838d0b961e5c8058be1228a2c02002c0e70ba200143658015010e01340da80a113fe2a1c35486c515664e1452b8331109a2abc0de859312f2172c10282a90a461e5a050c005002a06d405080c0836b17ac2f485e514ba25ac36281bc81831b2c043804d000a253c07389fb10220eac3628a0f270a27dc22c80bd1f7a057c6a387f91c5d02863658087009a005400280e7270a02844a785d10d8a030419881bd03b206d454a81ef127107663548a9b128a209c56241bd80be165a0dac45907ca21347de81b51376017c4d941b588b23034126865116ae156413e89410a3e05c477640c18d52294c530899f126a0934328826b16ba296c02f8a5c814319fc4a786c50142294c4b58a61055211ca050c6c5129e174419881d912e625444c2865108b219944268b5708763ef44c085590d7e057c3df85a90f66472a043c0e70a6a039c00286cb002a021c1cd85d1270a136ca1c87230d8a053c0e482c70142076442689fa810f27fc0438a9e81432a543958aa2802b1b2c05089ff13b200145438015009a4e140ed89d9270a0a947688297090a276415286171ce902863658015009a00144a780a113f6272408e86c5141e11649c281b481431b2c9c286c50d960054002804d129e03040da84a7098a10cc70980a1054a27520dace2f090a0a5c7428eed02de351a060c04d129e03047de815f82ea3bb2060c11b009a02844ea89a5054a2d247c740a183b611644f340158d9600144a7801513ae20640738a9f07364e1426d8e33090a0a5c7448ef102de212a00ac005002a27ec043c6c50001005607386cb002a1b140a7872b04ae27fa00ac9d90e561b144f340058d96039c0028015102225e433e80e70d8a261404384d702be1c8c4b786b91301021e4b580a112e90056073801513fe27dc8e687950ffe56644924015802a4e1409380e70ba21b140ec81c914c2135c0af8723149e1ae452e401581ce174452b86c506fe057c0da400581ce005436294a7000a2a7a00ad385024e180c07383ab018219f42e8959b09ae06f419886c5029e153c04389a70ca23e3c15289d7002a2a8c49d886528b5021e07383310ba25434043800c837b1b140e441b584be2a7a060d4bd0d8a4e1409380e70ba2053c0e48331036a06f44fe8a9f13ae03040ec8975002a2a8c49d81ef8c5a2cca0ecc2a917c21ca20dec1b5039217a40a781270cfa106c07385d1000a02844ff8811239a12cc3cd87950fae1ffc277860b253a06f2050c0e7066217440a6825f001a0ba42ff8087810e1f1a002c1c90cfa0eac14e800d000a005405080d4836b053c0738265051a06d41d5877b135615dc48e41b5829e0a3413281c901ce17443bd895104be263a0b2c5590b3d039e0ec8a4906c6076452480e7145e0594a5e8a2a82cb07bc0ec8a4902ca286c3628a4713e228cc20d845907ca253c51d889713322594328805f22e62902073c1d914920594362867f13e206d4515894f03de28cc523845903b2292450d8127270a1e647f78c0d14821afc4cc824d01cd06d624681d91492059436289f103de286c093854f13320934311800d002a25920b2c1d9149227c44e68165145604741038a2f036a076452481ef009a253c51589cd146611641128a27098a10cc9c28e2e840f076452489f104ae06d63628a4682cb076452489f1139a07bc51986c5148e08943338a2702be00145178999051a059400681b5014228ea0f7c1d90d9629220edc2a5023a384a05fc4c505ea138405f41d9933227c40ec83cd148e11e449841d99332179c4f882851261072e1c88376839327dc2118a54836b51143268569250d00e601c8317036900e601c803518fd06d60f886eb208e4b3c3b6836f149606aa0d9c5d3142627a45318b7f2abd06ae65682111e4d067e0f18503094900de01b803917c636040bb8cbc832b30cc8674127914e12a2090c93d12f226ac8468aac81c30154a5a404d81c2526c026812107aa220a090c04d07aa048424c84a106c6253c1c986c5144a28044ed8113a6be1d3a026c6c502421af41c480e1098e46940ae83732312191c19f837702b2054c0a88363129e0b0c2d48c53009a2554037404d80f203b41b9918907660dfcad78e230826429c1ec8127090a4844132947108ce044c370807d266a3104067804d1d963a8c50f8d7d04ba4cfa093c0ed04820a846f7916100c63104164804da1f64d340268daa82430384a6580e107120d8c4a784c727be0f7c21a833f02ba078c1bb837306fe0b9492840e181c212a41b140e1914e0d8a06ecebf272e3e3a069ce9b18f63c5406e803521f5032e5fc894117b224d427a893c81470ab4a8186ff105a18ac901408d89a6008a015c3a91411008e01180a30d0a1ab426081ef21824f942a080bf0b9216f418c802b09e61b0c234865d252e16040d993e680570c6401190c10b6a13042a0940d03de43dc0518685011a))))) (q (q (q (ReplayFast.packedGroup 6 0x3345e78327006e01b420d91b70cba0c7c28085530fe60cf43918bcd0886078430980410dde2ec2036c6cb09b601ae00086c50e4605fc0a4921080b7000436586c5032a52f4262805b02b2068202dc3d5098a05e49b290bb26be0d0c62d40018d961b14000806b06fe016c85d800480b7000436286cb00d60dfc2628ab3009a016c0ca81590822265c8c4865d0b52286415084852422099423387b7269204f47d5878105263dfa035c00100b61b2c36286af00da004419f806b00de2b440b3845926ce45244fd814b0f822a3a037c00100da1b2c026805b0d8a0654037406b8d5e004419f84c71112270c5078603257608c4115806b0336052c0ae810b23520de43ba82c505ae440c8098abe80df276c309815d090a484433f80830f6e30fc0d5806e80db000402d806c813f1edc323406d8d961b140ca86af0022251449c84c708b2276c309893502ba48441f287b70c8e24fa000c05b0d8a01b449d8001124901b6362814f00b61b2c0ca86ab0d5e004404f80e90c064aec118822b03fe06ec079816700da27ec22c89fe81e7276c1ee861280db07bc3ba87730eee440c3f6875d212a2b7ca31806d150a2a8c3e4827d13ad01b6126806d150e2a3c5c9914914c903a611c814712e60bcc4ae8975049a1994101814d01e6169c22b409f8d5e0044362814f0d96065435580950b7620149af815d01f6484435f8ba302aa020c203809f051625440b3898f0552266a02dc6cb0d8a0654a5e814f03e6016c04a85bb100a110c0b0815901f6387c35f85a902aa027c49980e9236e104432e82c5036e506414589b283e71b14a5e814f0d9624ec006893c80b71b14a5e814f0d96077495d822b269207cc0fc820500b60534a9c87c1001a2ab2102c6c5297a053c365800d13fd07e636294bd029e1b2c00689aa83e74d24a5e89a7297a27f436294bd029e1b2c0ca805b2a7207bc3ba910315be2a820f7d5d502fa340c67a868f19f9077611c86c503ba1b520bed26d02fa46a20eec6cb0d8a1abc0088979293600344ba41a18822265c8c4819d864e19742474149810a020c1f741478bc2254207ac04d062a136c20d846081ab035407a413184d62a82086c649050103d602d89fb039227f424889f881d31b2c362837f01ab07240a7854f13f24a744fe40ad8406081448a400d891a1abc00884e50cfa07242f48393253a03a42a7800d015a0352074c6af00221814492898f13f209ac0568a0480cb253c011806509fe1372032c1470046253c4ab817f1c3e4f248a89541248a03b403f839d01d203d427286d10292121c1f181b102620434382871b03163b5c75d8ec922461c2c0324147929e051c933819d060e068427492450251076e12a81b08047076c011837083b7008c4a790ce804713fc0114175a4da22a20b6c16d0436076c0bd81fc82db28a40b6817502e207e20bac409069a31420b6c17502da25220edcecd18de0d3476841d9852e121409441bd931e44f44d341b58cb2552a0d3d08913f5067e1e284b10d2505a64fb89fb13fe28241c9866f092a0774206411d85d60bc48008a7a81ef49f43514093898e42ec05381530731021e3ba810722061b6c2084053959a2a7455a8459142627a44e287c928362d02028c011079a014427284e1153a298c073838b00222b3422c80931fde014c43f8a831082124c2778ac708421f52029c70d07aa13140ac93e51575014627284e1153a298c073838b08a6024c028844f04661c3486c915124ce21f442a4051879a0046073800514260054272801100a6021c9c28a9d14c60e6c27285d109c210ec60b80f70e522aa44c3814d00a103de54e84e508aa116454182871599014e00a84e5000a433c073800500a62aa419980151426174433b8a632a1a159412f87c7158e261c060c6010c6902fe32d889080a700542729385000a005400884e5219e19dc1ed80e70736284c02980bf01ee126c06085150f860d7c2e291dd1abe228207bc0bf000a005427290cf0cee00149b380e7002200541cd84e5142603060738a6306620bdc2e889470fca196453586a3158e15645ca8d26817f001400a801100a60bdc53184e5093a02fc0ac8514817f039c00a839b000a139443f81a71ddd014e27283db01ce0e6c0cf94ab093e0362008c01509ca004400a84e5000a433c002801501ce0e6c2298a9d0126021c2728a130cf202fc029409389ca039c55487790c29014e272858d0d4219e454e80e707361aa443f8a83124640c402983bf15521ab44e280f7128e30fc12683ff0afe1b5c0b485dd174e09f456385d50ee605c48d44087800a27a407380150736139454e808710fe2a0c22a92752391021e0028015153a021c27289e914260a94128809308a60a1c0604093800a271400a84e5153a27a408e8a13054a19cc073839b120e242c2e880930ebe1d6c3b087f12126405c37187b52a1a49b427b8425155206240c3870d02961f7c3f385a52a3a182c0f9830d259d024e002801509ca2a744f48a13054a094404980c195521de410f4093800a2a7400a808709ca0f54238847d0cb613143568511153a27a408e8a1323a206ec35082db0d322de417d8555158e13844b8408793d22b340de84590ec627144108b40802b001417b801480a30ccc050879f22864aa200ac005156a005400280e714262714126808d1552053419985d1010e) (ReplayFast.packedGroup 6 0x27fc55a89ab14ae170c49e40238002138200bd4dd24022572009c001219d003e1ea802308e100360a695a48017197435683750652002c2e4820926ce5634085400b80020ed41ea86ad05ce160c1a181cf06b2042c3864007851a001a000c00106c5001e33381bf2b6500160a690a50ede125c31591f480070fb424491890a5d000636580011866001400180070d8a0dfc391800b0cfa107c8f286c1018e41842d7844122a9002e61980070d8a000c3558001000a0dfc32e800b12ae0034a1c8876801702640b081590015003600181d8800f001c001800518661b141bf8ab3001e18bc31d867f0cfa1054006814b12ae04ac09691dd010a00b4b07400f800a1b1400187231c4647940904003800a30cc00086ab0d8a0dfc5598003029602640b08159000e002c32e800d93fe26ac3e08aac801710ac4cb8102800700144ff8003000e30cc0058239001e0034304804d000a2acc1bf86af00222a7c4d58979029a1f043018e8f155a1af402d82610e61002e7328f6302e23ada003c0051279000e014800506fe003c0008003052a0134a5e84c5022628a2001c00f000a00a4ad78ab3000605040b880070d1e00e402080ed03161c6c382809700160c54185837d12c23edc221935e80170504076818b0e3a43c438f8ca708ca106c00581f11626034c9998013192d002e1d2935f1b11001e014800302e20504007800518663e3c4408f55009a0e9c005871b272e43b4020823d152e3232001c003000a0dfc35e86bf00021aac0038041006a00ec00b806724fa2f3c0fd8bf30a4e3b3c20240679d5e08ec49e403b8006003c6198ee717be0c54294918927b228a201ac03b006a204c44e8c7106360c9200bc00f000a00a40368143008203b4ad7801700ce01ac577406d8e664d24621406ba1722ec4384841b24be4d7c6b640178286003c00280292b5e07c400b8067008203b2033ca2921724af4384841b26be497c4b0401783e200140a195af01be42e43dd80f4800f0014ad78ab3001e30cc0008f9b186a04f482a9057269204ec0a180df248a03d444e90648007003c00280292b5e2acc619801700ce000c61a813d20ae04ec0a1868f009a037c76c8295001605ec95e90b91bc6106c384935f24be35f2001c0011866003c00b8067000a0dfc01486bd2b5e1aac2208149063e44c432e804126ce001c0bd82950016000c761880d1d5e03fc184831122ba0c6c11d891280cf3b9c8308bde801722fc0a6886c8007050c076800315de0b641eb8c430759000e0a180ed03e24af420d83d7189203b437686f9011e194c9b48003002607f2003ced11d623afc637800b03e2050c01a808f01623b349dd8e9b18d620fc0034017801e00141bf80290d7a1afcad78ab3186600040a0817100ce00e4220831f22621974020936701da062c38e90f109b6106c3dc8461018e031418280fd0136005a033c5730aea158434788ed11a2037201cc141001e00147e18ce303161c7487880f480530014ad78039005214f40078001248a03b40338e471c8238fc62f804d062a07c40a1803509b6106c46d92bc80cf03b4ad7814103161c6438e872f21e203d47368c651cc639d40f880350dea3a042948e5904ce08640e34029801e001461d8c3d0282062c38e90f1005203d49e18e6c807300e402dc00506fe003c619800108820c7c898865d26ce010406380c509b6180c04d82290f720984116852501ce083c0b64041a48a000201cc0052b5e003c61d8c3d0282062c38e90f100520504ad78ab30aea4f0c2b08e6d11da234477a4029828203d4745400f800a30cc00086ab0abe44d40149145279217f49be9385042e1b142d48027011602441148323023e0d1c1b385df06fe2acc2c481b126ca033c71184db083600e400780411c9e39c437b8e82801f3e247b78ebd001e3dda020c0411956325437b8c788083035cb0c80a904221be478986f51e4900e67988f851972586c7474029800200a433e91e5228900a600080e3007245440144039a8724512014c957052e0002006cadb1dd9001636280010d56003400287b7228a4f241b680e30abe4e1408f86030656226c06285a912ae00a401380670d7a136c08688a2800b00340208001248a30cc02d84db000a01ac8b08c33001a010402d84db000a20d4000924500d6128c8a8807d274e01bc0ac807900fe020425082d30d3a284435f80ed0d56085c5688411082646241d8865d03da01b41fc8c4111ce0c5c01c85170d1e15fc152903880df057c717406b87d628a2002c4c70009016e00081e310ee0584a1c861c808301341c981c8801b30cc00640018d8a1b2c0ca804100020036a5e814f0d5e00440e4800d01aa09842f483931276269c30681308003010436586c5032a016c0008ad113b50006035806f00b6010400086cb0d8a06540b0815d0946001404f93a715a2184a04fc09f0af101be03586cb09b5016e365805b09b601ae035812880831b2c362837f00b6010409484db0d961b140ca8041025205e41bf800107a6110c037806d099e0012037c041025205e4221841b0b760cb40f886cb0d8a06544ed81430d7a56bc0008163028a4774066806f063e140493e855323da07542c3895f12ee077441f92bc80df1b14365837f032a0984002406d8822067420940418d8a1b2c1bf805b2b5e00040ca816102b2057470f80790822)) (q (ReplayFast.packedGroup 6 0x19640da946d09764d3c0ed82e281ef02ec07480152ab220b480b88310fe200742f380130ba60a14307875102be051c92381530296054428489670ab6092431e40bb81d2004c04d80152ab220c43f885e701ce49c42ac8b430176546425b8285134502ee009809b002a556441887f101ce49c42ac8b43073620b480b87910bce26d422981b5006202ec3d58285054503a600a955910621d14074895d13ee482c49240e981d2174c49240e9802600744fe80e90c7a196404d80152ab220cc37188310fe227dc42985b90ab206d42368607248e51b415782d70332042a074c09b002a556441887f1140a173c0748269244227da074c01d13fa004c33b809b002a5564418860113ee214c3df855901ce53fca37924703a2176a00ac09b00260ab4414886901d227ec00a8785020a243c07b89f70ba6282427a8559036a09a200ac82f002903de1568869131e20a40098a6b04fa2814a9d890e81d3026ca72882f0f6219ac20d801310d219e400e82ad13fa20a427286a5131e003c4fc84810786195c08d828110f60924a1e8a0881b700c44fb40c1803a179c0af893a814f179c4d28939050a27ea04dc0a30051007600e89f7055a0074aac882d202e00c64cf94dd12690076051802907260cdc283809b12ba00742468099002624942e980a713f2218401882eb01ce1e7c259879b0745029e051802907260cdc283809b12ba179cab38621033e19a40ff87eb10d100c600986770cb6133c23683d3027e218405388d7081e09848ee811520c203dca2b8c6d0061026e00e80a300520e4c2468099066e179c00982ad029a1a348ff8625033e20c424b90d50c4e0e04a8482eb10c224da00ec0a30052179c19b83930a0e030425980e7096244f44ae809b00390306139917b13f5028e36880128143051c31f891c813700a400989f913ee249419b85d302d219d4060405f891a48d41e28a64803b179c41881a6802b0074ad440138026139404d80910146005406d84e5002a03a40408067049a01b4101806f00be02348a9806b012e02848fa405f80de021402f807f27420f3c04b84c900d503a603384e5002a01b42668081015205043e0808d029601bc04293ed080201fa050c777212a1dcc3d8942500d6023404280a122e9036e03680810122024c06982a500ce49b463a8773015219742ef82fe8147026c04580f501020aa403682230e86405c93680668137026c4a28a0f0bce224a04dc6610136028c15692bf105a405c06d85590ac2247437e817481b7028c15692bf105a405c41787e110621fc43f681a90136053c0098921123a093489e893b011a24d449c81c3068240544a080e7126e0cfc092936702960092051c9250137174c04d8869055a0ad427c94e7106220bc3f887352a361f8411f801309ca026c15a8869055a13e430286610d22263c09c8291051e21d443882b310520c542d0873729ce20c441791030fda2b7c50280db13f24af407480a300be2822051c5e70d4a518c051841c81b7539c41887ed105a263c30284f902720a3c2f3901513f6023400e815f14124fdca3180a38322070204dc5d30cc2053c00992bf106220bc41687f10fc2405c04d864f01461d24a8d81390c721c3c80a81f1047e0c54229813b04ca046493680da8233216c42b884681b70f8c272887110ea25744fd80db1db21a5c00e81230292046209dc03324da4f1c4e440a381360f8c95f882d202e20bc3ae88310f3619842f380130ab215840518033109249b44e4851d051a56cc59c81bb011a4f4ca7f815f15f60bac8f7895c814715842ac815509f213f44a8827d1375026e09e801302aa4afc41787e10eba20c43f885d30cc2053c2f384e5014604ec328828510e221d44fd851d139213e43a4951b027218e4a3c81f1047e0c5414880db0dda3b543e784b9091a026a09dc0a302aa4afc41887ed029e00cc4a889a5133e04940e189ba8147004c95f86610bce02340af80e9131e080c0a680a3133d03a6009846907a6023441887f10f36440c0a785e7050a2b7c50291530cba039c8dc89f7071a1e7c1a0813b05d6158427380e882bf269c14289fc82ab4afc4188745241619844fb87a1133d053e00984cd01ce132c26084af0bce053c156843d08c62a9a0a7ca0f13fa2d2c4fc4145954e269c23c893a8287100c25880fc8283019c054806d00d605343e0413d9502025c4fc89a309fa24da05dc38d10ce0cc42e887910f361fc41ab83830c1e02eca8d413b93fa27dc50791c509f104c655c8e4c8003000441c40538002014a028c00100a102fe00080be81430004050412d8002186a090c0010365047e00085dc8227000443f410f80021362019c0010065043600081a4820700043f240ff800211fa07ec0010ed503d6000878a81e7000417b40ed80021c4201fc001007d03a6000822681bf000408740dd80020d8206cc0011619035e00092e881ab00040ef40d380022102063c0010ef10316000901c8163000448540a980022b0204fc001120d026e00084e28133000426f409780022a0a049c00113d102460008acc811700044c3408580022a72040c001142501fe0008ac680df0004531406d8002251a035c0011551019e00089c480b7102c504404d88da024a020c1ff09d900ee7f9816101b100e60b79126806b039c18e81ad189500b60118136801f000400740298002) (ReplayFast.packedGroup 6 0xc1e6809080070014042800300d60f240408067049a1aa4328801900fe50f43e2806f066e560200cc00f00ce194400280850cca000c03583c9010209343548019088a15641f680a90a1a1bcc3ee920900d9006600280850cca02040338651000601ac12681d50ece022a001c00f0632000c04b80050052000402840158d06131409b82bf2299004e0338081235201b2002c00f0632000c04b83d30102004c07380050cba040415e8af300d6387c68687ee800b003c0018097000a11bc235801301ce01b41c884cf08a6019c1e680910d0a02a408685d7002a006403f83a9039a0ebc66180690e02075c1fa40198cc6157436e40158102080c03380a50166491410a807312a600fa009c00f005201bc1c583470006025c002846b08de0f3400985ef0bee01fc045840b03aa40042a690c704563f742e3836d006a00ea009c06d00de00a40408003012e019c3428019224e0054007850d0025006600785d90102080c19886a90006025c3cb90d520161bc4009c50f0152071403f40058102019c126806f002601ac19b8005018e1354036400580de004c035833700da003c001809704c202a41c884cf0102019c12683cd012200141628411020e045c480806100fe15641d481cd075e0c3a002c203202600143ee40138006025c0338081098a004c12190bb0152052c03688ef010e46a2009c00f0006025c262802900ce01bc04080e70026022c1da800b015201b43708137003217bc03f88e904fa400417c927b17dd0066101850d0d52166c00ad4eb0eea05f2009c08100ce093400c40038006004c0144003801e0054042806f0006039c1f1918701520dd45cf807f0d060fb4222852f26de4d2429b401580de000c073801507c61a1404680290226040c013803100fe17bc287806d0bb20e2c033833101022e54a7587d30eea0072018c00f06ea073420c83ed0b664dbca184027801e114c85b809107d21964351401dabaa13c200cc2a927ba0a62001c00f07c600540088003234a0064263801d0af60cfc27d82c50102019c126809108360e448c2806f0d52054c0a5864f0d5a099404f80cd00da080c8d487750ee61ddc88187450e2a404c05482d711460d641fe85b30a62022c07a807f0b0230e4154871323aa08d40c291fb05da04cc1e38702803b0054001815d2349006600780150006532c8d2802302ba12fa001c00f00220f8c00a83db01be02141ef83e10c760f043198091098e01bc001807f13c20bc45fb881b0ab202a421f8019004e0ff406480f51a820c642274019801e131c09b803d097e008a001c00f07220ea42a881d30006010a00ac00f00d60f1489783e3079a0204048864f002600a485b806f291a06343e2838900ce03b4126842d23f601fa009c00f063100461e6800f802a00c4035801d0026004404b80a3001d004600a808100da0064008803100d6019c00e80850786011403f804d0e761dcc41e926d2352022c0a5860104de16dc86382a50125013600a806700da0074042801901020f0c022807f0406146c086824d0caa173c28680b100261a243c287550e4a482413187a3012615642b5856d183609f4ab7803f81161ce43b794e280630054033806d002a020400c80150026123405f801d010a0f2432a850d00621e1439292090126156403290688063080c126877323e9007600a8081003a01ac00c814d007e005404080310026007405f801908da0f4c81b80670fa201b2018c0150021007600a8011002a01b400a8081003a024c152808d005201bc1c980f3248e054c0a8814b0032173c4b487750e8a1fc4a59808b0c16006428d80150ab2142406b401da48e052c00a80810032173c28d80b1013e004c3448265009a019c04b824d0cae01b4086820311de0a7c08487750ee6440c39e87550a42084cab787a30ad6442200cc015002202a400e901b012e019c32b8081049a004c057807f0bbe4f3c2ac86a900320214055806e803300540088067002602a42ef801d279e156480d80970cb24aac0368081014600a407c806b098e0064923814b0241007600a8067002a007400980a92692252c03f8031231a06c43688015002201b4040801301521964014809b0a0a01ac07c8077012d026e0148015002202040548013010a019404d809703ee133c087806b1c3e0534098409b802a020412686a90cae2ef4037403180261b4400a80a90022004c2c59149012e19640d79451010201b4126820300522e4c03584c7067e042c062401d802a0204045806700da047c15485d3002a02042f580a90022177c00987fd0eea1cf43f883b903464fbc9e740158182007404d80152ab220b480b88310fe213942f380310ab249c4073800101b648842cc85d3014e249449b8475123900c604d84e5003a008c032801500264944a659385024e3f0200ec015006200743a885590141007605d80e9002619dc00a9559105a405c00e859d0b9e174c49d80cb0cb224fa065d247249a0d12018c0e901360054aac882d202e0e4c01840a1817603a404d80152ab220b480b88310fe200742f3801301ee26d422981b50196174c142815f00621d44050855b248e054c0a885088197007449d80bb098e032a07bc0bb003a12bc07b893b01974a9400e893b0176491c0a8814b02a60f6c35680e9002619dc04d80152ab220b480b84e5123a093401285090196))) (q (q (ReplayFast.packedGroup 6 0xbe007800509461ab40088153003e0f34017846f1fba0544218802500ea044410483e70b2a4cf423580e7098a0ed410b800d09da223c03192451bda257c06787bd069e0d2c0ac8bb70092456a017c00f000a128c00883b50d5a00dc10482e706ea018c0174037801e007c002815302a2144c0db802f82b2003c00f8005098a00440128153005e085c00680290576310486e807d025e1e4c421915100e21a7441a804722b605dc399402f816a055c03e90dd0575009600784c507b6469419f94cb07fa054c0a888a307b20b54217805909f5007e00783cd10e600f40018b2115f600ec2f9882f050a1f844e48a0f025a1702008c00f000a0f6c35683cd003e0eec1e5809d004a21cc00891a5098e532c189832f02a60354abc820d033600bc21382fd018600f401b8095112a08440ae8548807b003c1e6803c806f003c00683cd005241b453e81e705162dec5e08079006e057413b92f6804b003c00286ad003e0274262802501ca010c02b816a8087003c00f80050d5a0094072879301ce0354262809d07120f3486e83a10a920d240018afb0a0e0362012c00f000a1ab400f809d07b646940a983bb065e08340cd83cb084e00bc2c080c3007e10e41a380d5098a00340148cb5032e05740ac83af019a00dc097846f0dd21bb4876874d18c6091412382770439007e00f801181ce0044001401f801e00141ed91a5098e0cfc0ae81ca8023003c1e680110051005e89a801f09590036001800d002e194401280e7004200a41cb845f0be64ffc198946910620c3493b40258052005c22f800d0562194400283db234a052c01085f327fe0e3ca34882d106615bc2b3830d202e1b8c27b90d5001e0e041c285ab02ee02f48a58a051392016c4ae4021926a11e44fb4017801e00341e68007941e0ab4003882d202e53744a2400d801e00341e68032801b003c006800500520f344e1845f133e006c30689b30ade51a2006c00f079a270c330802908be0a9c4cf94b50be651a41c788310ade159c186879b070a02f44d989bb08162542002c003004e00340018273131e0034001802904e60094002841b124a005c021882912ba17d40f5802101ce01444fc803f1409010e007800d000600a41398925002e1fb488180250cc2010c50485ed292a008450289f9007e039c2ec87ad03fe160c0dd934902ca150a021c00f000a0ed414d4017804a003400182730cc2005c002400d804a000c3308029000a106c02184b10966039c022804d007e00344928a0500a2005e3ba8831219254f400b8a090bc60a6a028d1030f364824809949503d21dfc4ae91ef13ed00360078029008612cc0738005004a000c2588661008a013401f83cd029a0ab423c824d000e24fc0068831105a24543f69017076a0a6c8a5894103fe1e740dd8582809b453c23c89f8808b06f40014027801e009a021c00f0006009e1e680268063003c1e68aa6804b003c1e68aa7001e0f34001913d141d0016001800f079a0374002800f079a2bea002c00f079a21a400388310f36001419b8099004a00c40218ed7095e17cc01484eb0c3e0e040b982eb1c324cf407d91dd27fa46da021c00f01320f340148869000e20c43cd8043007239ea021c86901323b5a01cc4eb02de187a018c00f0be60f340148869000e20cc371882d212620c43cd958f01fe133c07380392051009600783cd01f9001600783cd005221a400388330dc620b4849882f0fc20f8c0a180dd000a00c4139819f059a0094336887110ea168c327845b10c6493a01fc00f099e09848a482df08de0f2ca19848a807b17e4001403b801e000c2f983cd27fe0b42002d50d000900d62fd80288063000c43489c9031e2742013c14513f900960018a0f031e2a0200ec83b24d9006e00780030486002c0ad40198006268c4cf85911385004e0a58025229607fc1fd40119052001c418879b01b2473457d4007915e000a002c77113f1000e00783cd001e0014001831900a5001600180d3001e00441ba865d000a098416f84cf08de4ab425583af2865001600280270006024c048806d0022039c2ec80190026022c06a801b00fe001c033401b801e1132003c50f0be2001c3b185ac8027003c048801100360b14009807f0d02071200dc00f00221974001801b08f6160c00780110cba006c1ba92ad17e5004e007850f0a7a0204073801900da176400280270006024c333801106ea00742ac91552a72004c03783190b9217bca1486e70eea1e34018401d8a1e0204073801900da176400280110cba009c03785ef28521b9c3ba878d003a172410582090062132c23480888063003c1da806d01ce176400883750006024c0148353095e031c2d882b6804f01b41018080803b003c073801900da176428780050006024c03785ef20161fa42a191210376160c0454019866201ba009c00f00da004416f80e70bb20b7403f80050006024c1ba852d207601bc009808b04021b940734013801e155c02e80e306320eda008c00f079a0044042810d0152003c00180930122199c033828d0caa092c03685d70a1a02c404f807b0fc623dc3ab87530ab215c42ae873d0eb21dbc03f8427037609d413880d50102004c10b86a9040656e407786f3175a55bc0c982450572023c36c401181520044001809300da019c048807b0ea61d643e48080800b1aa40404003801e) (ReplayFast.packedGroup 5 0x20548b8827c8023004400284c70059005e153804b1385004e00783cd005200640078003001200141e680290026299452780e10be604743d44013801e004c1a383b5000a0f3400180550d4a00340048029096e164400f89fb0786005c314825b105e4324504868308161e0c502401f800a09345298017801e002400283cd000601540068029078609643b287dd0f4a1f4c40a921f0d2a152c12e8375111a2112009c00f000a0f3400180550d4a003400480291502283c54d83c3049a09641f88ac508162afa008c00f0012073c1048582801b003c00283cd094d00260028023001e00240ac8161000a0f34014848502fe00cc01787cd0c961acc34d85bf14710026007800512ae25340049511025604a404182890b7e000c0de802f0d65002600783cd10e600144ab894d025204ac14480830b7e1862002c0110012001c00989f7124a000c01493ff10621e6c3a29103131e21d433086a507c6003400283db002e20a44ae8201239a47540738235046e469401f814b140a44948099073030e0cd468c4017801e263c00283b500160a6c50294951411004e00780070006198401486a5000a0044262800904ca0f6c35682ad242a20c441688330e8a1e6c80b871501b617cc00983b50dc2002c012813701ce08bc8938331085244a405b80410fed004e00185f30052003400283db083602b40098915050a2542009c003055a02f48e691d5101e039c0f291a502960b3c83d9125030a215c1298189030e1c0a008c0070006004400989f9055a11dc49b4013801e004400380030cc200a415380090d0a0994006800507b6116c00989f710e24ffc2c89469105e20b441980e7086e15643f08715234a1d1c22e814b1bde007c414801712b9007e00784c7234a0cfc8c28559076a1b844a981e9187e228c50282d70a6d005e00786a50836449405e83870312061450487030a1e03c4127880a802700a40038011000600141ed82ad242a20b480b800f049a000c15680210b22039c00991a48023003c003800300520a9c0048265001a00141ed841b079a263c4cf88570032268c42d82ad0d1a17cc073845b09a220b44198c29234a156480b87151bde052c48e957b12ce06040c18253026a02e43814007801e0f344e180070005002600780050052004400f84c5002e002409b820909da4f24325802f90d2000a00bc00f000a007c9b383430b6a004401283b5005e130c2e480e7098a0f6c2769245002e05ac8ee816c805f003c00f800526ce17242da8011004a13141ed80290cba13b42c19245002e4d240b5853b23ba0e7c1ae82c08013003c00f8011076a00140a98151005e0dd428982090011)) (q (ReplayFast.packedGroup 4 0x1c0008391001619440098029105e20b43d89017004e036c224885900560032009c005001626944fd8479127100460058029002215f44d98479127d004600589bb08f22502006c00f001600a4002800913f611644fe882f0f621f84919908105d61564187852b07120daa005c00f0012001c1e689c3141e093448180051536000c132894501d626141568449006200740058abe800f003c006800904ca00141e680290006015400b8011000e270c4d2898f10ae216c4d1895107860aac3ec85f509a230a441781f50f6210848ba90e313760c3429f933f104a03444074007801e00441e6800500060154009800f000e00441e68005000601540068009003227ec4ae85f50d6220bc3d8842114120b844fb4019801e001c00883cd002e00140018009049a00644b983c304b22604210882f27fe25aa00cc00729b6000a009c00313f21e844b74011801e0f3400b800500060154014801301ce004400c89a71386263c1f989a28033003c1e680170026039c0088003001a0024002801914ce299452785f3023a120a00cc00f000e0f3400b801301ce0044002800300aa0034014801913fa27ec438887500be12c425a81b90596013c40f8b088033003c00383cd002e004c0738011000a000c02a800d001200a412683f3150a0f0c12c87651546) (q (ReplayFast.packedGroup 2 0x5400d801080030034416909310621e6c00980050046001c00480290002039c3fd800b13ee27f42c780151411002e007800b002600a4006800101ce20cc37188310f36116400283cd00aa0ab41268017006a0cc432280390e95005e010800a801b003c00283cd00aa002c9ff86b5055a27da000c00f000a) (ReplayFast.packedGroup 1 0x3c18c8003002600044c7899f0be600144d3833704f5001600480070002263c00980050046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31134 : (runProg 6 (evenMask 217) (s31134,get4 s31134 0) p31134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h47 h62 h64 h78 h94 h96 h103 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31134 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R Z5571 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2175,Z6630,Z2175,Z2175⟩,⟨(R u117 Z2845 117),(R Z7234 u88 88),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4486,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5786 u62 62) u126 126),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2289,(R (R Z6818 u88 88) u92 92),Z2289,Z2289⟩,⟨(R u121 Z3039 121),Z7377,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4722 u62 62) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1816 u103 103),(R Z6065 u95 95),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u128 Z2488 128),(R (R Z6943 u47 47) u80 80),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3382,Z7499,Z3382,Z3382⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z5305 u62 62) u126 126),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1998 u47 47),(R Z6330 u80 80),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2701,(R Z7086 u95 95),Z2701,Z2701⟩,⟨Z3635,(R Z7678 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,Z5666,Z1151,Z1151⟩,⟨(R Z2210 u47 47),(R Z6678 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2920 57),Z7268,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1473,(R (R Z5826 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2334,Z6858,Z2334,Z2334⟩,⟨(R u128 Z3095 128),(R (R Z7408 u47 47) u80 80),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z529,(R (R (R Z5100 u62 62) u86 86) u126 126),Z529,Z529⟩,⟨(R u68 Z1854 68),Z6142,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2582,(R Z6980 u88 88),Z2582,Z2582⟩,⟨Z3475,Z7546,Z3475,Z3475⟩⟩,⟨⟨Z859,(R Z5379 u90 90),Z859,Z859⟩,⟨Z2050,(R Z6402 u88 88),Z2050,Z2050⟩,⟨(R u53 Z2727 53),(R Z7141 u95 95),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3694,(R (R Z7715 u47 47) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1203 u32 32),(R (R Z5700 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2232,Z6734,Z2232,Z2232⟩,⟨(R u121 Z2940 121),(R (R Z7296 u80 80) u92 92),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z310,Z4623,Z310,Z310⟩,⟨(R u65 Z1700 65),(R (R Z5862 u62 62) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2378 78),(R Z6892 u95 95),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3263 u95 95),(R (R Z7436 u80 80) u92 92),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5185 u62 62) u86 86) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1907 117),Z6210,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2634,Z7017,Z2634,Z2634⟩,⟨Z3536,(R Z7586 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z938,(R (R (R Z5413 u62 62) u90 90) u126 126),Z938,Z938⟩,⟨Z2083,(R Z6471 u88 88),Z2083,Z2083⟩,⟨(R u117 Z2747 117),(R Z7179 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R (R Z7784 u47 47) u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4322,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1311 u30 30),(R (R (R Z5750 u62 62) u103 103) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2264,(R Z6767 u88 88),Z2264,Z2264⟩,⟨(R u57 Z3000 57),(R Z7335 u88 88),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4676,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1760,(R Z5994 u95 95),Z1760,Z1760⟩,⟨(R (R Z2452 u79 79) u103 103),Z6915,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3335,(R Z7464 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z5247 u103 103),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1961,Z6274,Z1961,Z1961⟩,⟨Z2671,Z7049,Z2671,Z2671⟩,⟨Z3578,(R (R Z7654 u88 88) u95 95),Z3578,Z3578⟩⟩,⟨⟨Z970,Z5500,Z970,Z970⟩,⟨(R u121 Z2128 121),(R Z6577 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z7199 u47 47) u80 80),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3778,Z7819,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z5579 u62 62) u93 93) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2180,(R Z6644 u47 47),Z2180,Z2180⟩,⟨Z2878,(R Z7242 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z174 68),Z4491,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1396,Z5802,Z1396,Z1396⟩,⟨Z2293,(R Z6825 u88 88),Z2293,Z2293⟩,⟨Z3052,(R Z7385 u47 47),Z3052,Z3052⟩⟩,⟨⟨Z456,(R (R Z4730 u62 62) u126 126),Z456,Z456⟩,⟨(R u4 Z1825 4),Z6082,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2497 128),(R Z6950 u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3417,(R Z7508 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z767 15),(R Z5320 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2030,(R Z6342 u80 80),Z2030,Z2030⟩,⟨Z2706,(R (R Z7109 u88 88) u95 95),Z2706,Z2706⟩,⟨Z3644,(R Z7683 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,Z5677,Z1174,Z1174⟩,⟨Z2216,(R Z6692 u47 47),Z2216,Z2216⟩,⟨(R u57 Z2927 57),Z7273,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4563,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u15 Z1567 15),(R (R Z5837 u62 62) u126 126),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2345,(R Z6866 u47 47),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7416 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z543,(R (R Z5127 u86 86) u103 103),Z543,Z543⟩,⟨(R u68 Z1862 68),(R Z6158 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2600,(R Z6988 u92 92),Z2600,Z2600⟩,⟨Z3491,Z7553,Z3491,Z3491⟩⟩,⟨⟨Z887,(R Z5399 u90 90),Z887,Z887⟩,⟨Z2068,Z6422,Z2068,Z2068⟩,⟨(R u53 Z2732 53),(R Z7155 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3712,(R (R Z7720 u47 47) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4182 u62 62) u86 86) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,(R (R Z5707 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2237,(R Z6749 u80 80),Z2237,Z2237⟩,⟨(R u121 Z2944 121),(R Z7302 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4642 u62 62) u126 126),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1724,(R (R Z5869 u62 62) u126 126),Z1724,Z1724⟩,⟨Z2385,Z6901,Z2385,Z2385⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R (R Z7441 u47 47) u80 80) u92 92),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5194 u90 90) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1933,(R Z6222 u47 47),Z1933,Z1933⟩,⟨Z2647,Z7023,Z2647,Z2647⟩,⟨Z3543,(R (R Z7602 u47 47) u95 95),Z3543,Z3543⟩⟩,⟨⟨Z945,(R (R (R Z5429 u62 62) u93 93) u126 126),Z945,Z945⟩,⟨(R u57 Z2095 57),(R (R Z6484 u47 47) u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2751 117),Z7184,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,(R Z7789 u95 95),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4374 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1347,Z5768,Z1347,Z1347⟩,⟨Z2269,(R Z6779 u80 80),Z2269,Z2269⟩,⟨(R u57 Z3010 57),(R Z7341 u88 88),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,(R (R Z4686 u62 62) u126 126),Z387,Z387⟩,⟨Z1764,Z6010,Z1764,Z1764⟩,⟨Z2467,(R Z6923 u95 95),Z2467,Z2467⟩,⟨Z3351,(R (R Z7471 u47 47) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z5263 u103 103),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1965,Z6286,Z1965,Z1965⟩,⟨Z2677,(R Z7065 u47 47),Z2677,Z2677⟩,⟨Z3583,(R (R Z7658 u88 88) u95 95),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5508 u62 62) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2147,(R Z6585 u95 95),Z2147,Z2147⟩,⟨(R u53 Z2809 53),Z7209,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3786,Z7825,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5585 u93 93),Z1088,Z1088⟩,⟨Z2184,Z6657,Z2184,Z2184⟩,⟨(R u128 Z2890 128),(R Z7258 u95 95),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z202 65),Z4499,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1410,Z5807,Z1410,Z1410⟩,⟨(R Z2318 u47 47),(R Z6833 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7392 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R Z5058 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u4 Z1833 4),Z6102,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6964,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3428,(R Z7518 u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5339 u90 90) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2036,(R Z6358 u92 92),Z2036,Z2036⟩,⟨Z2715,(R (R Z7115 u47 47) u88 88),Z2715,Z2715⟩,⟨Z3675,(R (R Z7700 u92 92) u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5687,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2221,Z6714,Z2221,Z2221⟩,⟨(R u121 Z2932 121),Z7279,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4582 u62 62) u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1571,(R (R Z5848 u62 62) u126 126),Z1571,Z1571⟩,⟨Z2349,(R Z6871 u47 47),Z2349,Z2349⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7425 u80 80) u88 88) u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5136 u62 62) u86 86) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u53 Z1874 53),(R Z6174 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2606,(R Z7002 u95 95),Z2606,Z2606⟩,⟨Z3500,Z7559,Z3500,Z3500⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5405 u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2073,(R Z6440 u47 47),Z2073,Z2073⟩,⟨(R u117 Z2738 117),Z7161,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,(R Z7728 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4246 u62 62) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5722 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,(R Z6755 u95 95),Z2241,Z2241⟩,⟨(R u57 Z2950 57),(R Z7311 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4655,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1736,Z5958,Z1736,Z1736⟩,⟨(R Z2395 u126 126),(R Z6905 u88 88),(R Z2395 u126 126),(R Z2395 u126 126)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R (R Z7455 u80 80) u95 95),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5206 u62 62) u90 90) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1942,(R Z6234 u80 80),Z1942,Z1942⟩,⟨Z2661,(R Z7031 u47 47),Z2661,Z2661⟩,⟨Z3550,Z7621,Z3550,Z3550⟩⟩,⟨⟨Z956,(R (R Z5471 u62 62) u126 126),Z956,Z956⟩,⟨(R u57 Z2102 57),(R Z6506 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2756 53),(R (R Z7190 u80 80) u88 88),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3756,Z7797,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4413 u62 62) u93 93) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1363,Z5775,Z1363,Z1363⟩,⟨Z2273,(R Z6785 u80 80),Z2273,Z2273⟩,⟨(R u57 Z3014 57),(R Z7351 u92 92),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4703 u62 62) u126 126),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨(R Z2476 u47 47),(R Z6932 u80 80),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3357,(R (R Z7476 u47 47) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z708 15),Z5276,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1971,(R (R Z6304 u80 80) u88 88),Z1971,Z1971⟩,⟨Z2681,(R (R Z7073 u80 80) u95 95),Z2681,Z2681⟩,⟨Z3591,(R Z7667 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5530 u62 62) u93 93) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2157,(R Z6596 u95 95),Z2157,Z2157⟩,⟨(R u53 Z2819 53),Z7220,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3799,Z7835,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z5660 u103 103),Z1134,Z1134⟩,⟨Z2188,(R Z6662 u47 47),Z2188,Z2188⟩,⟨(R u128 Z2899 128),(R (R Z7262 u47 47) u95 95),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4508 u62 62) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1469 u30 30),(R (R Z5812 u62 62) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2322,(R Z6850 u95 95),Z2322,Z2322⟩,⟨(R u128 Z3084 128),(R (R Z7400 u80 80) u92 92),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5078 u86 86) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u4 Z1838 4),(R Z6122 u88 88),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6975 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R Z7535 u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5361 u62 62) u90 90) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2042,Z6378,Z2042,Z2042⟩,⟨(R u53 Z2722 53),(R Z7123 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3683,(R Z7706 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3967 u62 62) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1186,Z5695,Z1186,Z1186⟩,⟨Z2225,Z6724,Z2225,Z2225⟩,⟨(R u121 Z2936 121),(R Z7287 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z290 15),Z4612,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u1 Z1668 1),Z5854,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2371 u14 14) u62 62),Z6876,(R (R Z2371 u14 14) u62 62),(R (R Z2371 u14 14) u62 62)⟩,⟨(R Z3237 u47 47),(R (R Z7430 u80 80) u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5163 u62 62) u86 86) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u53 Z1888 53),(R Z6188 u88 88),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2610,(R (R Z7006 u47 47) u95 95),Z2610,Z2610⟩,⟨Z3527,(R Z7574 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5409 u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z2079 u103 103),(R Z6462 u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7170 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,(R Z7777 u95 95),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4306 u62 62) u90 90) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5740 u103 103),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,⟨(R u121 Z2974 121),Z7326,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4666 u62 62) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1746,Z5974,Z1746,Z1746⟩,⟨(R Z2448 u103 103),Z6911,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3319,(R (R Z7459 u80 80) u95 95),Z3319,Z3319⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z5220 u62 62) u126 126),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1949,(R Z6258 u95 95),Z1949,Z1949⟩,⟨Z2666,(R Z7038 u80 80),Z2666,Z2666⟩,⟨Z3572,(R (R Z7637 u88 88) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z966,(R (R Z5492 u62 62) u126 126),Z966,Z966⟩,⟨(R u121 Z2119 121),(R (R Z6524 u47 47) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2763 53),(R Z7195 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3762,Z7808,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4419 u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1381,Z5780,Z1381,Z1381⟩,⟨Z2278,(R Z6791 u80 80),Z2278,Z2278⟩,⟨(R u121 Z3029 121),(R Z7366 u95 95),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4715 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1805,(R Z6042 u80 80),Z1805,Z1805⟩,⟨(R Z2480 u64 64),(R Z6939 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3375,(R Z7481 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5296 u62 62) u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1975,(R Z6318 u80 80),Z1975,Z1975⟩,⟨Z2693,(R Z7078 u80 80),Z2693,Z2693⟩,⟨Z3596,(R Z7673 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5549 u62 62) u93 93) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2166,Z6614,Z2166,Z2166⟩,⟨(R u117 Z2833 117),(R (R Z7227 u88 88) u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3808,(R Z7843 u47 47),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R Z5574 u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2176,Z6634,Z2176,Z2176⟩,⟨(R u117 Z2847 117),(R (R Z7235 u47 47) u88 88),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4487,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1391 u92 92),(R (R Z5788 u62 62) u126 126),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2290,(R (R Z6820 u88 88) u95 95),Z2290,Z2290⟩,⟨(R u121 Z3040 121),Z7381,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4723 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1817 u103 103),Z6070,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2491,(R Z6944 u80 80),Z2491,Z2491⟩,⟨Z3412,(R (R Z7501 u88 88) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5308 u62 62) u126 126),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z2001 u47 47),(R Z6334 u80 80),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2703,Z7089,Z2703,Z2703⟩,⟨Z3637,(R (R Z7679 u47 47) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1153,Z5667,Z1153,Z1153⟩,⟨(R Z2212 u47 47),(R Z6680 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7269 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z225,(R (R (R Z4548 u62 62) u103 103) u126 126),Z225,Z225⟩,⟨Z1564,(R (R Z5830 u62 62) u126 126),Z1564,Z1564⟩,⟨Z2336,Z6859,Z2336,Z2336⟩,⟨(R Z3102 u92 92),(R Z7409 u80 80),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z535,(R Z5101 u86 86),Z535,Z535⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2585,(R (R Z6983 u92 92) u95 95),Z2585,Z2585⟩,⟨Z3483,(R Z7549 u47 47),Z3483,Z3483⟩⟩,⟨⟨Z864,(R (R (R Z5380 u62 62) u90 90) u126 126),Z864,Z864⟩,⟨Z2052,(R Z6406 u92 92),Z2052,Z2052⟩,⟨(R u53 Z2728 53),(R (R Z7142 u47 47) u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R Z7716 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4167 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1205,Z5702,Z1205,Z1205⟩,⟨Z2233,(R Z6736 u88 88),Z2233,Z2233⟩,⟨(R u121 Z2941 121),(R (R Z7298 u80 80) u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4624,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1706,(R (R Z5864 u62 62) u126 126),Z1706,Z1706⟩,⟨Z2379,Z6895,Z2379,Z2379⟩,⟨(R u128 Z3295 128),(R (R Z7438 u80 80) u92 92),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5188 u62 62) u86 86) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 Z1914 117),Z6212,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,(R Z7019 u47 47),Z2635,Z2635⟩,⟨Z3538,(R Z7597 u95 95),Z3538,Z3538⟩⟩,⟨⟨Z940,(R (R (R Z5415 u62 62) u90 90) u126 126),Z940,Z940⟩,⟨(R u57 Z2086 57),(R Z6474 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2748 117),Z7180,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,(R Z7785 u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4326 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1313 u30 30),(R (R (R Z5752 u62 62) u103 103) u126 126),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2266,(R Z6770 u95 95),Z2266,Z2266⟩,⟨(R u57 Z3001 57),(R Z7337 u88 88),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4679,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6917 u80 80),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3337,(R Z7466 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z5251,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1962,Z6278,Z1962,Z1962⟩,⟨Z2672,(R Z7050 u47 47),Z2672,Z2672⟩,⟨Z3579,(R (R Z7655 u88 88) u95 95),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5501 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2136,(R Z6578 u95 95),Z2136,Z2136⟩,⟨Z2806,(R Z7200 u80 80),Z2806,Z2806⟩,⟨Z3780,(R Z7820 u47 47),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5582 u62 62) u93 93) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2181,Z6646,Z2181,Z2181⟩,⟨(R Z2880 u64 64),(R Z7244 u92 92),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z175,Z4492,Z175,Z175⟩,⟨Z1397,Z5803,Z1397,Z1397⟩,⟨Z2294,(R (R Z6826 u47 47) u88 88),Z2294,Z2294⟩,⟨Z3061,Z7386,Z3061,Z3061⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4731 u62 62) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u4 Z1827 4),Z6086,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2502 u80 80),Z6952,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3418,(R Z7510 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5325 u62 62) u90 90) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2032,(R Z6344 u80 80),Z2032,Z2032⟩,⟨Z2707,(R Z7110 u88 88),Z2707,Z2707⟩,⟨Z3651,(R (R Z7685 u47 47) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5678 u62 62) u126 126),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2217,Z6694,Z2217,Z2217⟩,⟨(R u57 Z2928 57),Z7274,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z251,Z4564,Z251,Z251⟩,⟨Z1568,Z5838,Z1568,Z1568⟩,⟨Z2346,Z6867,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7419 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5131 u86 86),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u68 Z1863 68),(R Z6160 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2601,(R (R Z6989 u47 47) u92 92),Z2601,Z2601⟩,⟨Z3493,(R Z7554 u47 47),Z3493,Z3493⟩⟩,⟨⟨Z888,(R (R (R Z5401 u62 62) u90 90) u126 126),Z888,Z888⟩,⟨Z2070,Z6426,Z2070,Z2070⟩,⟨(R u53 Z2735 53),Z7156,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3713,(R Z7721 u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4184 u62 62) u86 86) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5708 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2238,Z6750,Z2238,Z2238⟩,⟨(R u121 Z2945 121),(R Z7303 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z334,(R (R Z4643 u62 62) u126 126),Z334,Z334⟩,⟨Z1729,(R (R Z5871 u62 62) u126 126),Z1729,Z1729⟩,⟨(R u78 Z2387 78),(R Z6902 u80 80),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z7442 u80 80) u92 92),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z599,(R Z5198 u90 90),Z599,Z599⟩,⟨Z1935,(R Z6224 u47 47),Z1935,Z1935⟩,⟨Z2649,(R Z7024 u47 47),Z2649,Z2649⟩,⟨Z3546,(R Z7615 u47 47),Z3546,Z3546⟩⟩,⟨⟨Z948,(R Z5430 u93 93),Z948,Z948⟩,⟨(R u57 Z2097 57),(R Z6486 u88 88),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2752 117),(R Z7185 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,(R (R Z7791 u47 47) u95 95),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4378 u93 93) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1348,Z5769,Z1348,Z1348⟩,⟨Z2270,(R (R Z6781 u80 80) u88 88),Z2270,Z2270⟩,⟨(R u57 Z3011 57),(R (R Z7344 u92 92) u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4697,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨Z2469,Z6927,Z2469,Z2469⟩,⟨Z3352,(R Z7472 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z5266 u62 62) u103 103) u126 126),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1966,(R Z6294 u80 80),Z1966,Z1966⟩,⟨Z2678,(R Z7068 u80 80),Z2678,Z2678⟩,⟨Z3585,(R Z7661 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5521 u93 93) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2149,(R (R Z6590 u47 47) u95 95),Z2149,Z2149⟩,⟨(R u53 Z2810 53),Z7211,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3787,Z7828,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5586 u62 62) u93 93) u126 126),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,Z6658,Z2185,Z2185⟩,⟨(R u128 Z2893 128),(R Z7259 u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z206 65),Z4504,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1415 u32 32),Z5808,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2319 u47 47),(R Z6835 u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3074 u64 64),Z7393,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z470,(R (R Z5059 u86 86) u93 93),Z470,Z470⟩,⟨(R u4 Z1834 4),Z6106,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6967,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,(R Z7520 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z833,(R (R Z5352 u90 90) u103 103),Z833,Z833⟩,⟨Z2038,(R Z6366 u95 95),Z2038,Z2038⟩,⟨Z2716,(R Z7116 u88 88),Z2716,Z2716⟩,⟨Z3677,(R (R Z7701 u92 92) u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5691 u62 62) u126 126),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2222,(R Z6716 u80 80),Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R Z7280 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4584 u62 62) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u15 Z1572 15),(R (R Z5850 u62 62) u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2350,Z6872,Z2350,Z2350⟩,⟨(R Z3233 u64 64),(R (R Z7426 u80 80) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5141 u86 86) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u53 Z1879 53),Z6178,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2607,(R Z7003 u95 95),Z2607,Z2607⟩,⟨Z3501,Z7562,Z3501,Z3501⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5406 u62 62) u90 90) u126 126),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2076,Z6442,Z2076,Z2076⟩,⟨(R u117 Z2739 117),(R Z7164 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3721,(R (R Z7730 u47 47) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4248 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,Z6756,Z2242,Z2242⟩,⟨(R u57 Z2954 57),Z7314,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4656,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1738,Z5962,Z1738,Z1738⟩,⟨Z2428,(R Z6906 u92 92),Z2428,Z2428⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7456 u80 80) u95 95),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u78 Z634 78),(R Z5207 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1945,Z6238,Z1945,Z1945⟩,⟨Z2662,Z7032,Z2662,Z2662⟩,⟨Z3563,(R Z7624 u47 47),Z3563,Z3563⟩⟩,⟨⟨Z958,Z5475,Z958,Z958⟩,⟨(R u121 Z2112 121),(R Z6510 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2757 53),(R (R Z7191 u80 80) u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3758,Z7801,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4414 u62 62) u93 93) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1364,Z5776,Z1364,Z1364⟩,⟨Z2274,(R Z6787 u80 80),Z2274,Z2274⟩,⟨(R u57 Z3015 57),(R Z7362 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4704 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6934 u80 80) u88 88),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3359,(R Z7477 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5283 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1972,(R (R Z6306 u80 80) u92 92),Z1972,Z1972⟩,⟨Z2683,(R Z7074 u80 80),Z2683,Z2683⟩,⟨Z3593,(R Z7669 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5535 u93 93) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2159,Z6602,Z2159,Z2159⟩,⟨(R u53 Z2820 53),Z7221,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3801,(R Z7837 u47 47),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R (R (R Z5661 u62 62) u103 103) u126 126),Z1135,Z1135⟩,⟨Z2189,(R Z6664 u47 47),Z2189,Z2189⟩,⟨(R u128 Z2902 128),(R Z7263 u95 95),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4524 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1470 u30 30),(R (R Z5814 u62 62) u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2323,(R Z6851 u95 95),Z2323,Z2323⟩,⟨Z3086,(R (R Z7402 u80 80) u95 95),Z3086,Z3086⟩⟩,⟨⟨Z493,(R (R Z5085 u86 86) u90 90),Z493,Z493⟩,⟨(R u68 Z1848 68),(R Z6126 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2560,(R Z6976 u88 88),Z2560,Z2560⟩,⟨Z3470,(R (R Z7536 u47 47) u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5366 u90 90) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,Z6382,Z2044,Z2044⟩,⟨(R u53 Z2724 53),(R Z7124 u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3684,(R Z7707 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4142 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1189,(R (R Z5696 u62 62) u126 126),Z1189,Z1189⟩,⟨Z2226,Z6725,Z2226,Z2226⟩,⟨(R u121 Z2937 121),Z7288,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4614 u62 62) u126 126),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u65 Z1689 65),(R (R Z5855 u62 62) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2372 u14 14) u62 62),Z6884,(R (R Z2372 u14 14) u62 62),(R (R Z2372 u14 14) u62 62)⟩,⟨(R u128 Z3242 128),(R (R (R Z7431 u47 47) u80 80) u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5170 u62 62) u86 86) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 Z1891 53),(R Z6190 u92 92),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2611,(R Z7007 u95 95),Z2611,Z2611⟩,⟨Z3530,(R Z7576 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z917,(R (R (R Z5410 u62 62) u90 90) u126 126),Z917,Z917⟩,⟨(R Z2080 u103 103),(R Z6466 u88 88),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2743 117),(R Z7173 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,(R (R Z7779 u47 47) u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4307 u62 62) u90 90) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1291,(R (R (R Z5741 u62 62) u103 103) u126 126),Z1291,Z1291⟩,⟨Z2254,(R Z6761 u47 47),Z2254,Z2254⟩,⟨(R u121 Z2975 121),(R Z7329 u47 47),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4667 u62 62) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1749,Z5978,Z1749,Z1749⟩,⟨(R (R Z2449 u79 79) u103 103),Z6912,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3321,(R Z7461 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z685 78),(R Z5225 u93 93),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1951,Z6262,Z1951,Z1951⟩,⟨Z2667,(R Z7042 u92 92),Z2667,Z2667⟩,⟨Z3574,(R (R Z7639 u88 88) u92 92),Z3574,Z3574⟩⟩,⟨⟨Z967,Z5493,Z967,Z967⟩,⟨(R u121 Z2121 121),(R Z6526 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2780 117),(R Z7196 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3763,(R Z7809 u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4470 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1387,(R (R Z5781 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2281,(R Z6797 u95 95),Z2281,Z2281⟩,⟨(R u121 Z3036 121),(R (R Z7367 u47 47) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4716 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u128 Z2483 128),(R Z6940 u80 80),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3376,(R (R Z7483 u47 47) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z717 15),Z5298,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1976,(R Z6322 u80 80),Z1976,Z1976⟩,⟨Z2694,(R (R Z7079 u47 47) u80 80),Z2694,Z2694⟩,⟨Z3613,(R Z7674 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5557 u62 62) u93 93) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2171,(R Z6618 u47 47),Z2171,Z2171⟩,⟨(R u117 Z2834 117),(R (R Z7229 u88 88) u95 95),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3809,Z7844,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5575 u62 62) u93 93) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2177,Z6638,Z2177,Z2177⟩,⟨(R Z2857 u103 103),(R Z7236 u88 88),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z172 68),Z4488,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5794 u62 62) u126 126),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2291,(R Z6821 u88 88),Z2291,Z2291⟩,⟨(R u121 Z3041 121),Z7383,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z436,(R (R Z4724 u62 62) u126 126),Z436,Z436⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u128 Z2492 128),(R Z6947 u88 88),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3413,(R (R Z7503 u88 88) u95 95),Z3413,Z3413⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5310 u62 62) u126 126),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z2002 u47 47),(R (R Z6338 u47 47) u80 80),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2704,Z7093,Z2704,Z2704⟩,⟨Z3641,(R Z7680 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z5669,Z1155,Z1155⟩,⟨(R Z2214 u47 47),Z6682,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2922 57),Z7270,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z228,Z4556,Z228,Z228⟩,⟨(R u15 Z1565 15),(R (R Z5833 u62 62) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2342,(R Z6860 u47 47),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7411 u80 80) u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R (R Z5113 u62 62) u86 86) u93 93) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u68 Z1859 68),Z6150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2598,(R Z6985 u92 92),Z2598,Z2598⟩,⟨Z3488,Z7550,Z3488,Z3488⟩⟩,⟨⟨Z882,(R (R (R Z5388 u62 62) u90 90) u126 126),Z882,Z882⟩,⟨Z2053,(R Z6414 u95 95),Z2053,Z2053⟩,⟨(R u53 Z2729 53),(R Z7143 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,(R Z7718 u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z4175 u86 86),Z88,Z88⟩,⟨(R Z1207 u32 32),(R (R Z5703 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,⟨(R u121 Z2942 121),(R Z7299 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4632,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1712,(R (R Z5866 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u78 Z2381 78),(R Z6898 u47 47),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R (R Z7439 u80 80) u92 92),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5190 u62 62) u86 86) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1917 117),Z6214,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z7020,Z2639,Z2639⟩,⟨Z3540,(R Z7599 u95 95),Z3540,Z3540⟩⟩,⟨⟨Z941,(R (R (R Z5417 u62 62) u90 90) u126 126),Z941,Z941⟩,⟨(R u57 Z2089 57),(R Z6478 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2749 117),Z7182,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,(R Z7787 u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4362 u62 62) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1341,(R (R Z5759 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2267,Z6773,Z2267,Z2267⟩,⟨(R u57 Z3002 57),(R Z7338 u88 88),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4683,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨Z2454,(R Z6920 u88 88),Z2454,Z2454⟩,⟨Z3339,(R Z7468 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5256 u62 62) u126 126),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1963,(R Z6282 u47 47),Z1963,Z1963⟩,⟨Z2673,Z7051,Z2673,Z2673⟩,⟨Z3581,(R (R Z7656 u88 88) u95 95),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5504 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2137,(R Z6581 u95 95),Z2137,Z2137⟩,⟨(R u53 Z2807 53),(R Z7204 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3782,Z7821,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5583 u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2182,Z6653,Z2182,Z2182⟩,⟨(R Z2881 u64 64),(R Z7246 u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4494,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1398,Z5804,Z1398,Z1398⟩,⟨Z2295,(R (R Z6830 u92 92) u95 95),Z2295,Z2295⟩,⟨Z3068,(R Z7389 u47 47),Z3068,Z3068⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4732 u62 62) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u4 Z1828 4),(R Z6090 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6953,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R (R Z7513 u92 92) u95 95),Z3422,Z3422⟩⟩,⟨⟨Z811,(R (R Z5337 u90 90) u93 93),Z811,Z811⟩,⟨Z2033,Z6350,Z2033,Z2033⟩,⟨Z2713,(R Z7112 u88 88),Z2713,Z2713⟩,⟨Z3671,(R (R Z7697 u92 92) u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5681,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2219,(R Z6702 u47 47),Z2219,Z2219⟩,⟨(R u57 Z2929 57),(R Z7275 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z253 u14 14),Z4580,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u15 Z1569 15),(R (R Z5841 u62 62) u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2347,Z6869,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7420 u47 47) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z5132 u86 86),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u68 Z1864 68),Z6162,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2602,(R Z6990 u92 92),Z2602,Z2602⟩,⟨Z3495,Z7555,Z3495,Z3495⟩⟩,⟨⟨Z890,(R Z5403 u90 90),Z890,Z890⟩,⟨Z2071,Z6430,Z2071,Z2071⟩,⟨(R u53 Z2736 53),Z7159,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3716,(R Z7723 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4206,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5714 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z6752 u88 88),Z2239,Z2239⟩,⟨(R u57 Z2948 57),(R (R Z7304 u47 47) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4644 u62 62) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1734,(R (R Z5872 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u78 Z2389 78),Z6903,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3307 128),(R (R Z7453 u80 80) u95 95),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5202 u90 90),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨Z2658,Z7027,Z2658,Z2658⟩,⟨Z3547,Z7616,Z3547,Z3547⟩⟩,⟨⟨Z952,(R (R Z5452 u62 62) u126 126),Z952,Z952⟩,⟨(R u57 Z2099 57),(R (R Z6498 u92 92) u95 95),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2753,Z7186,Z2753,Z2753⟩,⟨Z3743,(R Z7792 u95 95),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4393 u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1349,(R (R Z5772 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2271,(R (R Z6782 u80 80) u92 92),Z2271,Z2271⟩,⟨(R u57 Z3012 57),(R Z7347 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4701 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1771,(R Z6018 u47 47),Z1771,Z1771⟩,⟨Z2472,(R Z6929 u47 47),Z2472,Z2472⟩,⟨Z3353,(R Z7474 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z706 15),(R Z5267 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1968,(R Z6298 u80 80),Z1968,Z1968⟩,⟨Z2679,(R (R Z7070 u80 80) u88 88),Z2679,Z2679⟩,⟨Z3586,(R Z7663 u88 88),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z984 4),(R Z5525 u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2151,(R (R Z6592 u47 47) u95 95),Z2151,Z2151⟩,⟨(R u53 Z2817 53),(R Z7212 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3789,Z7833,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R Z5656 u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2186,Z6659,Z2186,Z2186⟩,⟨(R u128 Z2896 128),(R Z7260 u95 95),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4505 u62 62) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1419 u32 32),(R (R Z5809 u62 62) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2320,(R Z6837 u92 92),Z2320,Z2320⟩,⟨(R Z3075 u64 64),(R Z7395 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5071 u62 62) u86 86) u126 126),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u4 Z1836 4),(R Z6110 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6971 u88 88) u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3465,(R Z7533 u95 95),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z840 65),(R Z5356 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2040,Z6370,Z2040,Z2040⟩,⟨Z2717,(R Z7120 u92 92),Z2717,Z2717⟩,⟨Z3680,(R (R (R Z7702 u47 47) u92 92) u95 95),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3886,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1183,Z5693,Z1183,Z1183⟩,⟨Z2223,(R Z6719 u88 88),Z2223,Z2223⟩,⟨(R u121 Z2934 121),Z7281,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4600,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u15 Z1573 15),(R (R Z5852 u62 62) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2353,Z6874,Z2353,Z2353⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7428 u80 80) u88 88),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z5146 u62 62) u86 86) u103 103) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u53 Z1883 53),Z6182,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2608,(R Z7004 u95 95),Z2608,Z2608⟩,⟨Z3503,(R (R Z7567 u88 88) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z914 u90 90),(R Z5407 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2077 u103 103),(R (R Z6450 u88 88) u92 92),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2740 117),Z7165,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,(R (R Z7773 u47 47) u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4275 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6757,Z2243,Z2243⟩,⟨(R u57 Z2955 57),(R Z7317 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4658,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1743,Z5966,Z1743,Z1743⟩,⟨Z2430,(R Z6908 u95 95),Z2430,Z2430⟩,⟨(R u128 (R Z3311 u126 126) 128),(R (R Z7457 u80 80) u95 95),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5208 u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1947,(R Z6246 u88 88),Z1947,Z1947⟩,⟨Z2663,(R Z7034 u47 47),Z2663,Z2663⟩,⟨Z3566,(R (R (R Z7634 u88 88) u92 92) u95 95),Z3566,Z3566⟩⟩,⟨⟨Z961,(R (R Z5479 u62 62) u126 126),Z961,Z961⟩,⟨(R u121 Z2115 121),(R Z6514 u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2759 53),(R (R Z7193 u80 80) u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3760,(R Z7805 u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4415 u62 62) u93 93) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1365,(R (R Z5777 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2275,(R Z6789 u80 80),Z2275,Z2275⟩,⟨(R u121 Z3027 121),(R Z7364 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4713 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1789,Z6034,Z1789,Z1789⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6935 u80 80) u92 92),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3372,(R Z7479 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z5290 u62 62) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1973,(R (R Z6314 u80 80) u95 95),Z1973,Z1973⟩,⟨Z2684,(R Z7076 u80 80),Z2684,Z2684⟩,⟨Z3594,(R (R Z7670 u47 47) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5538 u93 93) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2163,Z6606,Z2163,Z2163⟩,⟨(R u53 Z2821 53),Z7223,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3803,Z7838,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z5663,Z1137,Z1137⟩,⟨Z2191,Z6666,Z2191,Z2191⟩,⟨(R Z2908 u88 88),Z7265,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4528 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1471 u30 30),(R (R Z5816 u62 62) u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,(R (R Z6853 u47 47) u95 95),Z2325,Z2325⟩,⟨(R u128 Z3089 128),(R Z7403 u80 80),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R (R Z5086 u62 62) u86 86) u90 90) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u68 Z1851 68),(R Z6134 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2576,(R Z6978 u88 88),Z2576,Z2576⟩,⟨Z3471,(R Z7537 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5369 u90 90) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2046,Z6386,Z2046,Z2046⟩,⟨(R u53 Z2725 53),(R Z7126 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3686,(R Z7708 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4143 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1195,Z5698,Z1195,Z1195⟩,⟨Z2228,Z6731,Z2228,Z2228⟩,⟨(R u121 Z2938 121),(R Z7290 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4616 u62 62) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u65 Z1692 65),(R (R Z5858 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2375,Z6887,Z2375,Z2375⟩,⟨(R u128 Z3243 128),(R (R Z7432 u80 80) u88 88),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5176 u62 62) u86 86) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u117 Z1903 117),Z6202,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z7009,Z2613,Z2613⟩,⟨Z3531,(R Z7582 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z932,(R Z5411 u90 90),Z932,Z932⟩,⟨(R Z2081 u103 103),(R Z6469 u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2744 117),(R Z7176 u88 88),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3730,(R Z7782 u95 95),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4308 u62 62) u90 90) u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1302,(R (R (R Z5745 u62 62) u103 103) u126 126),Z1302,Z1302⟩,⟨Z2258,Z6762,Z2258,Z2258⟩,⟨(R u121 Z2980 121),(R (R Z7332 u88 88) u92 92),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4668 u62 62) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1752,(R Z5982 u88 88),Z1752,Z1752⟩,⟨(R Z2450 u79 79),Z6913,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3325,(R Z7462 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R (R Z5233 u62 62) u93 93) u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1952,Z6266,Z1952,Z1952⟩,⟨Z2668,(R Z7044 u95 95),Z2668,Z2668⟩,⟨Z3575,(R (R (R Z7640 u47 47) u88 88) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z968,Z5496,Z968,Z968⟩,⟨(R u121 Z2123 121),(R Z6570 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2782 117),(R Z7197 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3775,Z7810,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4474,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5783,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2282,Z6798,Z2282,Z2282⟩,⟨(R u121 Z3037 121),(R Z7368 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4719,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1814 u103 103),(R Z6054 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2485,(R Z6941 u80 80),Z2485,Z2485⟩,⟨Z3378,(R Z7484 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5301 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1984,(R Z6326 u80 80),Z1984,Z1984⟩,⟨Z2697,(R Z7080 u80 80),Z2697,Z2697⟩,⟨Z3620,(R (R Z7675 u47 47) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5564 u62 62) u93 93) u126 126),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2173,(R Z6620 u47 47),Z2173,Z2173⟩,⟨(R u117 Z2836 117),(R Z7230 u88 88),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3823,(R Z7849 u47 47),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1043 53),(R Z5576 u93 93),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2178,(R Z6642 u47 47),Z2178,Z2178⟩,⟨Z2859,(R (R Z7239 u92 92) u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z173 68),Z4490,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1393 u95 95),(R (R Z5800 u62 62) u126 126),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2292,(R Z6823 u88 88),Z2292,Z2292⟩,⟨Z3050,Z7384,Z3050,Z3050⟩⟩,⟨⟨Z440,(R (R Z4729 u62 62) u126 126),Z440,Z440⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2494 128),(R Z6948 u92 92),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3415,(R Z7506 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5312 u62 62) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2003 u47 47),(R (R Z6340 u47 47) u80 80),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2705,(R (R Z7107 u88 88) u92 92),Z2705,Z2705⟩,⟨Z3642,(R (R Z7682 u47 47) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R (R Z5670 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z2215 u47 47),(R Z6690 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2926 57),Z7272,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z249 u14 14),Z4562,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1566,(R (R Z5835 u62 62) u126 126),Z1566,Z1566⟩,⟨Z2344,Z6861,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7414 u80 80) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z5114 u86 86) u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u68 Z1860 68),Z6154,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2599,(R Z6986 u92 92),Z2599,Z2599⟩,⟨Z3489,Z7552,Z3489,Z3489⟩⟩,⟨⟨Z885,(R (R (R Z5395 u62 62) u90 90) u126 126),Z885,Z885⟩,⟨Z2056,Z6418,Z2056,Z2056⟩,⟨(R u53 Z2731 53),Z7148,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3710,(R Z7719 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4181 u62 62) u86 86) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1208 u32 32),(R (R Z5705 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,Z6748,Z2236,Z2236⟩,⟨(R u121 Z2943 121),(R Z7301 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4641 u62 62) u126 126),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1715,(R (R Z5868 u62 62) u126 126),Z1715,Z1715⟩,⟨(R u78 Z2383 78),Z6899,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3298 128),(R (R Z7440 u80 80) u92 92),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5192 u62 62) u86 86) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨Z2645,Z7022,Z2645,Z2645⟩,⟨Z3542,(R Z7601 u95 95),Z3542,Z3542⟩⟩,⟨⟨Z942,(R Z5424 u93 93),Z942,Z942⟩,⟨(R u57 Z2093 57),(R (R Z6482 u47 47) u88 88),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2750 117),Z7183,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,(R (R Z7788 u47 47) u95 95),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4364 u62 62) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1346,(R (R Z5766 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2268,Z6777,Z2268,Z2268⟩,⟨(R u57 Z3003 57),(R Z7339 u88 88),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R Z4685 u62 62) u126 126),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1763,Z6006,Z1763,Z1763⟩,⟨Z2465,(R Z6921 u92 92),Z2465,Z2465⟩,⟨Z3341,(R Z7469 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z5261 u103 103),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1964,(R Z6284 u47 47),Z1964,Z1964⟩,⟨Z2674,Z7062,Z2674,Z2674⟩,⟨Z3582,(R (R (R Z7657 u47 47) u88 88) u95 95),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5506 u62 62) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2140,(R Z6582 u95 95),Z2140,Z2140⟩,⟨(R u53 Z2808 53),(R Z7206 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3784,(R Z7824 u47 47),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,(R (R (R Z5584 u62 62) u93 93) u126 126),Z1079,Z1079⟩,⟨Z2183,Z6654,Z2183,Z2183⟩,⟨(R Z2883 u64 64),(R Z7257 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4496,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1409,(R (R Z5805 u62 62) u126 126),Z1409,Z1409⟩,⟨(R Z2316 u47 47),(R Z6831 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3072,Z7390,Z3072,Z3072⟩⟩,⟨⟨Z464,(R (R Z5057 u86 86) u90 90),Z464,Z464⟩,⟨(R u4 Z1831 4),Z6094,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6957,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z7516 u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5338 u62 62) u90 90) u93 93) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2035,(R Z6354 u88 88),Z2035,Z2035⟩,⟨Z2714,(R Z7114 u88 88),Z2714,Z2714⟩,⟨Z3672,(R (R Z7699 u92 92) u95 95),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1178 u88 88),(R (R Z5685 u62 62) u126 126),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2220,(R Z6704 u47 47),Z2220,Z2220⟩,⟨(R u121 Z2930 121),Z7278,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4581 u62 62) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u15 Z1570 15),(R (R Z5845 u62 62) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,⟨Z3211,(R (R (R Z7423 u80 80) u88 88) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z546,(R Z5135 u86 86),Z546,Z546⟩,⟨Z1871,Z6170,Z1871,Z1871⟩,⟨Z2605,(R Z7001 u95 95),Z2605,Z2605⟩,⟨Z3498,(R Z7558 u47 47),Z3498,Z3498⟩⟩,⟨⟨Z894,(R Z5404 u90 90),Z894,Z894⟩,⟨Z2072,Z6434,Z2072,Z2072⟩,⟨(R u117 Z2737 117),(R Z7160 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3718,(R (R Z7724 u47 47) u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4227,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5715 u62 62) u103 103) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2240,(R Z6753 u92 92),Z2240,Z2240⟩,⟨(R u57 Z2949 57),(R Z7305 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4652,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u78 Z2392 78),Z6904,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R (R Z7454 u80 80) u95 95),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z619,(R Z5205 u90 90),Z619,Z619⟩,⟨Z1939,Z6228,Z1939,Z1939⟩,⟨Z2660,(R Z7028 u47 47),Z2660,Z2660⟩,⟨Z3548,(R Z7620 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z954,(R (R (R Z5462 u62 62) u103 103) u126 126),Z954,Z954⟩,⟨(R u57 Z2100 57),(R Z6502 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2754 53),(R Z7188 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3745,(R (R Z7794 u47 47) u95 95),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4395 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1358,Z5774,Z1358,Z1358⟩,⟨Z2272,(R (R Z6784 u80 80) u95 95),Z2272,Z2272⟩,⟨(R u57 Z3013 57),(R (R Z7350 u47 47) u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4702 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1773,(R Z6020 u47 47),Z1773,Z1773⟩,⟨(R (R Z2475 u47 47) u64 64),Z6930,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3355,(R Z7475 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5275 u62 62) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1969,(R (R Z6302 u80 80) u88 88),Z1969,Z1969⟩,⟨Z2680,(R (R Z7071 u80 80) u92 92),Z2680,Z2680⟩,⟨Z3589,(R Z7665 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z986 4),(R Z5526 u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2154,(R Z6594 u95 95),Z2154,Z2154⟩,⟨(R u53 Z2818 53),Z7213,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3791,(R Z7834 u47 47),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5657 u103 103),Z1129,Z1129⟩,⟨Z2187,(R Z6661 u47 47),Z2187,Z2187⟩,⟨Z2897,(R Z7261 u95 95),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4506 u62 62) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1420 u32 32),Z5811,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2321 u47 47),(R Z6848 u95 95),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3083 128),(R (R Z7399 u80 80) u88 88),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u78 Z479 78),(R Z5072 u86 86),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u4 Z1837 4),Z6114,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6973 u88 88) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,(R Z7534 u95 95),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z843 65),(R Z5359 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2041,Z6374,Z2041,Z2041⟩,⟨Z2718,(R Z7122 u92 92),Z2718,Z2718⟩,⟨Z3682,(R (R Z7703 u92 92) u95 95),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3966 u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1185,Z5694,Z1185,Z1185⟩,⟨Z2224,(R Z6722 u95 95),Z2224,Z2224⟩,⟨(R u121 Z2935 121),(R Z7284 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z281,Z4604,Z281,Z281⟩,⟨(R u1 Z1663 1),Z5853,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2359,(R Z6875 u47 47),Z2359,Z2359⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7429 u80 80) u88 88),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5155 u62 62) u86 86) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u53 Z1885 53),(R Z6186 u88 88),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2609,(R Z7005 u95 95),Z2609,Z2609⟩,⟨Z3505,(R Z7571 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5408 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2078 u103 103),(R (R Z6458 u88 88) u95 95),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2741 117),Z7168,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,(R Z7776 u95 95),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4305 u62 62) u90 90) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z5736 u62 62) u103 103) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z6758,Z2245,Z2245⟩,⟨(R u57 Z2956 57),Z7318,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4659,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1744,(R Z5970 u80 80),Z1744,Z1744⟩,⟨Z2439,Z6910,Z2439,Z2439⟩,⟨Z3317,(R (R (R Z7458 u47 47) u80 80) u95 95),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z683 78),Z5212,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1948,(R Z6250 u92 92),Z1948,Z1948⟩,⟨Z2665,Z7037,Z2665,Z2665⟩,⟨Z3568,(R (R Z7635 u88 88) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z964,(R (R Z5486 u62 62) u126 126),Z964,Z964⟩,⟨(R u121 Z2117 121),(R Z6518 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2760 53),(R Z7194 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3761,Z7806,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4416 u62 62) u93 93) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1367,Z5779,Z1367,Z1367⟩,⟨Z2276,(R (R Z6790 u47 47) u80 80),Z2276,Z2276⟩,⟨(R u121 Z3028 121),(R Z7365 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4714 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1799,Z6038,Z1799,Z1799⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6937 u80 80) u95 95),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,(R (R Z7480 u47 47) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z713 15),Z5294,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1974,(R (R Z6316 u80 80) u95 95),Z1974,Z1974⟩,⟨Z2692,(R Z7077 u80 80),Z2692,Z2692⟩,⟨Z3595,(R Z7671 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R (R Z5540 u62 62) u93 93) u103 103) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2164,Z6610,Z2164,Z2164⟩,⟨(R u53 Z2822 53),(R Z7224 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3806,(R Z7840 u47 47),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z5665,Z1146,Z1146⟩,⟨Z2198,Z6674,Z2198,Z2198⟩,⟨(R u57 Z2916 57),Z7266,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4545 u62 62) u103 103) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1472 u30 30),(R (R Z5821 u62 62) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,Z6857,Z2330,Z2330⟩,⟨(R u128 Z3090 128),(R Z7405 u80 80),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z517,(R (R Z5088 u86 86) u93 93),Z517,Z517⟩,⟨(R u68 Z1853 68),Z6138,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2581,(R (R Z6979 u47 47) u88 88),Z2581,Z2581⟩,⟨Z3472,Z7540,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5371 u62 62) u90 90) u103 103) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2047,Z6394,Z2047,Z2047⟩,⟨(R u53 Z2726 53),(R Z7139 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3691,(R Z7712 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4163 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1198,Z5699,Z1198,Z1198⟩,⟨Z2230,(R Z6733 u80 80),Z2230,Z2230⟩,⟨(R u121 Z2939 121),(R (R Z7295 u80 80) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z304,Z4621,Z304,Z304⟩,⟨(R u65 Z1698 65),(R (R Z5860 u62 62) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2376,(R Z6889 u88 88),Z2376,Z2376⟩,⟨(R u128 Z3245 128),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5181 u62 62) u86 86) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 Z1905 117),Z6206,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2623,Z7014,Z2623,Z2623⟩,⟨Z3533,(R Z7584 u92 92),Z3533,Z3533⟩⟩,⟨⟨Z935,(R Z5412 u90 90),Z935,Z935⟩,⟨Z2082,(R Z6470 u88 88),Z2082,Z2082⟩,⟨(R u117 Z2745 117),(R Z7177 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3732,(R Z7783 u95 95),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4311 u90 90),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1310 u30 30),(R (R (R Z5748 u62 62) u103 103) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2259,(R Z6764 u80 80),Z2259,Z2259⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R Z7334 u88 88) u95 95),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u4 Z353 4),Z4671,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1755,(R Z5986 u92 92),Z1755,Z1755⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6914 u47 47),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3331,(R Z7463 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z687 78),(R Z5234 u93 93),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1954,Z6270,Z1954,Z1954⟩,⟨Z2669,Z7047,Z2669,Z2669⟩,⟨Z3577,(R (R Z7641 u88 88) u92 92),Z3577,Z3577⟩⟩,⟨⟨Z969,(R (R Z5497 u62 62) u126 126),Z969,Z969⟩,⟨(R u121 Z2126 121),(R Z6574 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2785 117),(R Z7198 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3776,Z7818,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4478,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5784 u62 62) u126 126),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2284,Z6800,Z2284,Z2284⟩,⟨(R u121 Z3038 121),Z7375,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4721 u62 62) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1815,(R Z6058 u92 92),Z1815,Z1815⟩,⟨(R u128 Z2486 128),(R Z6942 u80 80),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3380,(R (R Z7486 u47 47) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z722 15),Z5302,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1990,(R Z6328 u80 80),Z1990,Z1990⟩,⟨Z2699,(R Z7084 u92 92),Z2699,Z2699⟩,⟨Z3633,(R Z7676 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1023,(R (R (R Z5570 u62 62) u93 93) u126 126),Z1023,Z1023⟩,⟨Z2174,Z6622,Z2174,Z2174⟩,⟨(R u117 Z2843 117),(R Z7232 u88 88),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31134 ok31134)
