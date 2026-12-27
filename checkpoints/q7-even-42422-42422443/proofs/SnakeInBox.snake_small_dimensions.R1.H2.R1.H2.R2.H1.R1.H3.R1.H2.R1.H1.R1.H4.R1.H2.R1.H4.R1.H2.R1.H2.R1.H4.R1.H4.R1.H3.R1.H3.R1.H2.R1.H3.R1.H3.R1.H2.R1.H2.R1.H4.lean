import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s22994 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144008871808172037) (lf 90117) (lf 90117)) (node (lf 33538124849165) (lf 9372026955618059157562) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586579) (lf 855761998687207438) (lf 6107586579) (lf 6107586579)) (lf 16712114405)) (node (node (lf 13624254603) (lf 1135024762902249558) (lf 13624254603) (lf 13624254603)) (node (lf 3959840803) (lf 76972458213388) (lf 3959840803) (lf 3959840803)) (node (lf 104576584816600607743361050) (lf 140747554947094) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089087)) (node (node (lf 963853893275631750) (lf 1135001672419491884) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 90166597746724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642341) (lf 855785088431357984) (lf 66528037642341) (lf 66528037642341)) (lf 3326247)) (node (node (lf 125905692598437) (lf 837768491972378676) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035937878814244998) (lf 1153012773467504652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584210991) (lf 1153025970023153712) (lf 7584210991) (lf 7584210991)) (lf 3457381))) (node (node (node (lf 1597579) (lf 98965106835508) (lf 1597579) (lf 1597579)) (node (lf 34637904994343) (lf 1144046255204073550) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443285653) (lf 122055320895502) (lf 16443285653) (lf 16443285653)) (lf 16712130775)) (node (node (lf 81605370723237347941498886) (lf 1080990363466727526) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 1044959917650018318) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967054545) (lf 1153030366324899862) (lf 14967054545) (lf 14967054545)) (lf 2105599)) (node (node (lf 1269787) (lf 9371981911925203976236) (lf 1269787) (lf 1269787)) (node (lf 1423205656064114732) (lf 124806918537272) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9150666052579048063144) (lf 122058541875232) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326265)) (node (node (lf 15503515811) (lf 8486484157588052852788) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 5682272792713718054926) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992464) (lf 1044943972181000252) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3375473))) (node (node (node (lf 319495) (lf 102263641718842) (lf 319495) (lf 319495)) (node (lf 105015105904807) (lf 8855473103149164445786) (lf 105015105904807) (lf 105015105904807)) (node (lf 122610110881943) (lf 6494001592850987663380) (lf 122610110881943) (lf 122610110881943)) (lf 13872496542763149099064)) (node (node (lf 9731956877) (lf 1144052852273938439) (lf 9731956877) (lf 9731956877)) (node (lf 12819308695) (lf 1022407285701640218) (lf 12819308695) (lf 12819308695)) (node (lf 1876069) (lf 122056125710362) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 1212556) (lf 8043618181331607306286) (lf 1212556) (lf 1212556)) (node (lf 12819308721) (lf 936853182742134846) (lf 12819308721) (lf 12819308721)) (node (lf 2056429) (lf 17181687840) (lf 2056429) (lf 2056429)) (lf 3342661)) (node (node (lf 12416524455) (lf 9372026952319524274228) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 7674539167076483022862) (lf 14698504331) (lf 14698504331)) (node (lf 958563) (lf 140752388079678) (lf 958563) (lf 958563)) (lf 3375485))) (node (node (node (lf 1187975) (lf 117656804573262) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 9372063007504822370404) (lf 11879702701) (lf 11879702701)) (node (lf 1549304248486395928) (lf 6493947550754970746902) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1007675)) (node (node (lf 14161240211) (lf 8855247897879028072492) (lf 14161240211) (lf 14161240211)) (node (lf 1107989973884518550) (lf 124806918242336) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 108203214782563847118798886) (lf 90163980304416) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162391)) (node (node (lf 2617548835) (lf 8855419035764380090414) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 17181728860) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 1153022670817132582) (lf 8389501029) (lf 8389501029)) (lf 3211609)) (node (node (lf 11745468587) (lf 8486484160886587736122) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182758518798) (lf 7010501416418004992014) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056439) (lf 122059078991942) (lf 2056439) (lf 2056439)) (lf 126452897726469)))) (node (node (node (node (lf 286731) (lf 95666571952174) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 1117010363385823310) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728659) (lf 7969849201842958352398) (lf 1728659) (lf 1728659)) (lf 16980549813)) (node (node (lf 11476885643) (lf 1117012563415990362) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 140754333827084) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331868874) (lf 1153018271696814102) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1720444884832075838)) (node (node (lf 5972893719) (lf 8412697176895033917484) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 1022435873675477028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642281) (lf 1044936275599491104) (lf 66528037642281) (lf 66528037642281)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 9150422829054728552500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 999906878811570188) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1153040263674527792) (lf 8523735087) (lf 8523735087)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285319) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 8855419057754612645974) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154513055892) (lf 1153049057485979662) (lf 134154513055892) (lf 134154513055892)) (lf 2089207)) (node (node (lf 95667109314694) (lf 1135033558995271782) (lf 95667109314694) (lf 95667109314694)) (node (lf 99517816152213) (lf 1022407285298987028) (lf 99517816152213) (lf 99517816152213)) (node (lf 14899937488) (lf 999917874599100438) (lf 14899937488) (lf 14899937488)) (lf 17249018097)) (node (node (lf 12550627475) (lf 9298276000423524368428) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 107758783856700) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150666052578913616040) (lf 122059078811680) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473723)) (node (node (lf 2751782949) (lf 9371927873127721943092) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 675618013457858574) (lf 14564270277) (lf 14564270277)) (node (lf 132507191877809) (lf 140751984590908) (lf 132507191877809) (lf 132507191877809)) (lf 3482023))) (node (node (node (lf 1368199) (lf 1035930175722176517) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 9150666044325327929434) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976533143) (lf 1153018271562596372) (lf 122609976533143) (lf 122609976533143)) (lf 136905641238713)) (node (node (lf 14026940557) (lf 783720898397323308) (lf 14026940557) (lf 14026940557)) (node (lf 12819259559) (lf 1022424877887946778) (lf 12819259559) (lf 12819259559)) (node (lf 107598678076771388835266596) (lf 999895884634652698) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293449)) (node (node (lf 2214780943) (lf 9150422825756193669166) (lf 2214780943) (lf 2214780943)) (node (lf 12752191664) (lf 124807723843652) (lf 12752191664) (lf 12752191664)) (node (lf 2056431) (lf 1153018272636338212) (lf 2056431) (lf 2056431)) (lf 3375437)) (node (node (lf 15637749925) (lf 981886979388588090) (lf 15637749925) (lf 15637749925)) (node (lf 6241787973) (lf 738668406630514702) (lf 6241787973) (lf 6241787973)) (node (lf 974947) (lf 999913479639531588) (lf 974947) (lf 974947)) (lf 3473789))) (node (node (node (lf 1253521) (lf 126452897726542) (lf 1253521) (lf 1253521)) (node (lf 16174686383) (lf 9372026979807314968678) (lf 16174686383) (lf 16174686383)) (node (lf 16711885015) (lf 7674539171474529533974) (lf 16711885015) (lf 16711885015)) (lf 2056379)) (node (node (lf 1243022086067363844) (lf 837764093925867564) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1405154423310975000) (lf 107758783856672) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 128108608413863) (lf 1044926379994693664) (lf 128108608413863) (lf 128108608413863)) (lf 3408159)) (node (node (lf 11476983971) (lf 9150611976940543574062) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 7010402336126691033100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389500973) (lf 1153030367398641702) (lf 8389500973) (lf 8389500973)) (lf 3359067)) (node (node (lf 11745452195) (lf 9371927876426256826426) (lf 11745452195) (lf 11745452195)) (node (lf 7583965263) (lf 747675609643401230) (lf 7583965263) (lf 7583965263)) (node (lf 2056419) (lf 999917878491414608) (lf 2056419) (lf 2056419)) (lf 810742494416699399)))) (node (node (node (node (lf 1138821) (lf 1035923580867362862) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 1117018059967332430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 1153029266276384782) (lf 14698569923) (lf 14698569923)) (lf 2023543)) (node (node (lf 11610988683) (lf 1144034161180262490) (lf 11610988683) (lf 11610988683)) (node (lf 1466515) (lf 1022418280012775438) (lf 1466515) (lf 1466515)) (node (lf 9224371956382669815962) (lf 855766396733718550) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445881521099734106302)) (node (node (lf 3825475609) (lf 9371927868729675431980) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998013082) (lf 91266109374502) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 132506789404901) (lf 118753161871392) (lf 132506789404901) (lf 132506789404901)) (lf 3309873)) (node (node (lf 10846892702916925472774) (lf 1080962874132250676) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028807) (lf 1153040261258608652) (lf 7047028807) (lf 7047028807)) (node (lf 16175194287) (lf 140749836877880) (lf 16175194287) (lf 16175194287)) (lf 3309929))) (node (node (node (lf 565253) (lf 1116991672560844852) (lf 565253) (lf 565253)) (node (lf 91277957943850287122137102) (lf 9298239994716249522262) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426915254343) (lf 792714901499150356) (lf 65426915254343) (lf 65426915254343)) (lf 2039929)) (node (node (lf 3288473615) (lf 1117024658043895920) (lf 3288473615) (lf 3288473615)) (node (lf 1098979476296319140) (lf 124804636344342) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 827491) (lf 1044957169407819798) (lf 827491) (lf 827491)) (lf 3227907)) (node (node (lf 14698373275) (lf 8043591159733843034158) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 124809065988156) (lf 12819325103) (lf 12819325103)) (node (lf 909387) (lf 122059749982240) (lf 909387) (lf 909387)) (lf 3244349)) (node (node (lf 3288670245) (lf 9298185932829023305780) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 675618015605342222) (lf 15638143177) (lf 15638143177)) (node (lf 132506789224625) (lf 140753058463804) (lf 132506789224625) (lf 132506789224625)) (lf 3252619))) (node (node (node (lf 598023) (lf 1080966172666970117) (lf 598023) (lf 598023)) (node (lf 1450033) (lf 9372063002007264231514) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 1153029266679037972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445854497302812360888)) (node (node (lf 1543675923) (lf 9150368781461153497132) (lf 1543675923) (lf 1543675923)) (node (lf 16577454247) (lf 140754333941786) (lf 16577454247) (lf 16577454247)) (node (lf 9003074085041039229124) (lf 999903581216161818) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260685)) (node (node (lf 4228079639) (lf 1026916379263615022) (lf 4228079639) (lf 4228079639)) (node (lf 140750240546992) (lf 1044959921408114758) (lf 140750240546992) (lf 140750240546992)) (node (lf 1859755) (lf 1153029267752779812) (lf 1859755) (lf 1859755)) (lf 3408207)) (node (node (lf 1400875) (lf 1116994970222968890) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479684) (lf 78069352366094) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 811059) (lf 140750642446404) (lf 811059) (lf 811059)) (lf 3383707))) (node (node (node (lf 1646745) (lf 138546787237893) (lf 1646745) (lf 1646745)) (node (lf 16174686381) (lf 9298276037806919712880) (lf 16174686381) (lf 16174686381)) (node (lf 1777817) (lf 828744798566613014) (lf 1777817) (lf 1777817)) (lf 14020088513050675347516)) (node (node (lf 1253525) (lf 8855274919476792344620) (lf 1253525) (lf 1253525)) (node (lf 1515701) (lf 124809065988128) (lf 1515701) (lf 1515701)) (node (lf 9076870068535266394278) (lf 855780690384781344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244321)) (node (node (lf 88253503491431971867082756) (lf 9298194936729743179822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 1153003977374351372) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177901) (lf 1153049059096592422) (lf 16175177901) (lf 16175177901)) (lf 3490139)) (node (node (lf 12550758539) (lf 9298185936127558189114) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226540187664) (lf 792711603769704462) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224480056518695862450) (lf 140752388227152) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026915282100977708)))) (node (node (node (node (lf 1335431) (lf 1135002772669693998) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 1117019159478976590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14161584277) (lf 999913476015652878) (lf 14161584277) (lf 14161584277)) (lf 8523800679)) (node (node (lf 3154255887) (lf 1117018060974129252) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286643) (lf 1022425976594284558) (lf 33538930286643) (lf 33538930286643)) (node (lf 17114587355) (lf 1153025968278323222) (lf 17114587355) (lf 17114587355)) (lf 17249067261)) (node (node (lf 12416393367) (lf 9298185928430976794668) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 140754334122032) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789404841) (lf 17180360736) (lf 132506789404841) (lf 132506789404841)) (lf 3211577)) (node (node (lf 11342766243) (lf 8855401024664405458996) (lf 11342766243) (lf 11342766243)) (node (lf 5973352521) (lf 6493920524759159963662) (lf 5973352521) (lf 5973352521)) (node (lf 1144046262788341934) (lf 1153040264211398712) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3441003))) (node (node (node (lf 1613957) (lf 1135006071204577332) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 9372081014206750490710) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 122055723057172) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 13872496543863466164280)) (node (node (lf 5435957261) (lf 1135043453861691399) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296204436) (lf 1044959918186889238) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1876195) (lf 828746997589868570) (lf 1876195) (lf 1876195)) (lf 3416479)) (node (node (lf 10335977612) (lf 9297969756748374245422) (lf 10335977612) (lf 10335977612)) (node (lf 17114325167) (lf 127550328954940) (lf 17114325167) (lf 17114325167)) (node (lf 614443) (lf 1044953867785797664) (lf 614443) (lf 614443)) (lf 3178821)) (node (node (lf 7046832169) (lf 9298194940028278063156) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 6493947546356924235790) (lf 6107553867) (lf 6107553867)) (node (lf 9445818464107209818288) (lf 1153035866567475262) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3449251))) (node (node (node (lf 335897) (lf 1135009369000722437) (lf 335897) (lf 335897)) (node (lf 62125695672361) (lf 9150666049822886068324) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1153040261795479572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445854496202495295672)) (node (node (lf 10403111059) (lf 810742496161595436) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287270054) (lf 124805710135328) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9003074083391570215076) (lf 140747823874074) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227925)) (node (node (lf 1288063580436119566) (lf 9150548926545760272430) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 13356277955) (lf 1044959922079203408) (lf 13356277955) (lf 13356277955)) (node (lf 7584194661) (lf 1153049058962374692) (lf 7584194661) (lf 7584194661)) (lf 3539279)) (node (node (lf 3959808043) (lf 8855401027962940342330) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 78071499849742) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 1153035867104346182) (lf 2056437) (lf 2056437)) (lf 3506559))) (node (node (node (lf 1812045835) (lf 981902375571374166) (lf 1812045835) (lf 1812045835)) (node (lf 8855234388183685070992) (lf 16845135932) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133398278171) (lf 936831191234117654) (lf 51133398278171) (lf 51133398278171)) (lf 1153060609606975724)) (node (node (lf 5838675991) (lf 981879282807193644) (lf 5838675991) (lf 5838675991)) (node (lf 2039993) (lf 127558583386144) (lf 2039993) (lf 2039993)) (node (lf 1908841) (lf 122057602236448) (lf 1908841) (lf 1908841)) (lf 3260709)) (node (node (lf 95119098552483) (lf 9372026949020989390894) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 1044912086343483404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 7674701315354766327856) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 33538393350181) (lf 9298194943326812946490) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107619411) (lf 8560081961807954444302) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 17181687900) (lf 8121131061) (lf 8121131061)) (lf 1080958477629521964))))) (node (node (node (node (node (lf 155655) (lf 1144008871808172039) (lf 155655) (lf 155655)) (node (lf 90673421238059478307651620) (lf 9298276008120105762874) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761491) (lf 122055320633358) (lf 1761491) (lf 1761491)) (lf 2040053)) (node (node (lf 10403045515) (lf 1144031962157006934) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 1022424876948422668) (lf 3959840787) (lf 3959840787)) (node (lf 12765696388194831515674) (lf 1153011674626949142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1720444884832141422)) (node (node (lf 1677910037) (lf 1144008871808450604) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 124805576097828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454227497) (lf 936849882931986464) (lf 62129454227497) (lf 62129454227497)) (lf 3440941)) (node (node (lf 125906229502117) (lf 8043618184630142189620) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1153018271025725452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 1153029268558086192) (lf 8523735143) (lf 8523735143)) (lf 3506533))) (node (node (node (lf 1335443) (lf 963869285364187188) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 1135043453861691470) (lf 26941189316623) (lf 26941189316623)) (node (lf 134154915823812) (lf 140747018567694) (lf 134154915823812) (lf 134154915823812)) (lf 2040055)) (node (node (lf 783705509597364358) (lf 1117019159478976517) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 140752723230734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17248805081) (lf 936831192039817238) (lf 17248805081) (lf 17248805081)) (lf 17249050865)) (node (node (lf 3959644179) (lf 9150666019036560490540) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656064065580) (lf 1044959920468590648) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8855486620552901755048) (lf 1044939574134423584) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359035)) (node (node (lf 15503581351) (lf 8855419039062914973748) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 675618011578810382) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510992432) (lf 140750776483900) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408241))) (node (node (node (lf 581639) (lf 963872583899070522) (lf 581639) (lf 581639)) (node (lf 105015105872015) (lf 9150621008329054142554) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441649815) (lf 7010510426915794632724) (lf 119311441649815) (lf 119311441649815)) (lf 136905775456473)) (node (node (lf 11879456911) (lf 1144052852877934716) (lf 11879456911) (lf 11879456911)) (node (lf 16577454265) (lf 1022418280818081818) (lf 16577454265) (lf 16577454265)) (node (lf 57731139018789) (lf 140747823382554) (lf 57731139018789) (lf 57731139018789)) (lf 3211529)) (node (node (lf 2214813719) (lf 8412553062806469427246) (lf 2214813719) (lf 2214813719)) (node (lf 17248542905) (lf 1044959920871243838) (lf 17248542905) (lf 17248542905)) (node (lf 1941707) (lf 140753058463776) (lf 1941707) (lf 1941707)) (lf 3162439)) (node (node (lf 15637749927) (lf 9298276004821570879540) (lf 15637749927) (lf 15637749927)) (node (lf 119860392116362) (lf 693632414114856974) (lf 119860392116362) (lf 119860392116362)) (node (lf 958547) (lf 1153049060707205182) (lf 958547) (lf 958547)) (lf 3391869))) (node (node (node (lf 1253511) (lf 119855827861582) (lf 1253511) (lf 1253511)) (node (lf 132503030849709) (lf 9372081021903331885156) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777879) (lf 6789095455934860443670) (lf 1777879) (lf 1777879)) (lf 2072827)) (node (node (lf 1220629) (lf 9150395803058917769260) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 6644269088) (lf 1515577) (lf 1515577)) (node (lf 108203214782563297027211302) (lf 1044925280483049504) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211543)) (node (node (lf 3422871587) (lf 9150566940944269787182) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 17181925598) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893029) (lf 855775192826740774) (lf 893029) (lf 893029)) (lf 3227993)) (node (node (lf 11611234467) (lf 8855419042361449857082) (lf 11611234467) (lf 11611234467)) (node (lf 12322920480632667160590) (lf 1153011674090078222) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023651) (lf 140750776664134) (lf 2023651) (lf 2023651)) (lf 139647037456389)))) (node (node (node (node (lf 286739) (lf 963865986829303854) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 1080983764853276750) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 855762000700489742) (lf 14698602707) (lf 14698602707)) (lf 2007269)) (node (node (lf 13624369291) (lf 1135026961187028997) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 78071969611790) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868826) (lf 7969822184643240591382) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 8855419034664868462636) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 1044959919126413348) (lf 105015911211163) (lf 105015911211163)) (node (lf 108807456308923179341512744) (lf 140749836845088) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522863)) (node (node (lf 8412526040113556504708) (lf 9297996781644673400884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 1153029266142167052) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 140749300269104) (lf 7449731119) (lf 7449731119)) (lf 3457383))) (node (node (node (lf 106501) (lf 1035926877187244037) (lf 106501) (lf 106501)) (node (lf 34637770711055) (lf 9150611998930776129622) (lf 34637770711055) (lf 34637770711055)) (node (lf 134154915709076) (lf 999881590580625428) (lf 134154915709076) (lf 134154915709076)) (lf 16577781975)) (node (node (lf 1187857) (lf 1144040757645852677) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 81370504724500) (lf 101716973625493) (lf 101716973625493)) (node (lf 17181688024) (lf 8560262110191096102934) (lf 17181688024) (lf 17181688024)) (lf 2105593)) (node (node (lf 14698111123) (lf 9372062976718496792620) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 108858295500860) (lf 8523341883) (lf 8523341883)) (node (lf 909421) (lf 140750776483872) (lf 909421) (lf 909421)) (lf 3506491)) (node (node (lf 3288670247) (lf 8486529193584326639668) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 7010438366023221690382) (lf 15638012101) (lf 15638012101)) (node (lf 132507057856689) (lf 127550328897596) (lf 132507057856689) (lf 132507057856689)) (lf 3359091))) (node (node (node (lf 1630343) (lf 1035930177802911802) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 9298239996915272777818) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653068439) (lf 1153022669609173012) (lf 135804653068439) (lf 135804653068439)) (lf 141303956185305)) (node (node (lf 14027202705) (lf 8043564137036567134252) (lf 14027202705) (lf 14027202705)) (node (lf 12819259543) (lf 1022431474957811738) (lf 12819259543) (lf 12819259543)) (node (lf 130307766132901) (lf 1153018271965249562) (lf 130307766132901) (lf 130307766132901)) (lf 3326217)) (node (node (lf 4228128791) (lf 9297996778346138517550) (lf 4228128791) (lf 4228128791)) (node (lf 140750240546992) (lf 124809469526084) (lf 140750240546992) (lf 140750240546992)) (node (lf 1958091) (lf 1153022670682914852) (lf 1958091) (lf 1958091)) (lf 3457357)) (node (node (lf 12416589993) (lf 1026922976333381690) (lf 12416589993) (lf 12416589993)) (node (lf 5436383245) (lf 747675606019473422) (lf 5436383245) (lf 5436383245)) (node (lf 974931) (lf 1153035866970128452) (lf 974931) (lf 974931)) (lf 3506557))) (node (node (node (lf 1384593) (lf 131950321729614) (lf 1384593) (lf 1384593)) (node (lf 11879686313) (lf 9298276032309361573990) (lf 11879686313) (lf 11879686313)) (node (lf 14564384921) (lf 999883789738131478) (lf 14564384921) (lf 14564384921)) (lf 68727329235005)) (node (node (lf 12147925139) (lf 8043618180232095678508) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262892584) (lf 124807723647008) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 131407143297191) (lf 140748628738080) (lf 131407143297191) (lf 131407143297191)) (lf 3490079)) (node (node (lf 8338730055520019054755) (lf 9298185929530488422446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 999877191997177868) (lf 1630279) (lf 1630279)) (node (lf 892973) (lf 1153035864956862502) (lf 892973) (lf 892973)) (lf 3391835)) (node (node (lf 12550791339) (lf 8486529196882861523002) (lf 12550791339) (lf 12550791339)) (node (lf 5436465169) (lf 999890386271125518) (lf 5436465169) (lf 5436465169)) (node (lf 1859795) (lf 8560262142076933308496) (lf 1859795) (lf 1859795)) (lf 837764092583575557)))) (node (node (node (node (lf 1204357) (lf 1080959577141149742) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 1135032458745249870) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 891790797719519246) (lf 14698569875) (lf 14698569875)) (lf 8523817079)) (node (node (lf 11611021453) (lf 1035953265466703877) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 78071969841166) (lf 12550824099) (lf 12550824099)) (node (lf 8389369947) (lf 122055857504278) (lf 8389369947) (lf 8389369947)) (lf 9445881521099733975230)) (node (node (lf 5972959257) (lf 8486529189186280128556) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 140752723427366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904835916005) (lf 6174507040) (lf 136904835916005) (lf 136904835916005)) (lf 3424565)) (node (node (lf 10847144904496058220550) (lf 1116991671688085556) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 122055186677772) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 1153029269094957112) (lf 17114718439) (lf 17114718439)) (lf 3342697))) (node (node (node (lf 1155205) (lf 1116991671687872519) (lf 1155205) (lf 1155205)) (node (lf 91277957943849737030778894) (lf 9372026971011221946454) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 828743699054985236) (lf 48934106488855) (lf 48934106488855)) (lf 66528305946681)) (node (node (lf 5435957263) (lf 1135039056553410672) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319124) (lf 82470016352278) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 843875) (lf 140752387751958) (lf 843875) (lf 843875)) (lf 3260675)) (node (node (lf 120409073868939) (lf 8412526041208705155118) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 6644531260) (lf 17114325179) (lf 17114325179)) (node (lf 909355) (lf 1044949469739221024) (lf 909355) (lf 909355)) (lf 3309885)) (node (node (lf 3825541157) (lf 9371972909123995729972) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 999881590177972238) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014928) (lf 999906882167013438) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375481))) (node (node (node (lf 204817) (lf 1080966172666970119) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 9372081016405773746266) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 999907978860085268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445854497302812229816)) (node (node (lf 1812111379) (lf 9297942734051098345516) (lf 1812111379) (lf 1812111379)) (node (lf 16577454231) (lf 90166597550112) (lf 16577454231) (lf 16577454231)) (node (lf 9003074085041039229092) (lf 1153025968546758682) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244303)) (node (node (lf 4228079631) (lf 1116988373153202222) (lf 4228079631) (lf 4228079631)) (node (lf 17181376688) (lf 140752723689542) (lf 17181376688) (lf 17181376688)) (node (lf 1663147) (lf 1153030367264423972) (lf 1663147) (lf 1663147)) (lf 3440975)) (node (node (lf 3154485291) (lf 1135009369000886330) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688330010636) (lf 855761998686978062) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 679987) (lf 7969930297422576746566) (lf 679987) (lf 679987)) (lf 3408255))) (node (node (node (lf 1646761) (lf 138546787237895) (lf 1646761) (lf 1646761)) (node (lf 132503030833297) (lf 9372063014101892137072) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885001) (lf 82467398877206) (lf 16711885001) (lf 16711885001)) (lf 14020088513050675216444)) (node (node (lf 12147957909) (lf 9150422824656682041388) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 15234465824) (lf 12416622745) (lf 12416622745)) (node (lf 8781695141208057757862) (lf 882802288551657504) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277089)) (node (node (lf 88255274378863047984037892) (lf 9371981913024715604014) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834057990211) (lf 76969840738316) (lf 47834057990211) (lf 47834057990211)) (node (lf 16980484325) (lf 1153022671488221232) (lf 16980484325) (lf 16980484325)) (lf 3539291)) (node (node (lf 6862972516324592599178) (lf 9371972912422530613306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174948553) (lf 7674638246268285353998) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 1153049061915164752) (lf 2007157) (lf 2007157)) (lf 1035922479140667397)))) (node (node (node (node (lf 1597575) (lf 1144009971319816197) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 1144040757645852750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443449541) (lf 1153035863346249742) (lf 16443449541) (lf 16443449541)) (lf 8523800663)) (node (node (lf 5301739535) (lf 1135032458745249797) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 1022431474152505358) (lf 33538930286629) (lf 33538930286629)) (node (lf 17114587351) (lf 1153029266813255702) (lf 17114587351) (lf 17114587351)) (lf 17249067257)) (node (node (lf 14563877015) (lf 9371972904725949218860) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 101161714024504) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803301) (lf 936853181466918944) (lf 136905372803301) (lf 136905372803301)) (lf 3227961)) (node (node (lf 15503532199) (lf 9150548929844295155764) (lf 15503532199) (lf 15503532199)) (node (lf 7047094345) (lf 7010429358823966933006) (lf 7047094345) (lf 7047094345)) (node (lf 1974385) (lf 140749837140024) (lf 1974385) (lf 1974385)) (lf 3457387))) (node (node (node (lf 1105927) (lf 1144013270459334708) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 9150612001129799385178) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104419007622332438) (lf 1044916484389994516) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872496543863466033208)) (node (node (lf 3288604689) (lf 1135043454599921784) (lf 3288604689) (lf 3288604689)) (node (lf 12819308723) (lf 140747555495958) (lf 12819308723) (lf 12819308723)) (node (lf 1892579) (lf 855768595756744730) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 10335977612) (lf 9371756733043346669614) (lf 10335977612) (lf 10335977612)) (node (lf 12819325103) (lf 127558583386172) (lf 12819325103) (lf 12819325103)) (node (lf 109412288176133264657432618) (lf 140751984590880) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3195205)) (node (node (lf 7046897705) (lf 9371981916323250487348) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 6789095451536813932558) (lf 6107521091) (lf 6107521091)) (node (lf 9445818464106941382832) (lf 8560262132181328658494) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3473785))) (node (node (node (lf 598041) (lf 1135009369000722439) (lf 598041) (lf 598041)) (node (lf 62125695672337) (lf 9298240002412830916708) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 140752387735572) (lf 1777753) (lf 1777753)) (lf 1024123)) (node (node (lf 12013723795) (lf 8043591158634331406380) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974287270038) (lf 96763667415072) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1892455) (lf 140752387784730) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 1288063580436086798) (lf 9298122879135705120814) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 13624729795) (lf 1044959922616074328) (lf 13624729795) (lf 13624729795)) (node (lf 8389533805) (lf 792724797909237798) (lf 8389533805) (lf 8389533805)) (lf 3244369)) (node (node (lf 3154468875) (lf 9150548933142830039098) (lf 3154468875) (lf 3154468875)) (node (lf 43435743043599) (lf 122055320403982) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007267) (lf 999917877820325958) (lf 2007267) (lf 2007267)) (lf 3539327))) (node (node (node (lf 9597722763) (lf 1035945571099918422) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 124803965255692) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388745191374922) (lf 972859988789952534) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 1153060609606975724)) (node (node (lf 10256777027746147745798) (lf 1026915279751987244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 17181728800) (lf 16711622809) (lf 16711622809)) (node (lf 62129454243941) (lf 1044931877552914464) (lf 62129454243941) (lf 62129454243941)) (lf 3162407)) (node (node (lf 99517413499043) (lf 9298276001523035996206) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 140746883858444) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211047) (lf 7969849220534656024624) (lf 7584211047) (lf 7584211047)) (lf 3375461)) (node (node (lf 26941055082509) (lf 9371981919621785370682) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 1153018271159943182) (lf 5839151171) (lf 5839151171)) (lf 8389566565) (lf 1116987274648551468))))) (node (node (node (node (node (lf 286727) (lf 1144008872412823596) (lf 286727) (lf 286727)) (node (lf 90673421184014633310388236) (lf 9372062984415078187066) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1794259) (lf 1044913185855340558) (lf 1794259) (lf 1794259)) (lf 16980549861)) (node (node (lf 11476787339) (lf 1035947767908483077) (lf 11476787339) (lf 11476787339)) (node (lf 1482931) (lf 1022431474018287628) (lf 1482931) (lf 1482931)) (node (lf 122610245066907) (lf 1153012774138593302) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902529086)) (node (node (lf 2214797335) (lf 8412679162496524402732) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 1022425978070679588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500738601) (lf 972878680487821344) (lf 66527500738601) (lf 66527500738601)) (lf 3457325)) (node (node (lf 6641602578041397330052) (lf 8486340042399976734772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789254) (lf 1153022669072302092) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927759) (lf 1153030368069730352) (lf 7449927759) (lf 7449927759)) (lf 3359079))) (node (node (node (lf 1597587) (lf 981883680853491717) (lf 1597587) (lf 1597587)) (node (lf 34637904994319) (lf 1144050653250650190) (lf 34637904994319) (lf 34637904994319)) (node (lf 118761350267028) (lf 1044957168870948878) (lf 118761350267028) (lf 118761350267028)) (lf 17114783975)) (node (node (lf 79174434898054) (lf 1117019160485757030) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025196665124454420) (lf 140754333843470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 17248805073) (lf 999913476552523798) (lf 17248805073) (lf 17248805073)) (lf 2105597)) (node (node (lf 3959644171) (lf 9298239971626505338924) (lf 3959644171) (lf 3959644171)) (node (lf 1564735) (lf 140754334187576) (lf 1564735) (lf 1564735)) (node (lf 9150634525732254580904) (lf 140750239547424) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391803)) (node (node (lf 8486285992611741450374) (lf 9150566944242804670516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 6493929531958414721038) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510795824) (lf 140751447654460) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441009))) (node (node (node (lf 1171591) (lf 981886982408585274) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 9298194960918998990938) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609976631447) (lf 1153012774004375572) (lf 122609976631447) (lf 122609976631447)) (lf 136905775456441)) (node (node (lf 14026940559) (lf 6641611587432091074604) (lf 14026940559) (lf 14026940559)) (node (lf 12416508055) (lf 84669039607834) (lf 12416508055) (lf 12416508055)) (node (lf 107598678076773038304280644) (lf 1153011674895384602) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227913)) (node (node (lf 2214813711) (lf 8486340039101441851438) (lf 2214813711) (lf 2214813711)) (node (lf 17248542897) (lf 140750239850558) (lf 17248542897) (lf 17248542897)) (node (lf 1941675) (lf 7010510435711887654948) (lf 1941675) (lf 1941675)) (lf 3227975)) (node (node (lf 11879653541) (lf 9372062981116543303732) (lf 11879653541) (lf 11879653541)) (node (lf 6241787979) (lf 999883789201260558) (lf 6241787979) (lf 6241787979)) (node (lf 958515) (lf 7674737355146901635140) (lf 958515) (lf 958515)) (lf 3416479))) (node (node (node (lf 1384583) (lf 125353386082382) (lf 1384583) (lf 1384583)) (node (lf 11879702697) (lf 9150666050922397696102) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 7010456384819777716246) (lf 14564384969) (lf 14564384969)) (lf 2089211)) (node (node (lf 1243006692703223812) (lf 9297969755648862617644) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279119913) (lf 15234203680) (lf 66524279119913) (lf 66524279119913)) (node (lf 131407277777095) (lf 140748494503968) (lf 131407277777095) (lf 131407277777095)) (lf 3227927)) (node (node (lf 11208532131) (lf 9298140893534214635566) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 140753059471464) (lf 15369543875) (lf 15369543875)) (node (lf 7315693613) (lf 140748628918310) (lf 7315693613) (lf 7315693613)) (lf 3277145)) (node (node (lf 12550774955) (lf 9150566947541339553850) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 747675607495917582) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 140752388145222) (lf 2023635) (lf 2023635)) (lf 783720902222528556)))) (node (node (node (node (lf 548883) (lf 1026916381612605486) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1135026961187029070) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 999903580410855438) (lf 14430134467) (lf 14430134467)) (lf 16443547829)) (node (node (lf 1155085) (lf 1135026961187028999) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 124804099473422) (lf 1532083) (lf 1532083)) (node (lf 1126021967331803290) (lf 999900282412793878) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304358756543)) (node (node (lf 3825410069) (lf 9150566939844758159404) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 140752723410980) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108807751456828358694338600) (lf 104457765879840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211569)) (node (node (lf 8412526040113757855876) (lf 9371783757939645825076) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 999913475881435148) (lf 5436416071) (lf 5436416071)) (node (lf 16175194343) (lf 140752387964976) (lf 16175194343) (lf 16175194343)) (lf 3506535))) (node (node (node (lf 172037) (lf 1035926879402246196) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169894) (lf 9150621006130030886998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1153003977911222292) (lf 1761367) (lf 1761367)) (lf 2023655)) (node (node (lf 1140973581) (lf 1144040758250029158) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 1022424877485293588) (lf 134702591025317) (lf 134702591025317)) (node (lf 17181688016) (lf 1153040261929697302) (lf 17181688016) (lf 17181688016)) (lf 2105585)) (node (node (lf 12550627467) (lf 9372080991117006307372) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 114355853721660) (lf 8523341871) (lf 8523341871)) (node (lf 893003) (lf 972891874627551264) (lf 893003) (lf 893003)) (lf 3522875)) (node (node (lf 3825541159) (lf 8855464075059188760628) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 7305586271203111387150) (lf 14564335817) (lf 14564335817)) (node (lf 132507057660081) (lf 17180622908) (lf 132507057660081) (lf 132507057660081)) (lf 3424627))) (node (node (node (lf 204807) (lf 1035930175722176519) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 9372026973210245202010) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 140747420958740) (lf 135804116066455) (lf 135804116066455)) (lf 136904835801273)) (node (node (lf 936845489248256140) (lf 8412499018511429255212) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12013854871) (lf 1022435873004388378) (lf 12013854871) (lf 12013854871)) (node (lf 134705812644005) (lf 1153022670011826202) (lf 134705812644005) (lf 134705812644005)) (lf 3195149)) (node (node (lf 4228128783) (lf 9371783754641110941742) (lf 4228128783) (lf 4228128783)) (node (lf 17181425848) (lf 140752723673156) (lf 17181425848) (lf 17181425848)) (node (lf 1958059) (lf 140748494700580) (lf 1958059) (lf 1958059)) (lf 3490125)) (node (node (lf 15637815465) (lf 1035930175722340410) (lf 15637815465) (lf 15637815465)) (node (lf 6241787917) (lf 792711602964267022) (lf 6241787917) (lf 6241787917)) (node (lf 974899) (lf 1153040265016705092) (lf 974899) (lf 974899)) (lf 3539325))) (node (node (node (lf 1646737) (lf 131950455947342) (lf 1646737) (lf 1646737)) (node (lf 132503030833321) (lf 9372063008604333998182) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777865) (lf 1153006177068728342) (lf 1777865) (lf 1777865)) (lf 68726792364093)) (node (node (lf 1220755) (lf 8412553061706957799468) (lf 1220755) (lf 1220755)) (node (lf 1405189058262794264) (lf 124807857881120) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135805189808295) (lf 828759092217905184) (lf 135805189808295) (lf 135805189808295)) (lf 3178785)) (node (node (lf 1351717) (lf 9371972905825460846638) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1152999579327774732) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177957) (lf 1153040263003439142) (lf 16175177957) (lf 16175177957)) (lf 3440987)) (node (node (lf 11745452171) (lf 8855464078357723643962) (lf 11745452171) (lf 11745452171)) (node (lf 7583965257) (lf 8560036925811680657422) (lf 7583965257) (lf 7583965257)) (node (lf 1859763) (lf 122059750080592) (lf 1859763) (lf 1859763)) (lf 837764092583575559)))) (node (node (node (node (lf 1138823) (lf 1116988374160179246) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 1144039658134208590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352197) (lf 999907978457432078) (lf 14564352197) (lf 14564352197)) (lf 8121147495)) (node (node (lf 774698310208405636) (lf 1035953267681312868) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 855762001170251790) (lf 12550824083) (lf 12550824083)) (node (lf 191323345494106) (lf 140747555176470) (lf 191323345494106) (lf 191323345494106)) (lf 9445881521099197104318)) (node (node (lf 5973155865) (lf 8855464070661142249516) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 140754334040102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608659625) (lf 14898659360) (lf 128108608659625) (lf 128108608659625)) (lf 3473717)) (node (node (lf 10847144907794660253702) (lf 1135006070466002996) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286981) (lf 140746884349964) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 1153030368606601272) (lf 16040911023) (lf 16040911023)) (lf 3359083))) (node (node (node (lf 1220741) (lf 1116991672695062580) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 9298276023513268551766) (lf 97318524510351) (lf 97318524510351)) (node (lf 47834326425623) (lf 81367887249428) (lf 47834326425623) (lf 47834326425623)) (lf 66527500640313)) (node (node (lf 2214731789) (lf 1144046255808168048) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 1022431474689376278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 811075) (lf 1153049058022850582) (lf 811075) (lf 811075)) (lf 3293443)) (node (node (lf 981886983751221386) (lf 8855247898978539700270) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564847) (lf 15234465852) (lf 1564847) (lf 1564847)) (node (lf 811083) (lf 140751447654432) (lf 811083) (lf 811083)) (lf 3350935)) (node (node (lf 7046766629) (lf 8855473082258443518004) (lf 7046766629) (lf 7046766629)) (node (lf 647243) (lf 1153003977508569102) (lf 647243) (lf 647243)) (node (lf 9445818464107210014896) (lf 1153029269497610302) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3408249))) (node (node (node (lf 335889) (lf 1080966174210916410) (lf 335889) (lf 335889)) (node (lf 62125695688745) (lf 9298194966416557129828) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 999913476418306068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9187586568371679461560)) (node (node (lf 10134659219) (lf 9371729710346070769708) (lf 10134659219) (lf 10134659219)) (node (lf 16577257623) (lf 124805575901216) (lf 16577257623) (lf 16577257623)) (node (lf 8707908163813707907236) (lf 1153035864151556122) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178773)) (node (node (lf 4228046863) (lf 1135002771931119662) (lf 4228046863) (lf 4228046863)) (node (lf 1597507) (lf 140754334302278) (lf 1597507) (lf 1597507)) (node (lf 9224444023323630321834) (lf 1153040262869221412) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457359)) (node (node (lf 3959791659) (lf 1144016568389845050) (lf 3959791659) (lf 3959791659)) (node (lf 12249124504285802479628) (lf 891790796242812942) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111830139851395718072385586) (lf 999913479773749318) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3441023))) (node (node (node (lf 7379454317793767374980) (lf 138547525812302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 9372081028500401651824) (lf 16174686377) (lf 16174686377)) (node (lf 16711884953) (lf 855766396733489174) (lf 16711884953) (lf 16711884953)) (lf 14020088513050138345532)) (node (node (lf 1482901) (lf 9297996777246626889772) (lf 1482901) (lf 1482901)) (node (lf 1515689) (lf 15235530784) (lf 1515689) (lf 1515689)) (node (lf 9076843046387410583718) (lf 936845484885409824) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789)) (node (node (lf 88255274414891845003001860) (lf 9150666020136072118318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 76971988221964) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 855780690384879664) (lf 15906676909) (lf 15906676909)) (lf 3244381)) (node (node (lf 1417261) (lf 8855473085556978401338) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 792711605917188110) (lf 16174948497) (lf 16174948497)) (node (lf 8389599349) (lf 140751984623704) (lf 8389599349) (lf 8389599349)) (lf 1035922481355735084)))) (node (node (node (node (lf 1204363) (lf 1144009971319816199) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1117024657037197390) (lf 1433647) (lf 1433647)) (node (lf 14564237461) (lf 999917874062229518) (lf 14564237461) (lf 14564237461)) (lf 7986798679)) (node (node (lf 5301723147) (lf 1135032459483644004) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286613) (lf 1022435872199081998) (lf 33538930286613) (lf 33538930286613)) (node (lf 140202699612375) (lf 891795195766030358) (lf 140202699612375) (lf 140202699612375)) (lf 17249067249)) (node (node (lf 14563877013) (lf 9150620983040286703660) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 1022431476971077688) (lf 68723570810925) (lf 68723570810925)) (node (lf 136905372803241) (lf 972881979022753824) (lf 136905372803241) (lf 136905372803241)) (lf 3277113)) (node (node (lf 11745419427) (lf 9298122882434240004148) (lf 11745419427) (lf 11745419427)) (node (lf 7047159881) (lf 999880490666328078) (lf 7047159881) (lf 7047159881)) (node (lf 62129722499121) (lf 140750239547452) (lf 62129722499121) (lf 62129722499121)) (lf 3539307))) (node (node (node (lf 122887) (lf 102259816349701) (lf 122887) (lf 122887)) (node (lf 105015240155279) (lf 9298185953719744233562) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748119) (lf 140747420729364) (lf 119311441748119) (lf 119311441748119)) (lf 113643491687329514818043960)) (node (node (lf 5436088337) (lf 1144050653854679160) (lf 5436088337) (lf 5436088337)) (node (lf 12416606359) (lf 140754333909014) (lf 12416606359) (lf 12416606359)) (node (lf 1859779) (lf 891797393312579610) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 1261716) (lf 837765193437495342) (lf 1261716) (lf 1261716)) (node (lf 17114325179) (lf 17180680252) (lf 17114325179) (lf 17114325179)) (node (lf 1958125) (lf 17180622880) (lf 1958125) (lf 1958125)) (lf 3260741)) (node (node (lf 11342766245) (lf 9150666023434607001652) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 7010456380421731205134) (lf 6107521035) (lf 6107521035)) (node (lf 9445818463007429755056) (lf 1153040264614051902) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3187075))) (node (node (node (lf 598057) (lf 1135009369739460666) (lf 598057) (lf 598057)) (node (lf 11215841098488869093392) (lf 9372026978707803340900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882073) (lf 1153049057888632852) (lf 66526426882073) (lf 66526426882073)) (lf 1040507)) (node (node (lf 14161207443) (lf 8412526040109193527340) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675349635222) (lf 124806381305888) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 57731273252903) (lf 1153049058291286042) (lf 57731273252903) (lf 57731273252903)) (lf 3293461)) (node (node (lf 1288063580033433614) (lf 9371909855430677545006) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14161600707) (lf 140754334449752) (lf 14161600707) (lf 14161600707)) (node (lf 925805) (lf 792724800056721446) (lf 925805) (lf 925805)) (lf 3473751)) (node (node (lf 3959775267) (lf 9371909862027747311674) (lf 3959775267) (lf 3959775267)) (node (lf 12322920481182758551622) (lf 1044913185855111182) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007251) (lf 8560262136579375169606) (lf 2007251) (lf 2007251)) (lf 117656804573189))) (node (node (node (lf 10403029131) (lf 1080981567373705302) (lf 10403029131) (lf 10403029131)) (node (lf 3557187619) (lf 1022407284762116108) (lf 3557187619) (lf 3557187619)) (node (lf 12765696388745191374874) (lf 122055857274902) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 140754468946164)) (node (node (lf 14429659287) (lf 1080958476085739564) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 17181925408) (lf 1531963) (lf 1531963)) (node (lf 66527500755045) (lf 140749299908640) (lf 66527500755045) (lf 66527500755045)) (lf 3211559)) (node (node (lf 125905692565667) (lf 9372062977818008420398) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 1153011673955860492) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 855780692398161968) (lf 8523751535) (lf 8523751535)) (lf 3391845)) (node (node (lf 33538393350157) (lf 9150666026733141884986) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151123) (lf 999900281875922958) (lf 5839151123) (lf 5839151123)) (lf 8389566517) (lf 1135001672419213317))))) (node (node (node (node (node (lf 155659) (lf 837765197262700590) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 9372080998813587701818) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 140747018305550) (lf 1728707) (lf 1728707)) (lf 2072821)) (node (node (lf 13624270987) (lf 1080983766396960858) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 140752723214348) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 999895884366217238) (lf 122610245001371) (lf 122610245001371)) (lf 1720444884832141374)) (node (node (lf 3825410071) (lf 9150548925446248644652) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 1022431475628900388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642313) (lf 122058139172896) (lf 66528037642313) (lf 66528037642313)) (lf 3440943)) (node (node (lf 8412490009117514285188) (lf 8855274923874838855732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 140746884087820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735119) (lf 1153035865627951152) (lf 8523735119) (lf 8523735119)) (lf 3408231))) (node (node (node (lf 1597603) (lf 1026919677798285317) (lf 1597603) (lf 1597603)) (node (lf 34637770743847) (lf 1144052852273938510) (lf 34637770743847) (lf 34637770743847)) (node (lf 134154915823764) (lf 140752387686414) (lf 134154915823764) (lf 134154915823764)) (lf 17114783959)) (node (node (lf 95667176464518) (lf 1135033558256893957) (lf 95667176464518) (lf 95667176464518)) (node (lf 101716973740197) (lf 124804502126612) (lf 101716973740197) (lf 101716973740197)) (node (lf 17248755921) (lf 1153035863883120662) (lf 17248755921) (lf 17248755921)) (lf 17249018097)) (node (node (lf 6107389979) (lf 9372026947921477763116) (lf 6107389979) (lf 6107389979)) (node (lf 4228341807) (lf 104460248924220) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052579047833768) (lf 108857825738784) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440955)) (node (node (lf 1384489) (lf 9298140896832749518900) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 6789077437138304417806) (lf 14027399365) (lf 14027399365)) (node (lf 132507192074417) (lf 118753430536252) (lf 132507192074417) (lf 132507192074417)) (lf 3457393))) (node (node (node (lf 1237127) (lf 1026922978682372154) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 9371981937213971415130) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 7010555462912068419604) (lf 118211661586583) (lf 118211661586583)) (lf 136905775325369)) (node (node (lf 11879456909) (lf 6862972516317008347180) (lf 11879456909) (lf 11879456909)) (node (lf 16577405079) (lf 124804905009178) (lf 16577405079) (lf 16577405079)) (node (lf 107598678076773038304280612) (lf 1153012774407028762) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260681)) (node (node (lf 4228128795) (lf 8855274920576303972398) (lf 4228128795) (lf 4228128795)) (node (lf 17248493745) (lf 1022431477776384068) (lf 17248493745) (lf 17248493745)) (node (lf 1958115) (lf 1153012775078117412) (lf 1958115) (lf 1958115)) (lf 3342663)) (node (node (lf 12416524453) (lf 9372080995515052818484) (lf 12416524453) (lf 12416524453)) (node (lf 5436432397) (lf 1153006176531857422) (lf 5436432397) (lf 5436432397)) (node (lf 1007735) (lf 1153030369411907652) (lf 1007735) (lf 1007735)) (lf 3441021))) (node (node (node (lf 1646727) (lf 126450682937349) (lf 1646727) (lf 1646727)) (node (lf 11879702673) (lf 9298240003512342544486) (lf 11879702673) (lf 11879702673)) (node (lf 16711885015) (lf 7305604289999667413014) (lf 16711885015) (lf 16711885015)) (lf 2056411)) (node (node (lf 10182836929063844724740) (lf 9371756731943835041836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 124807320944672) (lf 66524279119897) (lf 66524279119897)) (node (lf 131407277777063) (lf 792724797103849504) (lf 131407277777063) (lf 131407277777063)) (lf 3277079)) (node (node (lf 11476967587) (lf 9371927869829187059758) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 6124958620587021942796) (lf 15369576645) (lf 15369576645)) (node (lf 1024109) (lf 855775194840023078) (lf 1024109) (lf 1024109)) (lf 3342681)) (node (node (lf 11611234443) (lf 9298140900131284402234) (lf 11611234443) (lf 11611234443)) (node (lf 5436465225) (lf 7305658328797149446158) (lf 5436465225) (lf 5436465225)) (node (lf 2023603) (lf 1153049061244076102) (lf 2023603) (lf 2023603)) (lf 810742494416699397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035923578652311557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 1144034160575987790) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 1153025967741452302) (lf 14430134419) (lf 14430134419)) (lf 2007221)) (node (node (lf 9887652990688889487364) (lf 1135026961925505114) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466531) (lf 1022407284896333838) (lf 1466531) (lf 1466531)) (node (lf 1126020317460381850) (lf 1153022669743390742) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9445881521099734106334)) (node (node (lf 5972893717) (lf 9298140892434703007788) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078618) (lf 140754334023716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487591464) (lf 114354578489376) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244337)) (node (node (lf 1368103) (lf 981883680853704756) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1153035863212032012) (lf 5973286983) (lf 5973286983)) (node (lf 17114734831) (lf 1153049059767681072) (lf 17114734831) (lf 17114734831)) (lf 3211625))) (node (node (node (lf 303109) (lf 1080962875676033076) (lf 303109) (lf 303109)) (node (lf 91277957943850287122169870) (lf 9150666042126304673878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 738671705165398036) (lf 48934106587207) (lf 48934106587207)) (lf 2023639)) (node (node (lf 2214731791) (lf 1117024657909678192) (lf 2214731791) (lf 2214731791)) (node (lf 828761849185206420) (lf 140754333892628) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17181638864) (lf 140747555438614) (lf 17181638864) (lf 17181638864)) (lf 3162371)) (node (node (lf 14698111115) (lf 6862999539014284247086) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 118753900298300) (lf 1564859) (lf 1564859)) (node (lf 892971) (lf 114355383959584) (lf 892971) (lf 892971)) (lf 3178813)) (node (node (lf 7046766631) (lf 9150611980239078457396) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 7674521152677973508110) (lf 15638077641) (lf 15638077641)) (node (lf 141303419314385) (lf 17181687868) (lf 141303419314385) (lf 141303419314385)) (lf 3473779))) (node (node (node (lf 335879) (lf 1035930177937129530) (lf 335879) (lf 335879)) (node (lf 8781505959233624260750) (lf 9298276025712291807322) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 1153025968144105492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854497302812360920)) (node (node (lf 1204243) (lf 8486285994806401679404) (lf 1204243) (lf 1204243)) (node (lf 12819161239) (lf 1044959918455324698) (lf 12819161239) (lf 12819161239)) (node (lf 128108474179749) (lf 140747823611930) (lf 128108474179749) (lf 128108474179749)) (lf 3244301)) (node (node (lf 1812127759) (lf 981880382318821422) (lf 1812127759) (lf 1812127759)) (node (lf 17181425840) (lf 1022435875957178438) (lf 17181425840) (lf 17181425840)) (node (lf 1859787) (lf 8560145024297365651492) (lf 1859787) (lf 1859787)) (lf 3359055)) (node (node (lf 15637881001) (lf 1080966172667134010) (lf 15637881001) (lf 15637881001)) (node (lf 6241689613) (lf 828740400520101902) (lf 6241689613) (lf 6241689613)) (node (lf 811091) (lf 122058944774212) (lf 811091) (lf 811091)) (lf 3359103))) (node (node (node (lf 1384601) (lf 136348502523982) (lf 1384601) (lf 1384601)) (node (lf 11879686289) (lf 9372081023002843512934) (lf 11879686289) (lf 11879686289)) (node (lf 2040025) (lf 792716001010778134) (lf 2040025) (lf 2040025)) (lf 14020088513050675347548)) (node (node (lf 12147957909) (lf 8486340038001930223660) (lf 12147957909) (lf 12147957909)) (node (lf 11511308765289616048152) (lf 124808529051680) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076870068535266394310) (lf 96761050169376) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553)) (node (node (lf 55528894341157) (lf 9150620984139798331438) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 999881590043754508) (lf 56630151028807) (lf 56630151028807)) (node (lf 16980517101) (lf 140752387883046) (lf 16980517101) (lf 16980517101)) (lf 3473755)) (node (node (lf 12550758563) (lf 9150611983537613340730) (lf 12550758563) (lf 12550758563)) (node (lf 7583965201) (lf 1153012773601722382) (lf 7583965201) (lf 7583965201)) (node (lf 1728691) (lf 140751447752784) (lf 1728691) (lf 1728691)) (lf 94567060324396)))) (node (node (node (node (lf 1204359) (lf 1135002771930857477) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 1080990361923141710) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564352149) (lf 1153030365788028942) (lf 14564352149) (lf 14564352149)) (lf 8121147479)) (node (node (lf 1171471) (lf 1117018059967332359) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1022424877082640398) (lf 1482805) (lf 1482805)) (node (lf 14967070935) (lf 999903580947726358) (lf 14967070935) (lf 14967070935)) (lf 17249067261)) (node (node (lf 10268893333) (lf 9150611975841031946284) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 96763667513392) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404873) (lf 127550328635424) (lf 132506789404873) (lf 132506789404873)) (lf 3178809)) (node (node (lf 10847144907794593103878) (lf 1144013269854961716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 6124985643284297842702) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 1153035866164822072) (lf 17114718383) (lf 17114718383)) (lf 3391851))) (node (node (node (lf 1351813) (lf 1135006070465789957) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 9372062999808240975958) (lf 105015240155303) (lf 105015240155303)) (node (lf 65426780905495) (lf 936830091722489876) (lf 65426780905495) (lf 65426780905495)) (lf 13872496543863466164312)) (node (node (lf 3288473613) (lf 1135043453861691397) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 1022435872735952918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 811043) (lf 792718200034033690) (lf 811043) (lf 811043)) (lf 3326211)) (node (node (lf 10403094669) (lf 9150395804158429397038) (lf 10403094669) (lf 10403094669)) (node (lf 2089151) (lf 14898978876) (lf 2089151) (lf 2089151)) (node (lf 811051) (lf 122060286918688) (lf 811051) (lf 811051)) (lf 3547567)) (node (node (lf 3825606697) (lf 9150620987438333214772) (lf 3825606697) (lf 3825606697)) (node (lf 745547) (lf 693632410088325134) (lf 745547) (lf 745547)) (node (lf 8892402629997261095088) (lf 1153030369009254462) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3424633))) (node (node (node (lf 598033) (lf 1116994971229945914) (lf 598033) (lf 598033)) (node (lf 62125695688721) (lf 9371981942711529554020) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061472918) (lf 1153035863748902932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445854497302006923448)) (node (node (lf 10403094675) (lf 6862999537914772619308) (lf 10403094675) (lf 10403094675)) (node (lf 855785096216887446) (lf 91266109194272) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9003056068993060733092) (lf 1153040262198132762) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195157)) (node (node (lf 1288063580436119574) (lf 1144009971320078382) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 4765294659) (lf 1022435876628267088) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 140748494962724) (lf 1941613) (lf 1941613)) (lf 3490127)) (node (node (lf 3154468899) (lf 8486466146488078221370) (lf 3154468899) (lf 3154468899)) (node (lf 44535523139599) (lf 936826793187606542) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023669) (lf 8560226107782356140102) (lf 2023669) (lf 2023669)) (lf 3473791))) (node (node (node (lf 1006739467) (lf 139647037456462) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 9372081032898448162936) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 891795194289324054) (lf 1794139) (lf 1794139)) (lf 114852565098911132447113276)) (node (node (lf 1237015) (lf 9371783753541599313964) (lf 1237015) (lf 1237015)) (node (lf 1515673) (lf 127550328954912) (lf 1515673) (lf 1515673)) (node (lf 9076870067985174806694) (lf 972874282441244704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173)) (node (node (lf 88255274414894044227608580) (lf 9298239972726016966702) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 122055186186252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484269) (lf 140749300006960) (lf 16980484269) (lf 16980484269)) (lf 3318163)) (node (node (lf 33538124898341) (lf 9150620990736868098106) (lf 33538124898341) (lf 33538124898341)) (node (lf 131955422724240) (lf 999895883829346318) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121131109) (lf 140752388292696) (lf 8121131109) (lf 8121131109)) (lf 1080958476085460999)))) (node (node (node (node (lf 1335435) (lf 1144009971924451374) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 1135039055815114830) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443449493) (lf 1153040261392826382) (lf 16443449493) (lf 16443449493)) (lf 17114800375)) (node (node (lf 5301985295) (lf 1080990361923141637) (lf 5301985295) (lf 5301985295)) (node (lf 31339638464533) (lf 122055320952846) (lf 31339638464533) (lf 31339638464533)) (node (lf 139652943790294) (lf 999907978994302998) (lf 139652943790294) (lf 139652943790294)) (lf 17249067249)) (node (node (lf 14564139161) (lf 9298194935630231552044) (lf 14564139161) (lf 14564139161)) (node (lf 1423171021246464044) (lf 1022435875017654328) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9150666052579048063176) (lf 104459779162144) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309881)) (node (node (lf 127005338427555) (lf 9371909858729212428340) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 1153002877996924942) (lf 13490512069) (lf 13490512069)) (node (lf 62129454063665) (lf 140750642249788) (lf 62129454063665) (lf 62129454063665)) (lf 3285391))) (node (node (node (lf 188423) (lf 102259816349703) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 9371972930014716657754) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 1153011674492731412) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543862660726840)) (node (node (lf 5436219409) (lf 1144052852273938437) (lf 5436219409) (lf 5436219409)) (node (lf 12819308711) (lf 124804904779802) (lf 12819308711) (lf 12819308711)) (node (lf 1859747) (lf 936833390257373210) (lf 1859747) (lf 1859747)) (lf 3383707)) (node (node (lf 1261708) (lf 7896044228741662457902) (lf 1261708) (lf 1261708)) (node (lf 140200551866543) (lf 17181925436) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941731) (lf 127558247841824) (lf 1941731) (lf 1941731)) (lf 3293509)) (node (node (lf 11879653543) (lf 9298239976024551850036) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 7305604285601620901902) (lf 14698504387) (lf 14698504387)) (node (lf 974965) (lf 140750239793214) (lf 974965) (lf 974965)) (lf 3219847))) (node (node (node (lf 79791760605869320014184452) (lf 1144016568994218042) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914660876304) (lf 9298276031209849946212) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549287205854838808) (lf 693636808134836246) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1007707)) (node (node (lf 12013756563) (lf 8486313016404165951532) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287171734) (lf 138000520839200) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 108203214782563847118798918) (lf 828752495148040224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326229)) (node (node (lf 158331889188880) (lf 8412697177994545545262) (lf 158331889188880) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 15235530844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194605) (lf 1153018272770555942) (lf 7584194605) (lf 7584194605)) (lf 3490135)) (node (node (lf 3959775243) (lf 8412697184591615311930) (lf 3959775243) (lf 3959775243)) (node (lf 12322920481182758551566) (lf 140747018076174) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007219) (lf 1153040265150922822) (lf 2007219) (lf 2007219)) (lf 119855827861509))) (node (node (node (lf 11476770955) (lf 1117010364392734806) (lf 11476770955) (lf 11476770955)) (node (lf 3557187603) (lf 1022418279878557708) (lf 3557187603) (lf 3557187603)) (node (lf 12765696388745191309338) (lf 1044917583901622294) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139105000128748)) (node (node (lf 14429642899) (lf 1116987273641574444) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 1022413883442593828) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642343) (lf 101159096746016) (lf 66528037642343) (lf 66528037642343)) (lf 3309863)) (node (node (lf 125906229436579) (lf 9372080992216517935150) (lf 125906229436579) (lf 125906229436579)) (node (lf 963880284776317062) (lf 7010510422517748121612) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584211023) (lf 999903582692556848) (lf 7584211023) (lf 7584211023)) (lf 3424613)) (node (node (lf 59927477755949) (lf 9298239979323086733370) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107586627) (lf 1153022669206519822) (lf 6107586627) (lf 6107586627)) (lf 7852564533) (lf 1135001672419213319))))))
set_option maxRecDepth 524288 in
private def p22994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12644d283b71d751a26249849913491a1634288e30aea26bc2588571137a19842ab857d0d121a0c3e787d70fa21ea43d087550f36264c1da83e90a7616841ee81d909f60dac76c46898d0a238c2b889bd0afa387433085570c36266c73386891cfa125c4d24e678c3226dc2a2853d064a0ca449b81a304c2091a70eced70d0a238c70e89c5065615c44de8e67066a3702733c937106a264c1f4809f1be2399c6134e1d9dae150429e86290d1d1e2e3d4878a8d0b150c2a08e1d0fa21f0434289c51da2124c4d2840509321222342c32b1c3a1f443e081d5063619842ab86710b7e17142fd8301135e1cb42b68737137a1f6c2be86849c3b075418d86610e461f3c77089c5065638741804ee19dae150429e8629066e1a4276bc6a1138a3b5c4d28ee1137a15bc75289c29dc31a844e2857d0626262432e8ee106561a22770c7d70f521e6c35089c50afa3b5c4d28313131219742ab83b71cfa270c2b98577135e238c25881d50a753b7e1da89929dbb1f3c3918edb8cba1a142e683009daf10142a185410912123c09086a1138a0c4c4c4832b1dae26f44c98587092e266c30d86830fae1ea43aa83b507d20f7c1ee809f06d60dd476cc9371bf626da76bc6a1138a0c4c4c485710ade238c18589c29dab38d43e04ed38b4609441234ed18cc2155c33786750bf60c6c4d7857511c53b3e3308ebb824e11fa75ac13106211d3e3e8874e89c712cc2714ea78c32160c3414e9f83460922744c4931349389e2a785eb091d38061ba84de90633a9c7444313862624dc3cbc66903d6389a35cc0c301490c4e1898e9f0b121974334883113863ad435c87971c013ad619685890cba3b3a418c8310626048419685890cba3a9c34448319d6a3aec19685890cba20c43cb86b91d9f1f4c3444ebb8cd2124c70289c29d1f0eac03a43138626269419685890cba1a2475d832d0b12197434487d30d721e5c18989a50cd2380670288318aae15dc2b988e3135e0edc0e984b10a750c4e41a8831052b19a46fe83131c020a4c14a8e8e9d9b396402f4dfd8cd2154c0f781f11bf93b2e378871b8f621c6a6fcc4931bf13b263cb87c50ea11c7e3bb871e9d6715f4759430d8bce0c32763c57d0d053b162c885b89d871e6c29d4ec18cfa17742444ebf8c4e1a3a6ffc669091a122c2a98dfe8f871ae43e14ebd87d2169275dc9c31cf7197c1db85671cf51afe35f87c10ce10c4633481eb06620c4275cc6a113893ace32f8ea71d663a2275bc6a51d6b124c4e14eb38ed21a0c35f85bf0f8219ba758c7d10ed13a2632f847f08fa14c47444eaf8cba1a22756c6070cf93aae2c38688861f0cbc334828d061d3aa604f8c0c9d4f196c3e787d30d7e1ae43e0876b1d4d396e02f8e5b05dd3a9e23f847d0a5a170c3374ea59c5a264a751c66906213a86171825106911026203840900513a7e09889a488af18bc170445188ae17942284e9d8cba18642c186849d37118c2544e99897612fc0d24e979c1a1a0a3b8c6bf0f2a14ea35dc6bb0ee13a5623880749d2719a41894e2d8ace124c32e8e930cde1f0435f87690f9e38b2749c3b90b0e19742df85c30d0638cc23d4e918f8a1daa747c3c1077e00a2719ce330ed53a362be865d065a1a22745ce750fa93a262e586829d0f12f425f80289d0b186c341474b8f521d2a713c3311c4d3a0e3e187c50f453a0670387a09cff1f443d04e7d876e197473dc7d30d721dac3e786bf0f82124c33785c308f539e62be8e778cba1a12722c4b90aea3912385ce630f9d1af635e870a9cd70a347354e758f721e22739c1d9045939c60e98253045939be2a6853d042515262a685490619382e705853a89c70dd4271475d8f161ea43ae4e6d8d16397c1164e6b8a9a1524197830c9cd32714341c65d0d0519e630386789ccf03140534e658ed2398e3e887c08e131ea43844e618cba076419482330d16397e38487a90fad3976176805f1cb71c7472cc79f0d8d395e14885f101ba0b6a273c359070108ee02484e70476069215cc037037a05940c442af855e177c15c4e558dae1efc3774e538816122a143c2870619394631781009c9f0a1416d4dfb8c5a37ea726c3a107ed392e25d84eb0aa939260b281869c8f183c15941f3809607ca185c31b1c3d090625c84bd06d107ce1ad837e82d30904185816903e5391633481e50aa9390e0db82e88003002400081b302e1390624385549c7f012c1d280749c7b350c2cf8d349c770d0c1a08cfc8e870d0c1a38cf08def1efc37b47258f7a1d0a374c30902ba1c943e286e89c73165c19c86908cf7198c2b986050cf538de1d780749c6b1f443914e338d721f4a268c4b909a138c631785f09c5f03d409e4e2d8cba161c1dc86830b9611ea715c127061138a62fe8569063a19c2713c28d0619389632e8e249c3f197470f86bf0f82386439286b90fa6389634386890b7e14ac3384e198606171470c4e238fa638863e287249c3f197439187cf060638762e686869c3709ec1804e19860a14bc3384e17851a3856334830c9c270eac2934e118cba1da43b586bf0d721f043e9866f0a561a0a707c12703b211f42e983089c1b14ec3e98e0b8f8a1e5a704c5f50ace19c2703c7d10f9d3816303867e9c071aec3ec4e01891e37fe2f783129bfb123c2088413005137ee25d8595034613da290c35b070d147e28f80730a41) (q (ReplayFast.packedGroup 6 0x3c7604186b884cf020c052426584ce099403a4f1b880a122278cc27b06113c5e2b3866e9e2b39943394eff8bea3bce2b384931d8639943374ee1818a029a76fc7230edd3b0e1fc8493076e11ea760cbdf02962ed2738c1c5031939b61dc847a9cd309bc135807484bf1b0c388825e9cc3125c20584889c57158433b4e1d83b20c2270cc1491a55383e06180a69c03074c3c947d186b20e0a3e2c6af0d6d1a1633086848f7f0ed470e47bd8cba39b2374c6610dd11ee61938e0e810f01140434439896610e23dbc3f31dc110ae76f842a8f63196c70c47af8c3a38023d5c6671d810c36332830c8f53162473047a78cc238aa3abc4b30ead1e0633087808f3f12cc7794237809208da3cec28d1dfd1e663308e688f0b160473843058cc20c12262c4b10989137e25984de82e700bc0b94175805e05d20b8c02f02e10d8e0188362811f00ac04740fb807e03ea073c02d01cd028601e80a0832701040c94191808206420cbc041032d03a601680e882ef00bc0bb419580820652072c02d01c90dde021837686f3010c1bc46878cba1a1a270c4b309c11df63e2877c8d971f4436547798fa21e12359c79f0d651cf63cf873c8df31e7c37c46d18f3e1b42358c7b10d611b963d886e48db31ec436c47458f621d123afc7790ebd1d363bc874c8dd71de437547938f523b0a3c8c7a90f4d1dfe3dc87b68e271ee438947418f721dfa39ac7350e811dde39a87928ecf1cd43b347478e6a1d1a39dc7770f211cce3bb87328e231ddc38846ff8eee1bfa39bc7bf0e751abe3de86ae8df71ef437d45d58f5e1752365c7ab0ba914ee3ce853a8d931e6429d405f8d96017a361c6c900bd1b06361805e8d6f1b0402f400f8d6e003a359c6b3001d1ad635a800e8d631ac4007472d8e5a1cdc789c7db1ced3c2619581270606174c32e83050a7217342998e770ed71f4c3e2876b09053aae32e8eaa8603198418043098cc20c22181c66106050c1e33083068cdf196c33746778cb619da33ac65b0ce9382632d8e0888ff197c23f44838cbe120a23dc65f08f511f632f847c8903197c24044c78962131a264c4b109913c1e0258f089dfb01147834efb8cca3bf235cc0450d713afe25d8efa9c0b07847024ead8cca3afa728c0471ca108ee0df823a8cc7198c75644e78096139a788c5871d09394e3338e52850f19a41434e49837a39220b4c08902d138e63328e38834b01240d2438380960e0a1c3c04b070d0e06025838086ff012c1bf438580960e12290c04b0a411a4e33286928d23199434846958cca1a52347c6650d1d061e01b8186891b199c246448b8cce122a18ac6690629124633384908913199c244448f8cce123a33ec6630cf905ae25f816a86bf12f41af40a9808a02a227bc4bb09ed04060238100814f011405340a3808a028a052c04501490256019809489a712e426944d78972135a27ac4bb09e913ce25d84f289e312ec27844ef897613ba0c2c0370309063601b818c831300dc0c4418b806e062a1b4c03906d138a632d8e2889ab12e426a44d98972136233fc6630cfd3c2e0228f0a9e03196c7804c55806e3152713c6671c4d3a660248e98848300e412046af8d5e003a043c0a3010a021c2aa4cc7998e33ac0a28bee9e1f0e0c25e835d0be13c362a881f103de17c4207c40d081e00a2701c141027a01f404a47578b061382345c65d0b0e0f7c3458e030ead3c2e0628f069e130d6c1c04f07810e0292782c04500920922781c6010a36193a101c56502de080a780c65f0cba294a76ec04b08a111d630184748cb3188430184670ca5195e32b85d70cb1315603280190311314e62a8b9d07b2314a35fc65b0d7d0d2e19a834a9cc7381c3bd47558cb61d525f0cd4504462f8270dc5fb0ac219c632d86708e0b1ea43824d4d9a9a313414f8d908ce7196c339478183b2386a116c25104591d563388e631db91c8e3d487548e2b00d401981408d7f1afc39142a385461e043d487148e071dfc3dc87029dff0be419782d89dfb163c3484efb8b1a13c277cc59104d216d23c4c2f90c4619423a9c7890f721d4a77bc467089d3bd63d487809de7160c26f46c58f621b1402f4ef18efe1ee43e34eef823201d223ac4750ca508de11b81a48dc31ef43704eed87b210cc4304eeb909e0c6441646c78d8e017a774c7610daf1efc36b4ee7876a0f4a772c8e7063223da3b1c7630f623b8e378815e9dc311d47684edf808e01241704ed98bfe1eb63dc87ad0ba917863d887628bb311bc2f085d90ebb0be432944398c3a10e43ae84de8d9b1efc3664ed785f21942768c3f500e93b26568814315791b1e36380e50f3e1b6a72cc05f1cb21d9275dc7630f621d6a73fc11f00e939f613b827500e939a60ea831b06093816131859104951e6e3318e048d0b0c14342848288570b8416c80d902320402212c4250bba10aa3cac35d06b2108a342c72d0e6e1dca33cc6650c4a164c34846118cc619e2189c61113120c4c4e28ed70a8a150429e8333061b0c3434846119dbe1a144e1856f137a15cc4d7899307d215fc2ab84b10aee238c0ea86610a761e543e887a10b4213ec4db84f90f361ea43eb853f0a7a38741b584ef0c2218947344e678a76168473f87949c3b15fc1f4853b1d920f723e7c7790ead1da606580748d131cdc39646859c3a198434289c50d123b443e087d10ed2) (ReplayFast.packedGroup 6 0x134028804f0c6a14343bb872105d91136079804117de0b145ff8043182e0e0c2748c2905722f8c2268c1f0c6a20cc3e8c29b180d11360208bef01e60ae45f18aa3154a010c60b838309da1d842748c29059a17c47f2841708991d860218c1700822fbc1c184e9185213b40798aa51546177c30582c505722ffc5f18761183e3f9420f844d982211345cf438381e601045f78043182e011c5528aa305aa0b341628bff0706110c2238659183e182c15c8e5717c61d84614438397fe01045f78043182e1f4460888970c06182c15c8be31cae30a43b084c3183e20a420f83829caf070c72b48978086305c3e88bff00822fbc5528f0f00e60e8c1d28473183e225c15c903f1fa715d42684897985230445f184d7112d395e1d285248ec3182c30188970c6a3044419842107070a7c5cf40f380822fbc5518aa50086305c3078fd30c1e01045f78043182e2a9455180f31cae046408d838317fe307c2748635185103ce14b8003009a395c0799043173e1d8436b80e69caf183c0208bef154a2a8c16782d5058a395c0805043809a014408d8461183d225e31a84c3112d113614f84c31051111e223844d0be13f4e223844d1fa50e0e038838306ba0b547e950419ca23f4a81fc1650309356e1158d5a9ec30a3431682da85270a4c7b0503d89b20724268500d8bee403281dc0cb069d40e613885b49fff3ffc3d94f159d86124c78a45bd9e861a0a2ddc5bd0a7a16ea3d7c4b30f5d40de0aa8bd09ccb399424050358cde3cac31b4f358d76156c79a503389be18dc1b5845b089d40c63e487910b4140be205844e9dc71b147714fa18c463e82816c5010c6d40ae14d84c69f4319a47d050298faa1dfc31b470d892e394a05bc0b704ba023c366870ca017402c31b50278c6e1de426f50258c721dfc3d250238a2216342d9458f8b1e3ab22eac7930ba940867da8e768d1f1264347501f8392063280ec3ab06d1406e1ba8f110fae1c8c1ee5019850a17c280bc1d50601405627c901384a2168a800d0010fad404624b844e8307060c2ba82128efb1df43d1500f9f7e1f52806c5010989402e3be87b4a0130a2c07582b2a00f10147b5500581ea0aba801c4fb098940063c885a29fff381c3414ffd8bfa0c6433846478c9a191c16284f09ff7037406d85f09ff316541234ff19fe21ada7ebc11b1fad3fde06880e69feb039c17486dd8e3e1b727f9c57509a53fc637d8191043a028a02cc02b01721ada02ac05d00b201543b1c76308bd3fbe2b685249fdb0e941c24feb8bae17942134fe987221b127f3c62d0b2a068c27842df8a86154c10942d785be179c16b4fe5882a106c2f84fc581823f127f1c4cf06d13f8606f85f09fbf034407246438c8614a41fa836900363a3a7eec4cd03113f6e26785289fb3039c003808e9faf110c0804fd5858e0af42f84fd3859a17c27e8c6cf011d3f3e06980e49f9b11241bf46f583261bec37a4fcb80f603040524edb8f261ca43eb8eda9f9339dc7e3ce2306013a3e01c8e8e9f8b01ec04a4fc38356064a7e0c40b08a53efe3bf86388b9b17341804cf5816202bc67a4fbd817a02cc5e64fbb87322d627dcc40f08a53ede30c8e9d1d161e7a3e8c39f0fa13ed63bf87d49f6705840b84fb1841a061a718c669051a38c2371c0e70dae1b8a7d7c5891ced2f4e0a78bd29f4b0a3419e8fa31f490cfe3098686861b0cfc1864fad83460b827d5c5670ce93ea606c81009f4f074c7ba4fa58c520cf43484fa38a9a0c527d0c28d0be13e7e7ca88309ef7184c7bd4f958ee61aec34487d91f291ef62c487bc9c2b0a341978e149f3b05bc2ff84c69f3714e41844f999c421e9a7cbc32d0d0d3e561958eaf0d0e14cc2e683089f1b0cb47c64f9385e23e461428e469f1f0c643c04f8d8b123aba7c5c2f9069938e63148e389f1318543d64f7d85e20a147be4f87864e07643d34f8583c2085a7c1c1e104953e060938306926b251c18c89348a930cf414686290a913dfe04f837507c51d76301875c9daf187c76b4f7d81ea391a792c3b90b160f8a306c60d1e493dee337870b0d0d3dde2fe85691eed3de6130834e9c2338444184f77863a19da700c58b1c013dd604f858b045d3dce36587c09ee3173c3c94f6f8aa6085a7b6c3b9013e162c1ef45498a921a42186c59703d60c327b5c60f01ea109a7b4c39f06d13d9e21384250c160da27b2c403084d3d8e732847e9ec307bc70a4f5f894e3d74654cca9029230727aec4a71a6d3d6e0ea827b060d3d66171863a9eaf079470a4f4f8c2617d47a74f558ac217ec3374f53810a02a2143c1e5050d3d460f781f108113c8e31285930d1d0cc61988f229e9f384423d852d0a6219bc38586829e9b388c3434f4b8e8a1d6a7a4c4f906d613ba7a3cd950866323a7a2c40508453d0e38586709e831654277429582620a5279fc35906fd3cf62e887a69e77100c2114f398286326279bcd351a560f645ef4f358f9619ba799c0d91ca13cc6748847a8ef31de43d94f2f9a7634ac2198c809e5b020c05144738c0611cc3294f2b8f861ed26ddc09f18291e362fb84fd0c711d7e0e7852688770ee41fc87870f1a3a443e7875f09060f8c0a7843a8e231c443614d3986561cb47844cab9a7232ac0a58dba9e53020c0544f279a8634ec31a8d0a9e4b060c1584f2383d63852790c0fb0dc21ada78fc60b09a1))) (q (ReplayFast.packedGroup 6 0x50217fc2ff0f59446e1e385a4a233009409a40e181c204d288bc62b1d7d324e0638094991b15ac3c94c03992605246014bfd9a0e2ff464651158772120a75ec57f1d79444e27f85a2a22329c452d84fd14cd443e2808a6aa21b16042d14a578a02295a885c04b06fa00a20e0c1c10349442608d81009ff3068c7fc4fad8c5a3eb252bc4ff14ad441e12386b9049d441629384d2a20740f429384d0a20343f403983ab030a134a87fc6150af613fc27087790c7113662698e1309b143f626c903d03093cc674283f91e621f4a87dc1cf074a14a287cc27121ef15c42dc50f58346438417082d9004a43ce08c8100a02b1654123901509e1021679480a9010a3a4a878c59104c615c42da821309f205b424550ef83d206740b5448b8ac217ec2634413882203cc245848d082643b61e08028a1d706840b5441188220efc2444f63876e124c7b18f54a1d315642808ef50f2240341e485a081d70efc1e080f3005203ac09e50e7a01e0142787c6611e1d43960e78528a00315f42ac80510a024002769c5951fce068c27c8ed2a1b716440f082630ae2091c15c82129c2f1f0429990da83cb079470b50e383c215c42aa4685824e3abc34385330a62172c34250e19bf641e47f350df9c521c2c7c647ab8c22150c3d55025a04a168a7a1cf431ced3b461f98ed0a193156c2fe861300a214043eb87d50fa63bd43bf87c3098e18e414d86709dab3ff476a8f8ea02f09ec18b90168007042c001505b835e416a7fac10d1fe9190e1d486429ebf12947af4f0d8cd23c323dfc55d0f7d1ee633087b8a18704548644ddb8c26376a80dc587203542d60e690c2a163043485a509f874e42c2821c2f1213d15be0e5856e9ebb06a482148298ae220a276bc4a51eb91e3630a878c8ebb188c3ae469b8d363b5a83fc1c920fd42f60e490bc9fbb07247ee42c3822e0b0a7edc1c91fb53ece0d48fb2a01b156480647af8b0a1eba811c56d20453f361d08fcc9f6307147d84cf5816633d27dec0bf1f791d5e30c87568f3f18643cf4237837e08da3cec6230f391a8e351824c809b00f402650dd87423c1a273c39f09cd392601b8e48a15312cc7068e9c97fb05245fe428b851642a286dce35060114ae295852f1f91183614282f10c19436628d86a90c021e2286bc62d09ed435604f858b065a39dc3eb87090e4608cc29c83e29cff072c73f50d38b2a13ca868c1c50309433e1d785b1039a14a2866c399017e1ada865c3a1070941fe1d5907e8833106421085f0a19318d417650c7807e0424362417382c205ca862c60109a5430e2d5820f04f1430602481a1005142fe0628266a17b133c0c450bb81a6043c07250b9822a1b1285bc0c31e5942d614f80e8a167166c1fb50b18072032403a801b06d142be06280a2a15b032404a4e37839a38da044c08b01121552855c0cb039a16c413c50a9851200a2853c027030d0f462b383b709260f42852c12d02523a1a851c235010f030c04350a1876a0f4284fc285056142761d083808adf071c108424d8ade1842122c24d0a9a09122e3c581045d14ee2e485c70a7515ce259857b0ee10e0e2b98382a1371f6c7574f57851a0cbc7ab509982fa05aa84bc7c91dea1322801c5592005425682c8fa9091d424e205849d091142461788e4e9813027c1968c08a11f027c60d4de98ab63ff26edc5f50b79307660e8de907b2376a21cc37509fa10e27efc1031fbd423672890590be1422e2248100a1131a7c77d4fe1817a3b8a070c0e11fc1421e0b08190a10b00c41c98ecca1070e8c03a4f2b9e5618f210dc0c501490846108854504353f8e1d58fe2a10318b4292507f899e149283ec3a106fd41ee0c28fd3031141e61d2837ea0ef10142474ffb9ff6040283ac2cb05a617c2839c3a306fd41c6377815e8587035408042bb85860aec2f8506f8c521a4a836c40509153fa60218fe88027004c00b80748023004400a8074855b0ab415385f09fb31b347ec4e43821a0a7472186dd8dba03a2835cffb20bd41a60e785248103042c7e7407f80fe02042aa506788824192001c02d02be1bbc37886d70d8a000c072503f837a40fa363c02d0d8d2a8e2b88aa2a0cb046c7d450638bea19c211ac235047e15527edc3ab1fb5418626682b8a0bf046c2208100a0bb1b0c38f82e8a0b701041c884dd0d861bfc0c94ee981a6043c0728ee908bd416622280dd02013cfe1cf8f3e9c6f032c71b505780620e54766505581063a1a829c0af153541462cf8aeea09f0a7408680e6a09b1c64174504385423eca060c0c12085412e01b80330431412676686350e3a0bba03cc079011d411682286c0a08f1b1436086cf1fb31b5c7ec50458dae03a2302c2ab0c09410e03d80a29e1f1e4c39483068c0b12e425f86049cb30ec42924e5783920852551c2730b71225e39d86c290670e9c1b4482984da073c2da444d806a11323b0c71104b9194615c82468c8f1bec35b4605838e0622276cae115aa0a7c55344eb837e0692226c0d700fa3a1a1c1c6050cfd03ce097812b005101462be86131ced013601f804d1769013e72c845e809b010c0208c1717de0e0c27484eb09da1d84026864f0c8e1942026caa3154a01045f78043182e0e0c276876109d203cc226804d183e0b340cd8fe509a2135c2ba903e809b1134260804117de0b145ff8043182e0e0c2748c2909b6) (q (ReplayFast.packedGroup 6 0xf8213fc141084a02341b08ee684fb37e421b89e1092e275c4e6849913f6186c78887d50efe198c4fc8f7d130a1f4c3e18e2911de3c9425790cb06da10cc21783730cb61d744fb845d0fae1c8c426884b1092213c07882c315761eb414c827d04fe18e47a382f51da227d428487c486db275c42688491bbe0db47ac875d13ed3d6669d863b0c6e0b8c0dd829b0222476c1a98d5504e2472a792cdf9086e278424c89fb092e275c4e68f110fa61f0c33189f91efa261471488ef0c361f543bf884b109e116c236846f08e227dc7348f5899b30f6465349458bfa27dc4c2846f200d10de21b89fb0cc627e471689cc886f37e466c812123f21ecc33189f9109a212424d89d7139a0fe41dc84830ede1c8c71c89451e52027c7b68f2517be0f9405e836d095e116c833846f176a27dc08284370bea18ec31b8ec383763b8a66ccdf923f61f0470391f71d62336433189f909263b0c69e847b13ae051c2e5849b0d0e27ea8fecfcb180d47ee33189f909263c5c2fe8e2f1309336633189f9092633628fcceb11c0e47dc24185cb07f2275c24d89cd22ce27ea8fbc3b9139947d619b906e9bf337e44f091f3a0da101424491a3095a12ac6a08f0b20ca47c66138149196537e63318df913f147be30d8ec6a3db11bc2574f038d4e3c0a8f5c6130d05134e30584d2a3d3170c33751e78b0e3a9c3eb872307c547961d48039008a030c73f47cb8d761f2a8f1c3f91cd93bc62458ef11ea90f461ca839907a1478606886c6a3bf0edc3c9468586561a12861c1bb2185477630d919ea2b70cd48ad4fc1892e3f02875c28f21d53e762b28f9c8d37180c34d4ff180823fc28edc26106a53c261308f08a3b301ac29442a38aca3e740b782a28aef15dc3cd51d782161b1a8eac5e50911474e2a584888f8b0ed41f4857f07be0f7404d809d0f891f3e3e7872a905309c441451d1862e24b28e4c0712391473e04f8c2287ab02ec1ea51cd89fe13f44d651cb838a34ec77180ab016a09e41068b90a12715fc51342b38d42424c15951c980d20fda8e3c17d05bd1a762bd85a08b1f1a742c751c5837202da2c7c49b0b1d3af62ae8ebca3870e7402751c186b20da27cdce211d223e6a7e9c60b1fa546fe2be85a0a37b048409f44d18b4213441e94e958c1610a421383671d290ff61fe86aea377109c21491b988da0da27cdcf9b090546de0b290bca28b159c8a245638962158c33e51b586d210a233ec6610b1207643c946098c1219f28d9c6a50cc546c633081d50abe1e4a7accf5906a546be806902d06c2116c211502d8bee40b28d6c3a9085146ae2fb8563098d3c260f082128d0b3c2471186848f8b0db43e251a98806469e2318f6a8a631a243ed872b0d760fe473b853109054696229862b09cd468e23184aaa34313fc3d7519f8b0e39da8ced0f90b6a146476849558b1225528cdc1e10491412e105820f0aa925562c389549e0b1634279437b8a2e18ac2c6837b09dd03ae2a185532096152c13082df1e0a05ec075514b8c6e168422d914a9f4f094c7d3515d8af645728ccc4ff0f3d465e2958f42840b074c1298204a32b3ca461151938ae216d28bcc58d22f146462bb8610a31f152c124512b8a0244aa8c6d10b09ed462e2ad866ea31301a413c518784c2060a7c1c1e11f0520a60e38e6f10513d261da85a11e920f7280ac1e9202945e62b691788ee307643b8418383c2060a646c66103aa0ed4646518589fe137a742c6131d8d38ce7198e848e070c9c3c042038e06080a1a8c25105c60d428c1c32900a1460619590169d8b09a4762517f84f6184c7e4c3290b1207647e4517d860e45ee71a877a8e4f0a1417882d88a6b049c3308f8722461c9c29a8482a127152c84951798a2216d23b8c58b076a1dc28a1c3b9228545de1348244a2eb15d415c51738ace455a8b8c54d042d45be1f283dea2db17bc29c83bf092143b620890ed091145960c79164a2d704bc1e08490a2d3067488351678b0e1a0a8b2c4fd0ead3e0e13082171f963e0a899c4b32265458e1308348a2c30ca47d7515f82620c3a8aec4ff22723a842d14f7384f63dcc7fe515b83c209847fc515981a63fd2882c13d028201f409a5101830a44048825157864e3b528aac1bf04f1422631483372111454e15c82488a730a3c29c50f183c243c2783c45907463c1a3e5c7cb1e2d438e70380509d5b18b475f449d837a0692179c59121c50ace24e8eac81df0a1407782f30565454631a8d16a29f18b416c514d8a223f9a7c4c4b31f113c363178f0c8a6f14dc2e88300a2970f942544fc188d218847e05149803e43be14790ef033a059c2a59106a02b067c80a514787361b12268c4f906c21342118c041007a08c28a2c3b50f25450e2c58792a283012402584f6a22715ec889513f82ca0b7289ec165034913862bd84ff0c2a138226ac57509a944ee098870c87ab0fbc05a85a50a620f5289cc4ff0c2a18e2894c4b322511ad637f86b4a1430fa485046c98efe1b2289bc4b30b0a1e4a89ac40b0be144ce2c287708a730a4401444f58c5a13d2182c4810a720c12898c57f225944be0d182d8a1f73f9c87d8dfaa25b0fa42d0512ba01a1df63be85a08a6b14d43d651298c3a1eb2893c18f224b0b8c87f51238cc21db43b987ad0d1214dc184443b86ea10ec3d751219f9604fa88fc0370066084288ec13501ae) (ReplayFast.packedGroup 6 0x21043568a1d9be237941ec8c2693fb011421c8047108f0f9425391f120592116753827c8c4b0ed480d44f38b0e47aa21cc45b0942128c4208439108a126424b885f108611bc42b84f310ba19ec3518a1c89e7161c30d804b009217d434187d50efe18dc27c84f3108e3abc81388551e0a09f2279c04b008e0ed4279827d06ea479c70c8ca089e7012c02480452046434c42a880707d2423a21cc84113fa128c231846f10ae012c024806500ce116c42183f90926217433d86a30c22211c294853d087213cc13e45938b2618948a04a1d90aa3abc42349fd9082128450e84a30096012400b8015008a28bc6098bd902862f0c09a849710860dd413e89fd21ad28be0a48d2707b234ba50ec04b008a011c64e8ca307b22ec24fec0450b2a473c40349bd8ae2098c70285b9012e45ba4bac0e7001605d2491c0f71f820c2a22cc04700961162435c86d10d600a2458c6031c6122be1958f971c4638723cdc3bb0905178602590828a6704647d4430ba40622bc1858a490a6627f42f08a710aee248c18b86848bc322bc1858a4906321a12299c8af0f2e25d42998a711eae437c4914533915e1e5c4ba8589240a0c2c524865f0aee1e6c1c189230aae29640e98533076e12c470644618bc21182457ca73066e3e923d5c31b03aa0ca4304c5890ea914ae75885cf1cd9072e0e58278891b124c78b430b8a5629c42468a730616287424b8a2f116222bc14a89fd06561a948c88609124647fc4de452b891a29cc1858497145e186c50e85870f5627f429587d31c420cac53289230f3247fc0908e2f137929963d589fd14ca0c649014a65891a29cc1858497145e186c50e85870f5627f429587d31c421f5438987d70656101429b8a650242123c717813d076626f407185670cfa09ec4ba85fd054a09840b682de94cb0c0c13d92028f5722c44578294861741b4098812f024227f445788b108260c2c20884ab0f5626f4145860f080a03d48dd817f056d1eae2468a7306561eac538831904f60c0c34487db08c628748ee8a2e8f570c2c3d547b1878a1e4a185d06d0242123453988b1115e04c420989fd06560c2c517840b0a661f4c71087c30d4a29c43d88319234e26f2185ca730656186c34387d31c421f0c3528a710f620c2c18c8923137a183c0bd9042891b1a84246854b0c521a3a246c49908221224730848d0bca28bc350868f1e4628742cb8a65070e0dd44ba8a1d1e5236ea7d2c6a10d0218a47d2876f0e4641bc5178a1d1c721a4c348867912ea12642bc8a6514920dd404f83b907c541be24d906e9dbf0ee48f18edf07c5481e0a28c0ca40b1e5c1968974a4073df44de45339d562872298c3f90a623e6c18487d30a6639da837c6a120dd3e965398fa513fa480c9028499024e2922901d20314e53e965398fa50242480e90192058d421a4a7d2c6a11f49480e24d8499145e292450e83f92229187674e8e8b0ead138e30e84e2a403068486b51ffa02e388c8ee51fb84a63af235fc6bf060d19be3e0866e9f8f12ec25c85248eab1d548fd85c51f8d47ee73b85bf0ea91a6634c8662a0f3156c33844f789ee13c41ad90789a1b07240c34c91980234340a48c90a3f332540a48c06a3ef0d9421444e38b0a138a23fc3b908fd44d603e80289c2f199c89a472d8ba6172c194872d1c3914ae1958e76856b14ac8cb8e170ce100de3078037006a0ad24c2c4f7130a13c2848c337212110e62c28438a3b72ffc64781491a151bd60b086f51f651ca63308728a39713f43d7424b9f96092a8cec3f9024e120a8a1c4b10ee21e8486a4729824e0ee473987290ede44b67c385d30905409e30b83750b0a409a86ac57f21a9448e13885ba8acb12c42b247718cc21dc288fc121061d40ce30a9032a07315c481c479f89fa1e7a88bc67d0fad409e27e9026909f063c42750d58a0244b2865c1b3091540b669884a71a811ef619487bc8acb15947005011868216ea323c58d222e13bc0c78646a01f161c2c4893c9eb317742eb90109d9704440af8ecb05d13d1e2c686ad0ae2447c8ce4563876a158a792c3b30ac51ef60ec87bc9db70bc41a94eaf8c263a147da902c8c8f0dac86a41958c8e06522e6ce351c0e0cac2e6470b8e163aba2e6ceaf0d0e14cc2e64e7383b2450a6fcd1230905377e29285ba93f71f5c7c649f98ae239bc2dc46e381a2040c37149f78d121f6c75549f58cba161c1da8eda8e3b1be438e49eb84ae0fbc2d249e1886605724ebc57d1d5d171e0e982530b8d10ee30e843a939b032c1fb469d89f61a723dcceb11c6a1ee24c2c3a5039214a24a2c6ad21f123be2ef85d7225d225e2d58554909f0944739484d8d4238e2425c10720b92126309900f1d091f162bf858112ad1d7617883488a1f13fc27d8a5e886f11bc301865287c3225c28743738d420db624c91f481c304dc21440898112038213fc0f1084909f613e86a113f61ab44fa86ab13ee3a143e987c30d4a27e42be855b0bea19bc7be89851c5223bc4e687d70f221c8c3a583b507d23af487485a107be06e44f5809f013a02dc305857509a109f66fc843713c212644fd849713ae273478887d30f86161c33189f90ace09f43388ddb128909f633189f91efa26142fe8df9086e278424c89fb092e275c4e68f110cc627e42b387d70e461d2c2c38f25095e0f94865827f058609f46508d2b0292)))) (q (q (ReplayFast.packedGroup 6 0xc5c1014a7d8c5e183c1428e1694f70cac13d8319232d29c602480450aa6152c127452381864552274c1c3074a13a4291439f873e47024e5c22304b9105e20b841f0be120ce0db8c9c8fef14042be85610c263b1c3eb8ddb10923bd4815467f866e296232ac3c915dd181611e80a28aa302ec0af403395062b2401944ed836a3f7a273ca9b02922ad21d4c38d1d9909061c88ecc843308f4060421581d206d636b907081cf030c70640cf839e3a3a01cc2c3156900ce54184b9097a40740194037871e3b8a019ca8316ca00ca01ac433009d00ce0198a8316b6154407380350caa139c01b8a9d151e086410a403780662a0c2a880e7006e00e42f584b9019e044c0828e8316ae2c2455b8047184209041cf8b4f1ed60f645988b3b139629f40b783a8819f139c01984af1506154407380350caa033c5ad8a7109da06d40dc834715fd13b6541855101ce13b401e8ee3006513b601784ed14f604dc56044e7806600d40678aa10292053455c82c116850856089802f151900de01c84b9097a0da401b806701da36ec7434035808a2a0c01c85eb0bb6109c0768035042a3a1a067ca830aa2039c27380ce8aa301cc12040e78bd612e425f8f6b0311033e019865501ce2d6c54180cf15422a4454781bb005e3b8c10cc043155a2a62067c7f70066039c53880cf04321544560829b158d15465ad803301ce19543fb8a710432033c01e8137161629ec7614219963a2c845618137079a29fa073c11302222c7a067c03d0fee00cc32a85db16b62a0c01c8551097214fc25e8a71019e04dc33f821901ce0da4033839f1842429453d860514fa20cc546c1b51dc529f629f85db0cfe153c4ca898f09262cd2302cb07160a18145814a7b805e00ac53e4a71828a00ca067c03d159e2b0c0678ac1037600bc72d47f7806e2a0a32ac0bd20a518161ec854e89db00b40178aa889cf2a0c1208bc3006a011425e84bf150600e40768029042b01ec09f40e78bd63daa067cacd159e18d4561403395062bec0198a8d097212f480e8b6515de033c022803915e603b474383cd00f629ea067caf915de0e6c55380cf14f602e40738215021a043c57091e515e108562738ad51cda2b640b0804115f206d401786c10dae08547e78abe842b39b456c80c301063fc2073caef019e29ec05c8aa715f20e6c2738ad5036a011401c85470aa214fc5ec85b71bc208543fb813b14e22a5c55840cf954e12e425e80cf021e46e457840cf808a12f425f803900f600a40678aa715de2be42738ad5036a181405f8add1cda2b640b084ed01ce1b6c37c817103ea3f12276c34709d918163028045097a12fc01c807b0052033c5538af915de0e6c2738ad5036a1b1a302c4b9097a010c7b48aec89cf00dc2738ae115f22d942f184b9097e176c20e803515e2195431a86051f6204fa302c5470a7e2f642db830a89cf181401b40339506139c0194ae58ab244aa564c4b9097a46e2419cb5907b22d42273c4bb09ce2bb41ec883280672a0c25d803309ce2bb24e5ca1311f60c6c4e54033950600cc4194a978206478246cc38f217120ce25c84bd10662bba019c03315e51a3618d86768753240418c88e880670dac54183a90065153e4c089950636236201bc5eb097212f42ed8bb106d100ce55f8033079a29ea019c0390a7e12fc25e85db00662ac433f803710ea03cc0aa8af515ce2bec2f185eb0d1a127c2518454806f0f9425f84bd15f6153c0798493006d153e25c84bb00ce01940248a9710d22d4c3258524806f2b940198ab110c642944e4831b0632055447c898f006e2b9a1d4c5eb097a12e42ed83690752109c57285eb0a9e048424785510bda14fc2ed8e930cfe2b244e9812714192b2624989c901ea0c644c74aad8976139a019c04701b200ca54bcaef15e2011c0258eaf15623bb45764a8395062d2c2528b4c95072d247138aad152e2b2409b8a82952f2bac54b91bc9d5f178c2f58e99808e012c22a4e838a7e176c33f4037868600da01ac045006900ce25f84bd006644d2736c1bf04723a62713c0e30bb617ac2144e23821a06cc14f82e89c3301dc0474e0d847a3cb254bcfcb028a2a5a702c0d1020603ea004c009011d2c8e1008fb296172c2c5914dbb8aa214fc6dd47898d561e2227dc4fd09f60c2a6f2c5a31d0641e201ac035097e12f404180d7005129ce6f28a0723a2271a01bc5ed006e176c5394b5396a62bb25adcb5b073a0e6c5ab4b5b9f762d6a5b2c4b9097a20ca5a9cad909ba2be2586cb0d16c92c4e2b085fb212e3d52586cb1309ba2d4a261cb65169a130c5864b3b8aa217b459d4b479f3a45ec80b4a65839e2992541ca83079a2d1a6f2cee5063a0c6c4c64de194f62b740fd8ad49b77024410c45b18b620d4a697c6351cb92cee8528e9296172c2c14d8b3a8dbb1b741744d2784f6405c0ea8147060d328e14f8ff4886f1aac21b4c21897e12f46104c9d81763b2a610c0f31c4d304e0e2818697b32be48288adc978717ac2ed8bb18752109a539d00901223a1a275c4eb05b129c606c9054937b16444de433d8c5e0cf452c4a65875e3f1a52cc49b0d252926129892091633efc3e341a1804e06841c0464f880622c2233c4670c9d28be1fc8f4e93fb37b461083d91bc110e642089fd10aa018403383f707d210e40228047183232940a4902c93fb27f421c80450096) (q (ReplayFast.packedGroup 6 0x2a3a451c06f2311227e5dc8cb702923182433c0c300e91fc6267901e8e17011c02482d68e0f01240e180748d23027c345407380da01cc13c4665999633542cf8cdc867b31ac0a48bc485b31994476832f05b2246c3f8866511da0a343488909061e0cc409088cd0e0e245c309833d1f2e24143e983f91d22219a383c6ab1f151a460988bb1062919968d9891905b2246c2b38f7d11f623742c38ffd06561c2a329c3bf078200a2144c289030d0b663508629066e1a442a682d91c2a23b216cc3370cf2244c84489151c720b6448b851f09fe23341938dc285b318a419b86910a8e47d433282f90e0e063c16c82d70bbe41ac329470785f218a419b869111f615e433c89131c7223340ec8327013e08cc3838e7509c619644824893836e3b8a433c483077223ea19ec28d0cd218bc2018463110a0cf4433891a867b1a8419e48678c0e2464433913b1cf62422442c5f108460d8401948679f1a3a9c466824f1225137e30b8e750efe3e2426f842f0c6d093e2ca81eb0676068c18891070106093a415c5fd1de5203e1ca83628fe7236c18d89828fc309ec54847bfa35a109a3dbc1e32131034e0698ca28f4b034482747898aba1e4488d87928f0712cc1ba87be86030c641804771a1d21f5a3a6c1bb21950c0e2e983028e930e643a0c11520b91c4e1db848d092639920dec1bd227901fe03f80948d37094c886468f8cbe477a32bcfa117d23852102c55f0409189e31084691e05187e2498faa8c0335646a984dd1a8d17ee1d3858b81920fda247c3f5095d0bee3d78e8b1e210a96063827884131a8431340eb81d646cc45340eb841203ac3f9831d0549082607587f30ad20bec3e48705005600bc10481d3101e07543cb827c85f703ac3f98e29054b3df441540eb81d63d5c13e40eb805e00b4075882b0bfa0c6413d82a50e261f1c2b38ffc81d70bec4338031006600ac01791871126158458985fb0f061d341da849307a622141f4866701d60bcc44f42fb90ce0ed42c5827105f6228c407809f00621ab484488ab0c260cb4716868b110a0f944fc90f90b76101483f854b091e3ca4608458b913e156c407860110ce027c2c5802b00620ed41e987490e9e0f7a300c3e910cd0bee43382fb113e0fa444f855b10ce203c2c58601112617ec3bd87411c0e1e942d084f91d1a1a6c4554601913e156c433880f0b16180427c85a10f42381c3a78f6d110a187c74688aa8c3f1aac30f868f0932152c78d46018c021e2217dc2fb0ac2436444942fb8d521f84017803105f633a443387e10ae20bec44984b10bf61dec3c1874d0cae3b144a2880f0a96219c2498771110a09f409890768caf00ac01883e51dcd0bee1388ac70a3606042dd87b718820bec32b45fb805e00c42fd84c899d32c4c4494205805600bc1024ce79eba0a8437c86db0c091c5614e8ff48bc31c542f04cdf8e2a3a52652c715231914e638a8538993f1c548764c9d8e2a45b263ac7151e19311e38a910a88271c542094c418e2a3b42610c71521810a2e38a828a98171c5473f42958e2a0a52079c71501e52fd638a8e3697d31c547a84bd98e2a3ee2207c715081d099638a826497a71c547014bc38e2a39a23dbc7150f6d2ec638a8dfc97331c5473e44098e2a10225b2c7151c7d00a638a802880eb1c5403a4b5b821200d221dc88f110221d421d88a88787022c1e14b598bf638aa5abc4e31d1647723b4c715075a1da25a9cec102aa05346404b5184e23d1a1eac55d07a90ea602183a891b3010c46c45318c3614c25a7c55921a92b3e32f8e728cff0fa456746278c4e19fa101c1d504051a362b4868c89ef152c27b472d8b121cb237ac1a90de910ee2c2843a8c0b040c7fb45238186181211cc2390a4529660d490868f37189c52c43ff87fe1e6a5a6c62921211f162be87c481df183c0774b4b8c1e410a15bc60f056d2d263078fdc8a6b0c9c29a4b438c5a43d22ffc65b22890a8e2ff82a296770cb47544b358c26439a598c55d21412c863079060875302f41d443018f86388413d8ffd0a5e0c0258fc2e105b203748794b1d995e308c0a48d3c9617049c7ca8ece93973a14731900c8e2306ac38889ca9613175c2ee8454960f18bc22a4b058226044431d409b876a0fac04d83de9607184c814916695ff012c023814915f7327c1ec8ca495f305340a58bb295eb01240228047066a0b5c1a3824495e7012c0228d3117b60f646944af1823241647ea435786ae0e2c1b14aed838e17c41568fdd099a14a4834858d24012bae1c98031017a04443604ae7816a02f45c74ae18806188477b4add80da01ac29347538c2e15fc1ba84ff09be1d4c1ee4ad98c06109a56ac57f0f221c8c1f48f48959f0ed42bf83dc959b08941118d6695932fd45f482211815119e310860308cd0ac630782b089031cac34486bb0f9a12042968674958f15b428d90c4846f0b6c11b82dc8b671c540238eee8a2f145c2d94ac3979a08ac6734ac1973231041158c46957f2f741118ce89573156c8ab4ab78ab2450a55ac27b1f912ac618c860986521822556c6130c7518260ec86088eab0c6c3aa4aa986523e3a553c57d0b4510de31182f9086d2a5e01f8a9695430edc2498f30953b00fc7904a9b82de3bc254cc5870b792a462588ed8951f053c63e4a8d99be0a8467f4a838bae17942144a7f99762f4c63a42039f3a) (ReplayFast.packedGroup 6 0x67c12445af8b5e16c271fc09301992e5617b8b949c6f17e46e74ded865637b2719c38d20b9380e2fa8f7a9bdb0cb44a54ddf8a8a09226e7c6131ffe18e26e0c5f70c7132e62be8e3309051f8633087e098ef180c7a24c43819201fa3b5c3b90ed6467a5cdcbdb02aa31f25b4c5430a9616e24fbc9f7202d2d9e1958c768efb1df4110822516cd1df63be8b68972f2e5c621822317352d665ac8dde950b00cc1e783c91509318e6508cb509ba32125ddcc631776052465c4cbd8ad2075435f4b5987620eb42dd42738d12426a136c26d04e601d2567cb590ac22b3c3e44c77865a251a4fac5870ad6075480b89f50d1217247894c6793fe0ca44bb4bd594020c9c4bc4b0d961a225211acefd046908fe11f8e0e977f051c6e04bad8ab63aca325c64b1c05260e4c18bd518ee053c65e498393062efc0a48c66930705140a18bac867b229c19e8982993b45ac64e4dc584a623da68ad1f11a812c7e2f78b1e9807300c68a48a78242229a34dc55f0d350e5e1cd8396880f101c6e24ca38176328a26bc60b09ad23360e488cc82e706a40b944d18aba1342388c0410e21191e315864694f717f453d47f78bf21fda652c62b194930c66758c8502922fba5c9cced021a30c25bfcafd157a0524552477d84462dfa263c77d098d2e365c68ded17260f2c6e74dc99cf23a045534b8d9b922e241e48b8c9b930f341e78dc8848f14f42a282469a7f34fc67c859f1a6138ae0c08d229a1334246814cbf819a32fa713c0bd015e306270cc1c50511194e329907685130a240c64cb399663502706c0c51e5932ce66d81431965380e1d891030a3d37f609b8ba4856f0adc35091f4984b309469f45e78d261a542f38fa29a8f06cc0d68d4699d333a467c4def821604446254c87990e33e265fce5700e9233e13e88df119e3b5448f42b7997e0adc09b82b7083a128435089449bcf47e468c42b782823f2c6f3428b85160ada6f3c3370d4232fc8338b52985b30b46a14dd196f634f41e68d349afb02bc05a8b6c99ab335469a4c65858629fa5e0c1050222323a5d7ccb51912167c6534a8f951e3742566cacd175e05146324baf9782050c5d74d5d863609f265fc6a1027a0b0c65f813e8a6b0fe429a4cf5847a383a664cd170cca050c6348dbb0b3e32d2636cc6d198632040a88d2498db3324669814b18d933260a38f3898af315c6244cbf9f962e9262bcc5d0b3e315a63cc145181d2e9667a8ba5178e05246364ba5828a050c5da489f913e31e40a28143174931e65e6814f18dd2b3663c8bd7029e32fa564cacd159233246be4d179c7a33f25d4c14b029a2ea2677c02d1dc5025603e809485130a2472342af99de345a144c289055d33261158d5c985700fc6154bf388222fca643cc87028633226f2c1cd10cd2b365668ac8979708841128bca9a1f101420891b499df33bc2cf8d0e9bc3150c7b74ddd8a7a45c2009c40900250e8e1d183848c8307847a9463f8c7e16fc320418b83aa3c3a0b3c1670315371630591f68027182c8fb80288023004c0084d238c163fca63fc929063223ca61ac29d0db930ce014840906bd0e5e1cb83911b8930be83d860b03112a365468c2f18660a6c61a4c6197860d2262fc319063a23a20dac1b5010129562ad90311875143e287910f14a930ee2fe907897cf010c020803d17cd30ae0218c60984b30ac6124bf380424462425c03f10952a465ee8c7f02aa348a53fca9114fd2ede05e839b1dc52a3e05d8bf294ff29fc5478bb702aa317a61bcc3b186d37466518bf29b97050c0a58cd099d333a46434dc3853e1b72651c0bf194530ee618859f18753426676859f1a112f265e4829b17a1338602481bf00e92a36546829d053e33826ddcccb19fa050c6444b5396a6303c6928149193102e605c80ad1835359e0169044974706ec5d14d61803e008c09a4cbb817a32ea008c01102692e3e5c78e1918352e861e5808f00ee3042433c04510cd2a465478a91029a052c5d04d539aa637cc1c88dd89aa70e6c1c68de69a53004404a4cf599862f7c0a78c8099d305245fb4cd5983605246534cbb815e306a5dccbb918792fce67a8fbd17e5144e1d38512996f07543c14cb18ab617d46f24bb197f633f40a48c888a2703245d8438187560d641cf85130701311e623835e98d333546348d34994702c45eb4c75871a3772634c143194d31960a48c6898c300f45d6437f87222a5a1aecf3f06fe0d742144b5b807e2d6a616ccb5029230a2615c14919612ef60a48c2a96df05245b74bb9985a05245cf4bb1802242b2120c04304812eae08580e91caa154210ac10b04292e8e1ce9048972f08841128b968dbb043436e4b9585ea01d25c5c0d5022e2c4e21681009617083464945559ac206ac6b940898aaa121c0444ac78376451a1a8c28d18e90a8e3158454840709ec18b820306a20a8a548cc65197605245de4a8f951e054c0a3815117452a3e53f814502862eaa453c983114e050c5d949839982229c5ed4945928a25d45ca83c9171525d61e583cd1ba125166e58b8f079e37ba48dc1b3036e352226bc36509ad246627f9032922f0edc58549158c1e12ec316901892270784484c4b90aea1552482cf0717b11d560ea87548f5715a43d548fb8c361a1a476c16703092376086829f12e9236e0169046919b133c8538fe29157196c7b948a7828a))) (q (q (ReplayFast.packedGroup 6 0x1fce66087f3063a0c644754cc193ce243c18b89a69963196c70043518c1e0d4470a422d869a0d4c192822c9953011c76e442f886a10bc6564c01810a30024fac3df0e4627ea3bcc2c31f251a3618b8ab486530c5c19489f48bab157489844798b0a12cc1dc86610ad207540c587790baa1f0423c868c993b15ec65845498d421522427c32b0b9b0c642e683010f821f4c71246218c42180c20185f08b6b163475f884f0b6916e66208b990b7131b625885011ccd1276178849c98d70d1c5a94bcb8ad219c2561cbcb158530e62fa9034977f2efc66d426984d23b1419a81a3048d2f3e5e78cb298430ca47014a0b9e22282a605d16714151a461da86908d931b2431e4be983b23e1c2e8868e8bcf0ccc2f34bdba1c61e825e7cf2d1a292ef61968690806700cc5e748978066225a5ddc0331d192e8e0198be88c8b00cc3224b9d806641d25bbc03317792d860198ba296bf00cc7fd40898066022203fc03300fd195e019865696b700cc8254aed80662bb258fc0331fa9105e019841694fb00cc53e4b0d8066428a578c0331c2d0bce01982f2883300cc20c40878066021a156c03305590aee01982ba95df00cc84644478066111a565c03320812a1e0198fe4950b00cc71845f1806617c2532c55b237d193e019864e9213076478c4905960a3b8a2eec0ff0bb9237605e87108cb329ac1ba8a3488cf00cc1a782bb06a50e0601986210cb2119c578838108a922c606c8f33205e04023e5c0331e663fea38ec71d1c4516de2b685b6836306ac0d88d448eab3ccc16b434b84d20d2a32ac3b70ab6196c8c587131ee21f222f4ce870c2a17a22f6cf3508fd17ae5bb8c38846b383c01980c3046917a62bd91848bc732a469b45db9fce09f2278c54b0782308427845bf974a33d4636458b87d227422a3c595121114fe1f489d489cf184c31c44c38c2622c225fc4bf173a33040a98bda897f2e7469044bd864a2eea25dc5ef193912e60468c6a88f7179458f419f8b2a067a22cc4931cf63b1c2df83b70b961f2c23d444d88b224121d6c38f16b508de2b4875481a706cc46e40398366034a019c2370bd212845af84a700660f3c5438237007217a42538b0d19a214fc2a380610096019c1fb84c30b6908de01c80330bd2011c0228b610792139c5774039889a00e42f48d750972129c29f85470b6a302c1d68b990bc617b425d84bf023608da25cc4a7075a00cc1e7858b150d113653280399aea00cc32a8d750bd217ac25c84bd0bb6118c8dd8033150a0f242268acb028600e26bac5e916c32d7c2518b608987012425c84bf1f62130a532cb0d097212ec532851e9817032c1d68c0a94cb29942d74b0d88de17a2261c03306c212e425d84c3161922162d9834116a517a62f48884893b393c80282d70c5a1272682c39d218d334603380651f8d31ee8118c8a912f169c44b4c71820e044464042db82220b6a621c409084d2f3e3338e408aab33442aa4bbb988605340a38bc6974f37741088de11c8a062216dc107022a31ea0a7cbbb05b62f3c0a78c7085b705140a18ba68383070416d41a585ae3d840d24377871a0ddc7a583f0991716ec7f785b898eb16e42dd858d0a492f961cd839918e909265f28c8b049234123d7c62f05b9088611087ae9ac7184c810863a848306bc1204d5b9afa31ac5bd4d33921a094c4b14d2d9b8a2532117c589045d30de1c783951b8d089622f8ebb07e10886110822497b3358c6ba822318011776228804b17b1114e2eb85dd08a50abe1578d09053a30da67dcd2d0c6a34ca67bccf70c6a33ea5f2c1131cd92f365e6859f17b908961128be48b3313942cc47118732013a058c0b10e212fc620284268f5f356c5f8477983aa198489943a38c2e1ebc3bc863c8407080c5a3438787460e1a65cc1d31d2d131e2ac84c68f2b0fe465c43878f2a0e1a700c5691c013a4e2c3837516ae088c1f14e8d8c0610247d04e8b8bea27142fe8a7684070c9410142078abe094c0e982069d0f1de489c419f83d2067a741c50f22213a063568ec4959f17d431b43fb8c26186c4ed43c389622b3a182c35b07850c0e181830485c312d41fd87ac838307041704e7f8a023e72538c3c1077e29c40144ad58aba2b5273ec3e90c4914c613d8530910b178c44244e3831e138a6e5ce1b0ce215a416c4cb189fe32c2455c55b0bea15f42de46498bfa22aa131c59104c643da0a8c1510c923482668c1ad036e357a635cd7d015a2f7a5f4c6031f420a345f48314910b176c2f685eb1109244e0e381848ca3244c0f08650851307241444bbf977e35020a8c64902a12f1621283a71ecd086e10d802120f92e765ce8147240d2e76668814d178919265ce8dcb18d5191632486450be1325e585820d003e4342621ccc317be054c6924bbd8b52310a5cec1470286325a5bbcbbd17392dbe5bb8b6f16d530366068c970292348273ac5f70a0215f474288490fae0b8c3c89013069138de27c82e31c6d05ee0bd90049c33083470c4e6d821239b2739c1bb1fd139b608a8c70991704440828c8a9bc70b0c09e4caf9bea32bc2198de282a333040a88c7c988716b41388c429cd303448eb4e658bca108a731c3291c39396e2028ad89caf01b48ec4e5591e20c744c34bd583460b5a5b3cb6717a9374e1c88dd29747183c80c45b1822a2e8a064c0c9012909260838c7a833f) (ReplayFast.packedGroup 6 0x38e449b41b9833e262475289c5016e0c9c19b908913262d14185855b0e51067e18980b70c22270c0dc89c5106a0a540cf41b9906a06e414a89a4837302dc186893709260ccc4c9809f043a02dc3cd899b0cf226dc1ba85851dbe269424c91950bcd067e4d28e7b08a102de05b86ad061502de35081b9138a067c4c480b7134a1a944e1911f175906e605b8eb71349067e0cf86a51385067e05b89a50372067c39586890d761f340938ecf0a5a47a423e41b9816e3a220cfc0b7134a049c0cf8f9f1389067e0cf831b11c602dc4d283130d3e0c2c2ad81b9126e3e1c3dc85c50cdd06e62cb83391f05067e05b89a50d421a144e240b79d7220d405b84130d4a270c18986ad052a0c2c4c4857d033e266c73083b30aa6152c4c9832b1d560fa411b87d711c61c8c3c883df1d7a025c04f8251126e084c8e39152833f20d414a89890d5a0c2c05b861b106a104c78d8993076647bc19583e90fae18943458791136e025c04f8ebd126e09440cf40b7893227144c9849713363c4435289c3076a159c3eb87910e461d2c2c384a3106a1ab414a830b13120fa42d285a10cfe0cac31283df09f206e41b58237136e027c04e8937016e3d041e98361017109fe238827e88a33e347538937049e26da223c45108a6100c8d28f3a887b0b4c32243af82220ea605d889286ff06dc0dd85a28553349463c8cd2854f10f488441ed8c5e3b4c0d18dfb0b2a40540f6837d194a14e407f8fac84830edc3ca41a9888e115a0c6c2a9083102e62eb8e64806b301c5ef80b9006a2f8c0c68b6d1afa05040158c55008e2ed4082804b182e01245f7804d04823044267841d1852307c0d784332385063605c803517c631540328019030a01245f78047176a083403d81ab017606341538b9e831b011c5da804b182e0634608838b152d06360258c17008e2ed4267837f185100d60238bb5020a012c60b804917de018c032802f035206346088035075e2e7c67386a703ea1b6c28983a918350ebe0238bb5054f04dc3634035831a30440248bef035200bc0238bb5020a012c60b804d16da35f41008ce7173e1f4420e8035183d06360c68b6d04830f3c611418d831a1b8c5cf418d80922fbc0238bb500c601840328067048102e60248bef008e2ed4031806100ca019c07a8b9f017235f405d807b031a2f8c120cce703ea34a20c6c015161502e614b8047176a03d45cf86050db61cf436886d7005a04141d78bff0096305c0248bef003601341208c2908aa2f8c15384b90d823f8c608891b00922fbc0d5807b075e2ffc0258c17003201940c38fb103ea2db405c818d219e193460f44b98096305c0318065154a0e2c1c6838f1822306c60f84cf0c862a1a22ac297008e2ed407a8b9f0c0a1b6c37c802d020a012c60b804917de018c032804d03520584591817507523b345b684c118360e2c84f8c10875f011c5da84b90aee11541d78b9e8fa30e2c1c78c11083a307a22ac0f50aee12e4023804b104618bc2018455083a304461186e3079e2db2371c0471bf915de171801900ca0a5c3e88be3030a15dc10683528aef019414b80190fa22f8c0c280170aee12e40238015180e04fc68a8f57026a125c440831910851b1e0a18bc68973011c5da804b182e10cc60f804917de06b402684b918360e346118bdf197639a45cf841d0792304225cc047176a012c60b8433183e128461343af8dc638120c6c1a7031a06ac5ff807b075e032c442418d871e06b402684b917be042c01586c10e6e1b3476686db21621b1c6b38be3000e0a5c0e4808f03ea23340c68c11123713041ab4707835a2a72353c2a10c0919461cc81150d851916165841689cb13947f64555889e1186305839e889708446ee8de10ca110fe1d78706875b1bc4172846082771424172902480f733f403d8dbb176242fc6c38d8b02760f345c1413b80f63f2c5d840a5887e3cfa03dcd8d15c2362409d842d0892361403d8ccb075a3124016844b071e010c35380a51dc5112e05a80af17063f2c5fd40a58276111403d8ccb014a2c642258d730aaa06ec48d8d8f164203f4565444b8276112c222844916320b0416282bd1b02357c0a681a9035e2fec6a48d8f0c8a2bb40368266875b010c3538137170600ac05a8055075901ee5708d89027611246c2838f0086111421686a7163205140a38bfb1b020b0457d8b8b18922e742108d830062013c05a8aa300f62e0a5c5cd89071e3ba257dc2cf0aa904ee1618afb1b0e2e2c85f8fcb02752e2e5708d8915f6361c5c582c3014a040408c8d73189200b4353804d17f602bc0a68d81059e155482e829d1aed2e2e1ca838f1b0636141ac8fcc95f70294080806915f636040a3814d1996099c5fd4afb95c236241cc80a50202046416186a7059e357c2aa8041017a33bc62440a581b2332c0a28bfb003a2b8405280c5095d2b866c6906720be332c00e814517f63f2c0528b83018a361c1e68d8a954702ac05246a79632044c0888105021636246b98c891892189e16182c7057a107c21e85f0875b0e3c1d6804f1716322205cc0b9171e02e45d045d995f62eca234c3f515450e0631384690d4e176430184031a8a0e7c1c08ae09a8b180c2348f3a939b01cc4e644f7824213dc83b4d3788e211b45cc4cdb86320c6c4624cd19efa238a660c127077244b223ac09f11d111ce23a84731731)) (q (ReplayFast.packedGroup 6 0x3b1404f881885f715b407c9023008a00d417d8ec5013e204217dc56d06e203e4022803505f63b1404f881488770dc407c846b1d8a205217dc2fb087611ae07c845d808a027c01a445389f2404221dc3250ada161c07c8ec50fca08dc197880685f70c9475587d50efe03e417d84f922450dbe6cb83d91b290bee07c82630bea186402280350c720bec56782e308b6027c024804706de202a1f5c045006a0c944378875067e1f5c3ea87d31dea1dfc3e183eb10ca408c434843b0c3a114c3f782631012088c138807a88a7160c1928237065e210221dd02310d215b427c85bb0096011c02484f918c6011401a801509a62c2c0a48dd087d7184c02580491c360fac27c84fd1e0a21a21f5c5f50c72122c171829b02da4014410437181f247b216dcd5d0fe906e6024804522ed03e616d80f90d4a1ab445940f985b603e40dc83710d56128c1f58f7d0d4a13fc75387d70f1601240238875107246842fc888110920b8c1b7c7af0c5e17bc74c42db83720dc4355843b05b60dbc73e886e86df3a9c3ea877f0fae1e2c2c186190cba17d48d0913909fe22ac7be84df0532208216dc3710876116403281b909b603e41b886ab00ce10ec2cd85270ab63a9c3ea877f0fae1e443c58619094600ec022804708a617d48cc913909fe444c16d8637237e0944651836f071e125c43087dd07b2224c5e6436f807601143ef886306de224c1ec8bdc887710ec00b80150032006c29c443b81f206e41b88e2d09461ab421d44539112125c43f443b8b061864443849710fa0dd42298131200e215453d882e86e31aac07c81b90d5a0dc423584db0d2e126424d88bb116613fc21d43718d4203e4251804b008e0dc44418403160d0dc67be8370886b192442f437181f206e435688bd0bea22d427f86150ab615ec3f1806509b6019c29384a300760114023883b086a0b8c1a1834721fe17a48128cab15222a3c0d5837108ba3b8a21acaf50e16207c192832f1daa217a0dcc6ad0d5606e44348593086a21da235c6a5118510d621a86a510e910d64378f7d10da20842be855b1bb60c6418e88411eae1fba0dcc1b90d4222b42c386a50d561ab445488a5114217d4309855b0b7a3df44168eeb063a3d5c3fa41b98b2610d423586a50d561ab445d830b0ab6012c024806500ce37ec27a90d7102a14a42a68e1510ae1eac55887fb0c1a06e2235c6ab117910d62c9804b0092019403386310d5a13d486b84f90a52153421a88b50d4a3854461885f0bea156c89887a30f8637a483c883b0636183440244358d5a1a94024804b21ae153427a84f91bf6385427987d70f2210d442a885d0ab644c221ac4f30fa6388421a88b310262aa47be882e886b13cc3eb87910ba90fae35288ba81f31a8407c42ff90fa13fc43f40f98d4a03e417f84b9008a012c24989fc85ff12e4461846b11020ee402280471e220fe43e98e91114e120a07cc6a50972012c0248045008e03e44478f1b0952152c2318af3110217640a48c1521ae0dd445440f988d61a9425c865b00960124022804705fe22443ef88791e22186c3ea85d901f212a4579845b08de389c0a48889153e2fac60a85f5160610d482d81630f590bfe02586a5097201144fe906d026212a4237843905fe1f1c3e0877f1c0e116c025803b008a011c29d8883117a185c29b85f50c762b3c2ec8af307ce0f341f581bb029239a45b5813718a50bfe8368131095210e4237845b0d4a12e4025803b008a011c17f87b50fa614ec3f18883117a185c29b85f50c762b3c2ec8af307ce0fac0838ec28a770cac75542ffa0da04c425484390d4a12e4025804505fe220c2b385371ffa2bcc1f5853b10750bfe8368131095210e478d83b30242012c02289fd06560bfc57983011c4e208c29dc21501ea314a17fcf110faa186c022804b008e17642c3865b08722bcc1958e1f029219ac3368a9f182a382c21a82fe8a6f011402580470bb230646ea8aff086640b460e44b9802e005400c801b10ee21d425c88630a6e14e6356886a8a6f11ac430861b0afa3df48368821026229ec42044b990ee1ab443684b908d6218225cc57d154111f62ac8e7488d7118c65444578096012422ac58d21ad114e0258045008e260a228cfeb1eca155421243d38c2640a4028437b8bf217dc7be89b086db27fc4df831712490ce62bf83b507d20f7a199c587013e27d2189c0a916750c36632813c852b2c842f840b7862602dc0cf8611138506e60cf89c3016e19ea0cfc1b9134a02dc1b6819f1312271419581b9134a02dc4c98295092e0c3418583e913ae37c43eb91c90e4619fc1b5846320da22c4223430d93260a541da8567138a161c0cf89890656198405b8313061a3be449b81d9066642a44db433383b2161c195862b0c8e16d435e853a861b06e44d282950ace125c4c989c50cce02dc189883509f20c344db837b0b1a14642dc846b09550c361da8587033e262419580b709663a743eb878b191a19f43ab88e3126e063c13882f30b22098c785919a852b264c4e2899b033e262419591dd0fae1e4430d8567076a0a5418583e9237e189434584f9136e027c7f38936852b159c0cf8989065647743e98e21016e0a5425884b30a6e26bc4db831b0b1a144481c88e2852b0ed40cf8989065647743eb87230b0e02dc646867d11c624dc19a89bc83733a944e280b70372) (ReplayFast.packedGroup 6 0x10c619383b9024e1ca42e785c10b9217446fc442f892e12aa1dec4fb14d90eee1dd83bd0d5d104e2bf8c6c881f07c40968ea284e7460419582728813146c2db43f79efa26020cfc5fd0bea3df40cf43f188da005a04ecf7d07ee1a844a686ad128e15f4352894b0ab624bc1f8893d09e61fdc6ed87d712860c743a587230f22182c4638575076a0fa419c8ebd2262134404e91c487ef0fdc8d9894a87ef24bc1fb84090932253449e84050cce0fc427987d70fa61e443e18e29118e0ed42b3840f1286182c233825104e23af44a3440f87e212644a6893d09e61f4c3e18e29118e1f5c3c5900f0cba0e0c49f84b10fee472c705894704fa07442c680f30ae200cc078813c881325041c1893f093e0fc434c8eff12950fde331894b07ee25041c1906d1e5204ac25591091a290fde1f88383127e124c51791f512990e0e207840912961a8c1f889470c2610244a583f70fae1f5477a877f0806181c8d78383128510262078409128e104c22c89408827118c20183f1081e184c2048947092e41b478d893d0a960efc223845122ce036408b87d7095239444588ad52139103e104894c8813163c4a6893d1c5a250424b86ad23450fde1f884f312790fc621b8948833305f43db90eb033213621f5d11d027d0f76178872705ae18bc16143db8c3229ea11bc32b046d0f66131834a87af16341f9851681df1e5c30786691c2a0c3c19782db01de07bc3e5849c86e31de45a6436f80ca322a1b4c6131f2e3ed431e435187320e746eb433b823604220f6c3650035004600881ec85ff004423942fb802234da16dc01106a10a2e0088c4284db00445dd426580222e8a131c01117290936008826c8453004425d42258022194a0fcc011197d06e6008828a832b004461940138022004a0c3c01118c105560088656819f0044067410980221da2079c01116a103ae0088cde80eb004464f40678022104a032c0111881018e00880f280c300445fa404b80223a3a024c011081d011e0088264808b00445e1403b80222e62014c0110811006e0088028802f004403a4015a062418a008d1b3002e0044025801501d622ca00ac011002e006c0248045008e00ec0dc824514fe2154130812106561fe43cc86890fb6005201dc335002d005600d88fb00290046008859b0075012e3cb8017a366005c40c8015236621d400d832d0c3600441f28690802f005c00d8681008a011c032804b093e01840318067064a0cac53f8131100d019e030801100ca018c1da801b0b0e00541f291dd0fae1c8c1ee837508ae2042031c6ad08b90186025801700361a0424f801109420184803882080c3006c00a861b10123e5c3e98e210096005c340849f1552457c420404b80ca1ab40314015a366005c00d801107ca012c0248015008a011c4408061094a1ab43558f5f10fa21fc2be855b1d0a21843eb87910b4213e431a82ff17fa21ec1a190d30626202a030c01700c2202c22e886080c30044030806707ee03ae19a81b8806b156434e4017808e005c0088045006a345200bc0eb0022005c00a84a1092e04d40258047161203e62018a8481d700440228047174a00d625384a51951006e008806100ce0fdc356801b2112019200dc01b00220114023803500c6128465681491a75018e02280471a29006e0318567008a00d422d804b008e12ac07580f91106006c2498891200e20ec0a48ba5157632840988431085e10d207cc045008e125c4488493163903ae255804b008e34f47978493030e220a032c03b0021018e33188c28077018403383f68037012c0238cae8033041c3834011807603e40088017002a006400d80eb10d5004607c8045008e2d4c19a80f9008e01145d2866301d621d44048011026212bc21c8f7d15722082008c04501f2011c5a9806500c6019c5d28061065e004201dc0f900760554084819510ee0cb40dc8808832b18a477d4109807603e46dc81550212313c0258db7071a011401a80b30b3606543ad83f0832b011c64c86d91fbd042601d80f91b72012c6db838d008a00d40598047193205542cd81951b6a10746de8433021208920cac3c91b7d055601d80f9009601140238035032a055466c8ca0832b36e41ec8db6830f125c448403b807603e419b887701d701140258f37006a011c66a814907b2328201dc0f9049a0dc407c8045006a0c94032806707d63aac3eb87d30f160bec0fc83690076227422b8525087622a201dc7c31dea03e4192806500ce061c01d84570a4900ee3e185870cba011401a804b0092354c78280eb112a12c470d85610e9a00ec6ec8d6b07b6382c114881121e20cec16d403b808a00d402580490076011c05983d907ae32846b48e0b020e08a40ca41878bea1e2c32e80f9008a00d4025804900ca019c26d852508760dbc2298dd907ae098c0c38dca84c703e4022803504c6027c40641878096012400c80650ace061c16c913703ee1802229c3d909ba35aa1b7c36f1f6d10ee27e879f06df0f646f9436981f20bec031806100360194033843b0ae20da4694894483f30c9475587d30f861f543bf87d71dea161c0228035009601241b784531176226470d846b114a3c142c684f921f20d0424587fb03f201ea235c06500ce136c292901088a7184c23585f508a6373a235c04b009222746e0878d09f23c1445442fb81f2011401a856d05f6))))) (q (q (q (ReplayFast.packedGroup 6 0xaa214ac14917c50a4612690f6848725fc04f8a268457165474f421b8a7a377a0fdc293174d071e7e582448387078410b85410895069e3198635098d06968a88d10832f25f44b3895d1dfe25fa0c6c24d232505d600e80230c5e17720b9cfeb084e109423084ee82ab0b0c7d481388297184c2be87711cf1051e18c8042818b1aa417c80c506a504660688714820b06347c84103868231aa074c38f06a10396148802301b2070206ec0490899036e2048c7a81a7180c0aa40c58c461aa417c82fe81670a4c3cb81a4814b0cac196809c80bf3f9c48f404381a602940218c9500be3134068810301ca1b543708e04814b02946d48043192a017c62680d1020600fc21684331b46039436d80b320ae0372059cd19008632546f381430296333c6ce80c51e51029668c80b30086325402f8c4d020600b401f8de70286052c6678d9d01ce01ec0748ee31a32010c64a8143199e036c6d28daf071a0e4c6d180a51b3d03a60d581b71aca0afc6c840dba17e036a062ccf50486031403d40dd9e7e367a06dc0431bcd017e0218c951a32036c0218dad026e2e1c6f390bf00bd036e0a18cce81a702cc68c4043808636ba067c05700a6117a062c1ab1ac9017e1e68da48087346406280dd0086368c062805f1e7e086c7e58d9f1b4a0f2c5c3405f8086368c0698da900be346406280b3009a0b0c06740d38086368c062811b20e6009408040439a322cfc02180e90236419c6678105189a00b40698d91028a051c82f9059180e3674011801d01b60b4c2f8852300f60ebc41983911a9a2d246d840d381d2419c66780d31a31041606282c281d303141618da9071e346402180c50166033c06ec533199e034e0a382c11b39033e6268da91a3200b40898ee31b223464089815f075a0852062c4410892368c68c80b31b520e3c68c8113085a1d8a059c0b5015e47f45c3405f8732017c7e68da48103083c2658d0c80bf0e3c1ca8da306b2367a02ec0d51fad016602c8b3d094a2cda02ccb3300b2017c54040599f962b8c02c805d1565017e1e68b2c80bb0524549405980be2c44040811905822c9c0698b2900b2069c0d781ab16722c5c02580c301d22b8a02cc0dd155600b40698b290102017c588804100ba2cbc08284b70966064c37d86ff019e071c0628b1702e62cb41cc80590d862a040598fcb152505ce1d380cb0b65031604080cf038e12dc259805f1622064c37d80dd155600b40698b2905822c9c020805d165e04148668b2d074e16cc57180c501d3053454940cf896e12cc02f8b1103261bf437b80d31652020408c805d165e12c4580817303ea033c1cc839d165a2ce403081cf162e144c0fd8a80819f12dc259805f1622064c37e86f709622c040b9808101ba1c043bb86ff155600b40698b290232010408286c30156033c59c850b04b603a206ec0d31652020416382bd14f21062069c08105822c9c08c805f1622017459784b7096a12cc258839501ba2aac06a80d3035e06ac59c8b1706c61cfc39c86ff0e4a065c1158a931bca0e945958b1306f1037602e8b2f072a02041608b2700be2c4408284b70966037439f87350dfe1b7c0c98197035608741158b171526030c79684508103017c588805d165e12dc2598b1b035a064c37e873702ea020459441759636017c58881ad096e12cc0c986fd0dee070c555817516023e4402e8b2f0e021ddc1538447167105d625b84b1053e05d20e1c05d165e2c6c25b84b300be2c440d681930e021ddc1538b390df61bb408b80d316522b8c082855102be2c5c05581cd009506361d59005031a072426786232101034e25b84b300be2c440c986fd0e6e01745978081896a12c4407405f80ba2cbc53c84b509620b1416682d51636034c08b841916520e541b1873f0e760a9c59c805f164217c42018b5e80bf017459782c5163612c425a82cd05aa29e4069841916520e541b1873f0e760a9c59c87370e6a00c408b82cf164e041458081b315c6070c055805f008602045958449166d070e0e18b65087e2cac596804315d5034e1628b1b05aa0b3402e8b2f15563e4406987190f1e0a5459482a7167246dc7118b00854f12cc258863503760e74286429580ba0d8421240d395562c6c53c84b10dae1bdc0698b0102ca0ae430585f100522aac59790bb158a01f40a040dd896a12c41b14081828e3ea4562405d88762aac53c84b709662b8c02e841b082a2c7c58d8f91052a1b7414f8b010102064c2298b11236e2ce2040c6fd0dae02045629067166d0176571843b155612dc25984b1165201741628b1108ae0d5a02ecb2901ba0174571843b155612dc25984b116360a54153860b08522c441abc1930dfa1b5c39b808106ae2b14595844320c910a615c8dc316010a9e06e843b08510a5653c81ad037606cc5888b3916020b3416a829481bb03741534457835603a658b83471679017621d8aab020a12dc25a84b309620a5c7c882c5162203a436a86db0df61cf40c9805d06c5114e53c84b70966106c20a8b1f163606ec0c98b11059a0b542f844519f9e2b12223d0bd004e3f8a21dc45108762c6c53c81ad088e2c42228c0d514f212dc25984b1083a2ca42238b1103261bf439b83571fae2caa223c2cd05aa105a21dca790c4d041653c8ae30216044c088810515562cbc58d8627156510e62be9092886b2dc45b6814916f5) (q (ReplayFast.packedGroup 6 0x381c7588953013a459c2e5830f22be048488a8962859b15f411b42878bf60b3412f8a37050e276c11b825f146e161c50442cd920e097c51b82cd050e276c2fd8f7d016e0c34185855b1bd218243e089591c0e456c7538a2c806b400c01a83c91b550c3614389db04be28dc2fd80b7059a0c3451585610c12256419a90da861b0a1c4ed825f146e17ec16685670c1225648a68a2d0b060f6a166c28713b617ec18c82bc854f051c05b428781de0a1c2a48a36850f02dc2fd8f570f2e241c86f895884bf0cdc0fd4249863611e20fdc6a11c720396350879b056e19e423581fb0c520a7c5a980e50586152488241fb8d42126434986950bca474a0f5c2870ade07ea074cbe5054e03a46f541798542359a0b9c34d2076072a0a7c1eb1e520c52095c49308e503d62a285430a823f9c44b8ff881d704bc205806721de122205cc60b08cd02967e98e2b01d60d9c078801680271aac35686a114020c2c29b837d13c60bfc4e787d70fa61f642c383b51dea1c8c3c587c30dd6004c4c3809b1c5223c407a8497094a128c4ec80b9068a0984707830d013a029409082cd181227841f140b993b223c44c389cf0a6e159c185885110a604ac83b814f026e377410880b90c1605f47a2836500c502e60b68537061617d44f682b92396132413e8361017226120a7c4050a6e17d45f884250c160d844f684c52396132427c827d02da39bc0b9412b890e378409e830d1f960b0c1a1814f113e2b3412482e507ce097a07ac6ad1e3641b403385430aa603d4253846d08e2120410b8fcb02f103d625483e5083604dc1998de104c20272009c4050c1e401c71780f5094604ac0978bf30916004c8dd437d8d5a38b422c89ce847f1a8435585a30d2e1ab45008a0513aa05d429f857f076a1d4c13e823f22b6027404f83df0ea21d3c3e187a10baa2d3c27c89f30aea0df211fc57f0d4226342d188f70cee38a452a87c9088e1e448fd40f386a603cc414836f00ca005c11f8e3e889b0a7410a43bf821600b446e41eb83d63d4a0bac44d0b3618c44ee85a308c6124c4f48e61092e18bc1d683bf02ea40bc3058e9b213a393472b84f0889b168c2fa918b0f8e1dfc3e487910f161d2c4ea857f13ba11344f4840b092e18bc48c8b4f0baa3af4598827d13e613e41b08fe71a5a13540be8066889b168c2fa918b0f921e444ea85d50b4617d48c587c90e462754223853f1ed90df62d1848d13d2134c78f817d06ca018c226813c84cf3bf4133907685470df41514109823a042234ec3b1023e005a0cbd1b3032d090e8d98242887346cc21c405fa366017a1bdd1b306f50db68d9836c8d3346cc3f94697a3663a2a32cd1b30cb11a468d98e828d1746cc6f64681a366319a33ed1b3119d143e8d9850e8cf746cc63f454fa366153a33bd1b314e519d68d989548ce746cc780466fa36621ca336d1b3116d19ae8d988b88cc746cc41b4657a36621c2329d1b3118119368d988168c9346cc4464647a366222a322d1b314c5190e8d988be8c7346cc4b24633a36625c2315d1b31271189e8d9895a8c4b46cc4e94623a3662652308d1b314bd181e8d989288c0346cc51145fba36628d22fbd1b3140517c68d9898a8bdf46cc42d45e7a36621622eed1b3149d176e8d989e68bb346cc52245c5a36626fa2e1d1b314d516e68d9897a8b6f46cc53b45b5a36625fa2d9d1b31471168e8d98a068b2f46cc5374593a36628c22c7d1b314b515de8d98a1e8ab346cc4bb4555a366289a2a8d1b314e914f68d9892c8a7746cc3ff4539a3661ff229bd1b313fd14c68d98a0c8a5746cc5294529a366292a291d1b314cd146e8d989c68a3346cc4ce4517a366269a289d1b311c914368d989b88a1746cc46944fda366243a27ad1b3120113ce8d988f489df46cc48f44d9a3662492268d1b31479132e8d9896a897f46cc50944bda36627c225dd1b3113512e60978224854f0e6c1ce8dd281ff03fc205849122920a9a24ed121097d08fe7e5823f1bb9126e16082c31f210a3e147913e89171044202860f03721efc0bf8d0e890311c4236804488f712ac08484ac88e70ee47bb87c90f8214ac658446b9dc212ba230c3b506650d6e1ad801a821f042c0878d1c831b163400b8519031911760e987050f12081a0f4c1e922d1115e2fc900b1f39110608d844102a9114e2be8bdb0b4111466c983cf170911360768224834b069467f43ad8e1a125c03a83ac888f13e427f8446889713e427f8fe711bd111e2ed809c83530a1448a8dfb034606a423d443f990e3ca4674443b865610a60938530884f0cd47bc42bb8c160aea17cc2f105f1106e21285fb0281105617882850c5a0cd489740df841a0a9203ac5ef051e037c03a43f1805203ac07880ed07e106660f1819887e3182c00d802906ca108c81e83f083330a3c0cc44138036012462344098ace17d4795867682f3084c71f8179002d0f2e0228c92860f19cc33a85c30b8a14bc2408306875b18bc57843ab99f6340a1cac58113d508861108bd8871b3244548814d18090c36890830c802b156c00a43639afe0d665fb814d19f10d5e08e804486a308340e28b770549001e0038fd085ff13cc4e742f9866a0d3216ac55d076a104a166c09f139d0b1e13d8e7f03aa0c5c8be42bd9efa02da154cd4b1aaa18d46ac42a794e212420cac55303e207bc0ca429f897a) (ReplayFast.packedGroup 6 0xe61a2807918e2000402b8e71052e0ba438f8c13003e00bc01f8335000a07140a4805b04f2028c17d80391ab610d460f85ad0056194466a405b81563b2a02bc02f007e0cd4002834500f231c400081c500ae228c039827910ce02ac0658149086a3354015815f18e21bc43798ac7210a30b42678c1080af15b401cc02f066a00141a280790072356c7658277066a00040e28345052e4344476832f179e2e946b082fb095e16a4019403984ee029a017c335000a0d1403c8c711c1e0d145bd802b1ab600bc1a28dd0805f00fc00081c500f20d141a080cb215609e46a181bb05f634ec793839d1cb9002e1c4839907360e4c00b8cad185a326c08e84cf0511001600580c10002037c0028079068a010c0178ba500fa04dc8568cbb204606f45dc8c31053a0f8a017cc13003e2c2a002c3451902002c0608dfd0002037c03c834500860d04002400b818e0d1411e80951749001661e8e1901a21c540dd81ad1a8633ac28881bc800301e41a2800500fe002c017805700b600045bd80c7012a00e203fc005068a01e4017805700b600045bd8afd026e08645d282cb05a60b0c20b8d411a7610642248c36800333940d9804305360004826402f86824014017405d8b360a92017c079068a001467281b300860a6c017800b066e0d0419a832f0cee01741008b7b043201345ef807f011a417404c862b19b60272046cafd00a6043463883bd087a30f203fc0c715fa073415285ab0b4e01fa02ec32f00860cd467281b305360c9428988c511ae07640468ceb00ba3ecc37a84f90dee186474e87190faa0ba4175877f022a2b3a046c589031e08b438489fa80bb350c67281b300860a6c67582a11f661bd437b84dd0e3234ac17482eb18e20174793400580f202340d9834500860a6c088800b066e0cd41978b4b05d219dc38c86d702ee015c05e80b5015e00140838ba5086a2ed409b86051771041e0738ee118d1001608881b305360ba438b86fb064a0944167800503ee041c0b08a59032608bc72f8ea682ef01e40d9834500860a6c76540018dee1b3414d82010002023a046c345011a0d140218079059e0b2c1698d4702ee33d45f14177961e05146628c35187e04dc5be8d5708320f3c6a84171840e02da056c67b016d0236641814902862f8c0738cc48017002c10c8079068a010c13080ad02e2002c0738ee10119002e0b88079015a09bc13583450086002c14a804d022200bc14d81b305d21c7c078801707121b0c6fe8d7c801705c403c80ad03ea002a0b8c2cf00f202b408881f5068a010c6a38171042a30d461f417180f20d146a380ad022209bc13581f500860d0408b801707120014587817105da10f41548061095d05c63908767161e0b0c21e842d08be3552002c111005e0a6c17487190dee05c47d9800520ba02bc05a810797de08645c040ad83ea01e41a2804306822bf4672829b036602b416582cf05a633ac15084171f6634ec37b8115209902b603c83451902041c67281b300860a6c01781f505d21b7438c8c3d0dee05dc7d984c119d616fc073834517be013422880ad026e2dea228c27100f20d141a0905d0712011408e8d3b077a0e3c2748d2a80170d140218111052a0a6c0d982e90e321bdc0b8800b1fea2ee214ac2951905085614d82e90e321b5c37b8214854333946758c3d151a1c747d9408d95ce023414d81b31d9508560b88fb30016413c6224039987a330c01c8ce4811b320c0a18cc480f30d041a28079170a342c10c8bff028a33341a283411a1601e45c2804301ce01f45ff80af026e312c10a82a11616352a03cc341068a01e46478d0b23b6050c0738ccc80f30d141a08d0b016a12640af86ef0d9a02340a08341068a0b2c0218d0b016a01e41008d4b038a2c9406a8117011a11ec6cd8aef0842114224ccb25022637bc5e0843d1b3101e603c808f199a01dc0738bfe81bf071406f448b9e521272244c493153511e654c89ce87e3275c19f830a853f2d4c833829e877b342c69d85b11a8509b613e850d062e13ba132c29304ca04b413642a79efa00d415385b6806b16dc356830b08d628147be80b7006a2ae44be403588d628142db86ad06163df405b8de90f921e443e0831904f6067c2ad865b006a24ac0ea8cbd077a15cc5368fe709f20fc21dec121076641dc52883b9144900d62358a050b6e1ab41858f7d016e37a43e487911dea0c640cf818122b629841858a6d0a3e0ef401a43f18baa28920c0c26103c215d4784821702fa0604049809107e111ae18785b70d5a0c2c8af8a51144a067c09084930bd911762a9918e81e70194257403b807603ca212d02d0946128469a441b8a0a140c18543e7960a2eda1f1c1ad1d950f7e103867a87b7019474042dd89360b721dfc55b0cb6185427f857b0bf2014430e8dc908a62cd41e987d5035602fc173829909be1c421becf57062b03944688607062a34cc1be88f30a921164495437d8c0e156c21888fe862b039430388d122be23cc55c8cd0861b06b442542cd80aa0efa103c31d062e17da072c0e5059a074c2c08253061a16dc32d8f7d016e0c7461d87c90e0a081c02c8788861b0c341968f8d0fae1c247d38600861b0cb47be80b7063a19742c082530abe38a42fe87c91e86172422e42cd81ca25f418a87c1061a03944be82cd0b710c562dc8e290579039619b80e4861b))) (q (ReplayFast.packedGroup 6 0xe40c7804d061e00be0178536809b00cc2ac825f0aa2164c30d832d0072063c090804d0a6e457c29483f900af1dac2bb404d8b1239dc3e98e210f7a2424128875d0b8900be01787a8807300e412f855080733df40268593006615642e280390a6e1a0430d916104f622bc09087d70e461624214852920ee0ecc7bf85768073015c02684db065e3d5c3ce830f1c2a00e42a281ef0bae440403782f50ea9015e2e2804d09b600cc2ac85930b1e015c29b832f1eae1e7470a84d90d22147c0b3832d02de353a02bc61b22c209ec3eb87d5115e1f8409083f90a523c9483b404d8a4618b4026828505e20b74393404d8a4618b401c85370066156419685930c36171413d8429115e13dc2944039865e0a34215830e8067164c19a80330b8a21342a8861b007214dc195804d00ae148c8ad84d91e9a460202bc32b0b8a3a743e98e212302136413081c7038501364268551007214dc1958593031e068c2918b570aed00e675a8593109a154401985c50a5210ec3cb8536806f3cfc01080270bbe43f42a29106806700cc1b88550806715dc20a85930a4603bc29b832b05e20a1419a8b57031e0f74723402f813e15da016c6751ced0066309861b050d005e1f9800d8d5a12ba005c2fb04e209d413b8bd301e21ab407940099cc60c240ea850a800f05c4056400598062ff414e85ea800333d40008005059e071403c834500860d0402680070012002c19d811b065e0b2c21e8e47001a036483390651fae287400b84650089005e03c83450086153c14e8c5a801b000464b8138801701e41a2800b000a0b3c021804d000e00246a0800505a60b2c03c8001059e0d1467581ad008600346618017187a0b0c08b80d5088a2bbc09f8b61041a182c7384017853a4562006c00505a60cbc03c8001059e0d1467581ad038a010c25780cb186a30f41618117088a125c00b806116c235841d38c2e80170d140218079000a0004167804d000e00241a080af001600b4071829d001a30d42d881ad198e35bc6b880d9065e44142428141173a133470c400d80f2001416783451ada06b461a80428017001c0a28079068a010c00282cf009a0024006800b18b2335c6fb811701aa0b2c5778137172237d421083cf1b9900361a2804300f20014167804d000e00240dd81ad198e31146b78d7101b2045c1658aef00c204dc6b58b81084225d2005c007015e0d14026800b00f20444000834506823e440af86f10de61c6c82b82ed218631443188c5d0fe209c47ed400b800e01e41a28043000a0004167804d0012071408b847b000a0b4c165832f01aa045c1618001038a0d1482c8aef16c2182c7388189041a007c21783ea801319a43338afd162a04440578145035a2b445b180d9026a419c03e8b5d151230d40158aaf0586112401b8b54800f0cd41a2800117be2a94003800d00f200141678bef035a044402681c50086002421e833b00162e7c60d8c17005a0a74719400997be2a9400681ad022201340e28c1f186a2e7c08b801916da00ac01780cb215609e400b80091852166c1c48c1709ba015a017cc1f17be013460d83991dc500665528351095d00366ad83511975002e2218fd70ef2008c868400780f20d145ef80050002010c1068d5b000e305c004844d173d00261618449184d001e03c8345000200141678bef035a08345b68d5b04e207d45ef81110086001c5cf829d1fb21c6402688db05de0e441c5863118523f6c6084007868a00041068b6d0056356c03c8bdf02222a940268005087a0b3c60f8bef071e06b477140058002071403c8345008631c400281f504c209bc106820f0416002c01f800d0292006411a80071ab62e9421a8c2d005606ec0048165037a0b2416881191772035c0178c170722397431a8417183d00be725808b06b500260dd802b007e31c461881191772002460b802f183e0e74697402f823a1782004c02b1ce6416c367800880332a940738ec8800f002c0068149068a00141378261179e0004105820f041a09c40fa807918e2010c19b82351ab62e9421a802f186206b408c8bb9007200cc60f8c17035a00ac01f838f086600643628006805f05941688b2104760cbc044400d868a00141378261179e002c000820f041a09c40fa807918e20714021833715fa2dec11a802b1ab62e945ef8077011e1b3c3a286d90dca1e9461e802f1a8600e469d805b01f600340198d2b071e23641bc81ad09b606f467540338b32082c1078b5b00660c1202dcafd085a3cbc1d284e503e62d6a01cc3b106ad00be01f81bb158e341469a81091a75002e1a28c81000200141068b71016a2af410781f500f231c411a8bb500ee023c3669070800b0cd47078079068a00bc01c8c85035a0104640800516e202d40158c7100163b8a02bc63507c1002e017833500020d141a08057194e42ac65a800b073a32b2005c0570016329a02bcabd07360e4c65a8c9b020a1fc2005c0cb1a2a071400584a1194d00e60008345066a06f481f8297065e0b440178c81000a2dc405a8079007206ec76540399c9232d402d8511047100be19a800100f20d1401780390376015c0de8e4905a20cbc0a1805b01ce08e42888cdc80b740fc3078165185a34545d28b7f010208ec0b4808880af01e401c81ad068a30c41a28079007206b419a81bb1ae22c5400081c5018609e485a85a7010d) (q (ReplayFast.packedGroup 6 0x166c4e640f581ea004a0b7c3db002505ae22a801282d30634009416798ea004a0b2c59b130905861488012818b0314009415f87ae004a03bc59b00ed053e1b7801282930f6400941478702004a0a2c4690025050e1a58012827309a400940db81b6004a09acb69002504ce2cd8e56823b16bc009411b8b36192a08bc24d002504365ac80128217166c45140738b3601ca084c48f0025041e7568012820b166c56e40ff93f2004a079cec5002503ae844801281cf45e400940e38b36439206fc59b1c250376179801280cb019400940d78b361d7a06ac59b0a4d03462888012817b164400940bb8b1a004a05ac571002502be2b68012815b147400940a78d5a004a051c3f50025023e1f98012811b16ec009408b8bea17f405b4089895e345c238846300f602ec0468c570216022c0858088811b10741618cc9026e2512045cbaf1f5206d43324089817613b2040c30f0526103c014915f04ca0484094801b010e004c2a4808904fe022c3058407084604dc231846d032e0234040848103d6061a046c45b0c263a143ea877f011e18ec04682e309020d22047c5f90bea18aa046c63b0c6e0b8c27c834921a2135a045c265010e1524009812122be022c046847d099611644af408986c20d940458089011b16e44b18f6312d1022e2da89671ec625b2044c9cb1d0a132c73d895e810f002c356834e810b38a4498408181ca234203fcb97158101de2ba8198802f11b400b40758aba0e52037c60f0351016e2fa837a80af1034151404d80ea08a2019c1cf0d3900be24986548027016c07780330026270402d8013006600bc17e804d00ad00be02b8493005d016e02d801300ae00bc019806f14021f040938eb1092611fc51040338066015c017849300ae049c02d802f060e1f047588e3506060c940fd405b84be00bc019831b0632015c09380131382249c3068f6314b900ce01780570926097c0098a01005e015c0198a3301de20ac4e040338026015c8d4804d1381004e02b802f00260c3c06981210616067c30984931c21004e01780771efa261c2fe84370616184c009805b006611e2009c02f00ee3df44c385fd00ae004c73d8ef3084e3e341c189d880ef015c01781271f2a124c418406f80ae187c017405780ae01bc3178497086e41b42318e611d36019c1d680751eb2154c2a590dd074206840b5860b130901be02b8403005e01bc526807713c6193c16d8a851eae0c2c4d185f31216184c18e8bcb0f82381c60540779efa2934017884f134501be104805780ae3df401789a30bfa01dc7ab890b063a01fc526806f0f82381c7c68ea712c2093c520407f8a9201de12f802f1346278c18c8a290bfa293403787c11c0e282a037c02f0ace19c202bd15f00de00bc21b830b0bea01dc7be80810fa61f0c042803300ae24d403f833504c20604213801306920c6417189b5239a373a042ce09005d0206185833f06560bfa03fc5870b06285a03bcf7d00de0dcc4bc8335086e457c5008a21005e270418c807900fe02040c0802f06e610dc037915f138225e403c83351402159c5348a33124e075403b4081946629a41ba802f14020c6452e851f09f6368203fca69070e14847f683850c1641dc036807114ba099c7d484fb071901e619a8dfb1fce00dc87d88ef17aa0e94161835c80ef2884017865b0966161403b812120ee0ecc2a9854b0782382c883878709c501de017831904f60c2c2fa86be80df01bc10e8373005e10dc185915f16ce3df403b86130b123ebc3eb87d30e121c8c710801303b22aa44cc8991013e3dd41da85ff0f523a4c2e8818f136a398c31684f680ef00bc11f9173138101be8af837300de28040178f7d028e2702037c373086e0c2c0378f7d005e1014309821d16ce162434187d70e12199c03b81d90b9a26447ba825108ce158c30589ac80ef184c2c486830faa1dfc01785f5139e00e423082e307ca18ec22d84ae80df08740778f57051a0cbc0a7802f065a303c04f899121be23f2030c2f10071016e2b3802e80af00bc019915b126900de8ad90e11bf6068c5a18595006d01360178a011eae1e5c493897908e6288201cc35300020d32019ce5506320c6c470402f805e1a842a886ab061600e429b8613006614a402b8325066a1564093804c80af15dc01786a10aa21aac1858613006614a48b387d31c423a443eb878b007214dc3428cc10ab23df41b6915b04c2070c0c08523038e45942c74039805e1a842a886ab0616184c01985290cbe00e41f887d70e120a341978f571c2a1e5c26c81d10ab216242bb80850772027c7ba8a95197207fc6004039805e1a842a8832d0f2e1562017c02f00720b6c01c8437061600cc294802f0a6e08242a886130656049c17c8559009b1cb402b4039805e118c01c84af065e07941a7879702e500e621b830b005e08242a886130b8a14dc13d80330a52049c4578559066a3de41b68d390b0e15da019c02f092e15dc01985510072156402685371bfe04cc1978312809b15dc01c8559013e00bc53e85c50066154413d804d0242394a026c1d9065a22bc3748613124500e60178a7d0b8a00cc2a8857700720c4429b832b13ee136420584910782152c317833522b603fc0f480dc807300bc19a80ea80670acc017c0330ab2097c2a885930c3600e40c7804d065e00ba026c59304be154401985590c36) (ReplayFast.packedGroup 6 0x37ec2cb406384be16cc2d1852b076e049c8ce825f0aba3df402bc7730d12168c28d80570a7a19dc7ad40578eda1dfc3b787911ef2456c21b80350b2e17e48ae404b9e7a1a3a024c6610b6a0764193855d0aaa090c1da83e906721d447058b411dc22a5201bc661050e181c65b85c280670ed41db853080630314053804a80370cd401b4013861e19a40098e151cd615142a9801b161a040c018401b80260cbc1498129081e006c70a828d0662457c2a4834f0066128c02b849e80673d4c06e4031865e0b5c0df80b280270364197828d1eae19a4031833105263854019855303e218bc024801b00263a6c0a0844908320d7a009cf57026e2f4c0698e1503e203641978f57051a0cc401981371ea60a4c21680ef006239ac0098063000602ac0638349058a32940828e9b0102118c224822100fe2f9c074810f00ce06c40bc8be080cf33c46bc82cd1af5018e06c80ef065e0a347ab80030cd20cc414980131c2a00cc706855303e203f431780670282106404081950826422c03181711b660b141b1877d079e2b22033cf57019100ce019853300bb002c1a4404d979a2f5a018c91321a20d22001c04d0062000c3cb83250a92127402e84a90956383435580dd1eae0a4c0968033051a03bc07c862f0092018c2f9844f05c60d1c1b5835906fa17a4040832d1491017602e8325000603743cb848a80bb0c94001849d08c64192026c325002500c619282930062000c3cb849d025a013406e853301b20b147358ca4809b0c942454031864a00c4146914e80630c941a680a71eae1e5c1a480730216000c334819b19c20a34316805d0196065c25440038f2e0c94334803109463d5c146830f1c2a103c09482931cd6154c00d804d0c5e012402b80fd21160d7c20c81410006329464982c50691000e026862f064a0a4c14687970006018e2758348800700c425184a5061e04a402683250f2e0a34149840f0036015c07e908b1c2a154c024835f014e1aac17a80df01d23ca40778347151e0b14334862f083203e42a480810c160cb403f8ac308d605340018a5717da06ac5fc40578c5e015c0e0404da2be152424f40338a663ea4085834880630c940098f570f2e0c94187834f216e00e401380cb02e500ae195919f0ed61f4c2e98f98804f0a7c25740258bf204ea010c497003d006601880a7003e006401284a1088200845d24025814e12bc084802a8043006401880a7003e125c257906502650066018915f014e003400f8497006600840128027044a04dc021804d095e47b405a845b053e006464983250d0e02343ea84f90efe00e4171863f1db6001a026c405003e023c25090ad15b2012e01d82f7007100ce01880a7003e125c0d68405014e007c09b8033016a12845e2403380c604bc00f8405014e125c33380c9012a324c25791ed011a01b4839803301764802018c667014e038483b8f29017a099c036806900d6030c05191ed0272053a006c00d014e002c04680a30057023c1318038801b007c3338405014e002c00b802b001a128409a9077025e00c4019804b027202a2025c0eb0cce007c20280a722be005c015800d0942002c09a9077006200cc26d80ab025e125c238909500fa01ec0668cd5026e010c01c8bb90cee06a414b860f03722eac1ae83551e6e0ddc695403380d6002c05c85248063002c053800d00660d4a006c0a7002e04240068263023900ae056846f1cb631dc08480f10095007e00f862f14fa199c0338e6108220eb402685530a9600ac3108e9b08c6182c817909d02ca43aa015c0a723e5007e015801f0146023c1318023814e00e200fc02300e2019c00f802b215e0374192833d02620f9401884ab0bc61a843e280010d560d0c026843f18062ff40db8c350bd604dc5b781fd0202021c1088de123aa0a3a043c3150cee18d40434101856205ec0b6817f062a069c16c403180e2019c00f802b215e008c423402b882212a483984ad00e2019c00f80230152037400080a7068610fc5478c0317fa00ac6128f1b1c86150c2a585eb2402107420f811a80572ff40db8c2b067a167c6988833000a04dc20e839702223b8c018802b171101c6033801f1e36152c19a81e88047019c0118101221201a403884ab095242cc05341618c02027c2dc41559efa188a08bcf6d0f9e3e1a07fc22317bd03862a182351e1604d206ec1a1181903565a78554816b12bc03ec405094611b42378471016a06cc03e8161022e023407f80bb0392149483f860b01c101f603e80b588e211bc23684a30cce03742439067016a0354099ccd5086a0f3458e40dd88e2128c24b80dd02aa2e9206ed07707821ae46f040d584ce3ca478e8641011201ac06a8547026502d60b080b501ba045c046854d1e5207e203ecfcb09460a7c0d9807d08e211bc23684050cce00e41e580890576038a0d9cfcb0946125c0d6cde3174906a62028667055a0aac4668a8283432be45cd41658572059200ac57b09fe00520ccc5f50bf217c20cbc4170281064e6488ba9032505a67c2821122ea086a0afc0b502be05a20c9d03718e503960728606831b0ae422e4029851600a407681ed0845062612381c71f09021e229852d0ab6157c27a83330a15004e043801280f3166c03c4017802e004a0c3c59b07e1003600680128017002c009403b8076004a0bbc59b083505ce2cd81ca82e3)))) (q (q (ReplayFast.packedGroup 6 0x33c07d85a5155a0ea40ab4063920a018a02dc0550a0213fc283850909f200ac19580510fa638843ea877f0fae1e44014861309fa145c32386490bb213442fc915b0c722424090813f027a024c0608075120a016403482c280b3048427c8ba514fe229c25180010686129444f859f07550156015832b00a21f5c3c880550aba17540148f7d00b21f4c710857d0a62245c5f4814b003a12fa02cc059029e016a02cc0510fa638843eb87911dea15f459a83d3022a15742ea8aa7237e0dfc311866f0cae02fc1f687610f02053c14d91ab097d0156015832b00a21f5c3c880290baa13d2021c32b00a21f4c71087d50efe1f5c3c8857d1f0e1e9c28581d10a5e0cd4769915d09dd00ae7be801300520664279802b1d0a1f543bf87d70f221c242f785e70c2615f402a8001066a027402c84f90a12010c03d8067068614bc2d283e507ce01e669f8d09094633da021c5070a1213e42798055066a02740cc85f11d0a1f6437587d50efe17bc2f3861304ae167c482842500860c8439886c500f20b9c55640798bce431c0ad809f0c49010e021834303490166279802b00aa0cd404e81990be23a143eb87910bde179c309857d0cba2cd41e982e505ce024412b8079237e0e647f086510e660c8402c8d13079a0f145b987930182087c5e840798a5a1674199862480ab06642f785e70c2601541288261013a01e4048c55d1b9101e61288e850faa1dfc3eb87910e1217bc2f386130afa1424033852f0b4a0f9c6908d2509460d1c03bcd1d0c6a3402033cf750c49015674287d50efe184c2be8349069e0b8c6b184e7073a1424223804519e235fc1f384a51af1011628482570b3e241468d84a51a4100ae192868b08fa09840c4915b097a060c1a4818f04fa066489240298026157c014832506560cb42238e850fae1f543c88aa7237e09443bf875d04b600a419680130656111c0cc86130c6e17c427382e705ca17bc2f3868b0732194437f8e850fae1f5477a878b1cfe12f402780550056006c13e402b8afa197427084df02c60642014c013005201443ea877f0fae1e442af86130afa00ac02285f904e6179c2f7809d088e0cd46e491bf09ce0f4c8a581b704b60e6417383af0d8a347c3ba849508ee03a2022c02b1efa00a402887d70f1618ac28c862300f24684286402b9efa004c02886130afa008402280550be20754093802b02a9015601087d70f221c8c009857d04e618941f481410ba9011628b82730bb500a602887d70e123e9c30980130c4a1a340aa401d8026182c0c08077029a01540b480d30c7202743058575005200740f38091220a085c0788127008a019c1b38f3a80ab182c03b814d0026060404e819f02ca054c06e80e3021e04441db8493091a0c6468987c90f821d2c3c88eb107aa05a46d383d102263b8c8ce805482d3118c002416581f211644b141538afa004c0c0809d029e054c22c893082a7184c53d4151a22e460a0a7c60b00ee053603e807e8283176c31285f71eda111a09dc3e908c22adc0404137929e272476a898e80af098402b813720ee063416f407d803e128403e413584be295a01ac25f006904ce12f82a68263097c0ba412f84be1a5a096c25f0a7d04a612f8676824b097c339412384be200208ec25f11ed046e12f86448233097c4b9411184be2072087c25f1035042e12f89dc820b097c4cf410384be286a080c25f12ad03f612f89d481f3097c4be40ef84be2892076c25f140903ae12f8a5081d3097c24f40e384be24ea070c25f13d1037e12f89a881bb097c4b340d984be291a06bc25f141d035612f85b681a7097c2da40cd84be16ca065c25f0b45032612f8596818f097c2aa40c384be14f205ec25f0a5502e612f851a816b097c4cb40b384be26ea056c25f11cd02ae12f88d48153097c48140a584be2442050c25f1241025612f8802811f097c4f9408984be2852043c25f12d9020e12f8a3e8103097c4d940778aea01dc0be81e30016084a03fc60b17e200a407684b880e7174c7c04071a02e054c7ad406f83aa0764285406d98be153a023ceff0d31001603684a300da01c41a1804700de000422d80731ebe00140a0841d171900165fe8ce918060cf409b80050bd620cc0db811918f901ce7e5813f1f96020c00983ea80e301bc023801302a203740418fcb07d501be8328de280db01b401c806f20ca0b045df406f80da345465990bf095901b602382b7093d01ae1478184808f199c00f84a3094211bc035811f1efa1014236806f008e01b4044406f88da1284251806f011202e4071406f8002383c14f406d80f2035a035c01f094600e2034c4030149019e31382410c71018e050815880af09840b4404984be10e4024825f0b463df428d827b08c6008429581270cc215541f481170b6a015c1b08f3b0be6180c30585b70c8a140416a82c7066a131c0e8853d02da0984737824b0421015e2d18f7d0a3609ec1f480210a56045c2da8127076e157421b85b715ca191419a80570302120c29e86770b9e062a024c25f0b66168c33086430ca615740248325066a16d40ec80630aaa090c1da83390ea21d647108e0b0d7a12d425b85d11eea08cc70e8fc3024a048c35a406383b219843c185548093097c2d985a30092018c3338555076a0fa4033867f0e9e1e8421b85b70ea603542cb864500de006a033c36b06ea) (q (ReplayFast.packedGroup 6 0x3342001c19f00110006004819f001e15f4004855b00060cb4012801504a200043eb87d50fa6004c38487910efe1f0c11885a5154e41e41f28e0f003a3df400d8613007e400422c83e9026e00dc00f802107ce009c002874300ed00767be8009001e000c19680150fa61f0c83c857d0ab6009412887d70f22169400983e900d9000e0078009000600543e987c320f2462c0148009013a0c640078003002a1f5c2be8f7d016e43a400e400380060cac04e40299eae457c22c88cb1efa021200ec00f0afa002404e8237063200747be88c4803b3df400e8932804b003c2be80090ab60cb400a87d70faa1f4c38487910efe1f0c83c918b0052184c01580251eae43a401a8a650b4a118427c8037007a00ba01ac0090ab6003c19680150fae1e443e987c320f2462c014803f0afa00ac01290e91eae1c241f48037007a00d201fc57d06fe142459a403d808200f411981d9107d00de007800908b23df47ab883d0632209c0a78824806b0024007832d002a1f4c3e1918b005600941f683c507920f943eb879100ea3df47ab90790052184c3ec86eb0faa1dfc2be855b0cb6241401a86c50d6e1cc4021859f166a0f4c02780370e820a6414d804500922a2c5698ae9236e00fa024c2e10f261eb40ed81d707f9011657b804d043e1e4a021c00f0c260cb4004855b1b9233cc6788adb1c7613e40a88ced063e33dc20e82ae806b0fa419680430b3e00d2021cb35022a0f4a01ac32d19e22b6c71d815119da0b9c1fb402b801e002419680150fa61f0c01486130faa1dfc3eb87910e121c142be855b1c52081412987850b8e1a6c11885a5035e026427c850707ce33c456f8e3b19da417467b830d172610f463740258012003c19680150fa61f0c83c918b00521f6437587d50efe1f5c3c8855b002600ac14b915721921fb43f582d9077e19f40128255006a13e428a91bf166a0f4c17383990c5a3f8401b847505c60a5c0ad8bc901ee01aa01fc0b1043e2b5c3d84037812e03048de8158806b0cb40128255052e184c01791bf166a0f4c173829b07323f84671903f079a2afc0608b78805f095412b85070b3e2414212802f006a01141a7403586860afc71e8ceb1dc203fa017c0390756129476b86351a0d0096309857d1b9201ec2d2802509f20f941f38cf11c7601e2015c0130012003c19680150fa61f0c83c80290fae1e44384802b005e3df446b81d91eea01b2017c00f00120cb400a87d30f8641e42cf8f7d08c201b2015c32d0ab62a9c8df8b3507a6095c12a811507323df43f487e720b9006e7ab801a8053004c00dcf7d001e00242ad80b722ae27442c58460802b275c007c0090ab6004c007801501da03e401a915700c202da00acf7d001217d40078013002a04a483c87c90f821c2439187911c6a04a400d80290156038c0808071067100a62ad9157064e02b47d380b48037047404e91fb01f9005600780090ab6006c00a80e31ffa1f243c8801d010e2d3c08040158bea156c2c0915703b2005406f8021016a001404f813b06721d3c3d085d509f2010a00dc013013a03f42fa809f026210b4779800501c20ce43a787a10baa2d3c27c8043011d0056093802e801f004c0048335005617d4007915b04c206241a4818f05c60bc416290ff038602cc13e83190051003e0048013005617d410e8f7d025241e43e487c70f221dfc0078123012a02b400d80a10c2a13fc00a8c9d22722b3c1f783ed022a0b943b0401b9fce13e42ea80a8801f3df42fa8013025241e43e487230f8238d43c8800f007e00dc7f384f90baa03f40ea804901ae008400d4049824e01cc389403f8bea004c09490790f921c8c3c587c11c6a00fc3e3877f066a12cc2bd8015193a44e41288259048a3f1409683ef23620f141e38b751a4e3b2a01fc0130252063c0d184e1014200de059827d00e20ce4081400f866a004c01b803f1f26003c5a5403f8bea04a483c87c90f22175405485f520f21f243c885d51dea02d473f8088806f13e47f38134805704cc07640299f96064a004c00900260122007ce4907b9002600980090bee0cac0c3800f0fae1c8c30081610671003e007821d03ea004c00485f7065619b4335857d030e1f5c3e987230f223a447108f7d016e09ec01485dd024e1e9c0c083ff1f36077c0ee861108021ac438786010baa026c75e817704b900a600980090bee003c19581870fae1c8c0f082610042180419c867f012e08ac32c400f802600242fb832b0afa181c2af81d5001e17740c387d70fa63884025400f8012181c07280130bee15f413980b7082a002400985f7004200dc30040098c2600a4015832b00a21f5c3ea87d30e121dfc710805509f2142428384ff001e00847be803f0a7614e4289805f09ea17e413d806f0a1600247ba812104ae04fc09e890501820b0c02c40439a4605f403f403f801e0154280814f0a1e12fc8ad83e908c2132a007cf7d00aa140427f85070a1200ac19580510fb21bac3e98e211d2200a402d8685024e00fc00785130cc60c8c286872f22b618ac7c3872d05020a0c1dd8482801f0cac02887d90dd6049c01f87d31d220ffc71085f904f610ec78c890900863e6c29781df03ba100400784bb0302193201fc03f007a0572007c0510fb21bac3ea877f0fae1e4439186130afa1acc00786b10eca1b9c3a386d306f219fc031805307de) (ReplayFast.packedGroup 5 0x400d8297086e003c0e780a700ca12bc1d880310026002c27c81671cb2155c09c8015000604a400880070012007c231810a803f000400180a709f2080c0528023015500260018083010e124c00440158002003c0e78065086e029c2578e590272002c1d881670aae006c0188013002a008416c801f121a0f7c30388f311a2008e24983c28043000421b800f039e004c03280a7095e0ec4018801b0016059c2ab8e590272005417184f900420c5c1018329099600144b44021803610dc00984f9003e27944f784890bed007e0008437001e073c0098065014e12bc1d880310036002c0b385571cb204e400a85871c6d005600782e3086e13e414b801d002a18944e8806d000900560008437014e13e400a82030c26284200ec4f511f223a446488ff0926308200dc0010031005600080a709f20c5c55a820312a1004600080a709f202a407e82030111003e0008022800f000400980c5052e003c0238006801f00042fe8013018a003c0088f1513bd004600080c5014e00440418a3b000a2ac4171814312bd00462fe8f14801f00042fe80a7001e0044101832500ba0b8c78a80a5000a2432008c27b0bfa2d1c78a80a50c360ad2007c5fd1e2a03844f288eb095e186c22d8456801b000405340098112020423982d8800b17d42618e088007000405380010006031406a40038006033400280bd07f2004c0658f7d017209ec33085f900120324894876d018e0ee48ce400980023df405c85f90006033430b8005017a0fe400980cb04f6198405d8009020e05ac27c80d1023612c4365877b1f3a030c0a2815f073e09fa004c003019a185c00980cb1efa02e42fc8005017a09ec0d1853501a50016000800c8007000400980cb018e3df405c827b0042029c23180bd095e042400b83e50292045c0694001886e0024007857d0002004c0028459000600444f2802100fa3df40c089d10b160a1c1fd8683076a406c3eb827d0e46165419c8ad5012e015c7f540118006003c004832b002a1f4c18082bc8007003c0048001000a1164001857d0ab6184c008832b14f600543eb87d50fa61e443bf87c323163df40a58261066a456c0c4915d033a26840a689aa80230984009833522b6458c0c4912704f900167be800f000a184c00180010afa00242ad8e850fae1f543c8877f002208dc1958a7b007e1f9c3f4844b0b422a9c2738acf017e1d22008c0030012003c00080051d0a1f543bf87d70f22156c009821d088e0cd45538ea109cd001600180010026003c2be80090ab6001411b8f7d000e41e43e487c10f22381c8f78015050e0c940088844800b004c007800911e60cac00a87d30602))) (q (q (ReplayFast.packedGroup 4 0x15e400480110ace15ac00a86070a1613cc30c801f1f6a4582008c125086e13e40088033002a12cc30c8021003e1eec00e879300de1892010c6070bee1a342dc401f801e0b8c27c85f90c79007630c87bb0f661e2c89b8e070eae01bc01682270139005614b826d0b8609f48bf86328023003c171843709f217f40088dcf002a290c4b7812b1239005630c85fd07be16f2008c437052e00740368ddb13a228644a986190d190026000800f039e019405384af000e034400d8297086e0ec4018845b00260b8c27c80030252159c00480d701de040c24986150811002600084f9086e003c1718297039e004c0538065095e116c1d880310036001c06880af01e6002c06d8579000604bc0048011014a10c40554011800213e421b800f05c60a5c0e78013014e0194257845b076200c400d800701a202bc079800b01b615e4001812f001209ec00880dd01f2046430a82488023000427c8437001e0b8c14b81cf0026029c03284af08b60ec4018801b000e034405780f30016036c2bc8003025e0024094801101d6036430a863d0f6a38843814011800213e421b800f05c60a5c0e78013014e0194257845b076200c400d800701a202bc079800b01b615e4001812f08620026001812501da047407e80e1013a09f430a85690772074c25986c8800f) (ReplayFast.packedGroup 3 0x1eec040856501c5002e32d80038012003476d8437001a0024000800302860cd417b82f502de019405780f5021a12ba001c0070016000c315801107ca188c00a85190c362ef200ac001000e18ac008862307ca002c0018147016e184c5de4011801200040068007011a13e4001862b0b12002c32e84af08b60ec423185190c36004401c82e3018a047c05b803b0a2632e42e083688023001c00083b10ad600c4289400b800e0ed431140078002002c053800700710026000800a800f000400380a705ee0bd4032808c800f003c17b80010016029c00781cf00ca10dc00984af08b60ec4018801b000e02bc06880db01e6)) (q (ReplayFast.packedGroup 2 0x5c00180a304c5000e00380090016000400680031efa10dc05b80190ace184c00b82e3011a12bc27c845b08e230e4002803b0026124c34c400b9efa001c05a83b500060024000800d000e3df4005800f05c610dc05b808b002e098c01880a3021202b4046845b08c613e408283a30c2e02cc31e80e70272) (ReplayFast.packedGroup 0 0x680390002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22994 : (runProg 6 (evenMask 217) (s22994,get4 s22994 0) p22994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h38 h47 h64 h78 h91 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22994 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4185,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1093,Z5583,Z1093,Z1093⟩,⟨(R u57 Z2102 57),(R Z6992 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z208 65),Z4616,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1253 57),(R Z5989 u94 94),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2320,(R (R Z7201 u64 64) u80 80),Z2320,Z2320⟩,Z3211⟩,⟨⟨(R Z541 u79 79),(R Z5146 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,(R Z6361 u94 94),Z1469,Z1469⟩,⟨Z2677,(R Z7435 u80 80),Z2677,Z2677⟩,Z3506⟩,⟨⟨Z903,(R Z5329 u103 103),Z903,Z903⟩,⟨(R Z1814 u103 103),(R Z6817 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2810 53),(R Z7659 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4272 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,(R Z5749 u103 103),Z1134,Z1134⟩,⟨(R u106 Z2182 106),(R (R Z7031 u47 47) u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z304,Z4696,Z304,Z304⟩,⟨Z1305,Z6094,Z1305,Z1305⟩,⟨(R u112 Z2485 112),(R Z7277 u64 64),(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z599,Z5186,Z599,Z599⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6518 u110 110),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2714,(R (R Z7458 u47 47) u80 80),Z2714,Z2714⟩,Z3587⟩,⟨⟨(R u91 Z958 91),Z5392,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1851 68),Z6901,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2880 u64 64),(R Z7752 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4380 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1166,Z5828,Z1166,Z1166⟩,⟨Z2222,Z7095,Z2222,Z2222⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z361 68),Z4731,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1373 91),Z6238,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2560,(R (R Z7304 u47 47) u80 80),Z2560,Z2560⟩,Z3351⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),Z5227,(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u96 Z1637 96),Z6577,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2739 117),(R (R (R Z7487 u47 47) u64 64) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3641⟩,⟨⟨(R u68 Z1004 68),Z5414,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z6926,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2916 57),(R (R Z7795 u47 47) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4520 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1210 96),Z5861,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7176,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z431 65),Z5084,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1393 91),(R Z6306 u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2635,(R (R Z7401 u80 80) u94 94),Z2635,Z2635⟩,Z3422⟩,⟨⟨(R u1 Z814 1),Z5288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z6698 u64 64) u110 110),Z1712,Z1712⟩,⟨(R u53 Z2758 53),(R Z7587 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3726⟩,⟨⟨(R u117 Z1053 117),Z5561,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2002 u47 47),Z6950,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2935 121),(R (R Z7827 u47 47) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4212 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,(R Z5722 u103 103),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7004,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z218 65),Z4640,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z6028 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2342 u110 110),(R Z7237 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z555 4),Z5166,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z6382,Z1473,Z1473⟩,⟨Z2684,(R Z7442 u80 80),Z2684,Z2684⟩,Z3540⟩,⟨⟨Z914,Z5337,Z914,Z914⟩,⟨Z1818,(R Z6860 u47 47),Z1818,Z1818⟩,⟨(R u53 Z2821 53),(R Z7681 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4291,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,Z5792,Z1141,Z1141⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7036 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4704,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1322,Z6114,Z1322,Z1322⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z7284 u47 47),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,(R u96 Z3308 96)⟩,⟨⟨(R u78 Z631 78),Z5190,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1568,(R Z6537 u94 94),Z1568,Z1568⟩,⟨Z2718,(R (R Z7471 u47 47) u80 80),Z2718,Z2718⟩,Z3594⟩,⟨⟨(R u4 Z973 4),Z5396,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z6907 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2895,(R (R Z7762 u64 64) u94 94),Z2895,Z2895⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4401,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z5832,Z1178,Z1178⟩,⟨Z2233,(R Z7117 u64 64),Z2233,Z2233⟩,Z3093⟩,⟨⟨(R u68 Z373 68),(R Z5062 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1378 91),Z6262,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2585,(R Z7340 u47 47),Z2585,Z2585⟩,Z3357⟩,⟨⟨(R u15 Z710 15),Z5232,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z6614 u110 110),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R u117 Z2743 117),(R Z7511 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3671⟩,⟨⟨(R u68 Z1012 68),(R Z5534 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u38 Z1935 38),(R Z6932 u80 80),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z2920 57),(R Z7805 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4536 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1217 96),Z5865,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u112 Z2274 112),Z7182,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5104 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6317 u80 80),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2649,(R Z7421 u80 80),Z2649,Z2649⟩,Z3462⟩,⟨⟨(R u65 Z849 65),Z5300,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),Z6722,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2762 53),(R Z7617 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3733⟩,⟨⟨(R u117 Z1062 117),Z5565,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z2033 38),(R Z6967 u110 110),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u121 Z2939 121),(R Z7834 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u94 94),(R Z5740 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R Z7015 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2999⟩,⟨⟨(R u78 Z262 78),Z4648,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6058,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2347,(R Z7248 u94 94),Z2347,Z2347⟩,Z3259⟩,⟨⟨(R u4 Z563 4),Z5171,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u94 94),(R Z6409 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2693,(R (R Z7448 u80 80) u94 94),Z2693,Z2693⟩,Z3550⟩,⟨⟨(R Z938 u27 27),(R Z5369 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1828 4),(R Z6877 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2836 117),(R (R Z7696 u64 64) u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4302,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1154,Z5812,Z1154,Z1154⟩,⟨Z2197,(R Z7070 u80 80),Z2197,Z2197⟩,Z3052⟩,⟨⟨(R u4 Z340 4),Z4712,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u94 94),(R Z6174 u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7290 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3321⟩,⟨⟨(R u78 Z635 78),Z5200,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1581 96),(R Z6550 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2728 53),(R (R Z7476 u47 47) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3601⟩,⟨⟨(R u4 Z982 4),Z5406,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R Z6913 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2904,(R (R Z7768 u64 64) u94 94),Z2904,Z2904⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4405,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1182,Z5836,Z1182,Z1182⟩,⟨Z2237,(R Z7151 u64 64),Z2237,Z2237⟩,Z3100⟩,⟨⟨(R u1 Z389 1),Z5070,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1385 91),(R Z6292 u64 64),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2607,(R Z7367 u47 47),Z2607,Z2607⟩,Z3376⟩,⟨⟨(R u15 Z717 15),(R Z5262 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6646,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u117 Z2748 117),(R Z7545 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3682⟩,⟨⟨Z1023,(R Z5539 u103 103),Z1023,Z1023⟩,⟨(R u38 Z1945 38),(R (R Z6936 u80 80) u94 94),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2927 57),(R (R Z7814 u64 64) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4545 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1223 96),Z5869,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7191 u80 80),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5111,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6330 u80 80),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2661,(R Z7425 u80 80),Z2661,Z2661⟩,Z3471⟩,⟨⟨Z885,Z5305,Z885,Z885⟩,⟨Z1773,(R Z6763 u64 64),Z1773,Z1773⟩,⟨(R u117 Z2783 117),(R Z7632 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3739⟩,⟨⟨(R u117 Z1069 117),Z5575,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2055 u48 48),(R Z6972 u94 94),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2945 121),(R (R Z7841 u47 47) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u94 94),(R Z5744 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2171 106),(R Z7024 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z289 15),Z4684,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1289,Z6074,Z1289,Z1289⟩,⟨(R u112 Z2430 112),(R Z7264 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u68 Z580 68),Z5181,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z6492 u64 64),Z1507,Z1507⟩,⟨Z2699,(R (R (R Z7452 u64 64) u80 80) u94 94),Z2699,Z2699⟩,Z3582⟩,⟨⟨(R u91 Z945 91),Z5386,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1836 4),Z6889,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2857 u103 103),(R Z7726 u64 64),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4308,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,Z5816,Z1161,Z1161⟩,⟨(R Z2210 u47 47),(R (R Z7079 u47 47) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z347 4),Z4723,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u94 94),Z6226,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7296 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3331⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5206,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u96 Z1588 96),(R Z6561 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2735 53),(R Z7481 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3632⟩,⟨⟨(R u4 Z989 4),Z5410,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6920,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2909,(R Z7786 u64 64),Z2909,Z2909⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4413,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1195,Z5857,Z1195,Z1195⟩,⟨Z2241,(R Z7166 u64 64),Z2241,Z2241⟩,Z3104⟩,⟨⟨(R u65 Z424 65),(R Z5077 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1389 91),(R Z6298 u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2611,(R (R Z7394 u64 64) u110 110),Z2611,Z2611⟩,Z3415⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5282,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u65 Z1689 65),Z6666,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2754 53),(R Z7566 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3688⟩,⟨⟨(R u53 Z1038 53),Z5555,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R (R Z6942 u80 80) u110 110),Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R Z7822 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4592,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1231,(R Z5914 u94 94),Z1231,Z1231⟩,⟨Z2302,(R Z7196 u80 80),Z2302,Z2302⟩,(R Z3205 u110 110)⟩,⟨⟨(R u15 Z500 15),(R Z5140 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6342 u80 80),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2666,(R (R Z7431 u47 47) u80 80),Z2666,Z2666⟩,Z3493⟩,⟨⟨Z891,Z5309,Z891,Z891⟩,⟨Z1789,(R Z6791 u80 80),Z1789,Z1789⟩,⟨Z2806,Z7654,Z2806,Z2806⟩,Z3763⟩,⟨⟨Z1087,Z5579,Z1087,Z1087⟩,⟨(R u57 Z2095 57),Z6980,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4187,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1098,Z5584,Z1098,Z1098⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6998 u47 47) u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z212 65),Z4620,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),Z5998,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2321 u47 47),(R Z7214 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z5147 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z6362 u94 94),Z1470,Z1470⟩,⟨Z2679,(R Z7438 u80 80),Z2679,Z2679⟩,Z3530⟩,⟨⟨Z908,Z5332,Z908,Z908⟩,⟨Z1815,(R Z6828 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2817 53),(R Z7666 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4280,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R Z5750 u103 103),Z1135,Z1135⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7033 u64 64) u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z328 u79 79),Z4697,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1310,(R Z6098 u64 64),Z1310,Z1310⟩,⟨(R u112 Z2486 112),(R Z7279 u110 110),(R u112 Z2486 112),(R u112 Z2486 112)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u15 Z611 15),Z5187,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6526,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2715,(R Z7459 u80 80),Z2715,Z2715⟩,Z3589⟩,⟨⟨(R u91 Z961 91),Z5393,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1853 68),(R Z6902 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2881 u64 64),(R (R Z7753 u64 64) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4388,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1172,Z5829,Z1172,Z1172⟩,⟨Z2224,Z7098,Z2224,Z2224⟩,Z3086⟩,⟨⟨(R u68 Z366 68),Z4732,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1374 91),Z6250,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2576,(R (R Z7306 u64 64) u80 80),Z2576,Z2576⟩,Z3352⟩,⟨⟨(R u15 Z706 15),Z5229,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1639 96),Z6594,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u117 Z2740 117),(R (R Z7488 u64 64) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3642⟩,⟨⟨(R u68 Z1006 68),Z5415,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6928 u110 110),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u57 Z2917 57),(R Z7796 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4524 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1212,Z5862,Z1212,Z1212⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7177,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z440,Z5085,Z440,Z440⟩,⟨Z1394,(R (R Z6309 u80 80) u94 94),Z1394,Z1394⟩,⟨Z2639,(R Z7409 u80 80),Z2639,Z2639⟩,Z3424⟩,⟨⟨(R u1 Z825 1),Z5289,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u42 42),(R (R Z6708 u47 47) u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R Z7588 u94 94),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3727⟩,⟨⟨(R u117 Z1056 117),Z5562,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2003 u47 47),(R Z6958 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2936 121),(R (R Z7829 u64 64) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4220,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z5728 u103 103),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R Z7005 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u65 Z219 65),Z4641,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R Z6041 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2344 u110 110),Z7243,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z557 4),Z5168,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,Z6394,Z1487,Z1487⟩,⟨Z2689,(R (R Z7443 u64 64) u80 80),Z2689,Z2689⟩,Z3543⟩,⟨⟨Z915,Z5338,Z915,Z915⟩,⟨(R u4 Z1822 4),(R Z6862 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4293,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1146,Z5804,Z1146,Z1146⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7050 u47 47),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u121 Z3039 121)⟩,⟨⟨Z334,Z4705,Z334,Z334⟩,⟨Z1328,(R Z6129 u94 94),Z1328,Z1328⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),Z7285,(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u78 Z632 78),Z5191,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u15 Z1569 15),(R Z6541 u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2721 53),(R (R Z7473 u64 64) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3595⟩,⟨⟨(R u4 Z976 4),Z5403,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6908,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2898,(R (R Z7764 u94 94) u110 110),Z2898,Z2898⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4402,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,Z5833,Z1179,Z1179⟩,⟨Z2234,(R Z7127 u64 64),Z2234,Z2234⟩,Z3095⟩,⟨⟨(R u68 Z379 68),Z5065,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1379 91),Z6270,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2599,(R Z7342 u64 64),Z2599,Z2599⟩,Z3359⟩,⟨⟨(R u15 Z711 15),Z5233,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6618 u47 47),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u117 Z2744 117),(R Z7521 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3675⟩,⟨⟨(R u68 Z1013 68),(R Z5536 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u38 Z1937 38),(R Z6933 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2921 57),(R Z7807 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4538 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1219 96),Z5866,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u112 Z2275 112),(R Z7185 u47 47),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3177⟩,⟨⟨(R u78 Z472 78),Z5107,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z6318 u80 80),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2658,(R (R Z7422 u64 64) u80 80),Z2658,Z2658⟩,Z3465⟩,⟨⟨Z859,Z5301,Z859,Z859⟩,⟨Z1765,(R Z6728 u47 47),Z1765,Z1765⟩,⟨(R u53 (R u38 Z2763 38) 53),(R Z7622 u64 64),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3735⟩,⟨⟨(R u117 Z1064 117),Z5572,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u38 Z2034 38),(R Z6968 u47 47),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u121 Z2942 121),Z7835,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u94 94),(R Z5741 u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),(R Z7018 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z268 78),Z4673,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1279 121),(R Z6061 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u38 Z2356 38),(R (R Z7254 u47 47) u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3260⟩,⟨⟨(R u4 Z564 4),Z5178,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u94 94),(R Z6446 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2694,(R (R (R Z7449 u80 80) u94 94) u110 110),Z2694,Z2694⟩,Z3566⟩,⟨⟨(R Z941 u27 27),(R Z5370 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1831 4),(R (R Z6878 u47 47) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2843 117),(R Z7711 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4303,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1155,Z5813,Z1155,Z1155⟩,⟨Z2198,(R Z7071 u80 80),Z2198,Z2198⟩,Z3068⟩,⟨⟨(R u4 Z341 4),Z4716,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u94 94),(R Z6193 u94 94),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7291 u47 47) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3323⟩,⟨⟨Z645,Z5202,Z645,Z645⟩,⟨(R u96 Z1583 96),(R (R Z6553 u94 94) u110 110),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2729 53),(R Z7477 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3603⟩,⟨⟨(R u4 Z984 4),Z5407,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z6914 u47 47),Z1871,Z1871⟩,⟨Z2906,(R Z7773 u47 47),Z2906,Z2906⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4407,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,Z5837,Z1186,Z1186⟩,⟨Z2238,(R Z7155 u47 47),Z2238,Z2238⟩,Z3101⟩,⟨⟨(R u1 Z392 1),Z5071,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1386 91),(R Z6293 u80 80),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2608,(R Z7369 u64 64),Z2608,Z2608⟩,Z3385⟩,⟨⟨(R u15 Z719 15),(R Z5265 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z6650 u64 64),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u117 Z2751 117),(R Z7551 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3683⟩,⟨⟨(R u53 Z1027 53),(R Z5540 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u38 Z1947 38),(R Z6937 u80 80),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u57 Z2928 57),Z7818,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4547 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1224,Z5870,Z1224,Z1224⟩,⟨(R u106 Z2282 106),(R (R Z7192 u80 80) u94 94),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u106 Z482 106),Z5112,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1423 91),(R (R Z6334 u80 80) u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2662,(R Z7426 u80 80),Z2662,Z2662⟩,Z3472⟩,⟨⟨Z887,Z5306,Z887,Z887⟩,⟨Z1776,(R (R Z6783 u80 80) u94 94),Z1776,Z1776⟩,⟨(R u117 Z2784 117),(R Z7642 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3741⟩,⟨⟨Z1070,Z5576,Z1070,Z1070⟩,⟨(R u112 Z2073 112),Z6976,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z7842 u64 64),Z2946,Z2946⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4249,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R Z5746 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2176 106),(R Z7026 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z290 15),Z4685,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1299,Z6078,Z1299,Z1299⟩,⟨(R u112 Z2433 112),(R Z7271 u64 64),(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R u112 Z3296 112)⟩,⟨⟨(R u68 Z581 68),Z5182,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,(R Z6493 u94 94),Z1509,Z1509⟩,⟨Z2703,(R Z7455 u80 80),Z2703,Z2703⟩,Z3583⟩,⟨⟨(R u91 Z952 91),Z5387,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1837 4),Z6892,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2859,(R (R Z7729 u64 64) u110 110),Z2859,Z2859⟩,Z3806⟩⟩,⟨⟨⟨Z88,Z4312,Z88,Z88⟩,⟨Z1162,Z5825,Z1162,Z1162⟩,⟨(R Z2215 u47 47),(R Z7080 u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z351 4),Z4724,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1368 91),(R Z6229 u64 64),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7298 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3337⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5207,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u91 Z1590 91),(R Z6562 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2736 53),(R (R Z7482 u64 64) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3633⟩,⟨⟨(R u4 Z990 4),Z5411,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z6921,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2910,Z7789,Z2910,Z2910⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4415,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1198,Z5858,Z1198,Z1198⟩,⟨Z2242,(R (R Z7171 u47 47) u64 64),Z2242,Z2242⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z427 65),Z5080,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1390 91),(R Z6301 u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2613,(R (R Z7396 u47 47) u64 64),Z2613,Z2613⟩,Z3417⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5283,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1698 65),Z6682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2755 53),(R Z7568 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3691⟩,⟨⟨(R u53 Z1039 53),Z5556,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1990,(R (R Z6943 u47 47) u80 80),Z1990,Z1990⟩,⟨(R u121 Z2932 121),(R Z7824 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4604,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5970 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2316 u47 47),(R Z7197 u80 80),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z517 u27 27),(R Z5142 u103 103),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1439 96),(R (R Z6346 u64 64) u80 80),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2667,(R Z7432 u80 80),Z2667,Z2667⟩,Z3498⟩,⟨⟨Z895,Z5310,Z895,Z895⟩,⟨Z1799,(R (R Z6792 u64 64) u80 80),Z1799,Z1799⟩,⟨(R u53 Z2807 53),Z7655,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3775⟩,⟨⟨Z1088,Z5580,Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R Z6981 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2951 57),Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4188,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1099,Z5585,Z1099,Z1099⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6999 u94 94),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z213 65),Z4629,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6006,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2334,(R Z7226 u64 64),Z2334,Z2334⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z551 4),Z5159,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,Z6374,Z1471,Z1471⟩,⟨Z2681,(R Z7439 u80 80),Z2681,Z2681⟩,Z3531⟩,⟨⟨Z911,Z5335,Z911,Z911⟩,⟨(R Z1816 u103 103),(R Z6838 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2818 53),(R Z7672 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4281,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,(R Z5751 u103 103),Z1137,Z1137⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7034 u47 47),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4700,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1313,(R Z6100 u64 64),Z1313,Z1313⟩,⟨(R u112 Z2488 112),(R Z7280 u47 47),(R u112 Z2488 112),(R u112 Z2488 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u15 Z613 15),Z5188,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1553,(R Z6532 u64 64),Z1553,Z1553⟩,⟨Z2716,(R (R Z7460 u64 64) u80 80),Z2716,Z2716⟩,Z3591⟩,⟨⟨Z966,Z5394,Z966,Z966⟩,⟨(R u68 Z1854 68),Z6905,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2883 u64 64),(R (R Z7758 u64 64) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4392,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,Z5830,Z1176,Z1176⟩,⟨Z2228,(R Z7106 u64 64),Z2228,Z2228⟩,Z3087⟩,⟨⟨(R u68 Z367 68),Z5057,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1375 91),(R Z6253 u94 94),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2581,(R Z7319 u64 64),Z2581,Z2581⟩,Z3353⟩,⟨⟨(R u15 Z707 15),Z5230,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1641 96),(R Z6597 u64 64),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u117 Z2741 117),Z7492,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3645⟩,⟨⟨(R u68 Z1008 68),Z5416,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u38 Z1926 38),(R Z6929 u47 47),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u57 Z2918 57),Z7797,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4532 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1213 96),Z5863,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2270 106),Z7179,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5086,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1409,(R (R Z6310 u80 80) u94 94),Z1409,Z1409⟩,⟨Z2645,(R (R Z7410 u64 64) u80 80),Z2645,Z2645⟩,Z3425⟩,⟨⟨(R u65 Z840 65),Z5290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1746 106),(R Z6710 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2760 53),(R (R Z7596 u64 64) u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3729⟩,⟨⟨(R u117 Z1058 117),Z5563,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,(R Z6961 u94 94),Z2030,Z2030⟩,⟨(R u121 Z2937 121),(R (R Z7831 u47 47) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4232,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z5730 u103 103),Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R Z7006 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z228,Z4643,Z228,Z228⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6042 u80 80),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2345 u110 110),(R Z7245 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3247⟩,⟨⟨(R u4 Z560 4),Z5169,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),(R Z6398 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2690,(R (R Z7444 u80 80) u94 94),Z2690,Z2690⟩,Z3546⟩,⟨⟨Z916,Z5339,Z916,Z916⟩,⟨(R u4 Z1825 4),(R Z6871 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2833 117),(R (R Z7686 u47 47) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4296,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1151,Z5808,Z1151,Z1151⟩,⟨Z2189,(R Z7052 u64 64),Z2189,Z2189⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z335 4),Z4708,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1329,Z6138,Z1329,Z1329⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),(R Z7286 u64 64),(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u78 Z633 78),Z5192,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1573 15),(R Z6545 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2724 53),(R Z7474 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3596⟩,⟨⟨(R u4 Z978 4),Z5404,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z6910,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2901,(R (R (R Z7765 u64 64) u94 94) u110 110),Z2901,Z2901⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4403,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,Z5834,Z1180,Z1180⟩,⟨Z2235,(R (R Z7136 u64 64) u94 94),Z2235,Z2235⟩,Z3098⟩,⟨⟨(R Z384 u80 80),Z5067,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u91 Z1381 91),Z6274,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2601,(R Z7352 u64 64),Z2601,Z2601⟩,Z3373⟩,⟨⟨(R u15 Z713 15),Z5234,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z6626 u64 64),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u117 Z2745 117),(R (R Z7530 u64 64) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3677⟩,⟨⟨(R u68 Z1015 68),(R Z5537 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u38 Z1939 38),(R Z6934 u80 80),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2922 57),(R Z7811 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4540 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1221,Z5867,Z1221,Z1221⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7187 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3178⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z5109,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6322 u80 80),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2659,(R Z7423 u80 80),Z2659,Z2659⟩,Z3469⟩,⟨⟨Z864,Z5302,Z864,Z864⟩,⟨Z1770,(R Z6730 u64 64),Z1770,Z1770⟩,⟨(R u117 Z2780 117),(R Z7626 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3737⟩,⟨⟨(R u117 Z1065 117),Z5573,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u38 Z2042 38),Z6969,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u121 Z2943 121),(R (R Z7837 u47 47) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4244,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,(R Z5742 u103 103),Z1125,Z1125⟩,⟨(R u106 Z2164 106),(R Z7019 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z277 u102 102),Z4676,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u121 Z1280 121),Z6065,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R Z7256 u64 64) u94 94),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,Z3261⟩,⟨⟨(R u4 Z566 4),Z5179,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,(R Z6448 u64 64),Z1499,Z1499⟩,⟨Z2696,(R (R (R Z7450 u47 47) u80 80) u94 94),Z2696,Z2696⟩,Z3568⟩,⟨⟨(R Z942 u27 27),(R Z5371 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1833 4),(R (R Z6880 u64 64) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2845 117),(R Z7717 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4304,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,Z5814,Z1158,Z1158⟩,⟨Z2204,(R (R Z7072 u80 80) u94 94),Z2204,Z2204⟩,Z3072⟩,⟨⟨(R u4 Z345 4),Z4720,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,Z6210,Z1338,Z1338⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3325⟩,⟨⟨(R Z651 u79 79),Z5204,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z6554 u94 94) u110 110),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u53 Z2731 53),(R (R Z7478 u64 64) u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3613⟩,⟨⟨(R u4 Z986 4),Z5408,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z6916 u64 64),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2907,(R Z7775 u64 64),Z2907,Z2907⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4408,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1189,Z5855,Z1189,Z1189⟩,⟨Z2239,(R Z7160 u47 47),Z2239,Z2239⟩,Z3102⟩,⟨⟨(R u65 Z415 65),Z5072,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1387 91),(R Z6294 u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2609,(R Z7387 u64 64),Z2609,Z2609⟩,Z3412⟩,⟨⟨(R u15 Z722 15),(R Z5266 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1659,(R Z6652 u64 64),Z1659,Z1659⟩,⟨(R u117 Z2752 117),(R Z7560 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3684⟩,⟨⟨(R u53 Z1032 53),(R Z5541 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u38 Z1948 38),(R Z6939 u80 80),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2929 57),(R Z7820 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4548 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),Z5871,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u112 Z2287 112),(R Z7193 u80 80),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5113,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z6338 u47 47) u80 80),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2663,(R Z7428 u80 80),Z2663,Z2663⟩,Z3488⟩,⟨⟨Z888,Z5307,Z888,Z888⟩,⟨Z1782,(R (R Z6789 u80 80) u110 110),Z1782,Z1782⟩,⟨(R u117 Z2786 117),(R Z7643 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3745⟩,⟨⟨Z1076,Z5577,Z1076,Z1076⟩,⟨(R u112 Z2076 112),(R Z6978 u110 110),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2947 57),(R (R Z7845 u64 64) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4251,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5747 u103 103),Z1129,Z1129⟩,⟨(R u106 Z2177 106),(R Z7028 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z296 15),Z4688,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1300,Z6082,Z1300,Z1300⟩,⟨Z2439,(R Z7274 u110 110),Z2439,Z2439⟩,(R u112 Z3298 112)⟩,⟨⟨(R u68 Z587 68),Z5184,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,Z6510,Z1518,Z1518⟩,⟨Z2710,(R Z7456 u80 80),Z2710,Z2710⟩,Z3585⟩,⟨⟨(R u91 Z954 91),Z5388,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1838 4),(R Z6898 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2875,(R (R Z7740 u64 64) u94 94),Z2875,Z2875⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4377 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1163,Z5826,Z1163,Z1163⟩,⟨Z2219,(R (R Z7081 u64 64) u80 80),Z2219,Z2219⟩,Z3076⟩,⟨⟨(R u4 Z352 4),Z4728,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1370 91),(R Z6232 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7300 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3339⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z5224 u103 103),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u91 Z1592 91),(R (R Z6565 u64 64) u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2737 117),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3637⟩,⟨⟨(R u68 Z999 68),Z5412,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z6923,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2911,(R Z7790 u64 64),Z2911,Z2911⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4416,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1203 u32 32),Z5859,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2252,(R Z7172 u64 64),Z2252,Z2252⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z428 65),Z5082,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1391 91),(R Z6302 u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2623,(R Z7397 u64 64),Z2623,Z2623⟩,Z3418⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5284,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1700 65),(R Z6688 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R Z7574 u110 110),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3721⟩,⟨⟨(R u53 Z1041 53),Z5558,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1998 u47 47),(R Z6944 u80 80),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2933 121),Z7825,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3938⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4608,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1244 57),Z5974,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2318 u47 47),(R (R Z7199 u47 47) u80 80),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u91 Z529 91),(R Z5144 u103 103),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1447,(R (R Z6348 u64 64) u80 80),Z1447,Z1447⟩,⟨Z2668,(R (R Z7433 u64 64) u80 80),Z2668,Z2668⟩,Z3500⟩,⟨⟨Z897,Z5311,Z897,Z897⟩,⟨Z1805,(R Z6805 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2808 53),(R Z7656 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3776⟩,⟨⟨Z1090,Z5581,Z1090,Z1090⟩,⟨(R u57 Z2099 57),(R Z6989 u47 47),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2953 57),Z4181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4200,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,Z5586,Z1100,Z1100⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7000 u64 64) u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z214 65),Z4636,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R Z6026 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,(R Z7235 u47 47),Z2336,Z2336⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z554 4),Z5162,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,Z6378,Z1472,Z1472⟩,⟨Z2683,(R (R Z7441 u47 47) u80 80),Z2683,Z2683⟩,Z3539⟩,⟨⟨Z913,Z5336,Z913,Z913⟩,⟨(R Z1817 u103 103),(R (R Z6847 u64 64) u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2820 53),(R Z7677 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4289,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1140,(R Z5752 u103 103),Z1140,Z1140⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7035 u47 47) u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4701,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1316,(R Z6110 u80 80),Z1316,Z1316⟩,⟨(R u112 Z2497 112),(R Z7282 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,(R u112 Z3307 112)⟩,⟨⟨(R u15 Z615 15),Z5189,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1567 15),(R Z6533 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2717,(R (R Z7470 u80 80) u110 110),Z2717,Z2717⟩,Z3593⟩,⟨⟨Z970,Z5395,Z970,Z970⟩,⟨(R u68 Z1857 68),Z6906,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2892,(R (R Z7759 u94 94) u110 110),Z2892,Z2892⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4400,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,Z5831,Z1177,Z1177⟩,⟨Z2230,Z7109,Z2230,Z2230⟩,Z3088⟩,⟨⟨(R u68 Z372 68),Z5059,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1377 91),(R Z6254 u94 94),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2582,(R Z7331 u64 64),Z2582,Z2582⟩,Z3355⟩,⟨⟨(R u15 Z708 15),Z5231,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1650 96),Z6606,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u117 Z2742 117),(R Z7500 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3651⟩,⟨⟨(R u68 Z1010 68),Z5417,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1928 38),(R Z6931 u64 64),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2919 57),(R Z7802 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4533 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),Z5864,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2271 106),Z7181,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z464 u42 42),Z5087,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1410,(R Z6314 u80 80),Z1410,Z1410⟩,⟨Z2646,(R Z7411 u80 80),Z2646,Z2646⟩,Z3427⟩,⟨⟨(R u65 Z843 65),Z5291,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),Z6718,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z7601 u110 110),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3732⟩,⟨⟨(R u117 Z1059 117),Z5564,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u38 Z2031 38),Z6964,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2938 121),(R Z7832 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4233,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1115,(R Z5731 u103 103),Z1115,Z1115⟩,⟨(R u121 Z2125 121),(R Z7008 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z249 u14 14),Z4644,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6046,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2346 u110 110),(R Z7247 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3258⟩,⟨⟨(R u4 Z561 4),Z5170,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u94 94),(R Z6400 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2691,(R (R Z7447 u80 80) u94 94),Z2691,Z2691⟩,Z3547⟩,⟨⟨Z917,(R Z5365 u103 103),Z917,Z917⟩,⟨(R u4 Z1827 4),(R Z6873 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2834 117),(R Z7687 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4300,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1153,Z5811,Z1153,Z1153⟩,⟨Z2191,(R Z7068 u80 80),Z2191,Z2191⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z339 4),Z4710,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1335 u94 94),(R Z6168 u64 64),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R (R Z7289 u64 64) u110 110),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,Z3317⟩,⟨⟨(R u78 Z634 78),Z5194,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6549 u94 94),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u53 Z2725 53),(R (R Z7475 u80 80) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3598⟩,⟨⟨(R u4 Z980 4),Z5405,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),Z6911,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2902,(R (R (R Z7767 u47 47) u64 64) u94 94),Z2902,Z2902⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4404,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1181,Z5835,Z1181,Z1181⟩,⟨Z2236,(R Z7144 u64 64),Z2236,Z2236⟩,Z3099⟩,⟨⟨Z387,Z5068,Z387,Z387⟩,⟨(R u91 Z1384 91),Z6286,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2602,(R (R Z7361 u64 64) u94 94),Z2602,Z2602⟩,Z3375⟩,⟨⟨(R u15 Z716 15),(R Z5260 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z6634,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u117 Z2747 117),Z7537,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3680⟩,⟨⟨(R u68 Z1016 68),(R Z5538 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 Z1942 38),(R Z6935 u80 80),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u57 Z2926 57),(R (R Z7812 u47 47) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4544 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1222 96),Z5868,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z7190 u80 80),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z478 78),Z5110,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1420 u32 32),(R Z6326 u80 80),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2660,(R (R Z7424 u80 80) u94 94),Z2660,Z2660⟩,Z3470⟩,⟨⟨Z882,Z5304,Z882,Z882⟩,⟨Z1771,(R Z6761 u47 47),Z1771,Z1771⟩,⟨(R u117 Z2781 117),(R (R Z7631 u47 47) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3738⟩,⟨⟨(R u117 Z1067 117),Z5574,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u38 Z2046 38),(R Z6970 u64 64),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u121 Z2944 121),(R (R Z7839 u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4148 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),(R Z5743 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2166 106),(R Z7021 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3002 57)⟩,⟨⟨Z281,Z4683,Z281,Z281⟩,⟨Z1288,Z6070,Z1288,Z1288⟩,⟨(R u112 Z2428 112),(R Z7262 u47 47),(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u68 Z574 68),Z5180,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z6453 u94 94),Z1505,Z1505⟩,⟨Z2698,(R (R Z7451 u80 80) u94 94),Z2698,Z2698⟩,Z3581⟩,⟨⟨(R Z943 u27 27),(R Z5372 u103 103),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1834 4),Z6888,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2847 117),(R Z7722 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4305,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,Z5815,Z1160,Z1160⟩,⟨Z2209,(R Z7076 u80 80),Z2209,Z2209⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z346 4),Z4721,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u94 94),Z6214,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7295 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3327⟩,⟨⟨(R u78 Z683 78),Z5205,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z6557 u47 47) u94 94),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u53 Z2732 53),(R (R Z7480 u47 47) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3620⟩,⟨⟨(R u4 Z987 4),Z5409,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z6917 u80 80),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2908,(R Z7781 u64 64),Z2908,Z2908⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4412,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1192,Z5856,Z1192,Z1192⟩,⟨Z2240,(R Z7162 u64 64),Z2240,Z2240⟩,Z3103⟩,⟨⟨(R u65 Z418 65),Z5074,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1388 91),(R Z6297 u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2610,(R Z7391 u64 64),Z2610,Z2610⟩,Z3413⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5267 u103 103),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u1 Z1663 1),Z6654,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2753,(R (R Z7563 u64 64) u110 110),Z2753,Z2753⟩,Z3686⟩,⟨⟨(R u53 Z1036 53),Z5554,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1981,(R Z6940 u80 80),Z1981,Z1981⟩,⟨(R u121 Z2930 121),Z7821,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4552 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),Z5872,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2295,(R Z7195 u80 80),Z2295,Z2295⟩,Z3183⟩,⟨⟨Z493,Z5114,Z493,Z493⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6341 u80 80),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2665,(R Z7429 u80 80),Z2665,Z2665⟩,Z3489⟩,⟨⟨Z890,Z5308,Z890,Z890⟩,⟨Z1788,(R (R Z6790 u47 47) u80 80),Z1788,Z1788⟩,⟨(R u117 Z2788 117),(R (R Z7651 u64 64) u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3756⟩,⟨⟨Z1081,Z5578,Z1081,Z1081⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6979 u47 47),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z2948 57),(R (R Z7847 u47 47) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,(R Z5748 u103 103),Z1132,Z1132⟩,⟨(R u106 Z2178 106),(R Z7030 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u15 Z301 15),Z4693,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1302,(R Z6089 u47 47),Z1302,Z1302⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7275 u47 47),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u68 Z592 68),Z5185,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6514,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2713,(R (R Z7457 u80 80) u110 110),Z2713,Z2713⟩,Z3586⟩,⟨⟨Z956,Z5389,Z956,Z956⟩,⟨(R u68 Z1848 68),(R Z6900 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2878,(R (R Z7747 u64 64) u94 94),Z2878,Z2878⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4379 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,Z5827,Z1165,Z1165⟩,⟨Z2220,(R Z7094 u64 64),Z2220,Z2220⟩,(R Z3077 u64 64)⟩,⟨⟨(R u4 Z353 4),Z4729,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1372 91),(R Z6234 u80 80),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7301 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3341⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),Z5226,(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨Z1594,(R (R Z6568 u64 64) u94 94),Z1594,Z1594⟩,⟨(R u117 Z2738 117),(R (R Z7486 u47 47) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3639⟩,⟨⟨(R u68 Z1002 68),Z5413,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z6925,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2914 57),(R (R Z7793 u64 64) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4420,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1208 u32 32),Z5860,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7173 u80 80),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z430 65),Z5083,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1392 91),(R Z6304 u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2634,(R Z7400 u80 80),Z2634,Z2634⟩,Z3420⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5286,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1706,(R (R Z6690 u47 47) u110 110),Z1706,Z1706⟩,⟨(R u53 Z2757 53),(R Z7577 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3722⟩,⟨⟨(R u53 Z1043 53),Z5560,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2001 u47 47),(R (R Z6945 u64 64) u80 80),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2934 121),(R Z7826 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3942⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4612,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1245 57),Z5986,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2319 u47 47),(R Z7200 u80 80),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u91 Z535 91),(R Z5145 u103 103),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1452,Z6354,Z1452,Z1452⟩,⟨Z2671,(R (R Z7434 u80 80) u94 94),Z2671,Z2671⟩,Z3505⟩,⟨⟨Z899,Z5312,Z899,Z899⟩,⟨(R Z1813 u103 103),Z6809,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2809 53),(R Z7657 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3778⟩,⟨⟨Z1091,Z5582,Z1091,Z1091⟩,⟨(R u57 Z2100 57),(R Z6991 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2955 57),Z4183⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22994 ok22994)
