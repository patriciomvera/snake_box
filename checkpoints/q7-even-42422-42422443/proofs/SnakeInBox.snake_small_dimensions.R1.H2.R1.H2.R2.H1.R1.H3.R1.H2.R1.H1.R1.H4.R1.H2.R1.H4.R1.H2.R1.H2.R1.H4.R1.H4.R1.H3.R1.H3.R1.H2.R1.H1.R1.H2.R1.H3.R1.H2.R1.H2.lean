import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s26081 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342681) (lf 90119) (lf 90119)) (node (lf 125905424130211) (lf 125356003328046) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973286981) (lf 15235153968) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 107764890763326) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 139647037456428) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 117660227125306) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432081) (lf 7010438364923710062604) (lf 14027432081) (lf 14027432081)) (lf 2056371)) (node (node (lf 14161240211) (lf 15301910628) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 8412697199984778100822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1153043560330412052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056411)) (node (node (lf 10805797005) (lf 1026943869269082208) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1022431474689376278) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 101166076067876) (lf 123710025179297) (lf 123710025179297)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 102266661453876) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1044959920737026108) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 114362363281476) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 1035926879268028468) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 9371954898024021098554) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916739) (lf 104463000387596) (lf 14295916739) (lf 14295916739)) (lf 16980549861)) (node (node (lf 10256632912558071889926) (lf 981896877879017548) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841255) (lf 9372081016405773746266) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 7010609507207108591638) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014)) (node (node (lf 10805797007) (lf 1144052852877934716) (lf 10805797007) (lf 10805797007)) (node (lf 5570650179) (lf 1022408385615937568) (lf 5570650179) (lf 5570650179)) (node (lf 1859779) (lf 7010555472807673069606) (lf 1859779) (lf 1859779)) (lf 3178801))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 8265105214304626065460) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 1022435875957178438) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906709713) (lf 17181769832) (lf 15906709713) (lf 15906709713))) (node (node (lf 1140973581) (lf 1144014369970962486) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 138552693194836) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 7674692289463813898254) (lf 119311307530437) (lf 119311307530437)) (lf 17114783959)) (node (node (lf 5972893719) (lf 1026937272199315540) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 140752723214348) (lf 12416622761) (lf 12416622761)) (node (lf 1126020317460381850) (lf 96767358402586) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162371)) (node (node (lf 14966841487) (lf 16912449580) (lf 14966841487) (lf 14966841487)) (node (lf 125907840311491) (lf 1130531060557086752) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 103365904662576) (lf 57731273252903) (lf 57731273252903)) (lf 3522875))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 14966939847) (lf 140752723837016) (lf 14966939847) (lf 14966939847)) (lf 958547)) (node (node (lf 11879587985) (lf 13690830855) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 139653010145376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 7010510426915794632724) (lf 48934106488855) (lf 48934106488855)) (lf 17248887001)) (node (node (lf 7969822190145161576596) (lf 1035945571099918422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 140752723230734) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587355) (lf 7969849211738563002400) (lf 17114587355) (lf 17114587355)) (lf 3162383)) (node (node (lf 15100813465) (lf 1144052852273938476) (lf 15100813465) (lf 15100813465)) (node (lf 13490512067) (lf 1022420480646676518) (lf 13490512067) (lf 13490512067)) (node (lf 15638257865) (lf 122058139484216) (lf 15638257865) (lf 15638257865)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3473755) (lf 286739) (lf 286739)) (node (lf 1026913085091496068) (lf 9371900848231422787630) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 1022424879901212728) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 7969930293024530235454) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 11678048302) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 126456320278586) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432137) (lf 87970325725196) (lf 14027432137) (lf 14027432137)) (lf 9224480056518695862450)) (node (node (lf 10182836929063844724740) (lf 15436128358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 8486511197877514797142) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 90170020102166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347516)) (node (node (lf 12684845197) (lf 1135030260326170720) (lf 12684845197) (lf 12684845197)) (node (lf 69823216672815) (lf 16845553686) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345375905) (lf 8191201135623248773156) (lf 141302345375905) (lf 141302345375905)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3260777) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 117659824472116) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679563) (lf 16845881406) (lf 1679563) (lf 1679563)) (node (lf 8389500973) (lf 127556503011396) (lf 8389500973) (lf 8389500973))) (node (node (lf 1215980696489771014) (lf 1144013270459334708) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 855780697969049742) (lf 117661435084876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430134419) (lf 122055186694156) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 12282175639) (lf 1026932874287022156) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 124805710831654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 8560145016600784257046) (lf 15101272217) (lf 15101272217)) (lf 1153061709118619870)) (node (node (lf 12819112087) (lf 918833285130780716) (lf 12819112087) (lf 12819112087)) (node (lf 14161584323) (lf 1022420480244023328) (lf 14161584323) (lf 14161584323)) (node (lf 64328477483045) (lf 6936804525309719674918) (lf 64328477483045) (lf 64328477483045)) (lf 3375413))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 9371927873127721943092) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027697860) (lf 1022435876628267088) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 15906513073)) (node (node (lf 2214731789) (lf 918836587491065914) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 107761669537806) (lf 134704738771093) (lf 134704738771093)) (lf 16577650871)) (node (node (lf 3825475609) (lf 1135023663256404052) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 1022407284896333838) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701915) (lf 7305766421785276301338) (lf 69825498701915) (lf 69825498701915)) (lf 3383707)) (node (node (lf 999903581619568782) (lf 981902372551442476) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 125908377215173) (lf 1022418281489170468) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608413863) (lf 104465416306736) (lf 128108608413863) (lf 128108608413863)) (lf 3178821))) (node (node (node (lf 1646725) (lf 98964972404780) (lf 1646725) (lf 1646725)) (node (lf 11745452195) (lf 139650191573046) (lf 11745452195) (lf 11745452195)) (node (lf 122059750981830) (lf 2097379) (lf 122059750981830) (lf 122059750981830)) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 138553901154406) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 7010591491709087449108) (lf 122610110882003) (lf 122610110882003)) (lf 1153056760913527000)) (node (node (lf 1270064574753816586) (lf 1144031962022789206) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224218816401005428890) (lf 1022420479438716948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827031) (lf 107762877497376) (lf 1827031) (lf 1827031)) (lf 3326223)) (node (node (lf 87650737709102135901454371) (lf 100067235512366) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503794375) (lf 1022431475763118118) (lf 15503794375) (lf 15503794375)) (node (lf 1908965) (lf 7305766440476973973564) (lf 1908965) (lf 1908965)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8412697177994545545262) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1022421581634715708) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 118760007204926) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 837768495663366196) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 8043744288718243676218) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206673) (lf 8191147079233580695564) (lf 15101206673) (lf 15101206673)) (lf 8389566517)) (node (node (lf 12147925139) (lf 16912539772) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 9298194958719975735382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691760790363645214744) (lf 7305658333195195957270) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1711436585663037500)) (node (node (lf 12684796045) (lf 1035953267547095140) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 1022420479841370138) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564843680) (lf 107763145932836) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326241))) (node (node (node (lf 172037) (lf 3457387) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 126455917625396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663171) (lf 1130517868833275972) (lf 1663171) (lf 1663171)) (node (lf 1941709) (lf 122059079008326) (lf 1941709) (lf 1941709))) (node (node (lf 11745239183) (lf 918834388467810358) (lf 11745239183) (lf 11745239183)) (node (lf 1369121227842846736) (lf 126457528238156) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1744981) (lf 7674566188674247294990) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 14429642899) (lf 1135019265344110668) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1022408384273760268) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002650) (lf 114359276273686) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1148555360443547838)) (node (node (lf 14966841505) (lf 12482723884) (lf 14966841505) (lf 14966841505)) (node (lf 1613893) (lf 1022431475360464928) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 104464745218086) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424567))) (node (node (node (lf 139271) (lf 3506557) (lf 139271) (lf 139271)) (node (lf 15637749927) (lf 9372080995515052818484) (lf 15637749927) (lf 15637749927)) (node (lf 1062962225558880396) (lf 1022439175163199568) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248690353)) (node (node (lf 5436088337) (lf 981886982274367546) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 122055320911886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577798361)) (node (node (lf 12416393367) (lf 1144030862645379156) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1022425976594284558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321435) (lf 114359544709146) (lf 15101321435) (lf 15101321435)) (lf 3260681)) (node (node (lf 158331889188880) (lf 1008926169741606956) (lf 158331889188880) (lf 158331889188880)) (node (lf 8412670170696942895236) (lf 1022425978070679588) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 118759067680816) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211591))) (node (node (node (lf 1384601) (lf 1089580) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 8486466144289054965814) (lf 12550758539) (lf 12550758539)) (node (lf 122059348295822) (lf 5903597691702104670220) (lf 122059348295822) (lf 122059348295822)) (lf 2007251)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 8486466156383682871372) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 104463537258516) (lf 135804653084887) (lf 135804653084887)) (lf 1153056760108089528)) (node (node (lf 1794203) (lf 1026940570734198874) (lf 1794203) (lf 1794203)) (node (lf 68723570860085) (lf 140752723279892) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018385) (lf 17181179936) (lf 53332690018385) (lf 53332690018385)) (lf 3277077)) (node (node (lf 11476983971) (lf 102266258800686) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 15235072038) (lf 15503909063) (lf 15503909063)) (node (lf 15638241449) (lf 8191237177614407335996) (lf 15638241449) (lf 15638241449)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 9371972905825460846638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1022435875286089788) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 127556100358206) (lf 2056363) (lf 2056363))) (node (node (lf 9887652990688889487364) (lf 954862085975212084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 8265123232001670463546) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 103363488743436) (lf 6107619411) (lf 6107619411)) (lf 2072821)) (node (node (lf 14295670933) (lf 17046757502) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091751) (lf 8486529214475047567450) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 96767089967126) (lf 14564384981) (lf 14564384981)) (lf 1139548161054703804)) (node (node (lf 103364831690892) (lf 1135033558995271782) (lf 103364831690892) (lf 103364831690892)) (node (lf 17114325167) (lf 1130522264061280282) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 127554355527716) (lf 811075) (lf 811075)) (lf 3309863))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 8412670159695316156468) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 16845930564) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 122060286967896) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171595) (lf 1026920779524898870) (lf 1171595) (lf 1171595)) (node (lf 97318457376912) (lf 119860995244116) (lf 97318457376912) (lf 97318457376912)) (node (lf 12544182333624451366932) (lf 1153012773601722382) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2089207)) (node (node (lf 1253401) (lf 981901275925528660) (lf 1253401) (lf 1253401)) (node (lf 1405154423310975000) (lf 1022431474018287628) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245066907) (lf 17181098006) (lf 122610245066907) (lf 122610245066907)) (lf 2105597)) (node (node (lf 14966841499) (lf 14630469676) (lf 14966841499) (lf 14966841499)) (node (lf 97926090784102505085681668) (lf 15235022880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229124) (lf 1153043561538371622) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359035))) (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 12416589993) (lf 112162400469046) (lf 12416589993) (lf 12416589993)) (node (lf 14027415695) (lf 15235481688) (lf 14027415695) (lf 14027415695)) (lf 140753327751344)) (node (node (lf 11879456911) (lf 1135009369605242938) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 139652607492186) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721043) (lf 7010456383720266088468) (lf 52232775721043) (lf 52232775721043)) (lf 17248985305)) (node (node (lf 14563877013) (lf 1008923973335646294) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 1130522263255973902) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843423) (lf 96767761055776) (lf 1843423) (lf 1843423)) (lf 3195149)) (node (node (lf 1297089471455625232) (lf 1035951066443415596) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687899719) (lf 1044959919126413348) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621353596925313064) (lf 103366441533496) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3342663))) (node (node (node (lf 1138699) (lf 125353251864620) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 9371954895824997842998) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513262256791027728) (lf 6051198665889813790732) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2023635)) (node (node (lf 10403111059) (lf 15033171973) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 9371909876321398472788) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 114359142055956) (lf 118211661586583) (lf 118211661586583)) (lf 1007707)) (node (node (lf 12550627475) (lf 1135026961791287386) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021045) (lf 1022408384944848918) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457315920) (lf 8560081973902582349860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227927)) (node (node (lf 1351717) (lf 116559910174766) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022424879364341808) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 122058407919676) (lf 893027) (lf 893027)) (lf 3178841))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 126455514972206) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 1044959919931719728) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 8191237178713918963774) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 810743599364210734) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 1712329) (lf 82472767504396) (lf 1712329) (lf 1712329)) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 8486484176279750525014) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 84672461881366) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056379)) (node (node (lf 12684894363) (lf 1026943867054456839) (lf 12684894363) (lf 12684894363)) (node (lf 34638576148527) (lf 1022435872735952918) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441489) (lf 8560118002699601379364) (lf 141302345441489) (lf 141302345441489)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 100617059360931) (lf 7896044232040197341236) (lf 100617059360931) (lf 100617059360931)) (node (lf 6107537483) (lf 140752723607612) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 8560226106682844512324) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758505101) (lf 1144013269854748677) (lf 13758505101) (lf 13758505101)) (node (lf 855780697969082534) (lf 9298185936127558189114) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14295916691) (lf 8191210129628363997196) (lf 14295916691) (lf 14295916691)) (lf 16980549845)) (node (node (lf 10256777027746147745798) (lf 981896878013235276) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642742935) (lf 9371972933313251541088) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 103364159832086) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102)) (node (node (lf 12819112091) (lf 11677319212) (lf 12819112091) (lf 12819112091)) (node (lf 97322144410151951708749891) (lf 1130494776672829472) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 96768163708966) (lf 1859747) (lf 1859747)) (lf 3211569))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 9371909858729212428340) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 15235334214) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 15906709681)) (node (node (lf 2214731791) (lf 12482723845) (lf 2214731791) (lf 2214731791)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 103363622961166) (lf 119311307530389) (lf 119311307530389)) (lf 17114783927)) (node (node (lf 2214797333) (lf 1026937269984591879) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 1022398488803180558) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 8191147086930162090010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195139)) (node (node (lf 855771900466610318) (lf 17046683692) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125908377182403) (lf 140752723378208) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 8191201142220318539824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935))) (node (node (node (lf 1187973) (lf 95666437472263) (lf 1187973) (lf 1187973)) (node (lf 3154485291) (lf 125356540198966) (lf 3154485291) (lf 3154485291)) (node (lf 13624729743) (lf 15235530846) (lf 13624729743) (lf 13624729743)) (lf 958515)) (node (node (lf 14027071633) (lf 13691314252) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 126459138850916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 7010555462912068419604) (lf 52232641372183) (lf 52232641372183)) (lf 17248886969)) (node (node (lf 1269787) (lf 1135024762768031830) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1022405086275698708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 104464342564896) (lf 1827035) (lf 1827035)) (lf 3211535)) (node (node (lf 15100813457) (lf 98967723868206) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 1022421580158320678) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257833) (lf 127555697705016) (lf 15638257833) (lf 15638257833)) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 8412679163596036030510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 1022431476971077688) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 114361960628286) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 954858787440328750) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 138550948364346) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 8191093036038052151308) (lf 15101206733) (lf 15101206733)) (lf 2007157)) (node (node (lf 10182981044251920580612) (lf 15436144742) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 8486529212276024311894) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1153011674626949142) (lf 1777753) (lf 1777753)) (lf 1711436586065756220)) (node (node (lf 10805747853) (lf 1135030260460388448) (lf 10805747853) (lf 10805747853)) (node (lf 105015911309487) (lf 140752723296278) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564909264) (lf 1153024869706203172) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 119858847760436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980291) (lf 140752723623998) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 17181474884) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448974183116652550) (lf 837769595174993974) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 855780147877691534) (lf 119860458373196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14698569923) (lf 17181016076) (lf 14698569923) (lf 14698569923)) (lf 16443416757)) (node (node (lf 14429659287) (lf 1035940073407561804) (lf 14429659287) (lf 14429659287)) (node (lf 9076626847213796245654) (lf 1022395190134030348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265118743802991411352) (lf 1153025968278323222) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1153061709118619838)) (node (node (lf 14966595735) (lf 1144013269854748716) (lf 14966595735) (lf 14966595735)) (node (lf 14161600707) (lf 1022424878290599968) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 101166210285606) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 8412724202890844700724) (lf 11342766245) (lf 11342766245)) (node (lf 936861435992506508) (lf 1130522267685158992) (lf 936861435992506508) (lf 936861435992506508)) (lf 17248886993)) (node (node (lf 3288473613) (lf 918836587625283642) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 126458199326806) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109380) (lf 108861181181966) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17249001705)) (node (node (lf 5972959257) (lf 1135023662652096519) (lf 5972959257) (lf 5972959257)) (node (lf 33539064487979) (lf 1022408384407977998) (lf 33539064487979) (lf 33539064487979)) (node (lf 69825498701911) (lf 104463939911706) (lf 69825498701911) (lf 69825498701911)) (lf 3178761)) (node (node (lf 999903581619536014) (lf 1008923970718318636) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 125908377247941) (lf 1022420480512458788) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108013067185963206) (lf 8560145030894435418160) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3227973))) (node (node (node (lf 1253521) (lf 98965106622508) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 8043699250522946633782) (lf 12550791339) (lf 12550791339)) (node (lf 114362766901390) (lf 2097403) (lf 114362766901390) (lf 114362766901390)) (lf 2023669)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 139653412798566) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 7010609506107596963860) (lf 119311441748167) (lf 119311441748167)) (lf 1153056760913526968)) (node (node (lf 1269907) (lf 1144031962157006934) (lf 1269907) (lf 1269907)) (node (lf 9224227823600260169882) (lf 1022424877485293588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587351) (lf 114359947362336) (lf 17114587351) (lf 17114587351)) (lf 3178773)) (node (node (lf 11208532131) (lf 8043600166933097791534) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1130517866820010022) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 104466221613116) (lf 15638241481) (lf 15638241481)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 9298140893534214635566) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399365) (lf 1022424880169648188) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 8191327250706466537534) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 12080021509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 8265105217603160948794) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 1153018271025725452) (lf 1728595) (lf 1728595)) (lf 7852564565)) (node (node (lf 14295408787) (lf 17046683653) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730988573316399126) (lf 9371981935014948159574) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 91269531746326) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153060609606975724)) (node (node (lf 846764701211852940) (lf 1135032459483644004) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819292335) (lf 1022421579353014298) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214162190496) (lf 1153029267752779812) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3522851))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 138550545711156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1794251) (lf 1022435875822960708) (lf 1794251) (lf 1794251)) (node (lf 16980484325) (lf 118761215164496) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187983) (lf 963870384741597238) (lf 1187983) (lf 1187983)) (node (lf 1369121227708629008) (lf 138552156323916) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 46734814781461) (lf 87970459942926) (lf 46734814781461) (lf 46734814781461)) (lf 7986798679)) (node (node (lf 118209782145171) (lf 1144026464464650316) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 1022413881831981068) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844702937114) (lf 118757322850326) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17249067261)) (node (node (lf 12819062935) (lf 13690830892) (lf 12819062935) (lf 12819062935)) (node (lf 55530505183301) (lf 1130517866417356832) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 1153025969352065062) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227961))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 102266795671606) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027648652) (lf 1044959922079203408) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 140753327947984)) (node (node (lf 5436219409) (lf 1008908580038639674) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 125358956118106) (lf 12550824083) (lf 12550824083)) (node (lf 1098995421161226388) (lf 17181032462) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577798329)) (node (node (lf 14563877015) (lf 981902375437156438) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 1022431474152505358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321431) (lf 118757591285786) (lf 15101321431) (lf 15101321431)) (lf 3293449)) (node (node (lf 1297089471455625232) (lf 1035947767908483116) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412670172895966150788) (lf 1022431475628900388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 122057602613296) (lf 1908841) (lf 1908841)) (lf 3227975))) (node (node (node (lf 1646745) (lf 1105964) (lf 1646745) (lf 1646745)) (node (lf 837765199679471754) (lf 9298122883533751631926) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 7010402336126691033100) (lf 1712209) (lf 1712209)) (lf 2007219)) (node (node (lf 10403094675) (lf 14630469637) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 8265123241897275113548) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 8560145015501272629268) (lf 122610110881943) (lf 122610110881943)) (lf 1153055660596461752)) (node (node (lf 12550627475) (lf 1026940570868416602) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 1022401787874983958) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 6789194542823244169252) (lf 53332690018337) (lf 53332690018337)) (lf 3326229)) (node (node (lf 12013854883) (lf 8043618181331607306286) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1044959919260631078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908937) (lf 108864268189756) (lf 1908937) (lf 1908937)) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 9298194936729743179822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 15235252284) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 17181425726) (lf 1663147) (lf 1663147))) (node (node (lf 9887797105876965343236) (lf 981883683739484212) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 9298140900131284402234) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 8191201122429109239820) (lf 6107586579) (lf 6107586579)) (lf 2007269)) (node (node (lf 7822230218758660702340) (lf 954875280248963148) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 9298185953719744233562) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 8191147084731138834454) (lf 15101272279) (lf 15101272279)) (lf 2089087)) (node (node (lf 103364428988556) (lf 1144040758250029158) (lf 103364428988556) (lf 103364428988556)) (node (lf 1144019321196298414) (lf 15234973722) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 811043) (lf 17181212708) (lf 811043) (lf 811043)) (lf 3440941))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 9298113875234985246772) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 1044959921273897028) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 17181638744) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 1035927978779656246) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 96766553096206) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023655)) (node (node (lf 1677910037) (lf 981901276059746388) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 15234859020) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331868874) (lf 1153043560464629782) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249050849)) (node (node (lf 12819030159) (lf 15033172012) (lf 12819030159) (lf 12819030159)) (node (lf 97926681115941660810297348) (lf 16845635616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041039229092) (lf 8191183127821809025072) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391803))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 15637815465) (lf 116560447045686) (lf 15637815465) (lf 15637815465)) (node (lf 14966988999) (lf 16846094424) (lf 14966988999) (lf 14966988999)) (lf 140753059315888)) (node (node (lf 14026940559) (lf 1144016568994218042) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 125359358771296) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721031) (lf 7010501419716539875348) (lf 52232775721031) (lf 52232775721031)) (lf 17248985273)) (node (node (lf 12416458905) (lf 1026938371710943318) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648939) (lf 15234875406) (lf 103916399648939) (lf 103916399648939)) (node (lf 14967070935) (lf 101165807632416) (lf 14967070935) (lf 14967070935)) (lf 3244301)) (node (node (lf 1319065) (lf 1144037459110920236) (lf 1319065) (lf 1319065)) (node (lf 12027664485213765386246) (lf 140752723410980) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257893) (lf 104465953177656) (lf 15638257893) (lf 15638257893)) (lf 3375437))) (node (node (node (lf 1006739467) (lf 126452763508780) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 9371981917422762115126) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396644407632368042000) (lf 7010429357724455305228) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023603)) (node (node (lf 12013723795) (lf 15033475168) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 9298140914424935563348) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 118757188632596) (lf 135804653068487) (lf 135804653068487)) (lf 1007675)) (node (node (lf 12550627467) (lf 1135026961925505114) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 1022418280549646358) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457315872) (lf 1153018272636338212) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277079)) (node (node (lf 55528894341157) (lf 117659421818926) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022425978875985968) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 127555966140476) (lf 893003) (lf 893003)) (lf 3211609))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 125906229469349) (lf 138550143057966) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973352521) (lf 140752723509296) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 108864402407486) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 837765197128482862) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 123157785346106) (lf 34637904994343) (lf 34637904994343)) (node (lf 1843409) (lf 1153003977374351372) (lf 1843409) (lf 1843409)) (lf 1859763)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9298140915524447191126) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 87970996813846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 68727329366077)) (node (node (lf 10403094669) (lf 1026943869403299936) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 1130522263792844822) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 7010609514903689986084) (lf 123709622460577) (lf 123709622460577)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 112162266251316) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107521091) (lf 1022431477373730878) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 1153040265016705092) (lf 7315693613) (lf 7315693613))) (node (node (lf 918813498284261508) (lf 1144013270325116980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792729753094504590) (lf 9372080998813587701818) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698602707) (lf 8560145011103226118156) (lf 14698602707) (lf 14698602707)) (lf 16980549813)) (node (node (lf 10256777044238889312262) (lf 1008918475643289676) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7010591510958326464662) (lf 9298194966416557129828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 7305766419586253045782) (lf 14564368537) (lf 14564368537)) (lf 115457101795695841518534718)) (node (node (lf 14966595739) (lf 1144009971319816236) (lf 14966595739) (lf 14966595739)) (node (lf 13356277955) (lf 1022413883174158368) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 8191147093527231856678) (lf 1876069) (lf 1876069)) (lf 3260721))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 8265123228703135580212) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1044959921408114758) (lf 114912724082829) (lf 114912724082829)) (lf 17248919761)) (node (node (lf 3288473615) (lf 12483338298) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 119861129461846) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771141) (lf 104463134605326) (lf 134704738771141) (lf 134704738771141)) (lf 16577781975)) (node (node (lf 3825410069) (lf 1035944471454072916) (lf 3825410069) (lf 3825410069)) (node (lf 833265998702641304) (lf 1022405085873045518) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826911) (lf 101165404979226) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 999887088542466190) (lf 1008918473160097836) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 117111747322053) (lf 1022408385884373028) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 1153024870511509552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567))) (node (node (node (lf 1253509) (lf 1105925) (lf 1253509) (lf 1253509)) (node (lf 3959791659) (lf 126456051843126) (lf 3959791659) (lf 3959791659)) (node (lf 14966939791) (lf 16846143582) (lf 14966939791) (lf 14966939791)) (lf 974931)) (node (node (lf 14027202705) (lf 14227767301) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593222676) (lf 138553766936676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 96766955749396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248755897)) (node (node (lf 50031738707979) (lf 1135024762163740679) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 1022407285298987028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587355) (lf 8191210140623480274976) (lf 17114587355) (lf 17114587355)) (lf 3244303)) (node (node (lf 2617548835) (lf 7896017207143898185774) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1022424878693253158) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257865) (lf 17181376568) (lf 15638257865) (lf 15638257865)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 9298122879135705120814) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399367) (lf 15235219512) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 8191291221909447508030) (lf 2056429) (lf 2056429))) (node (node (lf 13624270987) (lf 1026916381478387758) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 139650460008506) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1153011673955860492) (lf 14027432081) (lf 14027432081)) (lf 8389566565)) (node (node (lf 83418980840614172431630340) (lf 16912449541) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 9298185951520720978006) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 6936723451720333836310) (lf 53332287348821) (lf 53332287348821)) (lf 1711436586065690684)) (node (node (lf 12684894357) (lf 1144037459110920197) (lf 12684894357) (lf 12684894357)) (node (lf 12819325111) (lf 1022407285701640218) (lf 12819325111) (lf 12819325111)) (node (lf 1013431976446263456) (lf 7305766427282834440228) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 123157382692916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 1022425980218163268) (lf 14698520779) (lf 14698520779)) (node (lf 1941733) (lf 118760544075846) (lf 1941733) (lf 1941733))) (node (node (lf 1215997189231337478) (lf 12214902838) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1153043559793541132) (lf 14698569875) (lf 14698569875)) (lf 8523800679)) (node (node (lf 118209782161559) (lf 1035940073541779532) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 1022405085738827788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 107762206408726) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230)) (node (node (lf 12819112079) (lf 12214255660) (lf 12819112079) (lf 12819112079)) (node (lf 14161633475) (lf 1130511269347491872) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 8560118003799113007142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 9371954894725486215220) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 15235416144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248886961)) (node (node (lf 5435957261) (lf 954865384510095418) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 138552827412566) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 114358739402766) (lf 972894631594852500) (lf 972894631594852500)) (lf 17249001689)) (node (node (lf 10268893333) (lf 1135023663390621780) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1022413881966198798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 8191210137324945391642) (lf 69825364451415) (lf 69825364451415)) (lf 3211529)) (node (node (lf 999903581216882830) (lf 1035945568885194796) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 7822338331541218279556) (lf 1022421580024102948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108013067185963174) (lf 107763951239216) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342661))) (node (node (node (lf 1384593) (lf 102263507337260) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 8486421108292781178934) (lf 11745452171) (lf 11745452171)) (node (lf 122059750981774) (lf 140752723886174) (lf 122059750981774) (lf 122059750981774)) (lf 2056437)) (node (node (lf 3422724115) (lf 14362001413) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 139654889193596) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 103364025614356) (lf 119311441748119) (lf 119311441748119)) (lf 1153056760913395896)) (node (node (lf 1269899) (lf 1008926172224684122) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1022435872601735188) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 118757993938976) (lf 2089183) (lf 2089183)) (lf 3195157)) (node (node (lf 11476967587) (lf 8264961095818015064110) (lf 11476967587) (lf 11476967587)) (node (lf 14430036163) (lf 1022435873809694758) (lf 14430036163) (lf 14430036163)) (node (lf 15638241449) (lf 8560145037491505184828) (lf 15638241449) (lf 15638241449)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8412724199592309817390) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 1022425979681292348) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 1153040264614051902) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 12080685108) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 9298122885732774887482) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 101164465455116) (lf 5839167571) (lf 5839167571)) (lf 7852564533)) (node (node (lf 12147957909) (lf 17046741118) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091763) (lf 9372081014206750490710) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210304249880) (lf 1153012774138593302) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 9445872513900345131196)) (node (node (lf 87971266199692) (lf 1144039658604183652) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551833775) (lf 1022425977399590938) (lf 140200551833775) (lf 140200551833775)) (node (lf 827491) (lf 108862657576996) (lf 827491) (lf 827491)) (lf 3260709))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 1130522266879852612) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 122059750096976) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745239183) (lf 981884783251111990) (lf 11745239183) (lf 11745239183)) (node (lf 11879702697) (lf 139651667968076) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 90169483231246) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647)) (node (node (lf 14429905047) (lf 1144026464598868044) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 1022420478901846028) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388194831515674) (lf 122055857782806) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2105599)) (node (node (lf 14966546583) (lf 14227767340) (lf 14966546583) (lf 14966546583)) (node (lf 55531042054213) (lf 1022435873407041568) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 122056931524646) (lf 128108474179749) (lf 128108474179749)) (lf 3277113))) (node (node (node (lf 598033) (lf 3359103) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 8043618185729653817398) (lf 12416524453) (lf 12416524453)) (node (lf 14027415751) (lf 1130531063778312272) (lf 14027415751) (lf 14027415751)) (lf 140753327947952)) (node (node (lf 9731956877) (lf 1026922978548154426) (lf 9731956877) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 126458467762266) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070629994644) (lf 1153043559927758862) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16577667257)) (node (node (lf 10805780629) (lf 981902375571374166) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559987) (lf 1130517865209397262) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321431) (lf 17181130778) (lf 15101321431) (lf 15101321431)) (lf 3326217)) (node (node (lf 158336117121048) (lf 1135026961187029036) (lf 158336117121048) (lf 158336117121048)) (node (lf 8412670172896167501956) (lf 1022435873675477028) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 17181311024) (lf 57731273498697) (lf 57731273498697)) (lf 3260743))) (node (node (node (lf 1646761) (lf 116557158711340) (lf 1646761) (lf 1646761)) (node (lf 33538393350181) (lf 9371909859828724056118) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395921) (lf 7674485122781442850828) (lf 53331750395921) (lf 53331750395921)) (lf 2056439)) (node (node (lf 12013707411) (lf 14630821978) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8486484170782192386124) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 107762072190996) (lf 119311441649815) (lf 119311441649815)) (lf 1024123)) (node (node (lf 12550627467) (lf 1035947769988956250) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 1022405086409916438) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689952801) (lf 96768029491236) (lf 53332689952801) (lf 53332689952801)) (lf 3162391)) (node (node (lf 12013887651) (lf 8264979110216524578862) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 140752723427366) (lf 1646665) (lf 1646665)) (node (lf 1908905) (lf 114361826410556) (lf 1908905) (lf 1908905)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 100067638165556) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638143177) (lf 16845865020) (lf 15638143177) (lf 15638143177)) (node (lf 1126029664382959786) (lf 108864805060676) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 9887797121270329483268) (lf 1008905281503756340) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 9371927876426256826426) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 1153024868095590412) (lf 14430150867) (lf 14430150867)) (lf 2007253)) (node (node (lf 1237015) (lf 963882479369502796) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 9371972930014716657754) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384969) (lf 6936804516513626652694) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902529118)) (node (node (lf 103364831641740) (lf 1144052852743716988) (lf 103364831641740) (lf 103364831641740)) (node (lf 1597507) (lf 16845586458) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 1153043561404153892) (lf 1876195) (lf 1876195)) (lf 3457325))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 9371900851529957670964) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 140752723673156) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 127558247841886) (lf 8523735087) (lf 8523735087))) (node (node (lf 1433743) (lf 1035927978913873974) (lf 1433743) (lf 1433743)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 8191147080333092323342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023639)) (node (node (lf 2214797335) (lf 1008922873689800788) (lf 2214797335) (lf 2214797335)) (node (lf 12416639145) (lf 16845471756) (lf 12416639145) (lf 12416639145)) (node (lf 1126021967331868826) (lf 87971265249306) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17249050849)) (node (node (lf 14966513807) (lf 15301640236) (lf 14966513807) (lf 14966513807)) (node (lf 112713432342723) (lf 1022439171941974048) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003056068993060733092) (lf 8560118009296671146032) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473723))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 117659958689846) (lf 15637881001) (lf 15637881001)) (node (lf 14027382927) (lf 1044959922616074328) (lf 14027382927) (lf 14027382927)) (lf 974965)) (node (node (lf 11879456909) (lf 13690830853) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 126458870415456) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317923927) (lf 7231862348601457147924) (lf 65427317923927) (lf 65427317923927)) (lf 16443580633)) (node (node (lf 14563942553) (lf 1026938371845161046) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 16845488142) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612375) (lf 103364830920736) (lf 140202699612375) (lf 140202699612375)) (lf 3260685)) (node (node (lf 1319057) (lf 1135033558256893996) (lf 1319057) (lf 1319057)) (node (lf 12027736542807803314182) (lf 1022413883576811558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257893) (lf 107764488110136) (lf 15638257893) (lf 15638257893)) (lf 3440973))) (node (node (node (lf 1812045835) (lf 138547525812268) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 112162668904506) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206733) (lf 7231790286609372577804) (lf 15101206733) (lf 15101206733)) (lf 2056419)) (node (node (lf 14161207443) (lf 15033491552) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 9371972926716181774420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 122055723565076) (lf 135804116066455) (lf 135804116066455)) (lf 2072827)) (node (node (lf 14698373275) (lf 1144034161046044762) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 1022420479572934678) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457250336) (lf 6936804524210208047140) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293463)) (node (node (lf 88253503491431971867082756) (lf 119858445107246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1022431476434206768) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 17181409340) (lf 892971) (lf 892971)) (lf 3227993))))) (node (node (node (node (node (lf 548875) (lf 3440987) (lf 548875) (lf 548875)) (node (lf 810740302977712260) (lf 139649654702126) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047094345) (lf 1022420481854636088) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 1153030369009254462) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 11678031918) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 125356808634426) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712273) (lf 7674566187574735667212) (lf 1712273) (lf 1712273)) (lf 1728691)) (node (node (lf 46732801122323) (lf 15435874309) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930791) (lf 8412724221582542372950) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 7010501420816051503126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711436586065756268)) (node (node (lf 12684845205) (lf 1035951068658057312) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705583) (lf 15234940950) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345441441) (lf 103365099356196) (lf 141302345441441) (lf 141302345441441)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 116560312827956) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521035) (lf 15235268670) (lf 6107521035) (lf 6107521035)) (node (lf 8389501005) (lf 122058944790596) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 1144013269854748679) (lf 1171471) (lf 1171471)) (node (lf 855780697969082510) (lf 116561923440716) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14430134467) (lf 107761535320076) (lf 14430134467) (lf 14430134467)) (lf 16443547861)) (node (node (lf 118207768879251) (lf 1008918475777507404) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 9372081021903331885156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 104463671476246) (lf 15101272265) (lf 15101272265)) (lf 141304358756543)) (node (node (lf 10805764239) (lf 12080021548) (lf 10805764239) (lf 10805764239)) (node (lf 13624713411) (lf 1022418281220735008) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 8560081975002093977638) (lf 59930430971941) (lf 59930430971941)) (lf 3309873))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 9298140896832749518900) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 140752723689542) (lf 114912724033677) (lf 114912724033677)) (lf 17248919729)) (node (node (lf 5435957263) (lf 12483354682) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 123159664394326) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1153025967741452302) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 5972893717) (lf 1035944471588290644) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 1130491476929937422) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 103364428267546) (lf 53332690034775) (lf 53332690034775)) (lf 3514795)) (node (node (lf 999903581619568790) (lf 1144030862041055276) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 125907840344261) (lf 1022413883442593828) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 7305766433879904206896) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424579))) (node (node (node (lf 1384581) (lf 95666437472300) (lf 1384581) (lf 1384581)) (node (lf 3959808043) (lf 138550679928886) (lf 3959808043) (lf 3959808043)) (node (lf 14966907023) (lf 15571116136) (lf 14966907023) (lf 14966907023)) (lf 974899)) (node (node (lf 1204243) (lf 14228168788) (lf 1204243) (lf 1204243)) (node (lf 103916265447603) (lf 139653278580836) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 8191147083631627206676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 15638143161)) (node (node (lf 1270046982567772170) (lf 1135024762902249558) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150619963546) (lf 1022418280415428628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587351) (lf 1153025968949411872) (lf 17114587351) (lf 17114587351)) (lf 3260687)) (node (node (lf 3422855203) (lf 9297969756748374245422) (lf 3422855203) (lf 3422855203)) (node (lf 14430052551) (lf 1022425978204897318) (lf 14430052551) (lf 14430052551)) (node (lf 15638257833) (lf 7231979464182001549372) (lf 15638257833) (lf 15638257833)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 1026919682362613892) (lf 9371909855430677545006) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270279) (lf 1044959920468590648) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 1153035866567475262) (lf 1941707) (lf 1941707))) (node (node (lf 11476885643) (lf 819754097153851444) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 9298113878533520130106) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206729) (lf 96766418878476) (lf 15101206729) (lf 15101206729)) (lf 8389566549)) (node (node (lf 10182981059645284720644) (lf 16912523388) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 9371972927815693402198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 7010510428015306260502) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 14020088513050675347516)) (node (node (lf 12684894349) (lf 1144037459580928096) (lf 12684894349) (lf 12684894349)) (node (lf 12819325103) (lf 1022408385213284378) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564909216) (lf 104464611000356) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3277089))) (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 8486322021408760414342) (lf 125356405981236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 1022431477776384068) (lf 13758980235) (lf 13758980235)) (node (lf 2072813) (lf 1153040265150922822) (lf 2072813) (lf 2072813))) (node (node (lf 96216999387275) (lf 12214919222) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215841098488869093392) (lf 125358016593996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8043744303020015894674) (lf 84671925010446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800663)) (node (node (lf 12282159251) (lf 1135019265209892940) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1022407284762116108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002698) (lf 108861718052886) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1153061709118423230)) (node (node (lf 14966595727) (lf 1144014369366392876) (lf 14966595727) (lf 14966595727)) (node (lf 8338874188302428700867) (lf 1022425977802244128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 7010609516003201613862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 9371972909123995729972) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697804) (lf 16846028880) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 15638077617)) (node (node (lf 3288604689) (lf 963872583764852794) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 139652339056726) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109332) (lf 118756785979406) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17249001657)) (node (node (lf 10805780631) (lf 1144030862511161428) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 1022420479036063758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195735) (lf 8560145018799807512602) (lf 123710025195735) (lf 123710025195735)) (lf 3227913)) (node (node (lf 1318945) (lf 1144031961552699436) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1022424878559035428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044962122311188646) (lf 114361021104176) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3162439))) (node (node (node (lf 1646737) (lf 360453) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 9371900852629469298742) (lf 12550758563) (lf 12550758563)) (node (lf 122059750949006) (lf 140753059471464) (lf 122059750949006) (lf 122059750949006)) (lf 2007267)) (node (node (lf 1812127763) (lf 14362386518) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 8412670172889455689804) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 7305766418486741418004) (lf 122610110881991) (lf 122610110881991)) (lf 1108019664322756792)) (node (node (lf 1532059) (lf 1008926172358901850) (lf 1532059) (lf 1532059)) (node (lf 33539064504365) (lf 15234924564) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 122056528871456) (lf 1843297) (lf 1843297)) (lf 3227925)) (node (node (lf 12013838499) (lf 8486322024702932336686) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1130522264866586662) (lf 15503777987) (lf 15503777987)) (node (lf 15638241481) (lf 107764756545596) (lf 15638241481) (lf 15638241481)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 9371954891426951331886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 1022431477239513148) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 122058542137406) (lf 2056395) (lf 2056395))) (node (node (lf 42334217707533) (lf 12080701492) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 9371909862027747311674) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 7010609501709550452748) (lf 6107603027) (lf 6107603027)) (lf 7852433461)) (node (node (lf 14295441557) (lf 17046683655) (lf 14295441557) (lf 14295441557)) (node (lf 101717107957927) (lf 8412724223781565628506) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 7010555464011580047382) (lf 123709622509781) (lf 123709622509781)) (lf 1153060609606975676)) (node (node (lf 103364831690900) (lf 1144039658738401380) (lf 103364831690900) (lf 103364831690900)) (node (lf 17114325175) (lf 1022431474957811738) (lf 17114325175) (lf 17114325175)) (node (lf 843875) (lf 122056797306916) (lf 843875) (lf 843875)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 9371864822732938641460) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 15235317828) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 17181573200) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745222795) (lf 1008906381015384118) (lf 11745222795) (lf 11745222795)) (node (lf 11879702673) (lf 117661971955796) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623812) (lf 91268994875406) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986667575)) (node (node (lf 7896026202252887867526) (lf 963886877550231636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405154423445192728) (lf 1022425976460066828) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584825607806998102042) (lf 127553416003606) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067233)) (node (node (lf 14966546575) (lf 14362001452) (lf 14966546575) (lf 14966546575)) (node (lf 55531042086981) (lf 1130522264463933472) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 17181229094) (lf 130307497435301) (lf 130307497435301)) (lf 3309881))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 8264979114614571089974) (lf 15637749925) (lf 15637749925)) (node (lf 14966989003) (lf 140752723771472) (lf 14966989003) (lf 14966989003)) (lf 129757943038128)) (node (node (lf 10805715087) (lf 1035930177802911802) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1153003977911222292) (lf 1761367) (lf 1761367)) (lf 17248985321)) (node (node (lf 12416393365) (lf 1008923973201428566) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559979) (lf 1022435872199081998) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603743) (lf 90170691190816) (lf 17114603743) (lf 17114603743)) (lf 3178765)) (node (node (lf 158336117121040) (lf 1144034160575987756) (lf 158336117121040) (lf 158336117121040)) (node (lf 1630279) (lf 15235055652) (lf 1630279) (lf 1630279)) (node (lf 1621353597059530792) (lf 7010609525898806263864) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3293511))) (node (node (node (lf 7379454317793767374980) (lf 123154228576300) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 9298140897932261146678) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010118275088) (lf 78074720927756) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2023651)) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 9298167931624653324364) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 108861583835156) (lf 122609976631495) (lf 122609976631495)) (lf 1040507)) (node (node (lf 14698373275) (lf 1035947770123173978) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 1130491477466808342) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 8191147092427720228900) (lf 53332287299617) (lf 53332287299617)) (lf 3211543)) (node (node (lf 8338730055520019054755) (lf 112161863598126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 1022420481317765168) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 118759872987196) (lf 909421) (lf 909421)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 9297978767246163886132) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769540) (lf 1022439173821022268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1153030369411907652) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 1026919680013271092) (lf 9731940491) (lf 9731940491)) (node (lf 105015105904807) (lf 9298167921729048674362) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698586323) (lf 7305766414088694906892) (lf 14698586323) (lf 14698586323)) (lf 2007221)) (node (node (lf 47832447000599) (lf 963882479503720524) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 9298194960918998990938) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 101165136543766) (lf 14564384921) (lf 14564384921)) (lf 14093884496544902529086)) (node (node (lf 10805797015) (lf 1144052852273938439) (lf 10805797015) (lf 10805797015)) (node (lf 4765294659) (lf 1022407286104293408) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 6789194543922755797030) (lf 1892579) (lf 1892579)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 8043744285419708792884) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 1022431477910601798) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919785) (lf 17181687902) (lf 17248919785) (lf 17248919785))) (node (node (lf 1187857) (lf 1144014369836744758) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 7010609502809062080526) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023607)) (node (node (lf 3825410071) (lf 1008922873824018516) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 1044959917515800588) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331803290) (lf 91269800181786) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105569)) (node (node (lf 14966841495) (lf 15435874348) (lf 14966841495) (lf 14966841495)) (node (lf 117111747289283) (lf 1044959918857977888) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 7010609521500759752752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506491))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966988943) (lf 1130531064315183192) (lf 14966988943) (lf 14966988943)) (lf 958563)) (node (node (lf 14026940557) (lf 13691297868) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 138553498501216) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 90169885884436) (lf 52232775720983) (lf 52232775720983)) (lf 16443449529)) (node (node (lf 14564139161) (lf 1035945570965700694) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 1044959917650018318) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 7674701306558673305632) (lf 14967070935) (lf 14967070935)) (lf 3326221)) (node (node (lf 1843361) (lf 1144040757645852716) (lf 1843361) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 1022418281623388198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908967) (lf 114361557975096) (lf 1908967) (lf 1908967)) (lf 3457357))) (node (node (node (lf 1812062219) (lf 139646903238700) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 116560715481146) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712333) (lf 81373255860236) (lf 1712333) (lf 1712333)) (lf 2056403)) (node (node (lf 12013756563) (lf 15301640197) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 9298194957620464107604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 17181081620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089211)) (node (node (lf 10805797013) (lf 1144034161180262490) (lf 10805797013) (lf 10805797013)) (node (lf 138551150198964) (lf 1022425977131155478) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944728738332016672) (lf 7010591500505180471332) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3326231)) (node (node (lf 99517145063587) (lf 123156980039726) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436416069) (lf 1022435874480783408) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 8560289152679581302844) (lf 909411) (lf 909411)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p26081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e5e4308eec903f207c41a87ac8f3709f440e88410f353e5601c803b05860cec1804f9383f62f2a7c8c23717e53e3e14b829d06d53dc602b8f7101393e360318067057125e64bc8f8b893e134a7c4c59d0d3617a42dc4f878a3213fa7c2c835103d3e0e2a48ee88ec3010442187610151170e31c85c29f031e4423c47e98fce20cc3c7474f907e1d3c02b47918fd2074c3e187909eff11e43f2c7e500ad3df634686210b2a0c0417f81f906da16bc3848f7b903a21044264f7982a201da7bbc29904593dd67a68f4b0dd91dd642187748a5314a403b4f4b82b63d2a41cc84b107219a2435c37106e621aa4d8cf7513620dc44d34f7586e60dd451047518ea2015a7adc1d31d473d6c3bc476d908a1db23acc7591d460aca7b9c05701323dc67a9874c83b31e340ec4f6f81d2048a7b6cae115a2153456343d987b23aea7b5c3f308e1124624880769ed32bb41c38a049ecf3d645764f65857e0b0450f47b190821ec27b1c4870cb13d8634a883b908220ec33447fd907e1ff27afc8430ec13d760e987fd1eb720fc3c64f5995160e145334f558d5a18e42828f550a053d5e356863908da11ac7aac54507ae1c9441285c29ea721143ac4f51838211aa7a7c13506553d360ae8f4b81c201da7a4c0491e8f013c235486986e60dc44344f4588321ba27a1ca8706e626f27a0c0e300ed2c062a48b009e7f0ec425b4f3d92e625c403b47518ea2042c419877088f7015c23d87e58fca1d3a28ac405029615dc28a847b0ffa1f9641f87e49e7701241554f3981b601da405c15f00ed0d46357854d093214c440588170f7e217c1a886030e493cde132837306a13936729868f0bf61c1a26ac6fd1c991336266867109a93cd637d83850f693b1e37e8ec68feb21043fa4f3382be0964798c0e500ed3cbe3e287c0904f20d44134ec98df60e147644f2d87e2172a42ac8550f721c7e37b871f0cce0d32795c8110af53ca674488469e4f12642a3852e9e4b212c4084f238d5a18e438e4f218c261a0c2a04f1f8ce60b442658f1d877e00aa78dc47f08d53c6621484489e2f105c03b4ee1885a127c2a04e4b8e0639241b48e4b05a20b4c770478190861e0278ac78f1d733ae402b4e498e06186c13782711c911ece3c6883f0f651ede40687b689cf126427348318c62194a304c8310c113c4e36087289dbf1c0c34382d105a63b7c2a14f0f8e063c3c29e4f118e0605dc29f853d0c363c3e343836a8e8b1d144244f0d85963b4276bc6f90846189c76b4f0b84d61872784c0bd08d93c1e1e58448902b05bc78148058ce61a1c267480390ae200a391c6f70e451ed635887208e931bd442a88590e921d1442388051e0d1d1e3a388148673015c3da83389e0f14cc29885fb0cc21c1a782c50d09cd3c0e38182cb071a0d92774c6291dd21c72780c4a1094600aa77fc70307221cc277ec0b305713bee12d82b89df30b4c3444ef78e0605f476c4ef58d9204d4197450787123bba280c5070cf21402779c63d0dee1ac41c4871e9de310d4218802a9ddf1bdc3838ecf1ddb1bdc35686390e3d171e2cb85c69dd7167c1f886c50ba11c46313868f0e213ba6767870c9dcf167c2d1822c905b1824423885710593b963a3880a9dc7212c4024ee188723b7e21b802a9d0b1c7474288049dbb02441d6810100552096412885a9db716842d1802a9db312942af85428fbf20d43ef4ed790b21d1440288550e92211c38386610a5d3b5637b871e9d871c0c7614ed3817a09ac1c782a69da31b2409a83289d9f3afc42a4ecd8d0e1422412c84110493b2e3048809106a20c2764c2c106991c7637b871c9d8f1a8c3894ec59006215c3ed4ec382de0daa760c8031d7f215c423479f906a1e7a75ec0f102353aee19b80570f6b1ed475cc8330ea13ade01d824b03d6082a18dc31b06893ad6026824d053208aa759c0c903a103de07b80f50d113ac616283629c8b0b0c19444f18d8e3912274c4e909e21a22757c03902ae01da2e4c5c908223a82756c1eb04113aae34f82fe9d5316742d083ce88c3118475383f308b60e942244ea7881610342244ea1809a3a82752c04d049e01da751c8450f453a86117802907e513ee27d84f70d113a7e027841100ed3a761a28e9b8d3e0c0a74cc17f03060c0a74bc18b031e0c0a749c04d1d253a56125804d03d608ba748c2991d213a4e117801300ed3a46026824d04611f3e42187ce8e1f1d24423870e9d1f106c03b4e69893e1c042a88e689d1b01ac2954e8b892a14342724e8990ae1ee2743c6f705821ac41a98e5d0e3d3a163a288589d0704d40e64e479c8e150a740c3ed005539fe05e82a69cb3165434a86251cb139f616283029cf716742dc4e798ef220fc3b24e7783f6361a73ac6c90d1109fe156827e9ce71c0421685409ce304640cb4e6f882a1ba2736ce4f101d0f061e0802a9cd71c04252855b1cd310cc29d4e678e0212942ad84330a8539962ce83cb0b7d398e348862906ea1c22730c42d08a1397e37b87210e4619742fb87089cbb21643ddc84b0f75396e15f834c9cb307ec2d94e578dee200c40287490e8a211c42c87070bee1c7272ac6f70c7a098c38f882f8c122164425882e9ca71be424b852e9ca30e94205869b0d3a0f42727c85710a9393635187189c97150434383689c931504723c4ab095a00aa722c59f04521742721c6c30e61) (q (ReplayFast.packedGroup 6 0xaa4134822ea01b09ac1b147938e9a1e4c1584f378c463cda7b7cf6f1d0d402e7608708a01318a43845007893e0f2c26550059dc61d144205003876e143424a8693096d1d0e3ba87429e0f0f2c24e85170d4e132a23ec47d085218d47835001884620027ffc5ad1ffb12dc3f688209ff7189c3834ff98c6a1a9c1e58e7a9fef189c7c18fcb9d821c1a7d9c7470af13e3e31b87129f0712647bec4230a5d155e2ab87289eef094c1074f718d321baa7b7c4b70fb2201a159c74d0f260aca7abc6271ddd3d562a78f4b894a14ea79bc3b70b593c9e35c87289e3f1fd42724ee9874a0fca75fc1491d753a1e2118e529cb71bdc7aa4e4d8dee3d5a723c2d31e3d215e0178f7090971bd47be48458dea3ba2379c0170de5210e37a8f8286a31bec1a848418dea393241fc7011c8d16e62ce85b88a2b034428a4461809e118241ec3851d0d17162cb85c4825b1af409648378cf23eca41ac7011f9520ce3818f8e90571bec72d482980863dba2e1c5970b8520760268f76903709647a548178dee3afa406c6fb1e6d200637c8f268637054418d47b58dee1ed22d6c5950b590426018810883fb00cc0fe43b9806a0ee21ddc035077502660178098813700bc04d409d805e0272091c0430245049602181248243010c090410d80620432055c041015502a602080a8815b01040564219808a086210dc0450435085e0228216821f00c4087410b8062042a1eec04707b90f7e02383de87b7011c1ed47218dee1c823fbc84b10351d4e42b87528f2b20cc3ca475d90661d723f3c83310511e9641987a48ecf20cc3b347d590661f9a3e9c8330fa91f2e41f87ca8f2f20fc3cb4779907e1de23b7c83f0edd1f1641f87d283d31f140f447f1902e1fda3f6c8170fe11f8640b87e08c1320d430443a390820e8a3d5c8410f551f6642087ec8f9b210440e47c38f861f323e3c7c310011e9e3e187d88f3320344154793901a1e9a3c1c80d0f310036422800c8eab21143c1474190861d02334c83d0cd11d4e41b866887471f1c1d141e98f2607a202bc75500ad1d363a980568e971d3402b47438e96015a006c74300190d3637d834c86a71bec1a9434f8df60d3a383c6f50e0d1c3637a870c8e4b1bdc39245338df214ca29bc6f90a6d14be37c852e8a631be429845358df214d22d7c5950b5d16c62ca85b08b6716542d945298b4214a27d8c6ff1f613fd623f8fce9f8718c47e14f138dfe3c4a75ec0391d793b663808ed89d631c0c7584ead84963ab22e4c2510b9108ae026822a845b0134116422f809a08ba119c04d04650fce02783f28e5b1bfc396472b8dfe1caa397c6ff0e5d1ca637f87288e631bfc3984e438dfe390a118c04d0461082601d82088a7f1c0429f453d8e0214f21b5c70306d5150e38085428a771c0429d45418e02150238bc6fd0e2d07de2d181f6875f16841d745d18b3e174209bc04b026d029601b80a4823700e408d45bb8b3a16ea2dec59d0b79173e2cf85ce8b9b167c2e645cb8b3e172a103c03b040d083e01d820e841700ec105420d807608321e7c03d079d0f3601e83cc87a700f41e943d1807a0f421eac03d07a90d8e381836286cb1c0c1b243678e060d9a1b4c70306d1398e37a8e628b7f16742df47198dfa1c6238ac6fd0e291c4e37e87129fb71bd47ed4ee18e023b8200dc03b00353e263168f889e431c047904ee7809a3b9a754c03d1d51394601e8e50991b09e413a8c8c8e831d04006408d811a18727f9c3f30b420eac3444ff18d12040c7f54fef8c2a09c413786891fdb129c254802a9fd7185430980931db53fa619381bf06553f9e0ce8197010602922e2c6390b893f9633786770dd13e9e2cf82291f4d3f8e34d859d0b761bac12a8fd09fc31a6c2f486e89fbf18940fd827c9fbb0b2c1c68ef49fb71be437b8b209e5b1af42cf85df1e592c962ca8597164936ce34e85250dd9331e66382871b653f2619f8fc89cdf38f46cb85ab1c4d04b619f812d065516e634d8e6f0b713f360968fcc9fb31af428186710dd93dae35e869d0a321bb250dc63d0c72286a379c023086a3daa378c6f10cd61bca7ebc4350172024a294c40f082a0eba293c5270a513f560a981510dd93f4e33d86731fa31ba4375815f06893f3e214846c9f9b147c2804fcb8d3a127c3444fc9867a01da7e3c6bf0bea0cf4375401b80be006c1054fc5809601341974fc388fe19627e0c69d0a461ba27dfc6bf067e04a41944fbd8be6120c3294f9784ca0e1476487c18f821f147cb4fb78b2e18ec35a8fb69f7718847dcc68d1f6b099c792c3871f69212679288489f6f08542e24fb58c7a215637a8854828b051475d4fad807200f47d64fb38ce213b43764faf8d1a1884384c6f50e111ee62cf8fa68e1f243c37a803d1f1231ac7d78901112a21c4310868d1f2a22b473e88c504ca0dcc3dc8fb1122a1c3c7644fb18d721caa3dcc2c110e20dcc132803d1f12240434686210dea0e043dc4faf807a3e24480887103f600ec6cd47ad8f5a1e7641a879c9f5b14842664e7d86ee00e401d869f1cf93eae242846e9f531e040b3470b8dea1c2a72dc2671cb53e9e2ef86bb0b993e967d08211055a0a327d1c4850cb13e862ef86549d7f12642a6853090ab1c2475f88549f3f37b42d58de69f3b153438e47b9869a1c3e38787b89f3713ac3444f9985aa1a227cac69f1f29) (ReplayFast.packedGroup 6 0x3cbc4308ed49ccb1a9c732511d82fa312a88dc25305711e8e2b481350a010abe06582af01323d4c3d1511981ca0ae288bced50c060d3288ac2cb06c5444e81b83cd074a13fa888cf85101116b62d68441221f1f84410510d882e0f52885c67909421ba420b83cea2133b94428870c9027204c2bc510784ca0d32882c5491e45440e1e58f88a20307ac11550438d0e43a48218368a1ff393c76a50fd8592044417f50fb8c6a11242288e7b01be17c42f78076a1f319e437750f78d7e0cec72250f59c9e1c72879c69106e21c22878c177094a39ca83dc70320f543be3478706a1db17d438780768f4f1b743688688824f009400f812721a11da609b80fb81fa03ec344400b8016001405483db08a71e9c3b4410d896a03a4086444b88a6183c225479181a21e42875c2c7059a0d12874c2d104de0da210cc5c10431439e01080a4a1cb1dd409050e3819200bc02180e90ea12e660ad80d717314386320861ca03f0bd408d47c38d5216fa3afc3b90f861d7a10bc41b083201d4039901e801304840048216a1bf19ac33c84cea1bb1f0c3b9476180fe1d8286dc3fd0e9d43661618bc09d9b1b2409a8ecd1de9435e36382290b990cb63528718864b0cb433d8324898b13042628688968f10a422740d581aa2d1a07fc0ff0d114356074810aa1a707bc10550c98d3616ea863c0eb0215431641490c38eee42de3b6810aa0c30c2c0f2821a8f0b01ec3c24f179ea61d8a740c109216e048a711c07b01551e160548e230ec505a6077816902461de43c24e239ea6026a38fce4f1d121c7a66ec6850cee0caa62fced518ab39741a64c4b8866150261acfed21a213fc0988e809863094c1054bef8d56046417f830317d709541044bc18d7e0c9a5dbcbad01de2ece3b2877902452e6601e8f168dfb1c0c37e8b55936228cc4e0836f15152d1e04080a4838311fc31881c116a92c5e05e839a95f7126424a8afa936f0dcc4db47278a96153458b46678bee3b5227dcf7b0b590c66333834c838311fc21481c108da096486741c1838211fc31886e30cae1c9c5cc842908d61b6c367831909f6430c214846b0ad22c1c5a3844c89f7013c12c84290c3a0a5486290c7062a13ec7f9431984b21ee418c829904560e6c0f887030c390c6618e83190b992eb603f80a8974700c401a803319b92e66371847f0c62195c12c90cf08fe18c42cf8677085211ac75390c8970b101462947e5806608dc3f24b77838211a25accc4117da170462e4b558dc6195a5a3c42908da06fc0dc81b1168e2d645cc8c4b186a2fbc5c28bb718be0104063807f015200d41ff823d027a41825a3c0dd04b210ec15c8283168e100420484051c452d1e5aa90d316ee2e8c5d68b471782010c0a0823d006a031c83080ac96ab2ecc5f58b55186231540a58045047a030c056803520c117663a687990bb1434e068814b0aee1e463c884769ba337442bb8dcea1a33fb42814ee98cf61a1c2814b0f84ce0a3a583c40b1dd107f60f281fc96032c3c5808b06a19f0a7477e50cd8d1a3bba865c9b11599431e12c804f08520e6c38190c7219218741ae835706be0ae47f9806320e943262d0868307e615a423681bb0a05431e12c90c580de0ae2861c3190532417a860c6290e1942fe38182c50d3e0da430a8688a1530b2c85450bd892a12ea85dc2270ba142e608490b78eda1dda85ac63d0e4942ce135907ea163090c75c50af8d1e4022856c3650cf61caa840c623210142ae3ae8770a1530e2c135836aa14f0eac25750a58846110a851c16306d1421e35f9086a14308a4197509f8c4e1c3284ec6650c0214ba847c33b211d426e42f885121331c8c39085f70cba1c1a84bc2cb0d11421e34f9086a12b1b141f885caa12707ec34a85ae8c0f181c1a950918c7a1c8a847c2c31d554236347870aa1171a9438a5089859a08b2843c33b0dd94216161833b05f9420e0fd82e0a1030edc2d9507f86ee3ac283ec37720cd41ee1628fef1d61415e08c9056a0f33bc430e50778e0e3b3c39050759fde0da2839c6a91cf541c6302852ea0df0204015506d8c521c1a835c627201520964128fb6a0d3165c35a883aa0cf0b141b2506584e20d9a831c5f90e0d3c5678a81d0a0c31d3c3b24f05892a3c121a7c2c1069d417e1278230a0bb0554268505b8bfe1c7282cc6ab0232133a82bc6ab05fd41562708e30a0a70efc265505182320672827c2c505fd41363478ffb1d823a1a725c1771c9539b6357850d0e4239b42bd504b858a1a223f2c7e508ed4126772885f0e41411e310868d0e0d4116137904384e23c02820c119099940c624b9030a07f056c03b502f8d7640ba81ec3f108d1204634786af0a1a20442bd503b876e110281cc689206f0ea41e64e579cae14bc2fd86010e0e3b3c38e50318d1e401472b852f10b240c2408c811101e1d1472790358e0e17dc38e50339c9e14bc818c6010e3940be2ee85caa05b3b94298502b9d9e1c22814c1ef040d409e3f688509f673ecc4284f1d82320b1c78e84d2a04b0edc25b84410fbe1fba057c26d015e0a9a811c25104554086771852ea03f1ba434f8344a03b1a3c7fd405787721f0c02b501b8c661a843895019881e104437445b98bde16e21e3c635078e39ea80bc83910b119a677286689edf0edc7b750158d323e3a795d0051e55404e1bb8368a02309641a2500f854e))) (q (q (ReplayFast.packedGroup 6 0x43b62f990eca1f71a6c87d4c358ad230d283ac70320e9396e2cb8e5a9c9b165c7264e478d0e391a417c6f7105d1fee0a387fa843708f410d42f982ae0be2260c4c1221539b62a58e6c9fdf1c0c7f74ff3809e3fca7adc6b1223d2a4e0778f5a95232a4c548400b818e002a093c065024d3dbe3498f6ea4370b0490d4f4180963d028cfc0c717590f7620183dc973305048cf41fd846e07f22cdc1430215166612e8b98821b05040864219847a08620f4c59b03d10e8e2cc83a2a43f0df419651a7882e469a8d1c4332345407e0ab901ea1b30cec86c50bb8d8e42ea711c0c11c45459e1298208a00f1a9c80345c58d5a1712414c13b1051170e35685c2903b093440e47a1818a0ac48b387a0a02b1cec80a5101849644028a6c40b22993ab601d8eaca43b02f4155511f870a447c764521b84ca0e141a6482f8b2e20bc776520185924802429cf2f10a61c2a394c6b90e5148660ee81db00ed485e8e385caa42b17dc2fe8c5ea4271b1c2e8480b84b2202a908c3cf00460292907c253040d47761e691dd07a1439e03a806f21ce0822839c20720e60822906c5690a01482e32b92098c1e11b23e5c51b0a01000e01a87cb0e9e000c1dc52078c3611c2902c6bd0a113a3e12d8e8e81230244047861ca4071a9c0805201858e00aa8ffc029041147f621486310c3947ee313842308813d060a78f408e531cd4394504b8e06412a8fcc2c705923bc28fbc17502e705cc76d51f58ce219e437648378a021af441b84fe9d8f18bc76350b7975a03bc85b51f39ebe1dd40548005024147c61c6907ca3df177486b51ed90c21c8a8f5c691224947a64278f850b654036165900ca3cf16842ce83d0907b099c41e51e58abe3d2a861c0e92185478e0d181b10a7d435609d90d4a3c33ae43ff8512820318b42dd40ff820203fa8efc07b23bd399631a8e64a3bf030404d51dd8c6a16ea8edc03507fe3ae23b0c1d30ec21e228ecc0190022056420c8076a3af103c03b51b1827a46c28eac6d50dbe03da8e9c6d90d9a03ea8e8c48d079d473e3bd87d307b542de73c81208ff7144485b87faa39b0e7c1ed51cb882e0f428e4c41107e5439687281d09f633ec408451c7874a102c1e651c5882a14aa8e1c0cd087e026a8e0c07d01353d6e09e8f5b0245460e12e80768f6f127c2a0477d8f6e1df2861c13b2186460a3c2c0c10f0946fe18f91bd849e0d128ddc60f08e146e6060843f0f0946de03d80c1015146d62f4862d0ca91ece0e887b3066d3ec63b6878b03a10c7639a8fb0862b0c7418a8688a367127c29e50db808e436a17bc011003201da00bc00f002e01da174c2f705d21a228d8c0431e2946be1d383cea35b20e441185c6a3571af435d83f285f3046c17582f90d1146a62e68b06a18f050c8634087810a021c30e51a78b6a0f3a789c28b01553ad6125914886470c8c75a475180621d421eec39f0b820f7222cc4590c39159e2b38f12a34b0ea41e951a38ac614ea8d0c4630c390a5e14b861ca33f1384091444581be111404380a4a33b00a41f7822c843701141fe85c10e9a1e0c10d4e8d80de3a328cdc25d04aa16ea8ccc49d0a321a7426850c5827603a48624e8f81ca3a3a8cbc07f015546560448edaa3270cec8aa51918096013466e518f950a46361c28a60a317012c07c917b82da3b6a5b3d17b1792301c16f8b66a313030c5a9518796c6051c5da51858276460e0748120a2f319dc34281ad034e0cba8bad17518760ffc6294f91a2f23e445ec41fd85be07f25b6c14b02862db28c0c07d013130c62ce85a3186145fe06980c516a545f616f8a38a2f745ec5b482d916c945ee16d82dd179545e6121823d178945de01a8033179d45d62038403185d45ce8b9874a967303240688b38a2e71db4087517185ea45528b7c04500822d2a8b6d16d180608e45f9516d848e08f45ee515d881e45728b5c77b024545a65138a2f076e28928b3cf5f015543968728788a2ab16742d19154975716ac5d54b7f808e010c5bf51658cee1a0c282845b0a05458e059846ca2c32ee48afcc4d0aee3162105c59d0b46095c1054fff8c460edc7ff4c3d987a12d46304f8f8a8e12642984ea98b3a16841e88f8f1d511e663cc874ca2bb167c2d084ef07e5456e6308c570aee2f0a8acc413079d2a6601c8a98a2af19dc342859f0b460ca4195839304591f061c387c1105530265e485ab18113d1633b866f08363d1280cc6770cde40628aac2550415438e0a1823d21c5454e12e8344953303cc0418eda952715342a48a9295232a442a58a98a2a31844153514f83e60b528a6c3a507a113f6219846c89f313e427e8688a297093c1174ebd829a3af28a4c1eb040d3e3e3518f8e86c70b441378362a047174481185ca9b8716fc12b8e7a9937326c6c482771b85451e06e80e50899451636786db0d11450e324861ca283012c02481cca27305f476f9138a27f44dc1b4513d885a14fa89dc3bf089144e60be913706d53b7e3438edea26f186c1378271107d44d624c8536a2670edc2d65131885211fc81e512f84aa083a896c025041544663dc8fa12256093488c512b8bbe194a894c6310cad422e1bc908aa24f1abc24c8e56a0d741ac7c15125a0561c7229cc6870a7239241b54edf8a8610e476f4f9d8d5e3e720ecc74f03b1448e35f9096a2433bdc0be861b06d5425e3819096a23f) (ReplayFast.packedGroup 6 0x40c2868c2bd0d2e20e2742c5491d093b36391900510b1023e09a86c90ad202f41c98e8303964ae47668223043e4c4c86887a30a06023c1f38687054e206c194531382ba01dc207841908dd3b361c985691d9a3bd490e83ed04da494a95cc0bd01c6038495c531187ce11ba987c49d0a32140a986c0bd08d51e5e12681f1052608aa004c7790f2e00228eac52323aa046a389c6990e254c2e20a803d0092036440553099e6e0edc887530788524c1623f8448a607085457546698df2400424c8668a4d709ac0b7926a8aa305dc2a846ab86ee0464355904e906311fc41845af8b5e3dec8235301893e468a13fc09504fd4bfe0748750a5fb02f480752fb88461822893c9c303f628d21dec42b07793c2e3818f0aa1031524893400b87f2002a093c05d024d1b063499080895b1b0425652f98c624a520b9c61502e53cde3498f36a4b3158c92c50938c4a424a2ccc0490b313c763398f1ca5ef050c3a852f588fe11a2979c62f243d4bc688085bca5df0a6436146a586fa1a9291ccee3100118ce3199238a5db02f42384e8181d23a02975c26706993b263628ec8a5d30e941e745378f763b8c29b52e7817a070a972c54920ed181e0228043062514de30385368d4b1a9438b507185821bec2a4849720e14b8e2118e548b2312142ac8590a5c30354921843508d94b7e1d884d2a5bb39e48cb4517893a145c82c52db9e5e21843df8ee50932153439286010a6d4b662a48f7ca5af02f41524ec987e214222ffc2c1070a485438485ff1d911786307865487d7178436283eb0b9520f631e883ca5ab05ac09881c6a5a702840b68198a5a304c408150ff814210bc22747c38c320a9a0a6c14d026d1aa631686a90f853b2690a84908ccf125c2fc45ff908e180c7448ec88bf3199c2fc85ff21fe1c1a967c631007a00dc94a4ecb8b2e18ec76552cd861a36da1dec489077a1122965c3ed075d4b26025804903853d6e1328f5aa58f216c39241d780da02c480741d583aa014c0eb52c58552094480750719e6a41c442d85ff10754b0e132837325623ca41a64eb186f23ac4308908aa5830af4516512182fa157c76f91208ccf1bd441c883b10b221343334841909a2102838c6f90e3a216c8388858a57f3ab419552bd8d8e172a95dc2bf05c5317e1c3863d04ce317a95ccf090c360a9a95bce8910314ad6352837d0e2910b6380863108593a8e75181249e3f3c7c42d4e7b8c5a39ea959c1710a7d199e33387069e4b0dcc13286291e494ac61b990ae90a70dc442952af87a6107a93cd2791099494e16692528a7f10cc2b1853e8f8748e43e152ad85da1a22955c61b0a814aa60bb8e66a54f00ec01c8302a54b18e441752a38c7a1242742ce851d0d4a862ed90949d070e4c74152178bb6485c73d510d817a0aa21ead10d07aa104c329529f9dca3a1a94eccff1c7612d471545c7842a171a838c83b1dc641c294dc54d206141262a69049102d4a6605e8ff4a4b718f476a51f18d8e173287fd0ff108d39161c98e449e4312347524eff816e024a429c853105539ce0b791f08e5b1044280472b8ce21422361c24d057115ae28185010cfe1a0c25484a7009e496a256c56b0e590e5e36183970e5512ae360856b1dfd10b62168e731e4212ac256925ba4b6187294bc63108fe2d1a94ac47f08521132949c41307a90486074813b02411d0e3a18122a5230e64947c56d0e614a3620a83d4a47300f401d85be8f8748e43e14f6f892e3dba945c157023549a60bb9268a51304cc2548102a50f1b247a752858cfe1a0c8fe41738cee0b2c1c6922102f63f140b9528382de41f2940c0cf048e076293fc6130d1149f635e869f058a3fbc809527ba4021a2293cc68f0dea492e24a924aa4ef174c9385275886614fa939c4dd107549c635f869f06761bba937c037007206523c8c4050f2143e633890f8a0270b148094f3f8a163cfa936c26b24d70e3c1b35269858a46b2933c6bb0b954996339867b0ddd498e026804f0ba149863aa8166a17307ac1164e4b86ee392a090d0b90241497e0758108a4bb00c401a84bca497165c92545518866154429f4f99804e00a47cc525b84da09a4015525988663c2292bc22321b1421634f908485f31b3c17c50a187264282094c12902c1443e88790a4a4ab12943445253859e00aa928c3d10895493e31b921ea27b05c489e524d81aa0652925c6b310754926079811a9c8710541e64395872a390a3e1c7c30b76105c1e64ddf871e42ca64acddf087e3252923c60f0cad4916038806b0571490e06e80a4a483096415c43c18d520f0291dc693076e48ec29ac4970a6948fe35e85028a6b108c29a523d8ea6206291dd1110b6517762ee86358d7617321e0c6351cf60f042dd5239840600aa806c38b201948de1d383cca05f1a6c2ee902f0b7b16ec2de840b074a18d41e6523582b2046a919c2cb1da23f74918c24f0459428636390a0a45f125c29a522d809601240e543ad875a12ba787cf0f0c3614fa915c16f06cd48a637c84971071489e0b79220a44b156405e81c88783080c1e04dc38b7e370c103522382de42a2910c2cb071a0daa8d6c26b071e0daa810cf9d093215348108858a27f09ac758511f82fa44fa2d7c6210d1a16ba29dc4ab086e14ea815d0e904113e967d287b8892340ac76a448f891e1242883c2bf06de441a885c5972359)) (q (ReplayFast.packedGroup 6 0x167475689c30c060c9c04a828104ca098c546838b140d180e01d91910cee1a0c342859d0b4619bc1048ead00e20c9c1958603275e4a24269852a85f700ec20c91910cee184c342859d05f63ab44e1832706562f4c0788edb17ca30240da808908e1302630986150376024a5f2c6770d061a143378a99217e2a340df813506e6150c9d38c1e8f3319dc2e987ad0cde1bbc14e84190dd619449d19191060a1a142cf879926b242141808159031a3e4c9108077046a4ee48bb8c0917ca2eaa910d1910cee1a1403680df01b63b9c19580f127423faa7c9c6850cde0c040ac9359083246447c980771e72037c08881871fd53e4e10f825e8f331e649d14c2f946a3e4c4e14bf98c2a060c910837e97cb05245f280cf15d6245c9ce4be5978e16ac5fc481d888e0f3a14ed3a30cee19bc2e987ad0dde1a143058657276a20745e99157053a30ec26383010f33449c5eb429d8c16174c32b86130b3e168c3cc824d05391e6660485d322ea4ed418286770d0a0c9c0d4879897a7167c2d084f507e5207633b85d30f5a19bc377860b0cae4ed49d183050b3e168c03a83f5082a103c9dd881d0352455c6048799849245dc5d5814917ca01146178bd317a203442e08798985f16ac0f28c2f185a034410d4be5978a16ac5f253bb8c16174c32b86770c261a142cf85a3064e0a76116829d08d54ee62638c3a9f270dd47c947ada746174c30587ad0caa195c576833b0dca28d48e8d1d11cc6270a8e8c919122a474419d8a3523260cc44e1884d0f56213c7c2868d0c421a0c337837503f62f542d982e5020a12d42688ac2a3a316742d0841323a23f223d6c91515da0cec1568331274628d44e183750f5a05cc54653b7a3ee0da27a2c60b0ca63d140728fc8a76b19dc342859f0b460ca440e8cdc97572eac5cf53b3831605fc7f553b183520caa9d7c1bb1fd54dc6309860b26e10b8615f837105c14eb615f875297b707ec4e14b4197b6301413b8b40a757094477353a986fa28d275dc59f15d530ee20a91e6876b16745738ac31d760fd41da91e718750f666018047181e167c0a480cf15d60f6456753a7959e2b849d2c54715b14e8e2ce8ae6963b151c58e46038d0a19dc30153a18cee1a142cf85a3045a180a14ec6770d0a0a7414d8326a2af16742d191669fbf18541c99157034e0a9a3d6c2bf0d2a09940fd8fdf0f5a0b829cfcbd70b5630da2cdc6130d06167430585a10cde104c20a844f099e0f4a002c0050b354e762ea8ebaa32b03e48ca539b87e2484a9ccc2db05ba361a9cbc6110ca941ee34f92a720f54e560a181d0a467004c919539384e205ec910539181c2490279cc4191e713f766b88e370aea38fa786cd711c7615dc71b401382de004c7ee838d1e1a093c16591ad1e5a08b2919c38d0d920b2c7e2816f235a48ca9c7c5190dd139d69298e74a71b17cc2fa8076a7173df43308ffaa713013c0248f1b88523c6a9c3c60f08ae194a77ecf091df94e16207841908d14e0e784937725d94e062ef9266a46704d42b4838d24424d9c13892331fda3b229bfc04b009e142267bc4db19ed4df624f8c4a9abf15c46af48358d7e20d2473c8e711d601da8ebc04f23ad33b66f78ced096a37da9bdc37304ca0e1c9bcc63d10a94b6e35792da905f18e4132862b105d180e19381b306550d4e2a6849925b614dc1a988590c061c929a0d34110b94dde20683f2a4ff198c384527b8d3e1c04309843924f5150e380927f0a854dd63568724a6e710d405c8470a6e30284228482d8b2a18844168faea6df211c3865343a686211a9b6d01d1ef61b0262acf852125215642a936d0cc631529b6ced50cba215288bc6b1222d4dae34f91010456093c17e536984ae08229b3c2d104de0daa9b2c2771a0d4d8e1e184d28ccb14cc29886010cca1c929b0c6af22494d7e24c854d0d5e395a9aec08300554d6e31090cca4ab1c0492a53598d3e00ec01c8300a6af12048b1535582de404a704c5751c114bc62ed85cb25e2173297ac42925e944de3188448901b0dcc4068f291f5d0d7e1af9136a6a70dcc4e1535183da09ca27dc62109f6411a9a7c631260d4d169a28f36a69b18c4337866d23fa4be40f8808704e54d2e06c829b0d854d261c3838914a54d1e1c389faa68b3dec80e53439c9e3bca3f4c389092109f614080cb04f911de3f48476a067200c81950f5908e18f487a53419f0a3cda99fc3ed08d14aae0bb92ab202529ce41892971f86037477d4a0d941a435c53950bd8a1a42f22ffc3730bfd4cf61c38722961f029c1568b0ea1773b241f8903d217604cc77843198e461c84301831888c7186c23182aaa677411c42687d9109e1f7c24b83b7209a47ec2b884b6a6731ac43925335892a4cd299bc497076e12f27cfcf9f1b094cd628684b6a21f0edc88786c0a6670edc71350718d6241c294dc6af25354cc679b8f7b0e114cbe0758fb182863ec2811c3ef20454cb635885fe90932124385532b8a6a3b0480e4fa99f521daa3ccc7990bad4ca674391110d814c9e2349325881e0fca96cc6bd0ddd3f2e31386650cba3f2c7be509b8e723b1a799ced721361c84772866525b116e631685e9236a3f842dc86531e661baa991c3c50999460e20d9182a64310cc976531f8c5e4c7639c87129e4f15b4793531b82e23b8298cc73f1fc14c5e2e99092a62b07d416a52b98a92) (ReplayFast.packedGroup 6 0x304e03980750689300e61d8fe488f711ec17b829d180601cc03a83450d0a16742d185a106fa493c5f783d2980711ec17b87391d512e160c684ce96b3182c90f498d98322eba23dc2fb0c1611ec4c686e50ca526362ce85a105ee11ec20a83cf182600f417d860b091a202c372865488f70bec7f28c1305f60bdc2ce860b0b4211ec205914d079e11fc32b82590c261a0c305866f089e133c06e8eae8e2b1c54204840718911c565c28c5c88f711ec75d460387fa0fec62e447b98261c5417b829d13360bec341859d0b4219bc5ac8c4307f611ec61586510826479c1e784cf0876111c2468eaf0682180c60c814b008e3e4461685c1167e2f6460180cb131930b65e28bdd1662033c4c6c27710ad180e14e899b05f61854342817f031a0da460486030b822f8223dc3fb008e0a744cd82fb0e2a3e4417b86130d0a167430585a10cde11cc32b8259185a01cc1a28c2f07a610ec227847b1d2e306223dc14b0aee03444c6847a985f1a0c82c4c2d807a16742d091e7079e206c258843b0a2a3062615cc530b822fa260ccba10b822efa609c2f70b3a16840309389079d2fae0dc82aa979f168c2ce82088607188434691e9208d0bde17b830316d70bc48aa4a6f88061024619499b8b3e168c8a548bf985a16ac5e842f785ee45c4181ca6f0b3a4e7c57342f785ee29bc34186850b3a19bc268871506062b0c45f8ae713362f3c5b582df1469266e2d58bd5096a2d9238ac59d0b462faa17bc2fb0c161b9417b84190ca50bde0af8a6f05f60a74305859f0b46168433786e50ca6195438a825901ca08bc17b80170e1e00ac8eb899b17ea17046234b41a3ee46b2537c2fb18cd28265d58bbe922f1e6c50343238c2a1a141918368917f306460984b516d10e2e30a8685276d0bee1c5864f05f6184c7a442fb871617cc371825d0cee19bc17d89151ee90bee1c586e30c9e0bec37385928f374c0c534438b85f61b8c3058fa285f72b8417d859f053a168c12e822f0716185490e438b85f618542cf829d0b460974117838b0c9e0a940d686e30dce31845e1857308be31b21c5c2fb0dc61b9c309915b03623c2217dcae105f61b8c373859f053a168c12e822f07160d1445f8a070f36456c5fa82850c9e3012460ca8d070629a245fc6e318560bec373829d04ba18541cd838b26aa0d121c5c6830cde055c26742fb95c20e2c1a186e30dce167c14e85a304ba08bc3058a070f36456c5fa841b0c9e0bec46088bf1ec601da3cdc3430dc6182c9c8865901c64ad448c90ec87b31b8c12e86770cde3dd45f2438b8b4216748e586e30dce167c14e85a304ba08bc1a2815717ea0e2c17d888114110e2e37386e30b4216748e5829d110229ba17dc59f26050a7614e86770c161ce448c891505f619547a28f7085f70a744e18915123216742d1866f0e723f1c104860b0be60bec32c838b1f92037c5a0438b8c160a7439c82fb0cb217cc75489c31226245c48a89190b3a2b9c2d1866f1f8e082418286770dda0e2c61781531e8228d49c681fb017e12345e78bc9173e2ad41d98bc71d7d0e2e305829d0cde1ce433b85d31386167457387150d0a0ca466e838127560e2c54693a921264adc88342fb8be6174c2ce8ae7053a270c3128915123219bc39c860b0e2a0db433b82fb146a1e6c9c68fc907b130f65d28275175130be14e82fb8c164ad214ecc2f06da2bb42ce8ae70c42245448c8c3d05f60a74305833b067e4e3437386e3146a1e6c8e886588f370ab415b89c3140e07ec84982630f3530be576859d15ce0bec8c9833b185d30f614e8c66983f246430a868515320da45fcd35315192f9630586570dc61962440cc3d16e1180e1bf8aed13623082191c88110fe47da17dc2fb0646180c342866f17f20c040c88be513852fe651a8aed0b3a2b9c14e89c31357424c3d6c7cd109a398a301c6850b3a19bc301432385f61a142ce866f0646180e17e8ae7185e2bb2193ca3506ea270a191d3b505f6464433b86850cde0c8c1bf93590602061c08881911fd64d2c0dd83268647180c7c693b50646464414e86150d0a1eb41b589ab0572433c06e8feb01e206524d5c25b18cd1eb68c886770d0a0d648fb832700c61b0a301c36d23220a7434186150b3a19bc1c590a920fe061c8fb92cf007a267445289951266134c34886212662253a191c2fb0b3e168c30187ad049a08b419189ab030642a24d5c6850cde0dfc0c683008647180c3d685a3276a0c8c17d829d0c2a1a1433782fd222a2bb44d88c210c9a308a3d6c603276a19dc34281a9064d180e14e82fb17f226ac2cf85a30c0617d43d649ab9356300a604c9b115d92fe617d86850cde06341808bf88c0719dc342860297cb30045eb827716752f1e1208245178d26ae337868505fa303c5ec8c2105b209d44d547ad9fbe08b217dc2fb0c161e648ab865687b33f549da42fb876a2f9417d43b58cee19bc377864b0dd90bee14e82fb08320c1433b86850cfa167c3378799181e1bac0a486511806245c4898245019e0ed428c83d91fe631123ccc59d0b464da217dc59d0b464da45df429d95da1eb49d1829d05f61e625f2c03b0832464433b868501c6057403b824b0c074ec419342fb8b3a168c10681f90cee174c33786ef08321bac34686210e7e1a1417d82ff06da3ebc4278f850f3a16cc1d886850cde0bfc1b681f90cee)))) (q (q (q (ReplayFast.packedGroup 6 0x1a142ce85a117c6113c6178ebb07a601d414d8119219e304c17b832e97c700f4024818b06fa18542d185a10826479c0898be29d77182c32b4eb198222f0a619cc11007a1a0c33784cf23ce31b42cd4c2d810202240cd4c11809200f49dc86150b4616840d08c6d1d222f8e7eb802a969f0ff40658bf6965308cc12f429d97722f8c61b829d007a1674594804f081645346088c1f103a30b2594cc33007a19dc30986830d0a19f43378c1f1652063c7f881ab08e12ca6309819b103a11aa14ecb4f0826479c619829c8b332ee42cc8c371d622ca43258b4e965330dc2cc86e116513ac661b84170b3a16841e78bb9007a184c3058eb11d7631b42274ebb882e4ee46174eb18c9616625e1c6770cde1bba2cccbe30b322f0a754c25d1d5d31b62d185a1009202047544599986e31b42cc4ea980563a463418685034e06840814c6d9876184c2cf8c6d0a322c1c2358cdd835e11a2636d3b908fe2e422cccc371fca31b42cc8b6098db19bc33b86ec985f184c341859d0c1616843378c2e986701245ad4c2fa3ce0f3c267818b089d30ae09d8e80983318941b98fb88f4301ec3d04be397c62ee461b859d0b423064209881d079e10ec6158785166d30ae20991e7103a029c01e8c2b185b013c33b86830d0a19f43378feb0226133c5e98ff09857013c60fc16b22f5306661b80a7169e029c309846b1823184c341859d0cde4534236915d099d2f8e5f18c36969f062c5a74be397c6184c1eb80a708d5300e341866f099d2f8e2ce85a108260f3c21d878517c52fde09d92fe97c7207459d4be18c2611aa18fc31f13352f7662c84e1170d2f6e1b98708897b125425e4b918d0616742d0866f07a60f3c20a84ce969f184c2ce860b0b42113c1e983cf00c2166c14ec113053920762ce85a1082620725a0cc631886138c5c344fb8d1a13ea2d6c04b01f216b2594c6830b3a168433784cf2395026603d91b71e2e026254cc61308d92a4e2078bd2922f138454948db8cee1a0c025804f0a0922a607781229047094437547f7809241ba1bec04906f917562cf85a126ed16b62d185a1006e4d7214dc24d05363b9a26ac27708f701f40658098866b188c2d642af8c26182c1574333808a08f43a542f7809603c40d3829c801302b40048764855f112406a429d80724eca00cc901212621c200bc01905ee005c1c0829d140e0abc30a859f1d2a30c415142af855e0bdc23d859d06660a845e5433385ee0ccc157837e8667005c1c086150d0a3b0a00cc019002e0e0430a868507062a3448c891506690bde00c801707020bdc30a868526b20ccc1c18a8d12320cd68fb836a8667281c00b8381053a18542cf83331d2a455c151433385ee1a14337830126b2005c1c0829d0c2a0ccc026879b0baa0a9a199c2f70d0a19bc1809359002e0e0430a82ab00921752157c019002e0e0417b829d0cee1854342859d0b4619bc39c84d5151a0e0c19993591232281c37582af26d20a8c155830101b20cd226ac5a30b3a005c1c087391d620834337801905ee0a7433b82a10dd6174c5e48bd9060e0abc5e243358cee19bc37586ed02b24e3200cc29d14d1005e14e8a69002e281c00c891509a900662ce8ae7066a2bb400c836d151a0b047d788471d120d3413289c28f37167c2d1824d045d135626a804d0c2a0e3c79d84d48bab168c2d080b7022200aa26ac68516810df601c85a30b420224079802a866b00641be83338b46167410682a117ad0abe2cf85a302f709441174019802e3aec00c817b18210a8651a8bdb15cd05ee17b8c0702f61a1433782a116fa0abc9ac82ff01e206a40dd8edb17522d3c03c81490647030c17d80aa855f0abc51a42a1855e0bdc603829d0d0a16742cf85a30cde010c185813f17c208bc11982a11d223a5411a8251169e2fdc17e8c21018a228c52785d50f250abe17b8c0702f60a742cf85a306660c8c5f0823305423a4474a8b4f17ee2f2c5b3833517222a6459a827700f60aba19ac07f0f410c8e17b8c07066a0c2c5be81b3035206ec5c88ba9169e030c8cb82fb9ebe1e240e8417b8096013417d401985ee1674305817b0f36006402e801b11522d9c08d84d513420dd41b8832311b51e6e0bd8915146a270c1b7838b151911ee1938aec82f70bdc342859d0b4619bc17e936905ee1a1433782ff0cee182c37793b90e320bdc342866f05fe0464561859d15ce0bf40fc86130c162bb49b68c1f08a22ad200bc29d0b3e168c1418233002e0e6c48b8be2802f0a7414186150d0a05ec00b836922ae167c2d182330b3a2b9c3cd8bc506ee449a0bdc919122a47da00bc283053a167c48b89151232167c2d1829d050608cc5f18bdd02f60d641b682f70cee1a142ce860b0b4219bc573847b0056270c3fb86550cb21bb420e93690bea2f140fd8277146a2cc418080df02b2005a23dc59f053a168c141823317c605ec1ac836d08f61fde2cf8aeb0c760a742ce8ae70506168c1198b290d06182c4e182630e722bb47d7882d109e209c7db85d30cae312c23f8ad908462ad223dc29d0b3e2bac2ce8ae70b460a0c1198bdd05ee19dc342860b0cde1bac37685d31f6e208c3fb89c326d2424c32c85f5178a28d413b83011662037c8ec417b8c2a1a142d185a106d205ec0bc8919122a00aa17dcb7d06162f8217bc2fb05ee11ec60c8c030a423f9260cc73f08f5) (ReplayFast.packedGroup 6 0x182c024917910160d145ac870e83ab2cec06580c1001a2d145d2845f08ba0034327829b131a2efc5d78b75000a0ec433b86830b3a167c5de850909c62c2c8ab8baa821f2cec006810f03aa16145dc41d5819a00345d8858718ad043e33b8683021e154c281410f9676043c0ea829d18b208645c3429d800a0ec4309860b08a108662b780cb018200340298055000a16742cf8219168a2e945d7864f05360e7c270898d07be2bc458587cf076e1fe428742198b1231a20eacb3b019a3132087cb3b019a00342ea81df176102268b285d4801b0034064808901862cac14d8b311672193c59f845d166e1704002859d0b3e455c59785ab15c500360068b65000a0ec41574081809a1e6c40593b4801b030c5ad800d009216b401b80811db6039c0878b8683130b7c74040518d620b041a9400d8112193c006865118dd00362d180890b3a459c0c4845f08ba003414d80050cee1854342859f171e2e345b98b9507ba07940dd85c10fae1cc41b58b9315121e0c00b8387043100360c48b87037602f40448081009200dc76d845f08ba1a1433786770d06150c0e786150e62071c1b58017025e00343288c46801b012401b80811db6039c044829b0b4616748b38051001a19445fa400d800a0e7c2cf85c107ba2a243e8800d179a0e1c1c289ee801b001401a859d0b3e07942d5800d02ca2c620c4c081009200dc76d80e7021f04740298055000a117c22e8b411886048c1cf91ce8113033c6004005986e0a7408780050c061e32002c29d0a2a050c0e8878b186e022461d84b10a2a0a743b690c727722e4421d800521aa2cec5cd85ad170d00167a9876d000a026a087c10f186e02249dc8b91087630ec258829d0a2a2cec064831f188607540c48b9a863f30dc044810f1676182c9dc8b910c26113c21d845d0f0a2d6a0eac29d186e02240878b3b0192182c9dc8b910c26113c3278c670a2a050c018843b187612c41fe81d516b6477c3ad8f530ede436c19990d504922fc45c3831f1819075661b80890c164ee45c88613021e113c3278c671676145461d84b1053a00f4024829b232a2fc48718b868313431c85591c0821f30dc04493b916de043c0c48c37011230ec258829d03aa1f945ad8b9b218e1dac7af919e83ab0a740a1810f0312037461b881d011230ec2588415277200f434186850092020414d8edb01ce040c0a98bd300ee2f9c621823504b61c543a883f907fa314a087c0dd186e20740448415007a184c087930b1e8e202a087c29d0a2a050c61b80892772168c2ce91670b3230ec2588b67021e1dc40ea87150fca15d45eb8c0d18c609048ae8c43008e0fe475c47e5986e2074626475787fa3ae238acc370c07207414e80d11899075661b8089187612c428a829d0286168c2ce916727722d9c087876d0f16075228acc3701124ee45b742f79cf24612055cbe7063e2dfa04ec247047e09145ec9171181d022614e8c37007a1a0c2ce85a10cde022420b91cb079e12c42679059022e10ec105809d103a0614051915f1d860bdc74f804b009200fc026859b16ca02ac6248bd518822fb41fc87e4815714545cb8c3f122e2e0204ec0890b4230dc2ce8417079e184c305844f0c9e30040448c370b3a168434191cb0cde133c089803d0c0630dc01e8089082e16742d083cf0d0619bc8e584cf022e4164105860b0c26113c38a8b3b053a193c3c6843b0b3e45942cd8b0701562f5413b809d1ea61e2c75947158c9e2f1c11f823917923c845e240ab815609dc5eb40ab96fe215c1fd8c42811330dc01e8089103a1a0c337841323ce133c08980ab0c0716842d1804b0056462c05c8fea815730dc044841323ce1a0c82c859d0b461c54106829d0b3e30dc8b28b070c06166c5bf881d167630dc40e8c2f053a030c2ce85a108260f3c21d807b23be1d6c3ab874f1ebe2f8c14180aa8e2b30dc044841323ce1a0c33784cf0226045c61b881d0b3e4594583860316762d6c14e80c9005e167c61b841322ca2c1c5bf859d0b420f3c21d881d007a168c02480db005601dc03c82350e291e3606780c916651c562cd874b1ea6026c59d46038c0631042048c448b37052c09e8b8281130a7461b915f0e2a3b0c5e7808916ca1e342cd8b5716923afc419459b853a30dc044861317ca052c09e8b830096166a5f2c29d186e3b0c5e7808916ca1c548af861318222f947c8804d0b352f9661b8ec3179e2f94020829d22be07625f2c0330b3230bc0c28b8c8f1b0a740448b65186e3b0c5e7871522be2d7c62e8bd90082052c01981d30f121e347af874f17c60a0c0564833829600cc619459b9d620bda044cbc3186e0a740e7803d0d0a012417b806f1fca2f9476d80810112166c0cc82f310663aea5f3c047008a2f9a419d2410e7220cc1bf4be5986e012417b806f1dce3d040b58017053a2f0c7f28ec3039e1a145f287391e9203c40cb9241219e20cc1bf927122be2a148c68c269e930a6c33b86830d0a040c0888c13219e0cba7a2c9b115bd3d0639a8fe497bb2f746214ee78e7e3f92761c07500be0bda75fc047007e2d4420582f69d63102c2354c3384860762617c033005e2cba608c76105392f8e11a8ee71f212d9606891888b3300c40198b6485ef00f4341859d0c16168433791e7079e133c87f81131db50a7661b8bb90b320a747588c111866062c30586770c26)) (q (ReplayFast.packedGroup 6 0x1a4157850f1132252443a8e63109e211c7c28e4f1e4625148f790d7262e25021cad09b07291dd628786391f4e25d2268c4d10c67240401e8f888c0739f44624537807a3e2443c453380862fda268c06500c6019c03484d11f5a239a298c6bb0bbe1ba2268c4d1007200f41ca91990d3a14c445b84cd09a6142c249849f116a143c459854b0d5e00dc01e8533270222ec79188591dc63df497c88b08a6722cc01b803d07ae139497c87f311623b8c7be453191f6143c01e803923321a74299853110b2217c7718747208e14dc301863309a623d42498f7d11bd14de34e8039007a25e401e80392332258c2878ee3200224bc24c8039006e00f4266844b0a1611cc2bf81cf24de058c0b788d9070a0b0429b45318a1e00f401c91990a661dd42984533a60214ca3bac50f0d3a3cd435d8037007a019c46285df25f2237c3ba890f0c5e1ce48458fd08eeb1a347fd44d1872a3eb43ba803d007246644238e4f09a214c6287806500c6005403380691d260fcc2988545264214ce3c589570a92254a298c50f0d623cd43908f230702235c135921c89a31dd44388065002200f401c9199026e1a744238e891006143c01b803b00ce1aec2ef92f90a62142c37784d10d0e127c1a28e9d06da0ddc90d88d31192234480088ce8a6300dc01e92f90a6614c23c6c49f223914c634e803d007246644ab85311f16254a298c50f0d6221443a388471c9e200c2a487210af614c41c081cf02c64b9a299d38107ae143c358884d0fea14cc3c584e5093223d23c5c54b0a9a25b23bac69d007a00e48cc88471c9e200c287803711664be445887750c7222ec35d85df0f0a22dc8008f8b11691e1634e85210e7e1ba23bac6af0e3a3e742a588b51cd222da3b7ce6311291cc631b8037007a398238ace630e120dcc448470f8a9a41aa351c42320411a8679189088b7f00ec01e86a70c5a16fa319c49f007200f435184d28c0700dc01e8637252916662ca8f608b1309e46bb4553807200f47c545438d0e134a299c03d00721a747c545318a6214cc24c84231239143e48a86b92521118e63f827719bd0e56034806500ce018c47342af8a8a0e541578077007a00e4231850f129e466400a85450aa6150c92c932107e6193c86b45438a8a0e544b4897d0a8e3eb44c7450f855e01dc2a1850f11de153447a458792b615344b84553817a0e4c15382a90c3608a49c1450f817a0e4c00a854524b24c841f990d70452143a2a1c0bd08c60e4c15780770a8a04d474181cb02e200e401e81df233224e42a4893c8a2b1a4c7ff446388c604d41c98545017a072c0ef84630a8a02f474181630a2a0abc03b803d072a3e547c485530b0e47942a185890b32260443b896d0c4607ec91d45998a9223d22c4c9250a9224822c3c03b007a24cc4ca887f114a0edc0fd8d908aa7058c3078433263a154c499897d265626722a9c8f50a92249499589888a87229444e85491135145615792cf00ed118e1578077002a15141ca846307e614542a180bd0aa6152c2a68fab12d9154e2a289530a923eac4ab45438a8a0abc03b8463002a0fcc9904515802a0fcc2a289690a2a4c844be45158a8a151c4c780bd1f55118e1c9854521ae13c41148463017a3c24287c64f05510f7e364869f058649521eec3b71cb10d4e350863286671a7c16192a6863f0134024861b05550abe027804d00921514903839305550a76896811a8537102c974421982f20b4c8d641d5818e476a0c4c13d21c9043e76b871c8113188c899405380a62e1a040cc01018a2d6a029c081001a014c0c58bb880a70204006805303022ee2029c053001a2ee2029c6830d0a040c044808100a600141d8859d0b4619bc0ae818f09a6043c06380c5189a161420c852b09ae30048b38b6f183606245eb410f83422d6a044c1d516b61a14040808903aa08640c7866f0b4616748b38e97018e313462c85a30b3a459c3418005076219bc26891650baa193c5b780050762167425a810f188a30545e888bf22f9043e074810e843300340298005176a2d8c5a284b501d2031c0858bb10ed645942ea877517322eba0eac081006e1a0c34280490342307c0814089801a02245d28bb516c6031406980e9168a2ec422e8baf021f1384087408981021a0c3428181020606840ea821916ae1384044421989ae031c0628bfd17fe17542708bfa81132d345a8808922fd075660080c5168603a40878b56834300dc2d185a10fed043e02a8005096a1fea040cb3b0196300408780810c9e19447f2410f81022cec06580c1019a00345d88b5317fa0a6c5f48c49170219dc3418685035a309419781af061a314428184df14b9020659d80cb01820334309808116a62ff40ea915d021e096477e410f8cee1a1433781d50cfa167c2078ff309ae2cec066808122ba31440658bfd01822d4c14d8be91702043c60593b5061603340068bb101822d4c0298677035a06840928c25251e2e5c3bb801701de01f40b487550a9246340b341d596760304066808116a600345d8861319b902060408b3b01963002040cb3b018202fc0ea808108ba2d6a040c081053a086414d8b5a8433193c20c865104322d7c5a885c116950206327841901020abc14ec64f0cee19bc32886ea810300142ce859f053602045af803b05390abe20c865104322d8214ec9910b562d2210cc15d04b2) (ReplayFast.packedGroup 6 0x3c8214895801e43ea448c00f1dbd223e0078c34911b003c83a488b801e3fb2443c00f1e3922160078fee9107003c7f3487f801e3fc243dc00f1db921e60078fc88a4f003c2934877801e3d3240dc00f103521d60078e4890e3003c723486d801e3bc2434c00f1e01219e0078eda907f003c41f4863801e3a9242bc00f1d3d00ae007802a80ef003c03b4855887e320a429cc9d04ee362a425c68325be0012419c37705f920b600784191e612076349933a831303bc0c44811858a41ea3fcc5491e6510f62b4843c83ab01040ea47f78c522f6a3f2c42926ad1f5e34993368fa7188c98447d18c46443a04dc09b23491f3e2a588108f7b1a7c74c40038276000a3d6c3f723990cb621a832c8f37158c990478b894e4b2a1dec63107791df634f904e8edf1a7c82547678d3e43f217ec69f05f9199e34786668eb71a7c42544c18d3e3a5a222c69110a504263169216813719c426040198a92395a003c00f083a096c7a6400381d20422000c43f00061d6c04d8001000e0062042d243088a02148a14737827603a427183db22d517f63a287bb057e43cc2fe834c8e674d0c7fd4731801e1a740b9939302de448c9b38f008e33315442e46c5893a1b121d9c49d0a320eca38bc60f08d5141633586710a091c566448d6b087e35a2362c04f0096146435cc6bd0a091aa6027804b094a4812350c5930316133231bce8722223cda319c8311f86096c23f863108524a5c22480dd0762001478582b88c07003c74a86bb1d6a3ab434f85b886031a7c18045ff9eba144a2f1c6310f72167c6358fa122561e5c21491428bbb178c32a447b84f211ea2e8c00f23050f6e3b387d30152001c1ed43bb8b5612d451c439f873e0fdc1dd45bf849e055c17583448b0f11548a14565867a2f022abc6bf0ddd154e24e86bd1f0d12fe00786790dd247d412e903e89730c948448328887b003c36283f10ba24bb49b982251de23fb4098850881ff1b3c36d80fe87671a742674337866e1df4092439785120a1c6d84395997632dc1428cc486f31af434e938e86a703140658c76866700cc85841238282048a196c26d1dfd0bfe25f866109710b8600780771016096c3754069801e0394747880b0dd5019e2ee8eb5205d019631685e92191018e007804b1ef1015e7058ca1087e3802016c00f02321a7c17f90fd0d0e3c7200cc035087e0ffc02b400f803200b4319868d001e245439486030e6a15142b3856510e223bc47a837320d500664628e7d003100f6427870c80771ae439b85568033006444a402d8076243a00cc03b121e006401e8f891202180c032806300ce01a439888e680331a74007802d122a019c01e8f890e6a1ae47e885d310e21eb400c402d805a1cd41cb427d9b8a324c13d8d7a828b1a54841403b805a1ccc793402d801e2452009c6990e761c5a007c00f121e004c1b6803880271ce443886a10c7a00ec44a802d06f223147ad801280770d4c4808871007607ec6c5814506f623120a2c62f0d4221c4131863d070e441c02c87bd0d5a1e7c7d2890880b30afc62f40398c5e00de34c8718805b18bc1964015870e1e6a009cf95115900463578636801f00f47c486a110e2003c01b87cf0022180c3138039007a00543b7894106ea398c4238e4f00261abc8cc895a80273bcc45c863d224a004c3c68586802b00541ba8894802b098c31e8603006e1bdc7d7882d109e211c2118f851c9e3bcc00a843d000a396444c889b111e0b2c41a40159f5e213c3ce860304c6189c14081fb112900463018627002200b4436801511a900b64348fb4802b165431e86270dee098c38a8f25109e22447c2879d0c120dd40fd8e59087a0a02008c6030c4e0e5401688631106219c446888506ea398c0fd82650bfe0afc427884d1f0a1e743d58e59212609f417082e3076609240a2400f872a221c301843b001e39f4313863d002221e446a826306e61e2a008c0370c0610ec0078e7d002221c434685950d3e189c792801506da0ccc45585530d620e2497188d0802b1a3479282630c7a1a7c37b882d0846154c4684011872a222c43a894118322332007c0590022003c00a85bf0d511f3e34686910edd1e6e13393788f170e1c42a477586e621523b7c8990b7e227a31bc54b0e3900de31b88ad1f2a225401e8f89006e00f448092f911be1cc625988708c6f0e5431b88868d430e5444346379de621643a2901d0c074b3c46f4599857a1662287c68f0c4e402c74344b3876e14da1cac4b31f2a0e542878871115a1a8431b890f0c0617fe35885fe8d431a4c347890106a6243a31bd2f3096700f444a84b31f122402259c87103f612cc48786a10c6e1cc2350c395007600f446f83b70e72364a259c87103f616942ca83950a1e0194031806700d20dd47d7884f109a211c7c287ab1c9e006472c85d3096622b415790d70d4112ce34b86f70d620af43a984b305c51cc60fd850f0e62405447a88fb0a9200dc01d803d0896114422b8d968a6f398c7bd8e5889a31a34835439589a20e543c5890f0eea1dbc29b47758ede3e543ba8faf06da40344d8477580ce01940318069055e143c4238e4f1e463e9c43d476f8d3a00f401c91991f2a019c032806300d20abc28780371f4e1dbc791895f11421abc348871d25f224ac7fb85530ee91dbe7ca88590e8a1dba3c5c39509a23e54033806500c6))) (q (q (ReplayFast.packedGroup 6 0x1dd6132877494af3a2472782c1070a445a527c69f25592926314937a904b20947794a45881209248f04a4183da081a51fc61708d516d62da91ff234d285e27080e90ff500960ae852a803f009400f82728f3710cc3cd8c4b07564e0a4ebc1f3045d25c67f9897107e5272e38d89c91395274672e921a9397272c4e849c993ae15242a589c893af275c2a389ce941b1ac435686af14e127d654b8547153927be06c807693db203c2bd41ef83de08324e5c54d1395269e307899d8092013c2384995a3320a6c2a94991932215242a58a3e932329142a68a40931f29345248547148526263498697149d162664d858904ea09ec64845898b12322a40fc1af0e2d19a635b8668828b051440f8e58930309ec4bec5ab137925e635e930e8e5b1af439686e887770b7c1dd497592ea2a8453c8383142d25d64ba89f50712295a4bac387070a27b24b8c02700520b524b6c07500e214aa4b4c85b1125258e2d584030bb1257e2fd86610a5d256e34883712659255e6c28dd705ba33aa4a9d0d91d5a25024a7c437087200aa2aac5550b1d20ce162883292931a7c19d86ea919f10dc46749458d12132c1d88004916f158c45b4899913241624a0c2c306760c020bcc2d302f20d922e3c63b0b8d208e115824f104524f624b8423076e1b049948939104215c43f0844092730edc7fe86c09267095c12e8300925f121c15b80b50e2e1962495c62722124002398c38d0e6124960e481cd03b604da111d3830726186c43682232439248631c86a2923b3e2455749139f122b9244cc3771131237e2a58549160908a611488de921f09d416c89a6921b0bc41034417882e24261d483d0920f038488d48ff86d243a434282d3117117f61b885fc91f74d244f4838513e11d7e8e1843f0ebd23e62ce869b0d1123d644a8549205923ce44a8549253d23be2a488950e421c8c772909c91db0b0c17e400984720022473c159098e4712472c1c7162e071246fd21307de02f41c982ab04da09a445a802b025e428246ec3872169235e12982fc91871ac435e85191ed612741bc83310ba60c3c08e8e5a8c0b1ac444a8ee50a921bdc24b852f0c02181439290d110b1225644a885f10a2152484c489591864c7c42f85491129230e98f854910be224c57448958e421c8c3da86af112922fe35d93810bbe0f5c374850b09c9225631e85df1e5a2832449c63926e921be14d91a5251a13fa432c11907651d8e93087629083092c85c4567822a0c022b0c48722c5154673c91b68837021c05243f182da3f5a128c25b049a1732099c6c724c64e6c1f89095044e0944099888b086a40f4238841b01b63f3403b4133a12a4e6c128822707e21b1c93188bf09fe3b24099815310da235c238454f8852451c06c8b0708d5145e37c92fa893f0c2c0c4447d8d9a245a1e5c5e90ca500ee01d8907079623b447c8033006a127c479931f121a11f446e84bd12261ab495c830311ca440c47f44bd8e6a159a23ed31f121a23bc3ed87df1006393c427847d12264e2c2a2872888fb11f4791449f879639ac476447d8a9239ac47943cb879623fc487891c8797247447c803108fa23cc28b89130a963c8c42d88590fb21d1421984bd10ca127c1e588dc893f127c3138ffb0e1a1a4444992ab11860dcc43745178ac21ca21e5c3cb200e149444a44bd91ca1a3c85e447d91f211f446e88ef1d8a400223ec54710ca00c423e84bd11ca42f43f587d91006210225ec02f006a00c47fc83cb0be217bc6538cf50146045c03b447d90ca1a3c34888e5124a224a01dc9070b2e247437a84bd08fa2394347849711f61fbc3f587d91f0a200c727884d0aa223fc28b88ed0d661d4c15d803b122621bc31c854d102e24843fb872502c60db4461838106c9145e35e851b263111f646f88dd120e11f44768f070a2e23fc44988e706ea21ba23ec47d10b6153c01d891288fb1f342a8847d11fd237e21188f511de23943ed87df0a42200c42788df11261a447fd48df8062416428b8119092623b42668cfb0a5e2c1c67b4551806600d431088de8a9f18e47ce44bd897a39a4479453b84aa0d1225ec91d11ca23cc25e88930a761544461453b8d1e0dc448487ab109a423225ec865115a230c25e88ed0d7a12942a78f550a76233a25ec68f006a00c425e87d9109a1fdc437492582321a7c017803500620f2c73284d318fa080c050886892431a3c47d9027215d247698f890c922f03dc91a49158d221c3a487c033006a0c0a484c03300620dc495d4901805e00d40188ca7032233d22d9c033006a1a542d948fb892e4972473c6211f5e3dec473403d8fbe00f247ac68f092e49743f787df11df00bc01a86272149239e019803511bf1a342d948d994fa0dc4512479581de059a0fec30b0241000e0fe82df0f2a1dc4001400f801e307a46bc00f1e71235600791f68717003c1c543d9801e0f62469c00f18d92346007938c919f003c93d48cd801e4862464c00f23ad23160078e7486bf003c1af48bf801e42ea047c00f011d16e600785b89177003c98948b9801e41e245bc00f227122d600792529167003c890442d801e10b22b5c00f0ad522c6007927c915b003c7254173801e05ca1e0c00f078122ae007911e891f003c24748a5801e47e2450c00f2401202e007880a913f003c747489d801e462a29cc00f0a71226e00790449133) (ReplayFast.packedGroup 6 0x143c795884d01a21f6425d84b7272a0ffc23b4c7d9e5a2ba431c86ad1d0a2acc424c47f225100561b6884915ae2a0c47b868f265a297c7e18aab0c4e005404789fc90930db42858549191240c463e8f2b0d6211cc06881cf109132261bf8c8911e63f0c5594c8987023d64643c13521ed320e98f8ae10a322b0c2858aed190239ac56c4c8186da423442687d90d1e125c25b83b11f122b9c40e934f156931fe819880e908718e435688428f430a243d04c7d9f66423246ece5d11b92e4631089bc9093135c6b88fdd172213cc69c42ed80ca1a6c7c482ed207119762a48c7d1092203c330865d206521264248c7d8a9215e263cc429052e3f3a63bd18f15c1113e9218194885710ac2274c75a3be3c5c711439780920e5a215c42b24a12f8614a861c80d31af428f806893231af407284190092117439582e091f7331c14282891971230647d88c11321000606680008c0701343014237846e418254ccbe1153116d612b85b4921b0954486478b88621e2a034c41900d131c603991d4910f1a1c4434c6f8a9231b6356903098cb4d9464047ad8f5a310a62fc46f166211b402788a48083011c0208cca98bb033c0688dce82d301fc0b44bfd808e2ff262ac61708e113d62b4846f09ea0732629d037238e1422628c1c309e60722395c66b0e5520a60308075117515466558cff19a634e42a88828966311bc54c8f9a93072cc44c14c4b8ad211ba16ac2d5073530fe06787b318770c241838d128f6709143d9473787fa1cda61bc69d0dd52c8646f8b20977b186c5de4b238186033c65d49cb939627244ed4b1d9c6a32a421f8e2696030e4c8a8472796021c9c58e8b22986b16842cf8613264d30ce0a4813d1a3d30be18487b2972f04f45d7494f929e1eda594c04f0b9a0fbc5cb49b1841a2ca20a1c143027a335a2dbca410b6e18721b7c9b106de28ca613c1f104553096214846a90ff19bc342868310fd307e05181dd033100260628008983326ec1ba8a2c85ab0c8416a81f50549305606e82e0872f036417043958bce01da145c397072a0a2c6e44be790962f9a176c2ed20512fd609f8bf48107020c0524c11885e024a605ce9513ae0c025ffc0fb212e04da5fec0431a5d2eae305861308912c661b1817916310a2e1458da2829b1a143418baa81e303c40a64bfb9bde37ec2d58d8697ef018402e852a97eb0c2c0044b8f882a48da07cc15301f1260e4c18b8f1ae6090c6de4bed84b627ba5f4c25313dd0e5e1cb839497c345745f0433982920ce25edc86917b52f9e262844a97cb10541e74be384be0a8c0f6820c97b71a9c9b1802a97ab0ca445a83bf0a852f4e1ba89b297a321b4235436f93620dbc4e04bcf909a41a456e4bcd943a0dd44d64bc99a3a375c1868da8875f00ac43483ae8f6705243d94b81840e434c5c04bc7849e0c5c4eb4983971e260a018c031006600bc63c432183e60c8416a4bbd83ee21b2425c66f10952eee6968d370b5634225d8c309061a36aa24fcddb1a9636c424f8d268a8719cc2a14baf80fe0bea5d5c10310cd2e962d08f98972f07cc0154b9588da0fce237843107e52d8e0218b62953b034454e4b93809e11ba5c8c13d1d4607425c7c247047e09145988d82971b052478a49839662260a5c1c1ef041a2e062d18688966308d48a48b30930709041248d7883b3260c0ec4b7384ea26f25b3c2d9145d2d960ba802a96c7011c0228d1096c32d846c082431bc52d8612082491b312d7e026824d00ed2d6601891728ebf0ffc3af49ef809227ba5abc30d21852d4e6a787571a912d4634f83410ddd2d2e4368470819303245a580cd018e31c25a5cc87018232c2064c0c901a2030c63a49498d7e25225a1c25304b20c020f1c1191686415a04fc09f169507860f081e300ed163e2ac858e969b183430b844e969705b40ca408d84da02341524b49809e102c03b4b4593ae3a5474d4b4384aa3a6a5a0c34100ed2cfe1fe853296730eac26942fb85f602a252ac27713791d5e023875681f303e409b49eb8cf21baa4c8c8fb140d263e4c8898e87070e0c6328bbb0aea313a1c1c67f0c2e19b452a89eb0706132c205846887070e0c63589eb1672295433f86170c1a19b432b85df0bea11a42b08b0720ba215a59cc6750c2e19b432686ef1036012423648bd8b820c2c45e49f3834e11b24f5c15d14aa31ac1c186750c2e11a42369385009e035c03b89f313d6094458349f382ba19fc33689eb13e630740c684d294ab0e0c62786170ade31942b88c5b02ba4e1429549f381c20db4340881b00ee094c17e86fc93d7183437086568707185c23681ad1852185c23483e708da295478481ad0d0227cc4f586ff16720e0c5344b398dfe1c0c54649eb98ca27ac6144a558cfe19d40a7815d0a0527ce0d680d71da2218c77a43838dfe0e0c50349eb8e021c0c2a489eb14aa0e244f949eb870a0e1c4f54b378c2e11b2229d19f08a61eb2599c23f1b012cc65988b33048e08e46d64b339662367c11e8dbc966308ec12482451b4d2cbe16d82df1afd0e7e86e839e9657054c4644a23849a08aa4f2ca2314860e1c4f24b19a0ca00aa585c49711e90026143800895e3050485b48539c6e32ac21f8e2a80030ffc000427d84fa32344294aa18d2648a254ec0c319812a5e1b982650c5249fc1a645b98d3616e253cc15b01c61742538cf2d1405)) (q (ReplayFast.packedGroup 6 0x1061b78aed09321abc819880f0fd60144560850d1ada15e4068804109760bfc34983b11225010616b8105265e0102034c5471641014608c8e7102c601068478f5900a2299a01dc55100762a045418a8d21024a6c3468a7f150e0104495910314f901065468a83150242043488a210d1a2a1c24c854b0d5e40cc3ed929b14fe1c147c49103076229f42118443012a414201dc0691bee35742bb8573029637d46fc8dfd08b6117c6f980412702330c325865107f600ec0618dfb1b82091c3c982b30e9e17641448765175a2032034c37313860dcc4dc837300d215742af8ab725721ac43568a5d1596177c938455fa53626d22aec3730a9239c408c8163211e1d2479a89ac80d315241b88a2926be4a6c3468a27145e440c46c86a30ff23b5c31e838500d2278c7d38a1c8aa313d42a8442b8be610aa2a8cac715a23db424c8ae10d5e2b7c9af929b20661a3455d884715b6427c8818aac89eb2a1456f8373137513ce307865885bb0b7413b89a8897b0e4c19244ab848a2cca23bc63121fe221a229d2c50ca90bb620e84190cad05a620e84190cb5040e002840307ee3112034ca2b220a28c200bc6c91c89005600b851d0a3200548f380050c2616743058069127e26141db9305124d01a600a800509ae003c03486e10dca2e6c6338c0d0806092408184f308ed040e002803500a62e1c021816880d301a427782ec802f12f400a859f09ae005c27984ef02061b843728453009a46445f88b871886319c45e8c0c88a72dfc0298005006a003c5c38c4318ce30345cd83f7049205a609f80ef0e85040e634801480d30054002866f0a3e1af428e84d7001e040c1cb806916b631345cd84531885005e00a8017000a00d428e86130d06147c35e84d726fe003c17686e10dca158403b823508ee014c284816916be455c5f88bd718ce30345c38045027e258a0b4c60b0cae318c5cd8c0d0a922e1c22e813f02d22d6a23bca9302624dcc43342ed8d7a0054341937f000a19bc28f851d02060e5c0348c1516b631348dc8b3a82070054305851f190e195200ad31f0a32040c55d8519020611dc27a86bd094a12ac3b7851d002a43c438082ed15be26ec5168aad09662b6a176c06504a60bb227ac55d0e5112ae08185191576040c23b86bd06fe1a7c1ef9255057613d454289bb18ee4b0a23bc47706f6040c28c8abb02062b4423b810306ee48cc255836d092e13d43478fdb137628b453090af1e5a0af45e744f582062b7a23bc56908ed13a679791ec88ef4c7c081851915760054274865108ee13b60248b9288ef040c394836d15c211dc56f4227844e00aa274c015020623f4635851f0d7a14741bf869f072e01a462f44a985a60d6c45c41038aa248cc35e85190a3e00541bb901102de1c0c25480e1031e06340819367241e01942b4929722824a34468878b09d21bac32884f50172222c77c802a89d34d9c338867306d609c4968802a8207005425486bd0aa21c0c1aa81ad0362040c36c86511661040e25481a90d7a005428f81b10aa20e3c48380e10a3a0ae402f835516be0d5c0fb81ad0e0606340b782e10ce21cac081858710da11b2254c55102de1af400a87030abe1b6432384a926ce3144964856901724b5444588b906b61a22254c16f0e06147c35e851d06aa0d5c34484e90c3a13b425481c5009227bc9a582531779157e2a883770a32157c00a8ebd0a3e05bc2b481c513223f722afc55102de005428f851d0abe31445f688312499157e2a8835702de1c0c00a819501ba15a48fe92e10c92106a2a8c4bd263e157c63e85510d5131be15a82b700ed257e76788ee8d53157c28c86bd06da142c5608a7f15721974239837f136a15a434f8a49070627e405e8c5e8aa3147428f80150abe31f42a882b5056e232403b9381122223dc637890a8aa300541bf869f0d7a154437286510c8e15a41c18c5f00921a7c35e856918be02e428f851d13de1aa40c68ab116851aa62b4869f0a3e1af428e8c5f13de4d2c05c8ab11e9e2d0c344839b030e13b40e345518d3e147c35e851d18d615422afc6bd0abe1aa44af4c7d8a3232045614ab1858e0b2413988b88aa3154407082e100be0ae22a8c55100be016c15c45518a3e1af428e869f072e135c0348c151fba13cc27482ef0aa1257e252895f06fd005625e801492bf233c7a540158d7a0054381895f094a157c0be8ef70d52224463e495f802a324c558837b2466146464d470b8e1a257c3854c9b94b62ae45608abb1da6320c4fc8aa707121fe2558c01506f6324c00a923319062ac45308aad15be3b4c347873313fd2ac600a8c9319060db49198f2d1da6326c347908d108e393c5588aab14be1ccc4fe4ab18a9241347918ab09937299c56b8ab3140a0e244794c938a322b0c00a837b19022b82648d24708d132062858aed19022b62646c5e91fc5322e0e583590389322637b86ad202e3c8a643c6e11ec62342641cfc30dc22122215c6310bd2234424680a30855210e1c98c8687db0fb497a4015a63e320c28c836d1cd600545608ab915763cb455f8843136931f692a87a70db2178200ac36d002a2b7c47e8477950a1a3c996908d14c2211c7278f2d011e2b7463e89fe802b0db428580150dc211dc56b8a8311ee1a3c846932d108e297c7278f2d011e2b544fe8c7d870e3bb223bc4970a9231f4347908d0cba) (ReplayFast.packedGroup 6 0x370a3acc759065130ce38188dd0c8e18725e4c3f70802310216ec43f05b92d9612b8e7b041912fe35e85010cd6140c027872d097d018e4bc83790aa610440314b1996ca2c62548c38913f10c1e1838bc91a420c2c6d7428f8c7a0a3a2eeca911bc108ae2ee822a93bf184432c49afa41219622eec5dd046526964d289af042a277a613c3fb0802387a184c249048635f2183cbc906120c1c68646c78d7a14643634a9199a2374c69a8a911b692ec65d88c3b1a3d1e866ec8dc11986326412287a097e32fc46a2442f8c621c0c21782710c3925f66ff8d891be216244be4bcf9bae2f3c6df4337827e0cda60fc3e70a01304613582a68cd719ac338850297eb38cc67c84b51c412fc66818caf1a822a4469f4bed9b9233146ed8d27152236c219bc309066d2cbe09a812b06890e561ca86348a3f147c28e8076872b17941ca42d9965e336c16c8ce8979f32fc6908a911b5d20e641c89c2975f10142894b9787220c725c9c14f0ed1136626c9272850307ec312828086bf158c219911d1e222674341835f0c3927b681989ec89d30e1c27492ea97232e445764445888a27f21e5c62d079517be43c8fc71b6601da1e3c69b0bde0f1a4f9c1ab13e52ade20e852a94f7126424b8ab68d6f1adc4fb4839935a0e244d147af9df6194a35bcab50712296231dc5970c76145a189c215071218e42cb82bd0d5e22ac41c910b0f5e138c18946b38d661adc53d46c78d3a1bba113c6c7257a17341f78226972328141c48a66915718f41c482bd20d24b1a448c627136505f60be889111552d061c992569673165c6444b318d3e2cc2599c2c30601179e1f485e524cd03f607e83ac843b1aec2f3821d0b99088611085e70c692cc624486ec964705443b44b218422436258ac38514bd137e3478691144d136e26f84db1a5d2a7633d86ec8eb348c41974173871a0b2c0b987590d7e3f12114c54507023c42111c229044512e633b84b894971a443468a4a952f070c22f81c691bb09ac15c482b94821122411c38711ba20aa0e4c1c9063607120f9c1f310452a4e13782d103ed15063438540952303145fa4a7f8baa11c252aca8515c20e1c4ff4a418c1e194a51cc67b0dd527ae33889ea8bdb17b46df4a21a2a219624fac86d075d26a69c3846a928b0be41534913a64a2c1c59c47598d3a448c165854191360daa08bc11702320d12049c271012514e629c8540897319bc34286831289081e12a8206846312e411845518aa22b022f6cf9f1b0a295464b45eb8bda17ac03b447b84f21d6423d43f387e6244c90543f388da482c2ef83f2932309b4608478b9d6a1e2a4c2c69d0995258e06580c518e50be6308865681eb0be407a9144927f037420d492790d2414c0154791a35e1e42489c41108dd243e26d83fb0a25237e67f90c31a7122f68a68067160d06260688188910f03bc5cc480d8906121c75747a5952227d2336c66d0cea1bba3c9c14b1e291e4614d84708f1f283438e478b94820a923b1c4b5142d1d3e06f80828e571a3c346869114711c169a8827303ea0bf20ffc1ff05f91bee3148b908daf093c61346c99c22382c2bb8d628d471844152403b8d4600ec33786830d0a19f433b8945000a0ec42ce934f0d532b6c55d83b715591a8e01d8005006a16742d18bb918b200348af814b0baa0ed463480ab0dc6319c2418487056212241068bd68c93165437d82bf247a39622ecc54b274915d64da89bd076e26ca01dc0390075157e2868f6e8abb0b0c19d90850d7e4afa01dd2b3007515464da837314fd12ae3dd8745152d127e0b8927489130d0c5a0444386860d0417d44178ce219e437441d1882e07442b985751c65105e6b68d6f0ae235aa1b7c8d10dd10bee246848900ed0ace0f693688563090c4b141d19c6a15dc71c40bf9ae238ec2b98e3e80831a74829403b8076010405f82b11bee37f46ae814b0e0605bc0cc817b01aa37d454e81d0856302fc020803b1eda2b1c5688ae115be2ab44dd8ed70d461abc1ba863d0e4228b44ff8381227d07462028f80817f010401d8703068e05bc0cc81971e06035407880bf1ae234f46598d0502f6074205fc0d5017e38ec6aa8cd302960a160618bae817f03540bd8285017e3174323841a850b0a146a98ccf172e34ca142c14b0aee35445d78ccc83a335ac063807f175a03bc3b1417b8c8a025606f841a808310ec04a80411bee35740a5847f0f2237d2020c0950076010456f4095812a37dc6ae857708fe37d204ac03b056618cc17d816f24d6307c04a819721d23c0c07881d1109205ec37185e911a24da46ac8d5b022a243c6ab41d188fe10a4318864d0d8649043dc926508c23d441b2417b8e0647f49a7847f109231746e886cb0dc61b5c2ef85e902f6105c9b48c330d1212ac0e8835d0f1e127c3d28c3f05620a146d542fb9c7235bc2bb847f1c690ace318854502de49ac7818429269e4bd47538b07074a39448d5809525e20f42020cac715c226ec1ba804125362b42020ca2d0d3e010455d416594560dd44dc40958d3a0106318870308fe4d3c8fe90ff077e09bc44d802b0226133a01dc03b00822a2a034d0011dca2252020c551007601a40208df71aba37e42bb8dfd1bea117c328845b19862c8c6f98ad70296025469184e1159902560da8d4702ca0bea034c8df00d22c52020cad700822b32028c6bf1fc1))))) (q (q (q (ReplayFast.packedGroup 6 0x57401f80e3083201dc30580370cee1a1433786eb04ae0272040c001001e00fc0718419001a182c01b86e5091202aa007c03f076a03cc01f8651007e0004007815b01c6174400680050b3e168c0c3917104aa464c0cd88cd2296234c1fa916d22de31645cd8b6f0102051c3a840f3807e000433b866f0dd229e437640ab8716076201fc0f322ae000401f80f3000e02ac006868505fa00141d8859d183630346338bd7273e2d9a079c03f18d21b8475d40e78b3a168c10640ab832200fa04ec2fd03b100fe00686770cde00fc3768bc30c9a00141d88bab0cfa12e45e180011836300404e818b167609e40c2409d981a0014342859d1d562dbc105939922d100fe00680010cfa12e463486e3007e316460d8c67001e02740cd91710219027600286850b3a168c8b3818b09822f5c1dd8b6e807f1b8c75d400d800200340ae8015007e161420c852b008f0634425403f801a0054000818f0306063461a86770cfa011a006c001001a063c007818d0cee184c30a85a31fae219c0a6888f1d2206ac53f400d80020634006803f000200141d88bab0cfa12e48ab859d031e31646338c4d16762dbc9cf843f096a2bba01fc00d0cde19dc01f864d0dd9011e0d781ab10fd00fe00680010cde1b8c070867702b60dba006cebb0002063401f800d0d0a1e64180403f801a0004105818d007e00141d88bab180230345eb8c4d16760b745b7403f831e0002006c3ff0002167c2d183d90dc64064055800d05ae0bcc84382f1229608e2006c25d0dc600041ec860b03060634389837f06362cb2000c2db001a0b5c0738c690dc20004026823b009e040c01f804b00a60272006c00d05b6039c63486e10002013411d804f00962dec6188047020608ec5bd8ba7046e2e7a023c04f0206001401a803f0096014c78a400185b6003402386850002455c17e400198d20034328800d1862011c305803701ce0d6463486e105b600141c581a103320d140798b55246a301c6108c1706122cd4258814900010686006835901ce30c463486e105b608f408981a1153108f600283b122ea00d475e805317722e1c5b091b0847708ec124823d17bd08ee607823b17e50d6616d800d008e1a143059157060200dc1c58b748673012454c4333800a2fdc26b87ac85b7039c0c8c6e518d100360238685001a0b6c0c88eab05fa00141d8859d0b464dc4088820900be219a16dc0e70c161b94373865483b32d54611400d801a212c08c81918b3a168c10680e7008e31a43708187800a0ec42ce8c1b1802319c5eb939f16e502760028035032100360738c690dca1b8400280350b3a076416d82d7177230046338c0d001a0274201818685b7001401a89831d7a014c5dc8c67170e100c8d841d9808e039c37280050d0a167475591691836303416d8b6e83232ee419c8c0c830f0ce44748903076e23820c2c0050b3a15d2086c0050b3a319c5eb89811675011e2cf85a101ce00549928005006a2ee4621800d008e0fdc63486e50dc2303463382491719005628d801481cf039c1da835922c219f425c893681cf001401a859f0b4604340ab917103b2039c0c3837d16d20cec8a5916f030a227402991650b3617545b88191068a3e4478a41918dc631a2073c191033219f425c81d9021a45c40ab82f31d7a046c8b280e70baa02ac63486e316e2166c0298c5917ae319c5c38c4306661dec5cc419183b204348b88005076216740c88c690dc619442998b9f141230f44de45338b3e168c08681910c2a1a141b48c690dc614cc19d914b022206848b791711f22001401a83b1001a319c537879318b114ce60d860b006e2d521a2c0050b3a266a0eccbb907fe04348b88359000a00d42ce800d18d21b8c8b08c5917ae319c0a582430b560762086cbb918d21d344ae8881068a0674440895d0e9a31a400686e3000a00d433b86830cfa16742cf85a30cde16b48b285d501562dc429982551702464c8b382d7229645b4086453392ba1d346348881068a16b48b285d516e21b8c299816f0c1600dc5b64345a63e2dac00683450dc60dfc00280350b3e168c16b833b229622747c891650f0617545b8810d8e961db40028c5916de04345c3474d832e31a44ae8651177231a437185a3121a003460180050762167462c8b6f173630046338401096a03ac3a6939f12864bda4aed16106b2300c49bc00507622eac2ce86a886371854342837706360daa3a8c0eb096a1d421acc73f13190d161ac8344923f00142ce891f126e0edc4ae4b7596aa306a4c6c98d0cee182c33786e90c9e3e8a5b8cbc900092da6079867d0972046a299c053000a0ec46108b6917962df467682430a652db63428e9b16a92d66463889706e224424c6c73f0b25166e2cd898c91ab1cac24843ff800a0ffc2008c48868b0ddc46a805f00ba0d121acc6770d0a23541ac8fc491032db48c34239800a0ec4630888118ae30145b8814701a608e45ac4b2da0320fd400283b118c222046238b71142e2e2a4cdcb9f17522cb44c08bbe931b2ed40a08b748f0701140218b788e9b45b4123823f1336464c5ec4239847e08e45e2446588ca02e461f423797422dd40298005006a2dfc3a68783131a08da5bdcb7b174e04fc5ba4b7b827a05245bd4453a2a2114a091c77b0245311670785771c2908ae30881f10455310643484ce987f119c1d74c3b8c5a) (q (ReplayFast.packedGroup 6 0x17c46e8891057108f6026804b04790d2e131863a803b013c024801d0a8a11ba00ec4ed003a0d2c024804f08d610cc10585d3271217a41e7893512fe164c4cb86c50d1a3fdc4b543cf89da3c9a1a5d31f12210076027804908de4e2402793810e360e04276805d00b60074024805f00c2082c23585d30bd2108430d8433079e164439686c50696124442c8ee30e8a14842ad8ed7208e3cf2290c5210d42214a248cf230e421abc4b0434b926224b4491892915521ab431c8f230d1a188424c885909222ce49528ee306da0aec1a591352146232a396c72d0e9a24b4491891b0c723b323a6c74d1dae413479189468b230124027846b0866082c2f485d31d8e16422adc9310ab6223c4a6489d8d1e3bba276c4ed0e6a158c44e48ab85963f1244ec04f2702013c02493891896242c47b891911c62484478431f863e11aa448c04d1e75223e362896713164004980897a8ab7268402793811332262c44789672712013c9c089990c721ab44988e850ab625ea447c639009e01242358421086640844bd488b8d8a23c2440c6bb24c508f619d823c90ff1ad42e344a5894a1c0435e88f890fb4bd4583934e90d7400437c842304c63b2a433c0df0149215e2b6872890971a7c450830883ff0084450848903fd20fe34b924a907b10cc0b88563107d20de2b1913c906b358c0c08ca08f8b15a43d9c13512f11eb624b842320491e9e6228d66865b021c1964799814226423cbc6a700560f0c61d439f873e042a3cac0151d1902b641e80ac8f27130c18442ef85de0c223c8c0150a5505460a891be8f0700544b642f781820bda3bac6bd0dda394441b476f8a922a32158c2b115b11d7e03e875e8ec3030c3b0476d883618b4908476982822eda3b3c25d10ad17be34e86bf1f7a17ba3b1c6b125c919f631680650d36078439f8c6b191a19f47e390288ea31cfc293474d92e625dc49d934111251cb64c9894d12f618dc4984593926a25444bf8637132d164648288f711d618dc471452783be16420f0c5270e5a17cc2fa848b0e7e07842c945278e9a1cb42fa93890146149a3a6c48b0c622d1a0f0d38903c11d2e0ad90108e8f037488d472d8e7e20c2359c01525b11a269338e9486470d243ca430d85120c8a17bc30d05ee3c4a2ddc0f7203e16ea342d1c718a6147428045db840a0192265c429099517362ed85cd1d6a0402341c4a5119e3b62113d2bd009e089a33ec6bf0e7e3e2447c8fe107520ccc7214677836a43da337c3890d624a8a324c54913d9187690a8a5726dd18561c688b68c270b0c84389491f7e2ada273c6bd0d3a127418441899dca1d1c3f88f8f0af615e40c484e68c170c9415488c0820704f408141498292146a2ffc8c712220dcc43943db8d5e3e742a684991e3d031e06383da8bab2a0c1b989b88ba318a444845bf93be0a920ddc1bb178116de436933f005516b65488a5a8b472c5454145a1870e27f22cfc3770ef9167635e888b0715166e2ac84310445161e4e8889280c70de47b5825d00c5000600090e08aeb0004619442f800210ba2a7c001172514e60008b228a67000449f40958002025228dc001228903d600080f482f700040bd44a9800212a227cc001156113a60008c78899700045f044c5800216da25cc0010ed112860008bfe89030004527408d8002023220dc001083511f6000891688f7000423e40ff800203fa22cc0010b0d0216000808488a3000478543df80020f7a1ffc00110690fee00088c487b3000463843bb800222e2048c00101210ed600091fc871700043b740878002021a14bc001052d0df600091a086bf000422c43598002474a174c00105d10c560008314868b000427c40fb800203ea19cc0010f4d0cce00084c481ef000407b431b80021872184c0010d110bce35e8b3085bf211c727884f104e49dc77685c507022c8216ec6b111550b6e3088652856327f41c48a5e84f30f0c104425786c62c62124c62d0cad08f6161832a84771a443468a2e8473000416291450ef908de3398a9c80c7018c7b5422b8c7a13a2105c9a908dd076629c8f0e83431a5432441919fea1e420c3c79704550616381835e8133030404c40418942010200bc135002d00fe28e803e829b1abc3594149862e16fa086c14b0bfd040e01982b081e712042a740e78e0623fa055c6931279027606787b2810319ec59440538c521dd2023c3fb142d00fe335872c801f1a4c49c400d819611ea002c0e50832202a000c59d0b46003402f800500021b84007803f0ca208240c34001808e00fc040805302321674006801b0c2a1a14000817f06d2231c305871318362cec5eb886b04f621f2029c001010205fc0068005001e16140258053009e012419987c517362d6c3b28bac8103184c0068001008e267401f81a50335011e0028001001e161401f800d009601842ce818b1096009426b8c1b170e2dbc61582d705be006c5eb403f800a00340008015001e16140238bf6801f001419c800c800b0034027804b000200145b8800f031631646218b870ec62dba007c6830cde00141d884cb001a184c305845111b6013c0258bdd123d003601f809d0ca2003c04e86e1010200040ae803f01c6106403b800d000a0ec430a85a30cde02ac0bf818b1fae219c3b38b65030d02ae007809d0dc2003404086851d56039c0c3409d801a0e2c0408001001e) (ReplayFast.packedGroup 6 0x1f5c436807d020e01e43ff87870a2613749d68166819b1cf42c54079819a01e200ec5a5146e28f42118989092e0cd42b7801d0fa63cdc28a8089019a2064410840510061fb429a87d710da497c3b880798faa11e200eca37066a21a42a2856f147a125c2d289890c460edc21188a3114e165437c827b0fde20243eb84b710da14d408280eb0a1610240b1925f0ed61dcc3e3840708821f743e686c10a26243c26c83a303ce1d040ef8079003a1632203c473146e0cd413d884f0ba618ba13dc5d3147a188c1db84231f0a1f7c36084410486101c51e83b70c461f7c8528423088203342398f850d8215bc2d289891146229c23c8f7f09221f8c5288f5310da1fac3ec8803109a48bc384827b230121b624b83b70fae051c25b48698c4628f41db84231d0e18dc4048ee50ba61f7c428844108e618be248904714a1124639e862f0ca50cd651e8a37149a1244285850d066a290c2a286bd0c6e174c826886d14a1124651b8a4d092e16944c484910a2a11cc2e9881d14a218bc39c8652866b28dc51e8a4d0b4a26241db84230a16143452186bd10d215c440e833514a2174c436c6990e721ba2434c5a5149a28f42868a430d7a21bc9998a369097128c16983088b930e0447a445188521142267c27102ea0d9a124c5e90491026e267809b099916fe2438488816b13c424380b5125e17242df436f8e9a01cc1b748459572400457c483d95721434562483589ee107a416c6b114c9206e0b581cc902f19ac22d85049023115418d480da56627f2405c95f208d1f2e34f82c501824d5238bd3810d76177c34f85310dd613bc4b68e8d068623222cdc39303be12142ac808f244a3c240b5859a8b8f277c39d93968523120c026428d904e1e7c356863904c60e2410a85c71f6e0a4414683d70ba6029c15687170cad1efe0a9855a8f6f18f499e47ad81ee4a2a004c009109507fe00481fe8f2f002441e478980121e5a2f7c0090bdd1a0e00486828c2b002430a459b8012166a2dbc0090b6d1676004859c84af002412b400580120012179c00905e51d360048b3088cb0024232473b801229e2398c00917a11cb60048c40872b00241ca451f8012147a0bec00902f91c4e00489f48a8300242a045eb801217aa0ecc00903b11b16004880c8887002422146a58012249a1b7c00906dd122600484888077002401d42fb80120bea254c009095113e600484f88d430024637442b801210aa23bc00908ed1996004894e8bff00245de45cf801230522dcc00917a90ebe00483ae8b2700245ed4591801222da2c1c009169515e600485b88aef002444c40e78012039a111c009044515ce00487308ab70024416402d801200b221ec0090879001e004800685c30024170452180123aa2278c00911a113b600488cc87f700241fd408f8012023a247c00911750eee00483ba885b002445a43cf801222ca1e0c00908590dee00488b0869f0024456431f80120f0217bc009091d0abe00488a4847b0024450421b8012202a0f2c009113d074e004889a827b002444640c180122212056c00910f502a6004887880ef002443b40618012206a02fc00910e90176004887080b70024436404f801221a2015c009005501360048076809700241bb88108093012470985771c1901262b98e08806f152463f8578803b219c0ca40098a424c7c488800906f6007401b889712b622ba01bc881003a002444b890b118e1a4418f88af06f601247ab8733070222241e78c10803b007435f88c7071a22aa00ec01d12160dec0048897068e2d6402e805b00be018431c86ad00b22224157884510e50076027804d2425002611e8881115e00241bd85ff10e6231c7cb890a801300241bd804f009a404c83e861b04d60e0400e87b7122221cc44488eb0c521a3c8778eef108e242c72792131de622ba00ec00920fa0e041bd88fd122223dc3fc831e801300742ac8008803b00242a2816306f605c40b788c711ee23f401b8ee510be007201bc8170ad223c200ec04f1e4623bc79a890b070e22bc2788888801300240e7817f003a068c0278049009620d46788e171a4e3814662807b018203a409d84e3176602a200ec00902fe06041bd804d0092012c0ef817111fa23dc2a48db51a6a33446548cfd003701ec17b400982de231c0b88163245a0e041bd8009003600740e988f6803b0dec027804b11ee1f2c96d88f08037006c39d84ec80373cbc430837b003a006c4b78eed12ee00dc2ad8e3e806f01342a58eeb12a9006e7978861009a4b6c00d854912b23bac776898680373cbc43087bf1dca1992004d22d07020dec00e804d0092012c47b80ad03a600dc00d81e51b6a34d46688d6f027a00243288dd283cb086c1bd401b806e0dec00e86a52036006c0f2821b8a9223f20f2c04f009a01240258db51a6a33447188d6f1b2e04f4061803303ca002410d8dd30c9e38f201bc34f06da269c01b41d38702074c4c58b0b0b22222c4a641d391fa23bc2a48748815b15bc2c1837b0092012c6698d711a72030c09e81d30f123d7c05691f28b070dec00e804f0096160c28088f10b231abc824455b809e013432585ce86f7246439a837a8a43121400e423d8d7e08f2276c9a70e25124631187ac86f73c9c48c401386f6004a18fd38911c5007600e84ed009e012418f805b009a012402f888911f60ae46ea43cf80b6))) (q (q (ReplayFast.packedGroup 6 0x10043fd46ed8dda1cec37442178d3e1d3410b86ec90e715a405f45338c8e14ca2dfc4830b7d21c643887cf136d21c623c8e6d0bf5145698f851480734c7c01c486da63e302227ad31f09e921a698f8f6890c34c7c5c84479a63e11e2425d31f219520ae98f8b5490334c7c7a2480da63e2bea3ffd31f16491fce98f8a1a8fdf4c7c7b247eba63e3d623f1d31f15c91f8698f8b268fbb4c7c4a547d7a63e27023ead31f15651f4e98f8a668fa34c7c53b47cda63e284a3e4d31f14091ebe98f89e68f334c7c4b24787a63e2a523bed31f15351dce98f8b048edf4c7c58f4753a63e2ba23a0d31f153d1cf698f8a8a8e734c7c57b472fa63e2c42386d31f15491be698f8aec86ff4c7c1bf46c9a63e287a360d31f148d1aa698f8a328d4f4c7c4ea4699a63e2772342d31f16351a0e98f8b0c8ceb4c7c5514665a63e2b0231bd31f15fd18be98f8a3a896b4c7c547443981963dca21bce111c0212d467841f78a7646f40fb41d980be4d9c0ec836b086e10e4169c2d300551386350827280171384005461d890611b2091d31f15bd031e98f8ad68017031c00581228aa34c7c2a8460789e21a8432a4601a63e2fe457644a1a63e12820dbc1b717d517ee98f8acc8bef394437745c98e4221643a2909f2182271225cc631097108565898a0f042a29d22d9cacf14ba0e14540459980d601bc1c088c10d42075a25ccfc301e600ba24dc857158511960b185c8821703ac7d4810a80231fcc3fa8ee310b620043008010869718ac1a54087810e00221ffc1c708ca070a1dccc371f8202a21a4c15309710b361c084ad026a067c73382cd25060e840ef818d035637f471f8d5506921dbc63b43a18b462b62166c1dd035604c40958063023509767b5837904ba045a109c3ff059e0b3433241e9811e2b2a009c63d04c607ec31285950dee0af435883890e4a181442e885b10c23e1428b86090f6216642d990931cb20e84303849b08060ee43e48013042607a22f5c0810b9517961c2921b1cba1ed22ecc5970c72145a259c065096646d22d2c6f71c9e416c3a945a18b422a0a007c00f15cd163e64a8ddc891705b405b879887cb1af434143959cd62a0a177c69f05dd0b9e34f82e7061103ee2a780fb059a016c4f943698bca01cc0379267072a0f94112802a860704440c94291940e0a4418189fb066b153440643039dda29c2148ceed14061c843578f2d13f5081631f831a83ff081419a804c834300340d082c513be05bc1b441a1858a16740b7836911ba03740cc409999aa026465641758056068483940958e060eec138802a801b0034036c343022a1df201cca011346281c5028a030c4a4332006c2910bea0b142ce884905220d043be80950d3e17d496c927101e21bc439a82c505fa07e487c84ef00ea01b424585db03fe167411a80390e0605ec0ba8365223a00ec0d881ad02322fc400687270b0a2b7c3548302801b37e46e9800d195116162ec8ac50a922b3a0bac77d02fe05d2148c48705210ebe30d827104de0eba245c24f04960bf204ac09508320b140b7848b0b1e037c0ee81928917056408c837b0a550256381858509164d540b781990c2202522cec25911ad163e2448eaa8757039488d43a987560ea420f458d89e2196a2a9c5690aa5162e24991a280331ab400c4587909a216c81a43378fd61f64727884d2069091612283368b03056c29d455f82de06620bac1750b3a00ea2aac69d0612130c377453782ae492229ac415083a20aa024c0491ac2357c6b244ef83be13ba28ac36d202240345aa451385564e42277c73f0b1d13761c2858689b30e1416086b10c39131635784992066211c38685f70bf640821edc50d0d5e152474583db0fe6180491c44b780ca0924259c1ed241d12a60ef855489430dfc5aa8dfc87ef309c71283f71c5d12463398a3886df1a7c1b741f38ce607ca0ffc02903fd11ee35e868484731c0c11c4479868e3d9a23bc6810951111e1648476866b1a9c19a430b87220c2a213c61108350cb6048832c884b00a481140ab8c4602aa209c70310950c4e37b8312880f131410744058e061282111c08f04450fe636c847a8793148c292804c874705ac0b6802a808f38147088d2719e2380425a8046866b0f242f58e7a86171cbc0d290ac846f08dc339867b000e1baa13ccbb104f10b6616c895684f719d433f850284f336c45d88d270616376a12bc6bd002a1bb2126c23d0601031e1fc80c6821b0344202810c8453104c8ac92030799079e207858109de009203bc25300ed0686014827882f310642c28024820f111c20980df0ed903361268076812f1b240dc81d081133b54114871c80f305e412b401d88fe18c400e400fa63e003c1d88a3515da14dc4e1400fa69e003a017c47f0c621ebc7e1401da29a3c62009c425084e1d02007cab500262b0c24b8079003a1a542118623076e02242b789c303f612cc1ee87d12652003c410802f012e151428587e10fda1104436810708e60332083cc09154a267c15f81a1028a13745224089820e276c04481e70a5a273c4e4855e83cf1a642e986bd00721ce400a86e8820f188c0fd80ab15c1004e0098ab48113271c4f0881d13b5004e5618623003a270c25981fb15da02ac0098ae080f32b0c55a8497003a1a542ca86f908461f4c31b8f370a2a022440c8821080a15c440187ed0a6a) (ReplayFast.packedGroup 6 0x13f423783e908224c449048b370ca64e44049851304622f1c28d4231a14e03f440d4093836206b49048f19166e068c1c9838f07323c241968c1301260abc90582992486066c08882f50bfd024e1a084ed035a06c4237840b06760e6c141818f012606c40d4838103ba06341b6815b04621614796823315b200544bc85010cd60f9c3b384ed091209542de800e846716142a480c715aa1ab431c8ed510b21d1484683b3157108c60ef81dd15a22b842a68ac71e5a2b743568231002a307c054423195c22984091801512f2140455d83e70cce1224960421f92da0ae210bc4950bf108062a684c483df1a3c19b84ba83cb197c83141d58c7a3d6a0d9c69b03c231ac7c480650bd23f8420a87850dd619f481b82e8834317f442c837106323ca472f418b8a92152c3b9417f84ce0e1c31e871e82ab0f5c2e085cb0e5d052e77187450e15046e0ca819905de046a0a3cc19024505064ef8efb05b504c61bb81a0824b18ac435410d82e2084a077c5f10402432206dc69b0bd2155a067c0cf1a66136c69a40cf819e38e42718e2c819f136c82a400783ba001a066cd3110aa34b2003c1df000d026646c87d4800f0264012817902fe001c207841d0a7e28fc23584350862290436686d907f2002407b83ac800f001c04c896d017a0ae2003c099004a05540bc817f031a001c18e80cf035606bc066840f083a25b40b4938105f2251436683670462182c5f640cf81320094207841d02f23242066c6e50b19026600380990d9a4a3c04c86e10dca1b341e485230232062c0bf818d000e239c7c480cf035606bc06d8077019a0c94077832504f203ee5e687d281b7239c7c481130232130c264810d01f6097c41580db06c60d9c03c8f0304660fbc1d7410d9f12043412582a9024a2f3a086cf890f4217b206dd26d043e1f0c8a78308819f239c04c8f890dc21b941e485230226046426184c90962062c0bf818d000e033c06d8be3043e02f449240db800e06340bf818b0962132426181190226148c1e48099019e239c7c486e10dca1b340868deb098605fc29e88e71f120464264818b01b604961258b8303de1c0c2b288c081b73e2406d897c821b03ec12f882b06c601e47818425046503ee37e8b82819f14f44738f890dc21b94366815500ee033435086510896033c03c8f03080a0e7407780eb163a1adc7018e0d1a9a1d7c65140ef860e2fec53140cf91ce055441580cf064a2f0434080fa819f04dc07740998792148c0aa8113023213240bf818d000e239c04c80cf1f1213c47e38137124a049403b80cd04361a8411b8365021904969cb8367017a20ac06fc8c11bd5033e0aa88e7000e06340bf818b0992046408980990792148c0d580cf0cf61b5436886bb0d7e0d940d785231f12037c03b80cd0d42043641580ef91820c1c7cf8a6281bf16349cb845308b63f5c460882b0e2617b40f58bce819f06bc1708f8909e24e5c7e386eb06ce0a9c2c088c1105617b204cc30b0941001e0c681b1035a001c08c896d091d024e6548cd1163a31d2003c0990126001c0d181b111ce033c7c480d312da46cc06f80eb01de39bc4de40ef81de39bc51740ef86ea39bc3f140eb9396263c1ba85850245037e6fc80db8e4e272c73b898e81a706c40d6848e819f239c0aa807704a63e24291829c813306c4394409383621ca4067818b034606b40d888e7039e123c4b685f51f12046408980d3071e43a4781805b041a11c4049802b07de08cc12f86e504fa272c04c40d39056239c06d83f312da142c6fe86450d9a1b9406940db8e0620ac60e40d387e611cc7c485f5020a155406980e706363f5c16a84310859034e15d838104c20d7416a832123e2097c0fc80d30e4e263c34a80db05c61ea43d58e89109a0d347d787a50e81036e2c2881881a737e440c886d0afe203c72787211e461abc56540cf834606c48f191b30c1e0bb401240c58d7e0ee2048c5e50fa100b6318811920ae00b434080a10122066a01ac1590ab500ce01981cf10e500ce01a8d710066047406280e10ad212fa062c0330282135c6ea80c50e7638dc2b880d31c7e06bc0d281b119a6355470d828925ba22a2062c033023a135c7ec8de50362091470d40358066047435e84d70de21ba4339869f0a0a19ac34d8e511ae206bc0d281b1019e05040218e411c56334c6aa8dd5081200d406280ef048e1d0a067c15b02820474030901107ea1034182832f1c36049475b87770ef61dfc3aa87c70a22033c7208e2b19a6366c12181d4819f2fd46a88ccd031a01fc1918df480c72aec4ba84368067036c03184a91a7204ac0988e3b1ae2052c0198f6b0236033c0da81bd1aaa0a1466940cf9ed602fc3ba929d157500ce0318d711c76052c06d8d39026a04ac29d91bd2022454c5978d9b1b6e375472082350066011406784091e29036e03186bd1a7204d4095869f0dd238ec6b8814b01d6085c0f280df01b637546558cd300f604346aa830d1c3606fc05f8760821b34e403186bd0d3e03ac09a821701b6334c06f8cab00f61ba409581e51baa35c471d814b03660c3470d40eb9ae238ec26b8f0d021a38da031cd39026204ac09a81ab033e06a40d3806309ae38ec71f8d551c36334c71b8571233e1d9416687fd19fe051c5d740638d7a135c0718063042e046c37686710d3613fc8a68e3b1aaa33fc0758e2b253a)) (q (ReplayFast.packedGroup 6 0x9bc13582070dae040431a80c106ba0d8402381c6818309ac241847f1fe60c240e98039001e033c55485fb0e561ccc52e40ad8db61b94367864500c6121c24185bf0ca21cd439f835f063610d4218845502fa0c24056815b191600ea056c6cf0dc6172c218843502fa02a439a86e50db64acc431804d03ee0a948cd80ad009e0dac073838106da033c01c800f0bf6283431e86fb11a9018e774850101822042023c4870906056c431873f0ca2443437186350db602a42df8581020211fc39a86cf0dca4acc02388c100c625e44b88db1019e381470c85c1155208540aa8b030ff22c22031c8c10f5a4a4c007806319e2385c69384370a964312023c4870906056c431873f0ca2443437186db015216fc2c081010c8a11fc39a86cf0dca4acc198816f007207340bd845d06be1404065800f008e033c1c48a5c819714040b78101082615041d7816706120ec415d80cb1072272c70b40cb8b1203ac06540478f5a4a4c023422386fe00ea10dc56d0ab200ea10cc3490385017e0bb870100be0ed2107c3a5235617da0f2cad91506256c52f41818c66128201ccb97140e1f240b78181058a4d541bb92831ce60dec4d1861104de09c4006936b070227a44fd86290f7200e435883350bb601942f4824920ee1d1c483868f060605d44fc41818f922e5c4f1869103020e0414888590e8a41b44d14181972e079450387c913460dd473188471c9e0a440c089fb24660f3c158854903e73c8c5384181972e281c3e48201030107960f2873f13fd079629389fe83b306f43ac418f88fe212413f8b4682834d5409881dd028106062c889fc82fb0b44169416782de15045c2415d83a60c220a8c67b0bd5053633d81f2828b25e423d413d85a211da02ad22300a901b61bb806c8277186421341218d0213e204dc69d0135047e37b82dc81db143409080ed1e0a3ec43fa80d11025041e2c386f50b4a20ec42381e481d305c41f240e3a0d6143c57c40e1847e088a007c00f15b1037e5bb846a81b3050406c89de81af1bec383407d8d521f5c0fd87e280ab377c0b791ad071e4d9c13582190e060eec76986430c8e0ad47e94031892e1abc28686488037120c7ee400383be0cc40ae800301ae038c20c873b000a0134431823504aa1b9436f86d50152122406f800702f212c4635831d00ca171c3dc853905460384083836d03060dfc48981d90a820d1c1b584d305760ec4018883900aa032c00d8463259a430a00dc007003601f2065c98f028a1c9a00dc007035e323c6728cbb0036368a03ecda516ae339a02acd191072321413b8d0a80632d8c0188d171a52343c6838c651a4a17044d689bd134a1a644ec89d30b52169c3b140318062015466c8ce119c6336c63d8cef19e6170413b807d07fa27344d6811f0871015607490c5027643543b587710f021d7402a8dc71b1a327c26a8d4880ab1f9c271813d00aa032c6e58da10b82175a09ecb530eae059c03e8ca48197258c06581af1945041e9158539118220ac4b88ded19d6348464b8dbf02a22d3c6f440e182f212c4003818f0302041c4898367118220ac6758d211bce3e7c6f480e902760e7a06fc0030dca12b406b80150832038c054848902ba1b5436f8863000a31ac2e380df094e48ac5d240df80f2037a06bc6e501ae147437380610cb5035e0ae80030dce1b9432d80e104364e440be86df04b223249c0852318d6035c36a8857039e04f45548a7d09420cec1a4814d14b22ad455383851c0e34ac73684e309ea172439c413d82ba000c37386e50cb6038410d939102fa1b7c20a8e7b04b223249c0852314820b6c63586d510ae001c0e7813d041e128419d825d049637f40fc84f50aa24db44388a8684bb063c429420f8c022b9c7d7884d0fb22b3c561900315c104f642b86f902ba000c37386e50cb6038410d939102fa1b7c20a8e7b04b223249c08a4105b631ac06b86d5000e04f40fc820f06761fac125818f00ad092e12c80e104362d1474d85130d0e02dc2948008841f20ac1bf8dfb1bde16ac3f1417da44642cc808413d84b204f4107882b06fe361a09ec33b0fd6015c8738d8e822f21a439e40d78dca1b9c32d863101c214d410d403fa44e1282001c00302ba1b9437385e70c6a018443180e30cb5000e00186e50dbe1b9c6fe8015035a00fc0d8848f01c6035a01fc007035a09643c181b10caa244c8dd4003800606b40ee81b110521222001c6e50006057401f90111ba900fe1b688151055000e0ee82ad02ba06c40d4803f000e20ac1b6838d072205f42c091bd01d6340469d8db91b3a09d4001403f836206a40ae86d50dbe068c373836d035a146401f851f10c60954415926b072204f434385090b7a453408b40df9056037c0d682a50735037e15180de82a301140218daf02a2348206bc0e101ae26ba123c61b0549091637b854b107e25a2121c9bf14620dd43a9421f9d1a087a11bc857139508ce3818573244e1e54213423184ba0eca085c483262101fe03f810a80bb1c0c2738519085e0172111c2770871024e0ef809303ba056c43184ed04aa3fd4030873b0bc2195423886a30c5a0a6c08bce3f19a639046ea8d9b1b6e38ac14385ab143228542a58549141639ac508409383ba056c237876701260184905409388de102c905846f07c2103c03a8093099a2614251811704464e42049c46d0c36) (ReplayFast.packedGroup 6 0xc003859f03b613c40d48055071a05bc5cb8703068e1b340758413083604dc328813f0de6061c01480ef264a2f940c68eb503f601fc1a98d351c6238f459f8cfc83f708dc4c7872703f635d465a8463177636646ca83530e6d06360d881ad01d61c0c02a838d000607740ed84f1000e167c247875112da1a743668413026e194409f80750de6061c137831b084203bc7fa804703522e5c01c83810bba08dc393862b0b2a4e9c5068e54830f1e244d8413f843a109404a413780ea2e5412883f2823f13c4248407f9a8636ec65e8ce71a3604fc03f40f18bd20194316811e81cb149c10a805500c6051c07285e901e1047e32a83ab079503c61118831008d0396293805500c6051c01c822301e2178c023402f8a4e085402a806302de1c0c1b58365030e12cc110821f0a820ce4017818d01c903c65708123158e28b45308add15a2292c2a68499023d039602a8527043e1a740b7854109a612c410a8063248a404407280e7008d039621d8be5004e04dc13c88de805f149c10a822105b6039402a827102de2a5c078802f089d088e5708123158e28b448a8ad0844305bc381939713be05a42fa86d10dba13b41a48a96842b01542b9838d244e0b2c10f8e8d1f7e13c49cb42038d364b620fbc2790d9107a60f486a483df00e44f841e982261cb20f2c8571519032e30090c11385005e2a4801710b23b5c3a2814b200a011c823855122063d0a00bc54911de3c8c0658a89070a299400b882b040207a200bc33b002e2b2c4df83730401032e47787350e7e4e047d3822107ae032c52986b11e5a179c54084ed0022080424c836d09ca142c01d40cb9f4e0e1421e8a5d019608020e4c7350e7e068656880c715b201540d08a2b03ca3e9c56a81c91e46023c2c241c9818e21643a28e631371068656880c7150607242ea89b9034221643a292b11f5e2ae48818ad283432a0c56c81a10b46297c7768f3515aa1514898858483432b647d3833b15aa005c0d041c995a22a0c56c80470baa427c26c884714be393c7d3808f15aa06862c28f228283048c3a99105018d041e820811924e20cec2da8b32820b17ec80080c681db17ec2868664813305c42b18fa70f35011e42b8ab501da21643a287d5008e04140d04047808e015404c838d01da21643a2816f0faa0ddc00682c526aa0dec874861b26d6037c3dc8b071f121bec5f790ef154d018e031814081db011c04c838d0702015401c81c91de63bb40fb8a6d1e5a2aa204cc04702de015438d80ed020e1adc2a292331e1e0262076c1ef01da011c02a925b007103b602386b10d5e03b452c41ef8faa011c0b7907d10b21d14082804720fa06820e4c04700aa424401c41a18faa072480489b2820f1f54023816f20fa072402a80390c7a1c6c35b8a250ba248cc3489361155104163488a2481db48cc5544047808e29f43ea89f7149226ca04ccaa90a9a2aaa023c2030b36011c1c08203060a1f5404c8aa7020e0b5c161833b1da22aa43578495155a14343e7854b020a03b40f7410781322a9c53e8047070e080c3ea8a25155a27dc15f8105011e2aa2082c68f0d5e12542a581068133080c0238381020a02640d087c515510686101810d0faa08045554105821a1f54161833b20ae3b44555836d04022aa2023c203042a2aa411281a10676011c28c80da808f1f54553833b0d363e242f480db07621acc285908f020a174402341a18faa29f411181a0844b088c10a8aa904061f5411283df155a2abc4058aaa844b1f5453e81a183422892111c545042a2aa41018aad0a9204d40a28223026639ac57a42238faa4d6c48e4215842a15142a6854b093e2bca10aca7d0faa1abc3908859095626ca101ca5914fa1f544d9837309b107de2a692b314d507265128bd30fa9071e4de8839137e270c9ad87d6838b26b452e8a65024a297a080c69f040604020bec491060105ee2ef86bb0aa9059e4998b5082af06e433b415594421b844a240ffa48e1b8427940eb8c8a482205dc0bb065a09b432382a681cf18c488c84b8819f499419540cb86e626b205ac0b50be61a82060c84f218102b653e8675076e12d2049c37f1105011e877884d0fb20bfa022c487090602a40234043808a010c68a4047815a018c023848310ae03040d68092818311fc056816f038a03540238485015a120c243816f038a02e41c79241236a44bc22e938120be2a4c3cb870310ae0cc42af819506da0d541ab810506be187c06080bf241a38fc4e5898f0e4e048c34a81fb05ca1eac42687088183055c36a86df0f261e42056c857015a1cec47284870906148423f874f0b7e0dfc0ce40ad808e215c1cd8483015a16fc060806102b6171c8de92d68183105c91f837f10ae121401d40ad890e120c0af800510c64e5c96b406386ee0032023c6e5008e1c0c30c86ff04f6018c58b839b18aa103432885bf25ae093c75084ed03920fbc11283a280c7120c24380a8808f1b3c37286db25661b8c39a847f0ca219142df8483090e018c02380a907362c5c18d824708621154431824f0d12172c280815b02ae07244eb822901fe0c2426683ac808f018c2438483015216fc32287350d9e1b9436d86e30c36011c1cd829f25da15ac31a8970808f011c2df80630e6a1cfc37281cb08ba14041114063890e120c05485bf0c8a1cd436786e50db61b8c9598063015a)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc42b80c395c2048c52489ba815b04d434f833b1292095c2f4855c813b02740f788570d7a048c5708a850c7a1f2c91989bb028e28b453086290d221ac43f4409d813a02b44dd409d813a215c1a38a55158e2b444ff86af0a9a18f4392885909ea1d143dd826702460d3433187f7137502b604e81ef0c7a048c5638ad1150a18a42a6816f015a0db40a38e73001a419c87482c514c20e049b593390f7221741468adc815b02745688ac70a9a1abc09180ad23d628b2056c09d25362aec055c02f02de15da052c11912a5027642b8ae081273cb4544408580ca17a410392d88107427c7608f7c80ef0ec498340358262068c1bd40279be6348c6a388871bed00960b4865b090a14aa010d2b3006a1d4403f8047005e3a344b688570086008408b8025251a1f8c1db8ddd1b9a38041cd8305013a034c6b440259d1a25b442b80430c5a3e240328249236a0bb4721903711ce05e4366852b00460354049888302a60484240832b073630a2010c0350ea201fc4b680bd004200947c480650492390c8e388e70f1605e401380292702160c0ca81b902ae403a012c7d7008e4a3401287e3076e329c6e682771b2100961048ead04d24b5a010c0350ea201fc023802f1d1a25b442b850b014a020c011802104da390c96b8e7f1f120e4c11793810bce2cac01288e50a8a1f8c7b781a0806b1d4403f8e8d12da00d40428077014a1efc5958435261902163a8821e80ef01fc74680a50106008c21a807725de1ee4992930d010a19446354077817a07340e181e702f24c3201ac75100fe00bc746896d00860ae406180351f12019420a8b8f1c86471c473807700464c349768093089e19440ab81b90c0602aa01ac7511d1a25b415c80c3008602b401a8293097a02ae13c87d2806b02b43a8807f1d1a25b415c80c3005e010c90e8ead015605e401a864f0ca205f404940aba43a3ab41f8875100fe4a3405e8047005e3a344b680430b1e015c06680dd01ce1c540648c2f0246031c3f182410155039e0d2848e81bb02f402181cd0386001c0f3819b261a0dfc218824c818702f4746896d02a61efc59584f1261a28fc237820b01fa0d640da81ab0d9a046a056c7511d1a25b415c829507e203743df87511d1a25b415c8295070201fc94680bd008e00bc42b80dd02f200d43278651033a113c635836d02c606e422c80c3076e02b43f040c3999233d46968d691c52387471380c30e6d02b602383b7015a1a0c1a8868481bb3a3497787b912da0ae414a80bd00fe03742958025172a05640db844e81bb3a344b682b9052a4bbc05e807f005e17cc207820b261a28fc23786cd036e06c40cc844f06fe04441d682ee81ab00a48ce9381045901fe746896d08fe320c03f80dd1f1201942f483c7079601dc29586cd01ce035423391a90bd23e2492288bd25de122c18f816b0385039e214847f01cb3bf47fa40dd885211fc06a914d226d03562148c8308fe0346986821e80ff10a423f8b2b25ea06f423540438dca001637380050cb6096452080d51f1231ac36f86d500fe057c0019137008e214c06e85cf21ce232402183d9067614e471b8e411c5635c46cd8d3917fa03440814043a49a11aa002c0d518d61b7c36a815f00061b9c20c80050a5637542b782f7067a0d0412782551c8238ac6b8853908fa010a03fc15f00061b9c06a807f083200142958dd50ade0bdc19e8341049e09547208e2b1ae203e429b804380862e8c2018143250101fe03f80d58daa057c20a852b03c206cc946407f8dce196c5209137008e214c06e808280fb031c2228a2a805f01f4381805502de1d44941803900fe039c01782150ce619ec0a6834901aa087c23e81690516009492640d58cf619cc292852301aa2a5c0e180b3072e163206ac1dd0006047a03fc07d02de4d9c3a887030d9a1b6406a857308260d2403f800711ce0ffa03fc07d02de4d9c06a86d90d9a104c075875101ca01fa075c05b0c6211fc89d809481cb035429187030db21b340b7807d0a820c242b984130dca1b849b3928309da07740b780550e06150c3b6819b027a0d6c3238fd702a2061a06ac6e10db21b3403e92830ea20154381896d1d1a087c23e884900fe076c012817911920bb440f8c9080ff1b64366816f0e06065c0ca80d50466086203ec70300aa05bc3a8807f00fa1b3436c86e10dca03ac09b804701ca18b47c4806511ce05744b68b8f080d05763818333027a065a09bc70319060ed410f835d02b9039602a816f0ea201f437086e501d62e5c0728147044503ae355901306ee087c00682f881cb10ec1c68b970702142c09b858501d501f61c68b9700aa0e0428580e500c6039c078804700fa1514075813781de04dc2fd80690df104de3fc832681df0594063407d80aa039c02380f100c62e5c072838d02de0e04285858501d60db4874820d1b3a01f40b287f9054103ae0238055007203ac09b82bd01de1a542ca8623031a2b643348ace831b015401c866f027f17ec03480c681df1f8c5738ad301de2b2209bc6a9146a28a451580ef84761c3a075c9ad14c603ac7c2879d143a098c72c8281087e29a452f865d0fa503ae40480eb15b23e0c53a40eb90ba424203fc0550ea2076c0ee81b10006001c0d684f1091e01d44b6869d00fe03c44f5819109a501fe3a881dd036206b4247896d0d3a12c411a80751fea) (ReplayFast.packedGroup 6 0x1cc276803d003a011c02880cd00760db40a6802308e607442a280830cc2038a011c051004603348fd83b11f12019c04e80b10a8e1342033c4230c4e143c81d80f8804703343ed87df1006213c3888120803b007401e8047026a10cc38080730c5a01947c4831b079a008c0f68071080e01b4139403d906e007401e806702ca21242ef8fc30dc60074086803d085211fc318805102c204a4007806d01ba040c02481bd08d62c1c9834165803a4912033c115001d00f623f806b00e20ae4124401d807a10a423f930d003a01cc7c485e9160e083c1a18066807b01cc06680470c4e05947c483b1246e471c0868169029a4c34211803b08e60db401e844082d301cc7c4903723450596023813580a2044624d80cd0c4e43bc42687d901aa400c060410d80e201cc276410789d20a5c2308c24806b1af401a804a820310a423f934f14e620c41df8fa723924c3207ec2c306764a1c42181350aba23b4950884081ef24ac02340f58fba14343cc40d7833a0b640518b5f03ed018639580d68017018400540d3808e04f40a181df00a23e0c77288511006203c42f81cf1fee411c065857d0af61a2c0ac8f2308e6142c1e5853115c502ee56287f901a901860a3805b8ff21752013c051001704fc066400383be0144001805b017a056c0ee805700c2000c278865107521a1c33f86470db61b3c959841b004e0cec06980bb06da002a05dc003075219fc0cd80bb023203dc2dd84af07a620d2069c16d02d61ef401583691d2a07b415540bb80060ea4343867f0336073408c85bb0a9e0d14957400b8cfe07740ad805500ae191c20d92b3004e0cec02386870926018432884f10db61b3c00180d303060bc4032800b039a153c1a2849d10de107a005c33b2566011c24980550a8a002c05d813c81a737ac6fb8df5027a15c405dc083010f1fac08880d2804f011c0ad81dd00aa015c12c86510506000c28a837f1bee330c64c8df5087e388c2b88def0eca37e45a48779034a06ac013405789e20aa44a2848310c5002e0d58d270006384466281dd06760d04244805707d613dc8078e050ca2002c70540578356349c023867f0bce120c97e80bb1c16490c0058057160e381202dc06104b213bc0ad865100a21b6c367808707060c2487580f518260c5408382cf0172016c21683e108d103d617382af05d618742348c2d07c20022043c0610ca203f427786470db61b3c0d881a5035e04043a5928320b20434173808701ea0ef4299819a821b179c30b86190d0228fc7538b07008e3e246148c39189e040c21f82ab167a3ab42604101835e06940d581b100c2191c3288305020e040451f410780c20964328815b061243ac167873107c210b405d939081fb018432880fd18260f9c3d1410180a2185c7538047189e2d745ce8b8918b611d457840fd89ae13bc030864700a2416407e81ab034a06bc35c83e3010e185c7538047189e2d745ce8b8918b611d43b440878d9e0b9c07a808681fb416403084ef0c8e014436783830a0613fc17380f5033e0f8c043c0870335026e19f833d013601341e2934e8137028c94b4099867e1b8c2f9809b013229ca04dc6e30be617a4373833d013613b43628f0c813f1a8488640598206016408685450f66048a02cc1030f8a10ec081810d02be0e0402c810706760b0c87b8119014a0c042918525025e18b42f481010bb607fc0ba84ed013d016608b8fcb00b220ac495405981fa2a0406a884b00b227ea0afc5a10299057634e81e882b3040c00b87ea8197215c065415790ae06820a8c857038d038e42b80e2822f215c08b400f90ae003a0a6c85715b1051e42b86008287215c2d9413d90ae0e8209bc8570b31048e42b85848243215c422411f90ae0ac208dc85710c1044642b84788077215c01d410390ae230207ec85713c903e642b872681d7215c57540e790ae29a206ec8570735035642b8ace81a7215c38640cd90ae1be2064c8571469030e42b89c28183215c57340b190ae2bf204ec85715f1026631886a10c0e123432c408990ae281a029c69d00a6149429186a10112075c05891511f41022624484f10dd5014e298836f056e075a028c9bb10ae01440448055150a026404e8ad115c2048c255805310b218e43908add0a9a3cb4563409d90ae014404e8c771f4e030431880bd011e4a642308f1a8183215c04e8a8513760994091862909ea31dc0288ae11f4e2b740448ad1008e1764060409d80aa014204cc85715c2014435886ad14c23e9c56e408990ae02245168ae10246014402a8a850132256c5304099811228b40288055150a0afc0b883c1008e2064091810d1f4e2aec7338add0e2249e4563408990ae0144934817107ca022404c8c768113215c091805102e20f04023862715c202240868fa71576227456e408980a249a45428a61058202249808aba8113215c570817107ca2b1c35781230d1e085a028c09d1cd6215c0448a610246030c516869100a22b744ff8ae1013a2b1c2c583128113022430a809c818702241a7809c8113215c044405190ae0144044ca85018627fa028c9bb00a22b6c2ca8857024618a44ff8263013a05c4570863d0dea032442788470c12393c21080891db21abc56340c982460274731834f1459014635d87b900a20194739910080a31a6c2e640438d7e17a434d8051094a010c375409d813a)) (q (ReplayFast.packedGroup 6 0x5447fd873304c6213c0a6863b01d5003e02a800500020144250800f0036055c70d801d0d7e15e4052401d804203dc0a1401b8942003c1c08005000201440ab83930042011c49580ba801f31ac002805106da003c1c0800b008e18c42658fc2801f046484780530cf61aec75581e3168a1b4c2df82db243900160008005001e137c00d818100a2048c00080471ff638ec4238803107a29ec7be401b800a00c471d400f80a2003c0918005210e000400d81db03ba38fc27881a5036220c483e80d31c35006e0008051003619ec01280330ba617a427886d3003a04543ad806715a500ce02886f10b7e3c32012c051090e3c3200dc1310d3e14c4843836f0dd201ac2438137016a017a007c00500a21af41b7856903ba006a002c001000a0d1c017805503de00547969233006a03c40078dfd09be1bec121850701f50016250800100a2001400a8f2d015a37f40a385510baa1a3c24b854920620064416400580a2048c002896d1d1a38fc38b8033008a1b449c3803f0a562324012848301a100fe6f282d7022a054c67f8c0b007e34e2022cde50d3e0b5c63586eb069213c469c811519fe302c01fc1fd1b6d00ce38b86bf058625243098fe909e20e4c4208566804331ac3188fc308fe10a402185e3020e29ca000c02100a2033402480010062062c71f40318a1600cc028400180da011c024850b0062008402880010de200fc7de8653090e02a4022403f8c2200fc022c56901160332000c0450c8217cc2fa8045090e013409c8c6b0c9e115c000845f08b613b42f4856900da01242858051011a03d41ea821b12020acc09d8d9b19a60fdc6ea8cab00f60382046c045090e15a403680470042033402885ef011701cc09f40458be617d427680490a160112036c0490a160144318883108fe3ef42fa84ed1e190126018802100a2023404c80490266023c91980cd018e1aa439e87c90ea61524356882b1045012604c806d011600c401080cd00a2031c35487d30a92181415e86651e5a1d4c449804910b5026603685fa811b01b42b485fa811701cc03885fa80e7021c02a811a80e348cc047811680db135c03680471f8620c423f842904b601c403983d7011619940808633010d022e01080c7019a0f6c0284073a61a11ac08b811b016623749134071804201b4023842908fe0334028854b0d5e031c44a84990fe213941eb930d14e501b601080c7004200f606686af00a2152c24c9001100e1fd427283d71dca217c9c08140806300c401e405f81ba1e9a00dc01b05e6121c7ee4031806204c41c08087129202b430985e9014900f602880cd0042031c2a4803102621cf401e8f2d0d7a02b43a985790fa6165c35688930fae1f8c16084dd10b62164550855100931ec4461403d818e033444a87f11dca1524635869f0bf604143578499117e011c3a9883108fe10a41da85d31c9a02f406c4031807a008402880c7019a15240ee81cf1c7e15a40d281b10bf641f470d8031010e0314332403d83ba076c2784021807a1aa49808665086639ac01091a30ac619e42b0836e807b0b5c01e84a080870de47b58099046100f63eb805102ee00f43e9821300be0b2c332804700861f8c1ee88210fda012201ec05100da00f43f1862d030901b615e830502ee033487883c11dc2178c2fd811b0cca09143a9403d80a2011c01e88210fda1e343328049a0064aa42fd403d82ee1f5c1ee937d0cc900ae01580cd0bd21b842e980c109f60ec401e9041019226ac061403d8e7e03342f480c10ba613ec1d886e10c9618fc24d9345008e0074214844d014613c2015c73f00a21b8c2ef85e90dc2192c2e9803d00da152402480710fc61d4c0a0873d0c721ab442e88591f0a209c77185c30b8a0f5c108802b00e6199424b86930a5e41c421087d301be4362039c11920820c041d887d703f218942d8402b904e177c3a985e90fc61ffc370864d0c9618fc2e9868105760b0c16382c90fa63edc3e4808d00562a843329041088e0e9c02382050c46098428b40718e7e01442a485df0bd2192c03982c3011601c482388471c9e0564477408b85861cfc0288447008e05643fc40738e7e014437185e90dc2019c08c904106024da40f685b5250a4162033c5490bbe17a4033807195c631b455e40678a92177c2e990470b5e211c0fc8e4f00ce3c8c023904d157d01b60e480c715a62b544fe882514be0b7c82340678ace10aa024c03d0e7e014436586e30bea17a4162837707160bf42499369205611941b1403d8bbe17a42e980490e7e01442a4803d0df608ec38388471c9e3c8c5718a31135626fa024c0c715a628ac4d589b8807b1f8c3eb86a90e320502011c01d1cd61af401e80230a020f9c0ee84f1009a01245a881451f12003a011c03d03ba00f40d38ff50d7a042c8898f89003a39ac2788023009900f6028803d017d012697a83e71fea007435e884917d227bc0328022807b007435e80511cd6074423f8483090e192c889804d1f12008e5a8800e803b0074735801d00e6008c023803d02b6053c9a780490bd2080a024d14d12121ae2022cf0d00a100f600e80510046011c2b4847f0c621af497a8ff50706049c1be808b0b6e09bc0f8826903ea04b406e81030091008e00e86bd00a204340118545017e0744325812b241a205c22e86ef008a072a011c49b029a4134066401d80e2) (ReplayFast.packedGroup 6 0x6e40d882270226065a010c011001a045c004401b8022003400f8117003a0dfc003800b0002148c29286e50d9a4acc015801b008e440c4248429269e21f423f8f77098e2c1c23580df035e06f42dc80d6803f000400585250a461a8400e801106fe001c37286cd0d3a4acc01580bd003e03fc32b8155241611ac3068b01037206c44b8819702f6044c040401f80024acc015800b0a4a148c3508849008e02f4008801d10560dfc00386e510ce1e8400dc00d2566009a003c023001a004400585250a46008400e92b3000a01440c5837f1056001c02380250036007c1c980910d4d001e0b680a125a6001c0cd4025808e006c00f807c80470034008800b0a4a148c010801d0013004400440218702045c350826d016e0a9a00ec011001a002c00092b30056046400e838100e6045c87b92711282254c5a08153025e148c2c981ff0d4202ba00ec00100a24acc015800b000a003400e801f008e0084223865110910086005811900020144959802b000a003400e801f008e008436680231686320a011c52502320bec1e4844701462d345f340218232416440290df264643e40b38489088613b405180970329007e44a8ee502090076959800d018d006e3be80690f0d0046006801100aa1f22008c005001a17ec35792b3005e1c0c028818b001618f438e88591dc60414023863108fe0ed487f826f02b90036005800125660014028800d0022048c56281c913fa26e4357863d0e3a21643a28e63145604641bb823903a64d52008c0510022011c00692b3000a000456281c9001e016c00e4011801a4acc2ea800b0002440c00692b3000a07244fe8a831f762b4a007c1c902bd003600592b3000a00340238011002e006c081809b003e0804007401f86da00b4415401b80364acc0288005000200ac0088017001a011c318854911de30a442c814b08fe212494b83b506da43fc051882b24821c1200dd2b300a20014000802b0022005c005800d008e440c2a4869d0702037444a88ef060a026c42c85570e8a142c8238ac90d5e0622008c051000a4acc005800d008e440c37d8011070223bc42c80ab0e8a08ec3834011801a011c00592b3005e010488186fb000a01542b98079250600e41b6823b0cde080452e400d800a01442a48fcb1dae1c7431e87f91e460034008805514050046959800100a200143fc800d005e1c0c1c085491f9610ec005869d00564e0435d87b900221bbc14d801b099a124c0a4401b8106395c1b684cf06c6013c1c5823a80231aec34e84130f7218b47c48065078607ac04a400d80164acc028801700b1002e959800500a2002c023800d0246006c53d8ed700223f2c72b8f230d161a3455f8abd0d76042200dc0512566048c006800b008e00140008ab9158a07244fe901d0d5e43d2008c0510a924132006d2b300a2002c02385fb01da00f4063400ba5660014028800d0016062c2fd866501da031c40686af00223a2c01b83d708e610a4986400b801a002c9598017800a000402880170391003e9a38a80801b0004959807f005621240059245001a02e40599241057219b403a8253076a1384032802907a24d3a006c00d00024acc0158849085211fc3188ff508d6003c3dc8460801f18c488086c300ca45348a3400d80024acc03f84290056212423f800b0c621afc938837f001a3fd4235800f0036499418b92412352451a00dc849085211fc00d8ebd13e606d40c980a324821b0c5e0401b885221243188329065e1b6c19e92411d6a467403791dd228d003e0df81c1019e036c2ab914d26990036059934b2482033c93281ba801718c400092b300561c0c017847f076a1144214826f0016003435f82cb1ce60e3425b8449229a4e040ec846a801b0014318845125660004015802f001600e431e854510920ab438183b504de0984214847f00a2288c3dc80f3141a1e3c920857510ba216c42c82530f3e1fd43a280651066018408d85fb051e029c23583d71d161992005c849085218c4228847f25ea3fd43f28efd248201d41079306801320ac1bf8dea800b0334000800503ca002c023863100124c6c881802b0182032c310884f0f3a030c0a38265031d0026066849b0d1e014400580470c620014065884d0fb2002406a807726690026000800b008e18c423f800500a21af42b492991fea4bd41f68023070602e41be84eb0db20c24004801f07f64c52005c005019a0144959814d0196108c42688470fb2200c40080d50016126c3478497103a394c06085451f123cfc011400ba56605342118051019a000400280cb108e200c40080d5109a1ec442788270056079436383310ad242542a987c512f203ac1eb83e701ce047409586b510fe0b04188830f011208441c0809e800b01440b78005029a002c023937d2552061431681108017001441b814c800b05bc02a803900020144296802b018600149aa8e73058a0ddc1bd86110c3609bc9b5800d01aa1ee432b80eb0b3a04942ba80f3008d001602a80390a5a030c13180cd0c520004015805101920dd4731884f108e1e744018005008e18c40c74005a0020d2c06a909501d5000600081710a7e00060028051008600140008051001e29cc023801b00b202ec005801da13e24ac423814d150605fc4fe401b800200140078a73008e189c34e8051005e03c4298816f00c600e40b9823b038a))) (q (q (ReplayFast.packedGroup 4 0x2d44006c47f085215a4072400b8012000400186bd00a203a401585690016127436381190b7e26541c182e900c9002e001800901d2011c0438f2d000a01443eb80c711e6108c25a882f0c6d00260018009001601c4039400b801a002c00080070056002400180051e5a15a43e2808f001e1b04415876f0f821f32007c0031e5a00143f980510a921c8c42e879f001e18bc3d788f3008e21245878ff4801f01440028549057e199424b869716721d4a006c00b0002001c0158009018e1f4c001800500a2003c19886c70019003e02880050a921ed442d87b10d62000c2b487ef061e04744bc800d8d521814332400b8e7a00260018e6b001220ac000801700160afc006800f00f90036001800500a215240a5822b10b207ca005c00500a228ac4f18549029621643db40099056000c1ca8003000a01442a4814b10b23c8c04940079cd6000e00e801106fe001c01d801d00224acc0028051001a062c4158003036237e2001c011003a20ac003803b03ba076c00480bd001a0004005869d256600ac6f580730aae026c00180568013001c00e801125660014028800d0316045c00d803b003e06c4004401f905637e200dc011003a0dfa003c011003a20ac1bf92b3000a0144006818b1bf2000400d801f003a00441bf800700164acc015802101ba) (ReplayFast.packedGroup 3 0x1a7428c84e705a20212005c0090006002c91980728017000c35e80090702012c00280070016011c02e84df00a248cc02a80390b5a047c1c4849700323cb4532400b800e0024001800500a248cc02a8039023e18f42a48fcb021d00260018009001e03a402880030012002c002800d0a9223bc42c9005029621942a8400d801617540068005002e2a0c52f89fd03aa26e2007c00100060024074800d000a01440ac813c801b0024001800d0001002e00480030002002c006c3df00561a7c19d86b301f9002e00480030002002c735802b1092003c00a8569001a0fb47fa859d017208f2007c001000639ac01588490d7a)) (q (ReplayFast.packedGroup 2 0xc00486bd0f960014003800b000207244fe800d000600244dc8629145603bc348866f2466297a005c00d0016000c004800500a215243fc88ef008e21643a4805d200a052c0b189b506ea0dec513400d8016001c0018009000a014402a80390d7a1f2c9198703018e1aa43eb87d30a92181400986650fc6) (ReplayFast.packedGroup 0 0xea2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26081 : (runProg 6 (evenMask 217) (s26081,get4 s26081 0) p26081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26081 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,(R (R Z5241 u32 32) u96 96),Z894,Z894⟩,⟨(R u4 Z1833 4),(R (R Z6478 u46 46) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R (R Z7772 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4188 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1101,(R (R Z5512 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u103 Z2060 103),Z6755,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4446 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z5790,Z1338,Z1338⟩,⟨Z2237,(R Z7171 u64 64),Z2237,Z2237⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z680 78),Z4650,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨Z2487,(R (R Z7518 u46 46) u110 110),Z2487,Z2487⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R (R Z5327 u32 32) u96 96),Z950,Z950⟩,⟨Z1871,Z6562,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R (R Z7804 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4294,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1172,Z5571,Z1172,Z1172⟩,⟨(R u121 Z2117 121),(R (R Z6852 u46 46) u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z514 u15 15),Z4482,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1378,Z5837,Z1378,Z1378⟩,⟨(R u124 Z2280 124),Z7248,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z733 79),Z4732,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u1 Z1677 1),Z6298,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7569,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z5383,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z6634,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2897 120),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4368,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R (R Z5615 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6995,Z2164,Z2164⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z555 4),Z4566,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1435 124),(R Z6026 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2346 u110 110),(R (R Z7339 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3317⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5125 u32 32) u86 86) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1744,Z6344,Z1744,Z1744⟩,⟨Z2623,(R (R Z7648 u46 46) u110 110),Z2623,Z2623⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1023,(R (R Z5436 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u103 Z2014 103),(R Z6686 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4423 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R (R Z5637 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2198,Z7098,Z2198,Z2198⟩,(R u124 Z3095 124)⟩,⟨⟨Z595,Z4604,Z595,Z595⟩,⟨Z1490,(R Z6098 u64 64),Z1490,Z1490⟩,⟨(R u103 Z2441 103),Z7456,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3382⟩,⟨⟨(R u78 Z797 78),(R Z5192 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u103 Z1792 103),Z6410,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u120 Z2698 120),(R (R Z7727 u46 46) u110 110),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u86 86),Z5276,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1838 4),Z6502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z7782,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4204 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R Z5516 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u120 Z2068 120),(R (R Z6789 u46 46) u110 110),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z461 u14 14),(R (R Z4450 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,Z5797,Z1347,Z1347⟩,⟨Z2241,(R (R Z7211 u46 46) u110 110),Z2241,Z2241⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z686 78),Z4666,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1571,(R (R Z6220 u46 46) u110 110),Z1571,Z1571⟩,⟨Z2500,Z7528,Z2500,Z2500⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3797,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R (R Z5343 u32 32) u96 96),Z961,Z961⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z6588 u46 46) u110 110),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2762 53),(R (R Z7813 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4312,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R Z1180 u119 119),(R (R Z5589 u32 32) u96 96),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u121 Z2125 121),(R (R Z6878 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z525 79),Z4492,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1390,Z5903,Z1390,Z1390⟩,⟨(R u124 Z2287 124),Z7263,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u79 Z737 79),(R Z5076 u86 86),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1694 65),Z6310,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2575,Z7578,Z2575,Z2575⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z5396,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1971 u110 110),Z6654,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u120 Z2901 120)⟩,⟨⟨(R u4 Z345 4),Z4374,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R Z5619 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2178,(R (R Z7012 u46 46) u110 110),Z2178,Z2178⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z563 4),Z4582,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,Z6046,Z1450,Z1450⟩,⟨Z2404,Z7363,Z2404,Z2404⟩,Z3341⟩,⟨⟨(R u79 Z755 79),(R Z5157 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1752,Z6358,Z1752,Z1752⟩,⟨Z2649,(R (R Z7656 u46 46) u110 110),Z2649,Z2649⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4126 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R (R Z5442 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R (R Z6698 u46 46) u64 64) u110 110),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4431 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R (R Z5645 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2216,Z7119,Z2216,Z2216⟩,(R u124 Z3099 124)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4618,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1498,Z6130,Z1498,Z1498⟩,⟨(R u103 (R u79 Z2445 79) 103),(R (R Z7464 u46 46) u110 110),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3390⟩,⟨⟨Z833,(R (R Z5209 u32 32) u96 96),Z833,Z833⟩,⟨(R u103 Z1797 103),Z6426,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7734,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5286,Z917,Z917⟩,⟨(R u68 Z1854 68),Z6534,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R (R Z7787 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4258,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z5551,Z1155,Z1155⟩,⟨(R u120 Z2076 120),Z6826,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z4464 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1365,Z5809,Z1365,Z1365⟩,⟨(R Z2266 u60 60),Z7220,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u78 Z695 78),Z4674,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u79 Z1595 79),Z6254,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2504 u110 110),(R (R Z7542 u46 46) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,(R (R Z5347 u32 32) u96 96),Z968,Z968⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6608,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7827 u46 46) u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u79 Z315 79),Z4322,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5593 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2136,Z6940,Z2136,Z2136⟩,(R u57 Z3012 57)⟩,⟨⟨(R u79 Z532 79),Z4508,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1394,Z5978,Z1394,Z1394⟩,⟨(R Z2318 u46 46),(R (R Z7279 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u79 Z741 79),(R (R (R Z5102 u32 32) u86 86) u96 96),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨Z2583,(R (R Z7601 u46 46) u110 110),Z2583,Z2583⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3878,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),Z5417,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1975 u110 110),Z6662,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u120 Z2905 120)⟩,⟨⟨(R u4 Z352 4),Z4390,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,(R (R Z7031 u46 46) u110 110),Z2186,Z2186⟩,(R u124 Z3086 124)⟩,⟨⟨(R u68 Z580 68),Z4588,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z6074,Z1471,Z1471⟩,⟨(R u103 Z2429 103),(R (R Z7384 u46 46) u110 110),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3355⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5165 u86 86),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1762,Z6374,Z1762,Z1762⟩,⟨(R Z2665 u119 119),(R (R Z7678 u46 46) u110 110),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4138 u32 32) u86 86) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z5476,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u103 Z2029 103) u119 119),Z6716,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4436 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,Z5675,Z1325,Z1325⟩,⟨Z2221,(R (R Z7141 u46 46) u110 110),Z2221,Z2221⟩,(R u124 Z3103 124)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4626,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1507,(R Z6166 u64 64),Z1507,Z1507⟩,⟨Z2459,(R (R (R Z7485 u46 46) u64 64) u110 110),Z2459,Z2459⟩,Z3417⟩,⟨⟨(R u65 Z849 65),(R (R Z5222 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1808 103),(R (R Z6434 u46 46) u110 110),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2707 124),Z7745,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,Z5302,Z940,Z940⟩,⟨(R u68 Z1862 68),Z6550,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R (R Z7792 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4274,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1160,Z5559,Z1160,Z1160⟩,⟨(R u57 Z2095 57),(R (R Z6844 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u78 Z485 78),(R (R Z4468 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1372,Z5823,Z1372,Z1372⟩,⟨(R u124 Z2271 124),(R (R Z7234 u46 46) u110 110),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4704,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u79 Z1599 79),Z6276,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7562 u46 46) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),Z5376,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),(R (R Z6616 u46 46) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R (R Z7843 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4346,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5609 u32 32) u96 96),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2158 u46 46),(R Z6970 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z546,Z4558,Z546,Z546⟩,⟨(R (R Z1420 u32 32) u60 60),Z6006,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2334,(R (R (R Z7289 u46 46) u64 64) u110 110),Z2334,Z2334⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5119 u32 32) u86 86) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1734,(R (R Z6334 u46 46) u110 110),Z1734,Z1734⟩,⟨Z2607,(R Z7631 u64 64),Z2607,Z2607⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),(R (R Z5431 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2007 103),(R (R Z6674 u46 46) u110 110),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u120 (R Z2909 u119 119) 120)⟩,⟨⟨(R u68 Z366 68),Z4414,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R (R Z5631 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2190,Z7059,Z2190,Z2190⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z587 68),Z4596,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,Z6084,Z1476,Z1476⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z7430 u46 46) u110 110),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3373⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5173 u86 86),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1773,Z6394,Z1773,Z1773⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z7693 u46 46) u110 110),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3651⟩⟩,⟨⟨⟨Z175,(R Z4166 u86 86),Z175,Z175⟩,⟨Z1090,Z5493,Z1090,Z1090⟩,⟨(R (R Z2055 u39 39) u56 56),Z6734,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4441 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,Z5760,Z1330,Z1330⟩,⟨Z2230,(R (R Z7159 u46 46) u110 110),Z2230,Z2230⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z637 79),Z4642,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1533,Z6182,Z1533,Z1533⟩,⟨(R (R Z2475 u46 46) u64 64),Z7510,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3425⟩,⟨⟨Z864,(R (R Z5237 u32 32) u96 96),Z864,Z864⟩,⟨(R u4 Z1825 4),Z6462,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R (R Z7763 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z899,(R (R Z5242 u32 32) u96 96),Z899,Z899⟩,⟨(R u4 Z1834 4),Z6486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7773,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4190,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R (R Z5513 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6760 u46 46) u110 110),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u121 Z2942 121)⟩,⟨⟨Z436,(R (R Z4447 u32 32) u96 96),Z436,Z436⟩,⟨Z1339,Z5791,Z1339,Z1339⟩,⟨Z2238,(R (R Z7184 u46 46) u110 110),Z2238,Z2238⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z681 78),Z4651,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1564,Z6214,Z1564,Z1564⟩,⟨Z2497,Z7520,Z2497,Z2497⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z954,Z5331,Z954,Z954⟩,⟨(R u53 Z1879 53),(R Z6566 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z7806,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4309,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1177 u119 119),Z5575,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2119 121),Z6853,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z515 u15 15),Z4484,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1384,Z5842,Z1384,Z1384⟩,⟨(R u124 Z2282 124),(R (R Z7253 u46 46) u110 110),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5060 u32 32) u86 86) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1680,Z6300,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7574 u46 46) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z5389,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),(R (R Z6638 u46 46) u110 110),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u120 Z2898 120)⟩,⟨⟨(R u4 Z339 4),(R (R Z4369 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),(R (R Z5616 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,(R (R Z6997 u46 46) u110 110),Z2166,Z2166⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z557 4),Z4567,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),Z6030,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2347,Z7340,Z2347,Z2347⟩,Z3319⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5126 u32 32) u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1746,(R Z6346 u64 64),Z1746,Z1746⟩,⟨Z2634,Z7649,Z2634,Z2634⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3907,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R Z5437 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2016 103),(R (R Z6690 u46 46) u110 110),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z4424 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1313,(R (R Z5638 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2207,Z7109,Z2207,Z2207⟩,(R u124 Z3096 124)⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨Z1495,Z6110,Z1495,Z1495⟩,⟨(R u103 (R u79 Z2442 79) 103),(R (R Z7457 u46 46) u110 110),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3384⟩,⟨⟨(R u78 Z799 78),(R (R Z5195 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1793,Z6414,Z1793,Z1793⟩,⟨(R u120 Z2699 120),(R (R Z7728 u46 46) u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z914,Z5279,Z914,Z914⟩,⟨(R u68 Z1848 68),Z6510,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R Z7783 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4214,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R (R Z5519 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u120 Z2070 120),Z6803,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2946⟩,⟨⟨(R Z462 u14 14),(R (R Z4452 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1349,Z5802,Z1349,Z1349⟩,⟨Z2242,(R Z7214 u64 64),Z2242,Z2242⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u78 Z689 78),Z4668,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1590,(R Z6230 u64 64),Z1590,Z1590⟩,⟨(R Z2501 u110 110),(R Z7530 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R (R Z5344 u32 32) u96 96),Z964,Z964⟩,⟨(R u117 Z1903 117),(R Z6598 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4314,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1181 u119 119),(R (R Z5590 u32 32) u96 96),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u121 Z2126 121),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u79 Z526 79),Z4494,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1391,Z5954,Z1391,Z1391⟩,⟨Z2290,(R Z7264 u64 64),Z2290,Z2290⟩,(R Z3259 u119 119)⟩,⟨⟨(R u79 Z738 79),(R Z5087 u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1700 65),Z6318,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R (R Z7584 u46 46) u110 110),Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z5397,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1972 u110 110),Z6656,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u120 Z2902 120)⟩,⟨⟨(R u4 Z346 4),Z4376,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u110 110),(R (R Z7018 u46 46) u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u4 Z564 4),Z4583,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1452,Z6050,Z1452,Z1452⟩,⟨Z2407,(R (R Z7366 u46 46) u110 110),Z2407,Z2407⟩,Z3351⟩,⟨⟨(R u79 Z756 79),(R Z5158 u86 86),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1755,Z6362,Z1755,Z1755⟩,⟨(R Z2660 u119 119),Z7658,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4128 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z5446,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u103 Z2026 103) u119 119),(R (R (R Z6700 u46 46) u64 64) u110 110),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4432 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R (R Z5646 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2217,Z7128,Z2217,Z2217⟩,(R u124 Z3100 124)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4620,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1499,Z6138,Z1499,Z1499⟩,⟨(R u79 Z2446 79),(R (R Z7475 u46 46) u110 110),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3412⟩,⟨⟨(R u65 Z840 65),Z5214,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z6428,Z1799,Z1799⟩,⟨(R u120 Z2704 120),(R (R Z7737 u46 46) u110 110),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z5290,Z928,Z928⟩,⟨(R u68 Z1857 68),Z6538,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z7788,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,(R (R Z4261 u32 32) u96 96),Z225,Z225⟩,⟨Z1156,Z5552,Z1156,Z1156⟩,⟨Z2083,(R Z6828 u64 64),Z2083,Z2083⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z473 78),(R (R Z4465 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1367,Z5810,Z1367,Z1367⟩,⟨(R Z2267 u60 60),(R (R Z7223 u46 46) u110 110),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z699 78),Z4688,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u79 Z1596 79),Z6258,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2506 u110 110),(R Z7545 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3486⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,(R (R Z5350 u32 32) u96 96),Z969,Z969⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6610,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2784 117),(R (R Z7833 u46 46) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4334,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5596 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2145,(R (R Z6942 u46 46) u110 110),Z2145,Z2145⟩,(R u57 Z3013 57)⟩,⟨⟨Z535,Z4510,Z535,Z535⟩,⟨Z1396,Z5982,Z1396,Z1396⟩,⟨(R Z2319 u46 46),(R (R Z7283 u46 46) u110 110),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5115 u32 32) u86 86) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1724,Z6328,Z1724,Z1724⟩,⟨Z2585,(R Z7604 u64 64),Z2585,Z2585⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R Z5418 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1976 u110 110),Z6666,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u120 (R Z2906 u119 119) 120)⟩,⟨⟨(R u4 Z353 4),Z4394,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z5626 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u110 110),(R (R (R Z7033 u46 46) u64 64) u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u68 Z581 68),Z4590,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,Z6078,Z1473,Z1473⟩,⟨(R u103 Z2432 103),(R (R Z7388 u46 46) u110 110),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3357⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5167 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1763,Z6378,Z1763,Z1763⟩,⟨Z2666,(R (R Z7682 u46 46) u110 110),Z2666,Z2666⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4140 u32 32) u86 86) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1070 u86 86),Z5479,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2030,Z6722,Z2030,Z2030⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4437 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,Z5680,Z1326,Z1326⟩,⟨Z2222,Z7143,Z2222,Z2222⟩,(R u124 Z3104 124)⟩,⟨⟨(R u78 Z631 78),Z4628,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1509,Z6170,Z1509,Z1509⟩,⟨Z2461,Z7501,Z2461,Z2461⟩,Z3420⟩,⟨⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z6442,Z1815,Z1815⟩,⟨(R u124 (R u120 Z2709 120) 124),(R (R Z7750 u46 46) u110 110),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,Z5305,Z941,Z941⟩,⟨(R u68 Z1863 68),(R (R Z6554 u46 46) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4282,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1161,Z5564,Z1161,Z1161⟩,⟨(R u57 Z2102 57),Z6845,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z490,Z4476,Z490,Z490⟩,⟨Z1373,Z5826,Z1373,Z1373⟩,⟨(R u124 Z2274 124),Z7235,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3211⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4708,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1601 u96 96),(R (R Z6278 u46 46) u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),Z5380,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z6622,Z1924,Z1924⟩,⟨(R u53 Z2819 53),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u103 Z323 103),Z4350,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1235,(R (R Z5610 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2159 u46 46),(R (R Z6978 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z548 4),Z4560,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1424 124),(R (R Z6014 u46 46) u110 110),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2342 u110 110),(R Z7291 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5120 u32 32) u86 86) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,(R (R Z6336 u46 46) u110 110),Z1736,Z1736⟩,⟨Z2608,Z7640,Z2608,Z2608⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R Z5433 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2008 103),(R (R Z6676 u46 46) u110 110),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u120 (R Z2910 u119 119) 120)⟩,⟨⟨(R u68 Z367 68),Z4420,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,(R (R Z5632 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2194,Z7086,Z2194,Z2194⟩,(R u124 Z3091 124)⟩,⟨⟨(R u68 Z589 68),Z4598,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1478,(R (R Z6086 u46 46) u110 110),Z1478,Z1478⟩,⟨(R u103 Z2438 103),(R (R Z7440 u46 46) u110 110),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3375⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5177 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1787 u39 39),(R Z6398 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2693 120),(R (R Z7701 u46 46) u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4170 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1093,Z5502,Z1093,Z1093⟩,⟨(R Z2056 u56 56),Z6739,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4442 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z5766,Z1331,Z1331⟩,⟨Z2232,(R (R Z7163 u46 46) u110 110),Z2232,Z2232⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z639 79),Z4644,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u78 Z1536 78),Z6190,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7511 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3427⟩,⟨⟨Z882,(R (R Z5238 u32 32) u96 96),Z882,Z882⟩,⟨(R u4 Z1827 4),Z6466,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R Z7764 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,(R (R Z5245 u32 32) u96 96),Z905,Z905⟩,⟨(R u4 Z1836 4),(R Z6490 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R (R Z7778 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4198,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R Z5514 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z6763 u64 64),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u121 Z2943 121)⟩,⟨⟨Z440,(R (R Z4448 u32 32) u96 96),Z440,Z440⟩,⟨Z1341,Z5794,Z1341,Z1341⟩,⟨Z2239,(R (R Z7198 u46 46) u110 110),Z2239,Z2239⟩,Z3176⟩,⟨⟨(R u78 Z683 78),Z4652,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z6216,Z1566,Z1566⟩,⟨Z2498,Z7522,Z2498,Z2498⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,(R (R Z5340 u32 32) u96 96),Z956,Z956⟩,⟨(R u53 Z1888 53),Z6578,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),(R Z7811 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4310,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1178 u119 119),Z5586,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u121 Z2121 121),Z6854,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z518 u15 15),Z4486,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1388,Z5855,Z1388,Z1388⟩,⟨(R u124 Z2284 124),Z7258,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3237⟩,⟨⟨(R u79 Z735 79),(R Z5072 u86 86),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1689 65),Z6302,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7575,Z2560,Z2560⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z5390,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z6646,Z1954,Z1954⟩,(R u120 Z2899 120)⟩,⟨⟨(R u4 Z340 4),(R (R Z4370 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2176,(R (R Z7005 u46 46) u110 110),Z2176,Z2176⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z560 4),Z4570,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1441 u96 96),Z6042,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2401,(R (R Z7349 u46 46) u110 110),Z2401,Z2401⟩,Z3331⟩,⟨⟨(R u79 Z753 79),(R Z5131 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1749,Z6350,Z1749,Z1749⟩,⟨Z2635,(R Z7651 u64 64),Z2635,Z2635⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3922 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R (R Z5438 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2018 103),(R (R Z6692 u46 46) u110 110),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z4429 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1314,(R (R Z5641 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2210,(R (R Z7114 u46 46) u110 110),Z2210,Z2210⟩,(R u124 Z3097 124)⟩,⟨⟨Z619,Z4615,Z619,Z619⟩,⟨Z1496,Z6114,Z1496,Z1496⟩,⟨(R u79 Z2443 79),Z7458,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3385⟩,⟨⟨(R u1 Z814 1),Z5199,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6418,Z1794,Z1794⟩,⟨(R u124 Z2700 124),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u86 86),Z5283,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1851 68),(R (R Z6518 u46 46) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z7784,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4230,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R (R Z5520 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u120 Z2072 120),(R Z6805 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2951 57)⟩,⟨⟨Z464,(R (R Z4461 u32 32) u96 96),Z464,Z464⟩,⟨Z1358,Z5805,Z1358,Z1358⟩,⟨Z2243,Z7217,Z2243,Z2243⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u78 Z690 78),Z4669,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u79 Z1591 79),Z6238,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2502 u110 110),Z7532,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨Z966,(R (R Z5345 u32 32) u96 96),Z966,Z966⟩,⟨(R u117 Z1905 117),Z6602,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7823 u46 46) u110 110),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4318 u32 32) u96 96),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1182,(R (R Z5591 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z6882 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z529,Z4496,Z529,Z529⟩,⟨Z1392,Z5970,Z1392,Z1392⟩,⟨Z2295,(R (R Z7268 u46 46) u110 110),Z2295,Z2295⟩,Z3260⟩,⟨⟨(R u79 Z739 79),(R (R (R Z5089 u32 32) u86 86) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1703 65),Z6320,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z7586,Z2581,Z2581⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z5402,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,(R (R Z6658 u46 46) u110 110),Z1973,Z1973⟩,(R u120 Z2903 120)⟩,⟨⟨(R u4 Z347 4),Z4382,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2184 u110 110),(R (R Z7023 u46 46) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u68 Z574 68),Z4584,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z6054,Z1469,Z1469⟩,⟨Z2413,Z7367,Z2413,Z2413⟩,Z3352⟩,⟨⟨(R u79 Z757 79),(R Z5160 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1760,Z6366,Z1760,Z1760⟩,⟨(R Z2661 u119 119),(R (R Z7663 u46 46) u110 110),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4134 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),Z5449,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z6706 u64 64),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z4433 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1319,(R (R Z5652 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2219,(R (R Z7133 u46 46) u110 110),Z2219,Z2219⟩,(R u124 Z3101 124)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4622,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1500,Z6150,Z1500,Z1500⟩,⟨(R u103 (R u79 Z2447 79) 103),(R (R Z7479 u46 46) u110 110),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,Z3413⟩,⟨⟨(R u65 Z843 65),Z5215,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1802 103),Z6430,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u120 Z2705 120),Z7739,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5292,Z935,Z935⟩,⟨(R u68 Z1859 68),Z6542,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z7790 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,(R (R Z4262 u32 32) u96 96),Z228,Z228⟩,⟨Z1157,Z5557,Z1157,Z1157⟩,⟨(R u57 Z2086 57),(R (R Z6835 u46 46) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z4466 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1368,Z5816,Z1368,Z1368⟩,⟨(R Z2268 u60 60),(R Z7226 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3206⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4690,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1597,Z6266,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7548 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z5351 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6612,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2785 117),(R (R Z7837 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4338,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u120 Z1215 120),(R (R Z5597 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2151,(R (R Z6955 u46 46) u110 110),Z2151,Z2151⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 Z538 79),Z4512,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1397,Z5990,Z1397,Z1397⟩,⟨(R Z2320 u46 46),(R (R Z7287 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5117 u32 32) u86 86) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1726,Z6330,Z1726,Z1726⟩,⟨Z2602,(R (R Z7627 u46 46) u110 110),Z2602,Z2602⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3880,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),Z5423,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2004 103),Z6668,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u120 (R Z2907 u119 119) 120)⟩,⟨⟨(R u68 Z361 68),Z4398,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1282,(R (R Z5627 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2188 u110 110),(R Z7035 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z583 68),Z4592,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1474,Z6080,Z1474,Z1474⟩,⟨(R u79 Z2434 79),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3359⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z5170 u86 86),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1764,Z6382,Z1764,Z1764⟩,⟨Z2669,(R (R (R Z7684 u46 46) u64 64) u110 110),Z2669,Z2669⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4150 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,Z5480,Z1087,Z1087⟩,⟨Z2045,Z6725,Z2045,Z2045⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4438 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5682,Z1328,Z1328⟩,⟨Z2224,(R (R Z7148 u46 46) u110 110),Z2224,Z2224⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z633 78),Z4630,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1518,Z6174,Z1518,Z1518⟩,⟨Z2463,(R (R Z7508 u46 46) u110 110),Z2463,Z2463⟩,Z3422⟩,⟨⟨(R u65 Z854 65),Z5228,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z6446 u64 64),Z1818,Z1818⟩,⟨(R u124 (R u120 Z2710 120) 124),(R (R Z7755 u46 46) u110 110),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,(R (R Z5314 u32 32) u96 96),Z947,Z947⟩,⟨(R u68 Z1864 68),(R (R Z6556 u46 46) u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z7799 u46 46) u110 110),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R Z254 u14 14),Z4286,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1163,Z5565,Z1163,Z1163⟩,⟨(R u121 Z2112 121),(R Z6847 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z493,Z4478,Z493,Z493⟩,⟨Z1374,Z5827,Z1374,Z1374⟩,⟨(R u124 Z2276 124),Z7238,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4730,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1659,(R (R Z6280 u46 46) u110 110),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7565 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),Z5381,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,(R Z6626 u64 64),Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R (R Z7849 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4352,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u57 Z1239 57),(R (R Z5611 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2161 u46 46),Z6979,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z551 4),Z4562,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1429 124),(R (R Z6016 u46 46) u110 110),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2344 u110 110),(R (R Z7303 u46 46) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5121 u32 32) u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1739,Z6338,Z1739,Z1739⟩,⟨Z2610,Z7641,Z2610,Z2610⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R Z5434 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2010 103),Z6682,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z4421 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R (R Z5633 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2195,Z7087,Z2195,Z2195⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z590 68),Z4600,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R (R Z6088 u46 46) u110 110),Z1484,Z1484⟩,⟨Z2439,(R (R Z7449 u46 46) u110 110),Z2439,Z2439⟩,Z3376⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5185 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1788 u39 39),Z6402,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2694 124),(R (R Z7708 u46 46) u110 110),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4184 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,(R (R Z5509 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u103 Z2058 103),Z6740,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4444 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z5778,Z1336,Z1336⟩,⟨Z2235,(R (R Z7167 u46 46) u110 110),Z2235,Z2235⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z641 79),Z4646,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1545 78),Z6194,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7512,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3428⟩,⟨⟨Z885,(R (R Z5239 u32 32) u96 96),Z885,Z885⟩,⟨(R u4 Z1828 4),Z6470,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z911 u86 86),(R (R Z5246 u32 32) u96 96),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1837 4),Z6494,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R Z7781 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4202 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z5515 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6787,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u121 Z2944 121)⟩,⟨⟨Z450,(R (R Z4449 u32 32) u96 96),Z450,Z450⟩,⟨Z1346,Z5796,Z1346,Z1346⟩,⟨Z2240,Z7206,Z2240,Z2240⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z684 78),Z4656,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1568,(R (R Z6218 u46 46) u110 110),Z1568,Z1568⟩,⟨Z2499,(R (R Z7527 u46 46) u110 110),Z2499,Z2499⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R Z5342 u32 32) u96 96),Z958,Z958⟩,⟨(R u53 Z1891 53),(R (R Z6586 u46 46) u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2761 53),(R (R Z7812 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z4311,Z281,Z281⟩,⟨(R Z1179 u119 119),(R (R Z5588 u32 32) u96 96),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u121 Z2123 121),(R (R Z6859 u46 46) u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z523,Z4488,Z523,Z523⟩,⟨Z1389,Z5862,Z1389,Z1389⟩,⟨(R u124 Z2285 124),(R (R Z7261 u46 46) u110 110),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3247⟩,⟨⟨(R u79 Z736 79),(R (R (R Z5075 u32 32) u86 86) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1692 65),Z6306,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,Z7576,Z2573,Z2573⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z5395,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z6650 u64 64),Z1963,Z1963⟩,(R u120 Z2900 120)⟩,⟨⟨(R u4 Z341 4),(R (R Z4372 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z5618 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z7008 u64 64),Z2177,Z2177⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z561 4),Z4572,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z6044,Z1447,Z1447⟩,⟨Z2402,(R (R Z7358 u46 46) u110 110),Z2402,Z2402⟩,Z3337⟩,⟨⟨(R u79 Z754 79),(R Z5156 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1750,Z6354,Z1750,Z1750⟩,⟨Z2639,Z7653,Z2639,Z2639⟩,Z3625⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4122 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R (R Z5441 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2021 103),(R (R Z6694 u46 46) u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2922 57)⟩,⟨⟨Z387,(R (R Z4430 u32 32) u96 96),Z387,Z387⟩,⟨Z1315,(R (R Z5642 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2212,Z7115,Z2212,Z2212⟩,(R u124 Z3098 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4616,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1497,Z6126,Z1497,Z1497⟩,⟨(R u103 Z2444 103),(R Z7460 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3386⟩,⟨⟨(R u1 Z819 1),Z5206,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u103 Z1796 103),Z6422,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2701 124),Z7733,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z916 u86 86),Z5284,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1853 68),Z6526,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R Z7786 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4254,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,Z5549,Z1153,Z1153⟩,⟨(R u120 Z2073 120),(R (R Z6825 u46 46) u110 110),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z466 u14 14),(R (R Z4462 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1364,Z5806,Z1364,Z1364⟩,⟨Z2264,Z7218,Z2264,Z2264⟩,(R Z3183 u46 46)⟩,⟨⟨(R u78 Z692 78),Z4670,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u79 Z1593 79),Z6242,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2503 u110 110),(R (R Z7535 u46 46) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R (R Z5346 u32 32) u96 96),Z967,Z967⟩,⟨(R u117 Z1907 117),Z6606,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7826 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z310,(R (R Z4320 u32 32) u96 96),Z310,Z310⟩,⟨(R Z1203 u32 32),(R (R Z5592 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2131,(R (R Z6928 u46 46) u110 110),Z2131,Z2131⟩,(R u57 Z3011 57)⟩,⟨⟨(R u79 Z531 79),Z4506,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨(R Z2316 u46 46),(R (R Z7274 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3261 u119 119)⟩,⟨⟨(R u79 Z740 79),(R Z5101 u86 86),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1706,Z6322,Z1706,Z1706⟩,⟨Z2582,Z7588,Z2582,Z2582⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z5407,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1974 u110 110),(R (R Z6660 u46 46) u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u120 Z2904 120)⟩,⟨⟨(R u4 Z351 4),Z4386,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u110 110),(R (R Z7027 u46 46) u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u68 Z577 68),Z4586,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z6062,Z1470,Z1470⟩,⟨Z2428,Z7368,Z2428,Z2428⟩,Z3353⟩,⟨⟨Z758,(R Z5164 u86 86),Z758,Z758⟩,⟨Z1761,Z6370,Z1761,Z1761⟩,⟨(R Z2662 u119 119),(R (R Z7674 u46 46) u110 110),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4137 u32 32) u86 86) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z5472,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z6710 u64 64),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4434 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,Z5666,Z1320,Z1320⟩,⟨Z2220,Z7138,Z2220,Z2220⟩,(R u124 Z3102 124)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4624,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1505,(R (R Z6154 u46 46) u110 110),Z1505,Z1505⟩,⟨Z2454,(R (R Z7483 u46 46) u110 110),Z2454,Z2454⟩,Z3415⟩,⟨⟨(R u65 Z845 65),Z5217,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1803 103),Z6432,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2706 124),(R (R Z7744 u46 46) u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,Z5297,Z938,Z938⟩,⟨(R u68 Z1860 68),Z6546,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R (R Z7791 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z244,(R (R Z4264 u32 32) u96 96),Z244,Z244⟩,⟨Z1158,Z5558,Z1158,Z1158⟩,⟨(R u57 Z2089 57),Z6839,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z479 78),(R (R Z4467 u32 32) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1369,Z5817,Z1369,Z1369⟩,⟨Z2269,Z7229,Z2269,Z2269⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4692,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u79 Z1598 79),Z6270,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7561 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z5362,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R (R Z6614 u46 46) u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4342,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u120 Z1218 120),(R (R Z5608 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2157 u46 46),(R (R Z6967 u46 46) u110 110),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3015 57)⟩,⟨⟨Z543,Z4556,Z543,Z543⟩,⟨(R (R Z1419 u32 32) u60 60),Z6002,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2321,(R (R Z7288 u46 46) u110 110),Z2321,Z2321⟩,(R u124 Z3296 124)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5118 u32 32) u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1729,Z6332,Z1729,Z1729⟩,⟨Z2605,(R (R (R Z7629 u46 46) u64 64) u110 110),Z2605,Z2605⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z5424,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2005 103),(R Z6670 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨(R u68 Z365 68),Z4402,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z5630 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2189,(R Z7052 u64 64),Z2189,Z2189⟩,(R u124 Z3089 124)⟩,⟨⟨(R u68 Z586 68),Z4594,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1475,Z6082,Z1475,Z1475⟩,⟨(R u103 Z2435 103),(R (R Z7407 u46 46) u110 110),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3372⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z5171 u86 86),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1765,(R (R Z6386 u46 46) u110 110),Z1765,Z1765⟩,⟨(R (R Z2691 u56 56) u60 60),Z7688,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4162 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,Z5486,Z1088,Z1088⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6727 u46 46) u110 110),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4440 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,Z5691,Z1329,Z1329⟩,⟨Z2226,(R (R Z7154 u46 46) u110 110),Z2226,Z2226⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z635 78),Z4632,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1532 78),Z6176,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2472,Z7509,Z2472,Z2472⟩,Z3424⟩,⟨⟨Z859,(R (R Z5235 u32 32) u96 96),Z859,Z859⟩,⟨(R u4 Z1822 4),Z6454,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R (R Z7759 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,Z5325,Z948,Z948⟩,⟨Z1865,Z6558,Z1865,Z1865⟩,⟨Z2753,(R Z7802 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z256 78),Z4290,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1166,Z5570,Z1166,Z1166⟩,⟨(R u121 Z2115 121),Z6849,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z503,Z4480,Z503,Z503⟩,⟨Z1375,Z5830,Z1375,Z1375⟩,⟨(R u124 Z2278 124),(R (R Z7244 u46 46) u110 110),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z732 79),Z4731,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7567,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u4 Z982 4),Z5382,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z6630,Z1937,Z1937⟩,⟨(R u120 Z2896 120),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z334,Z4366,Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R Z5612 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z6992,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u4 Z554 4),Z4564,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1430 124),Z6022,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2345 u110 110),(R (R Z7328 u46 46) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5122 u32 32) u86 86) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1743,Z6342,Z1743,Z1743⟩,⟨Z2611,Z7643,Z2611,Z2611⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1018,(R (R Z5435 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u103 Z2012 103),Z6684,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z4422 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R (R Z5636 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2196,(R (R Z7091 u46 46) u110 110),Z2196,Z2196⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z592 68),Z4602,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z6094,Z1487,Z1487⟩,⟨(R u79 Z2440 79),Z7455,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3380⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5186 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1789,Z6406,Z1789,Z1789⟩,⟨(R u124 (R u120 Z2697 120) 124),(R (R Z7719 u46 46) u110 110),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4186 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,(R (R Z5511 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z6744 u46 46) u110 110),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4445 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,Z5781,Z1337,Z1337⟩,⟨Z2236,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2236,Z2236⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z679 78),Z4648,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6206,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2479 u64 64),Z7513,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3430⟩,⟨⟨Z892,(R (R Z5240 u32 32) u96 96),Z892,Z892⟩,⟨(R u4 Z1831 4),Z6474,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z7766,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26081 ok26081)
