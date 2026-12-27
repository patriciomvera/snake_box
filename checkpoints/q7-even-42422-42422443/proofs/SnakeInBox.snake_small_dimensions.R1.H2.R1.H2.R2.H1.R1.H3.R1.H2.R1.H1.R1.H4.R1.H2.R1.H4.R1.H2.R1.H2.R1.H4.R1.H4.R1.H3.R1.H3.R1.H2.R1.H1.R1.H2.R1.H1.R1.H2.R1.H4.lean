import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29717 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 3959791659) (lf 139654889193596) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 1153022669206519822) (lf 14564270279) (lf 14564270279)) (lf 1958125)) (node (node (lf 1155085) (lf 14227767301) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 855760901658624012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 1044917583902130198) (lf 15101206673) (lf 15101206673)) (lf 8389599349)) (node (node (lf 2214797335) (lf 11677859886) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 855774095798157348) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 87967239208992) (lf 66526963769417) (lf 66526963769417)) (lf 14093884496544365527102)) (node (node (lf 2617548835) (lf 1135007169977909302) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 127550328954974) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12986944728738600517712) (lf 972880879913992252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227961))) (node (node (node (lf 873787397950750854) (lf 3359091) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 26941055082509) (lf 1135019264605814860) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 6789095455934860443670) (lf 1663171) (lf 1663171)) (lf 8389500973)) (node (node (lf 1140973581) (lf 17046683653) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409680) (lf 78071970103310) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 792718202986954778) (lf 14430134467) (lf 14430134467)) (lf 8121147447)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 891809489886953520) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1153025969352065062) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17249059040)) (node (node (lf 99517413531813) (lf 8265123232001670463546) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044470) (lf 1153011673955860492) (lf 139650796044470) (lf 139650796044470)) (node (lf 811075) (lf 140750642462788) (lf 811075) (lf 811075)) (lf 3260741))) (node (node (node (lf 204805) (lf 3416479) (lf 204805) (lf 204805)) (node (lf 130304007577741) (lf 9371927891819419615318) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 8560009908611962896406) (lf 114912724082885) (lf 114912724082885)) (lf 1958119)) (node (node (lf 14026940557) (lf 8043618180232095678508) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1044917583902171158) (lf 12282388627) (lf 12282388627)) (node (lf 14564368581) (lf 6789194540624220913696) (lf 14564368581) (lf 14564368581)) (lf 13872496543863466164280)) (node (node (lf 1319053) (lf 8265123228703135580212) (lf 1319053) (lf 1319053)) (node (lf 101717040758936) (lf 140754334187576) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555817045) (lf 8560172052492199690288) (lf 53332555817045) (lf 53332555817045)) (lf 3244301)) (node (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289283) (lf 6124994650483552600078) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777063) (lf 3391829))) (node (node (node (lf 1646745) (lf 94566053412871) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 137999715950628) (lf 34637904994319) (lf 34637904994319)) (node (lf 114362766901390) (lf 1153022669743390742) (lf 114362766901390) (lf 114362766901390)) (lf 974931)) (node (node (lf 1745043) (lf 8265123224305089069100) (lf 1745043) (lf 1745043)) (node (lf 12685090997) (lf 747685505717813280) (lf 12685090997) (lf 12685090997)) (node (lf 135804250415255) (lf 1153024869437767712) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347548)) (node (node (lf 4228079639) (lf 126456051843126) (lf 4228079639) (lf 4228079639)) (node (lf 9224218816401005428890) (lf 107758784069700) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523620447) (lf 855785090444673080) (lf 8523620447) (lf 8523620447)) (lf 3162407)) (node (node (lf 7046832169) (lf 138553095848026) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 7969714093854136991758) (lf 127008023044291) (lf 127008023044291)) (lf 15638257865) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3260777) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 954875279242330188) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 1153029266276384782) (lf 15638012101) (lf 15638012101)) (lf 2056431)) (node (node (lf 9887797121270329483268) (lf 14630469639) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 76972458475532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 6789122479731647971354) (lf 1728595) (lf 1728595)) (lf 8389566517)) (node (node (lf 5972959257) (lf 918829989012013102) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669463) (lf 1044925280483565604) (lf 135802102669463) (lf 135802102669463)) (node (lf 103972048137830297449857048) (lf 140748226543648) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 141304358887615)) (node (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705591) (lf 5682236762817187397644) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944727638820388896) (lf 140750105591868) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359035))) (node (node (node (lf 122887) (lf 3539315) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 8486484175180238897236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 693636812161368086) (lf 14698504331) (lf 14698504331)) (lf 1941677)) (node (node (lf 2214731789) (lf 1008922871206674439) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 720658410395402262) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 828747000140202010) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798679)) (node (node (lf 12550627475) (lf 139650057355316) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136281) (lf 1044931877553332272) (lf 66524279136281) (lf 66524279136281)) (node (lf 52233044189211) (lf 7674674293757002055728) (lf 52233044189211) (lf 52233044189211)) (lf 3293443)) (node (node (lf 810742502202319010) (lf 116561923440716) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 4765294659) (lf 792710506405560332) (lf 4765294659) (lf 4765294659)) (node (lf 16443580581) (lf 114355518275664) (lf 16443580581) (lf 16443580581)) (lf 3211591))) (node (node (node (lf 335897) (lf 3539325) (lf 335897) (lf 335897)) (node (lf 130304812884109) (lf 1144031961552912470) (lf 130304812884109) (lf 130304812884109)) (node (lf 936861435992506508) (lf 747680007824130070) (lf 936861435992506508) (lf 936861435992506508)) (lf 1958063)) (node (node (lf 7674638256168252850316) (lf 119858310889516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 747682207182929946) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7969786161343779700768) (lf 1761367) (lf 1761367)) (lf 13872496542763149099064)) (node (node (lf 103364831690892) (lf 1008905280094470196) (lf 103364831690892) (lf 103364831690892)) (node (lf 94905178124558541550665770) (lf 936852083230507068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 936845485825196080) (lf 68725718605909) (lf 68725718605909)) (lf 3326231)) (node (node (lf 8486322021408760414342) (lf 139652204838996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295834821) (lf 675618015605342222) (lf 14295834821) (lf 14295834821)) (lf 1108016365787996358) (lf 3408215))) (node (node (node (lf 1812045835) (lf 12080021509) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155307) (lf 138001460781118) (lf 105015240155307) (lf 105015240155307)) (node (lf 130855441318030) (lf 855766398881218582) (lf 130855441318030) (lf 130855441318030)) (lf 679987)) (node (node (lf 116560313385106) (lf 98967723868206) (lf 116560313385106) (lf 116560313385106)) (node (lf 9002857885867424759972) (lf 882793494539173920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 7674728328156437577760) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852565098911132447113276)) (node (node (lf 6375858203) (lf 139650191573046) (lf 6375858203) (lf 6375858203)) (node (lf 68723570860085) (lf 108858295681094) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523604055) (lf 972878680890736696) (lf 8523604055) (lf 8523604055)) (lf 3326247)) (node (node (lf 12416524455) (lf 15033368672) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1153009475066789902) (lf 4899528773) (lf 4899528773)) (lf 893027) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 981896876469731404) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1153040261392826382) (lf 1663051) (lf 1663051)) (lf 2056363)) (node (node (lf 13758505101) (lf 15436144742) (lf 13758505101) (lf 13758505101)) (node (lf 62125695688721) (lf 693632414584619022) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151171) (lf 7969714100451206758426) (lf 5839151171) (lf 5839151171)) (lf 16980549813)) (node (node (lf 12416393367) (lf 819754095744565300) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322647) (lf 882796793074057254) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 1153025969217847332) (lf 123709622509769) (lf 123709622509769)) (lf 1153061709118619838)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 6493929530858903093260) (lf 4228309039) (lf 4228309039)) (node (lf 141302345375905) (lf 972881979425620030) (lf 141302345375905) (lf 141302345375905)) (lf 3506491))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 103915728511147) (lf 9298167936022699835476) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 6493974572352735019030) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 5436088337) (lf 138546787581957) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 828744801452490774) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400632900) (lf 855768597904474138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783959)) (node (node (lf 14698373275) (lf 918833287546896436) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 882806688678707256) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357895706) (lf 1153022671488221232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178761)) (node (node (lf 88859811084653856798556166) (lf 126457528238156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 855760901323079692) (lf 14161600707) (lf 14161600707)) (node (lf 129757942939812) (lf 140751984623704) (lf 129757942939812) (lf 129757942939812)) (lf 3342663))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1144034160576168026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415751) (lf 7674638250666331865110) (lf 14027415751) (lf 14027415751)) (lf 13577312605488510992432)) (node (node (lf 1466515) (lf 11543707692) (lf 1466515) (lf 1466515)) (node (lf 11363716799950966136882) (lf 855768598240018458) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48934106488855) (lf 1153018272367902752) (lf 48934106488855) (lf 48934106488855)) (lf 1007675)) (node (node (lf 6375612443) (lf 1144013269855240244) (lf 6375612443) (lf 6375612443)) (node (lf 94905178124557991190806554) (lf 1044938474623098940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 972874282844225584) (lf 68725987057741) (lf 68725987057741)) (lf 3244321)) (node (node (lf 2751782949) (lf 14362214486) (lf 2751782949) (lf 2751782949)) (node (lf 56630687883331) (lf 5903651735997144842254) (lf 56630687883331) (lf 56630687883331)) (lf 1908841) (lf 3178841))) (node (node (node (lf 11476770955) (lf 963870384875814966) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 675616916563476492) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 891795195900248086) (lf 62127843418129) (lf 62127843418129)) (lf 2007251)) (node (node (lf 118209782161559) (lf 819750797746552878) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930775) (lf 87967574769696) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108003719927611542) (lf 7969930276531855818784) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513900345131196)) (node (node (lf 6375858191) (lf 9298113876334496874550) (lf 6375858191) (lf 6375858191)) (node (lf 103916399665325) (lf 118753900331096) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051105) (lf 140749837156408) (lf 53332690051105) (lf 53332690051105)) (lf 3211569)) (node (node (lf 15637749925) (lf 15436021862) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 7010555459613533536270) (lf 5436416069) (lf 5436416069)) (lf 909411) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 8486511192379956658252) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 140747018584078) (lf 1679563) (lf 1679563)) (lf 8389533805)) (node (node (lf 11745239183) (lf 1106040) (lf 11745239183) (lf 11745239183)) (node (lf 97318524526761) (lf 792711606386950158) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 1153009475872096282) (lf 14698586323) (lf 14698586323)) (lf 2023543)) (node (node (lf 1777817) (lf 116560312827956) (lf 1777817) (lf 1777817)) (node (lf 9076653869361651925142) (lf 1044926379995193382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638600) (lf 7010591501604692099110) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304291885280)) (node (node (lf 95119098552483) (lf 139650460008506) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866551) (lf 6493974566855176880140) (lf 140200551866551) (lf 140200551866551)) (node (lf 140752589553824) (lf 140750239809598) (lf 140752589553824) (lf 140752589553824)) (lf 3547567))) (node (node (node (lf 139271) (lf 3187075) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 1135023662652391508) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 7674566193072293806102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735143)) (node (node (lf 11879456911) (lf 98967589650476) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 972859989528608790) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 140747823874074) (lf 119311307530437) (lf 119311307530437)) (lf 16577650871)) (node (node (lf 12684894363) (lf 954862085102796852) (lf 12684894363) (lf 12684894363)) (node (lf 833265998702641304) (lf 101163324899384) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 137453652033690) (lf 1153025970023153712) (lf 137453652033690) (lf 137453652033690)) (lf 3293449)) (node (node (lf 100616656707747) (lf 139651667968076) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926090784102505085681668) (lf 140746884349964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 140753058463836) (lf 57731273252903) (lf 57731273252903)) (lf 3244369))) (node (node (node (lf 1253521) (lf 11543830572) (lf 1253521) (lf 1253521)) (node (lf 26941189349415) (lf 1144052852273938552) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040730767) (lf 7674674279463350894614) (lf 16040730767) (lf 16040730767)) (lf 958563)) (node (node (lf 14161207443) (lf 9298077842039919706156) (lf 14161207443) (lf 14161207443)) (node (lf 12416622771) (lf 84669039886362) (lf 12416622771) (lf 12416622771)) (node (lf 103367511405016791359471638) (lf 8560118000500578123808) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056379)) (node (node (lf 4228128783) (lf 116560447045686) (lf 4228128783) (lf 4228128783)) (node (lf 105015911276699) (lf 140750239850558) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 140749300285488) (lf 69825498701915) (lf 69825498701915)) (lf 3178789)) (node (node (lf 3288670245) (lf 123159932829786) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504451858438) (lf 1153006176531857422) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 66527500754985) (lf 3293529))) (node (node (node (lf 13624270987) (lf 12483354682) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 747674510601535500) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 8560262110191096102934) (lf 14027432137) (lf 14027432137)) (lf 2023603)) (node (node (lf 7896026202252887867526) (lf 117659421818926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 747687704741068836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1153035864554209312) (lf 66526963769431) (lf 66526963769431)) (lf 2089087)) (node (node (lf 1297089471455625232) (lf 9298140897932261146678) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091067) (lf 140751984681048) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800657) (lf 7969930291925018607676) (lf 53332555800657) (lf 53332555800657)) (lf 3359031)) (node (node (lf 8560118009301034123428) (lf 16912449648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 792711606051405838) (lf 7047094345) (lf 7047094345)) (lf 811083) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 8043735291414593568844) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 1153024868229808142) (lf 15638012103) (lf 15638012103)) (lf 2056429)) (node (node (lf 9887652990688889487364) (lf 14228185172) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 882782499422896140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 140747555454998) (lf 123709085556937) (lf 123709085556937)) (lf 8121131093)) (node (node (lf 3825410071) (lf 11677925422) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 891802892817186852) (lf 105015777091735) (lf 105015777091735)) (node (lf 103971162662587912732344344) (lf 1044923081460252704) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 115457101795695841518534718)) (node (node (lf 2886000675) (lf 1135007169977974838) (lf 2886000675) (lf 2886000675)) (node (lf 1564735) (lf 17181925470) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 1153040264479834172) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277113))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 1144026463994773580) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794251) (lf 7010456384819777716246) (lf 1794251) (lf 1794251)) (lf 7315497005)) (node (node (lf 2214731791) (lf 17046683655) (lf 2214731791) (lf 2214731791)) (node (lf 97318457376912) (lf 1044913185855660046) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 792718203121172506) (lf 14430134419) (lf 14430134419)) (lf 8523800679)) (node (node (lf 6107127827) (lf 12080513076) (lf 6107127827) (lf 6107127827)) (node (lf 31339772813337) (lf 972874283179769904) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627771322520) (lf 8560181054193896308774) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 17249042656)) (node (node (lf 11611218085) (lf 981886980865081402) (lf 11611218085) (lf 11611218085)) (node (lf 139650796044462) (lf 6789194529629104635916) (lf 139650796044462) (lf 139650796044462)) (node (lf 811043) (lf 140750776680518) (lf 811043) (lf 811043)) (lf 3293509))) (node (node (node (lf 204817) (lf 3441021) (lf 204817) (lf 204817)) (node (lf 103915460010125) (lf 9298167937122211463254) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1153009475603660822) (lf 130306155323589) (lf 130306155323589)) (lf 16040911023)) (node (node (lf 11879587985) (lf 112161729380396) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 140754333909014) (lf 12550824099) (lf 12550824099)) (node (lf 16443449557) (lf 7010555469509138186272) (lf 16443449557) (lf 16443449557)) (lf 13872496543863466033208)) (node (node (lf 1548449) (lf 981883682330198068) (lf 1548449) (lf 1548449)) (node (lf 101716906541208) (lf 855787289937690684) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555817037) (lf 1153029268558086192) (lf 53332555817037) (lf 53332555817037)) (lf 3260685)) (node (node (lf 127005875364007) (lf 14227996756) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758931139) (lf 6493929531958414721038) (lf 13758931139) (lf 13758931139)) (lf 128108608413863) (lf 3424597))) (node (node (node (lf 1646761) (lf 1144008871808172039) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 138000521257008) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074081079438) (lf 846759199626461206) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 974899)) (node (node (lf 1482905) (lf 9298140892434703007788) (lf 1482905) (lf 1482905)) (node (lf 12416622757) (lf 792721501991600160) (lf 12416622757) (lf 12416622757)) (node (lf 118211661586583) (lf 7969849211738563002400) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675347516)) (node (node (lf 6375563287) (lf 12214730806) (lf 6375563287) (lf 6375563287)) (node (lf 9224227823600260169882) (lf 1044942872669610052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1153025970560024632) (lf 69825364451415) (lf 69825364451415)) (lf 3211559)) (node (node (lf 7046897705) (lf 139652607492186) (lf 7046897705) (lf 7046897705)) (node (lf 15503909063) (lf 720654011879129102) (lf 15503909063) (lf 15503909063)) (lf 15638257833) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 9298113888429124780108) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 1153030365788028942) (lf 14564335817) (lf 14564335817)) (lf 1958091)) (node (node (lf 11610988683) (lf 14630838362) (lf 11610988683) (lf 11610988683)) (node (lf 1450033) (lf 1044912086344032268) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 7010483408616565243930) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 5973155865) (lf 963865985285799982) (lf 5973155865) (lf 5973155865)) (node (lf 105015642841239) (lf 792724800526483494) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 1153049058693939232) (lf 123709622509781) (lf 123709622509781)) (lf 140204310388927)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (node (lf 4228341807) (lf 5903597691702104670220) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441489) (lf 1153049060572987452) (lf 141302345441489) (lf 141302345441489)) (lf 3391803))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 981901274516242516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 693636812295585814) (lf 1679437) (lf 1679437)) (lf 16980484301)) (node (node (lf 3288473613) (lf 1008923970718318599) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 738672808904917014) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1153022670011826202) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 14698111123) (lf 8043699249423435006004) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119913) (lf 140754334122032) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232909905947) (lf 7969822198936891752496) (lf 52232909905947) (lf 52232909905947)) (lf 3416479)) (node (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 792710506539778060) (lf 13356277955) (lf 13356277955)) (node (lf 15637979301) (lf 140751447752784) (lf 15637979301) (lf 15637979301)) (lf 3227975))) (node (node (node (lf 598041) (lf 3359103) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 1144031961552978006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697804) (lf 6789194535126662774806) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 62129856913457)) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286643) (lf 792718203456716826) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 792721501521838112) (lf 48934106587207) (lf 48934106587207)) (lf 1024123)) (node (node (lf 2214813719) (lf 1035926877858742324) (lf 2214813719) (lf 2214813719)) (node (lf 94905178124558541550665754) (lf 972880880249536572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 8560226095687728234544) (lf 68725718605901) (lf 68725718605901)) (lf 3359007)) (node (node (lf 8486322024707362447494) (lf 119861129461846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14295867589) (lf 675618015739559950) (lf 14295867589) (lf 14295867589)) (lf 1108016365787996326) (lf 3424599))) (node (node (node (lf 1812062219) (lf 12080701492) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 138003205611608) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1153025968278323222) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 100067235512366) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 891800693793931296) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 882793494203629600) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304224719037)) (node (node (lf 4228046863) (lf 918834387595395126) (lf 4228046863) (lf 4228046863)) (node (lf 68723570860077) (lf 140750776721478) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1153040264211398712) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 15637749927) (lf 138553498501216) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1153011674090078222) (lf 5436416071) (lf 5436416071)) (lf 1007725) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 981896877006602316) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 78071634558990) (lf 6107537483) (lf 6107537483)) (lf 1663147)) (node (node (lf 13758734477) (lf 917511) (lf 13758734477) (lf 13758734477)) (node (lf 62125695672361) (lf 720654012348891150) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 720660608948895770) (lf 6107586627) (lf 6107586627)) (lf 2007253)) (node (node (lf 14563877015) (lf 102266661453876) (lf 14563877015) (lf 14563877015)) (node (lf 135801968320663) (lf 891803992328814630) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 6789194543922755797030) (lf 123709622509721) (lf 123709622509721)) (lf 1153061709118554302)) (node (node (lf 88253503491431971867082756) (lf 12483166266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 675616916227932172) (lf 8523341879) (lf 8523341879)) (node (lf 140752589619408) (lf 1153040264614051902) (lf 140752589619408) (lf 140752589619408)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 9298194957620464107604) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 6789122477532624715798) (lf 51132727140365) (lf 51132727140365)) (lf 7584211047)) (node (node (lf 5436219409) (lf 138546787581959) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 846759199962005526) (lf 3959840787) (lf 3959840787)) (node (lf 12544308438262711230546) (lf 936833391197290522) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 17114783927)) (node (node (lf 981886983751221386) (lf 9298077846437966217268) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511308765289750265880) (lf 891813887933464632) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 846773493143404592) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211529)) (node (node (lf 88859811120682653817520134) (lf 13691125836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 1153025967607234572) (lf 14161633475) (lf 14161633475)) (node (lf 134155989450916) (lf 140751984640088) (lf 134155989450916) (lf 134155989450916)) (lf 3457357))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 1135026961187274842) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415695) (lf 792716003963699222) (lf 14027415695) (lf 14027415695)) (lf 13577312605488510795824)) (node (node (lf 1728659) (lf 138550008840236) (lf 1728659) (lf 1728659)) (node (lf 11363716797751741530148) (lf 882790196004290586) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232641372183) (lf 7674674284960909033504) (lf 52232641372183) (lf 52232641372183)) (lf 2072827)) (node (node (lf 2214780943) (lf 102266795671606) (lf 2214780943) (lf 2214780943)) (node (lf 105016045559987) (lf 140754334220348) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718556749) (lf 1153040263674527792) (lf 68725718556749) (lf 68725718556749)) (lf 3277089)) (node (node (lf 3288670247) (lf 14362280022) (lf 3288670247) (lf 3288670247)) (node (lf 12027664485213765386246) (lf 6493947546356924235790) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 66528037642343) (lf 3211609))) (node (node (node (lf 13624254603) (lf 100064618741814) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 693631315072991244) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632368042000) (lf 936831192174034966) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007219)) (node (node (lf 118209782145171) (lf 102266258800686) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 1044923081460310048) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 936836689597956128) (lf 1777753) (lf 1777753)) (lf 1153060609606975676)) (node (node (lf 10551960982613844475918) (lf 963870383869182006) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12685107381) (lf 118755510943832) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 1153025970828460092) (lf 53332690018385) (lf 53332690018385)) (lf 3244337)) (node (node (lf 12416589993) (lf 138553901154406) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 7674638246268285353998) (lf 5973286981) (lf 5973286981)) (lf 1007727) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1008918474234003532) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 1153049057485979662) (lf 13758980291) (lf 13758980291)) (lf 7584194637)) (node (node (lf 11745222795) (lf 16912449541) (lf 11745222795) (lf 11745222795)) (node (lf 97318524526737) (lf 828740403405979662) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916739) (lf 6789194537325686030362) (lf 14295916739) (lf 14295916739)) (lf 8523817079)) (node (node (lf 12416458905) (lf 117659824472116) (lf 12416458905) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 140754334040102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265118743802991411352) (lf 8560118003799113007142) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 17249059068)) (node (node (lf 99517413499043) (lf 9298077849736501100602) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866543) (lf 7674566187574735667212) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214162190496) (lf 1153049060707205182) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3178821))) (node (node (node (lf 204807) (lf 3219847) (lf 204807) (lf 204807)) (node (lf 97318390243469) (lf 981902374027870294) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 7969714098252183502870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449927727)) (node (node (lf 14026940559) (lf 8043591158634331406380) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 82470016614422) (lf 12148170899) (lf 12148170899)) (node (lf 14564368595) (lf 1044919782925385754) (lf 14564368595) (lf 14564368595)) (lf 66528305946681)) (node (node (lf 1269901) (lf 9371900851529957670964) (lf 1269901) (lf 1269901)) (node (lf 101717040857256) (lf 101161714303032) (lf 101717040857256) (lf 101717040857256)) (node (lf 137453651968154) (lf 7674728336952530599984) (lf 137453651968154) (lf 137453651968154)) (lf 3326217)) (node (node (lf 127005875314855) (lf 117661971955796) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953832472922519257092) (lf 1153049057351761932) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 140753058463838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260753))) (node (node (node (lf 1384593) (lf 918828887084204039) (lf 1384593) (lf 1384593)) (node (lf 26941189349391) (lf 137998105337868) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 828744800982728726) (lf 13624729743) (lf 13624729743)) (lf 958547)) (node (node (lf 12013756563) (lf 8043735273822407524396) (lf 12013756563) (lf 12013756563)) (node (lf 12685058227) (lf 1044919782925426714) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038389123694614) (lf 7674692299359418548256) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072701)) (node (node (lf 6375612431) (lf 117659958689846) (lf 6375612431) (lf 6375612431)) (node (lf 9224227824150620029098) (lf 140754334236734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338139) (lf 1153049059767681072) (lf 6510338139) (lf 6510338139)) (lf 3195173)) (node (node (lf 3825541157) (lf 126458467762266) (lf 3825541157) (lf 3825541157)) (node (lf 14430052551) (lf 6493974567954688507918) (lf 14430052551) (lf 14430052551)) (lf 66528037642313) (lf 3359067))) (node (node (node (lf 11476885643) (lf 13690830853) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904783) (lf 792710506875322380) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206733) (lf 1153040261929697302) (lf 15101206733) (lf 15101206733)) (lf 2056403)) (node (node (lf 963870386017198214) (lf 119858445107246) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091763) (lf 792723701014855716) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 972865486616985632) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902529118)) (node (node (lf 15100813465) (lf 9298167919530025418806) (lf 15100813465) (lf 15100813465)) (node (lf 12685058221) (lf 6644547676) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800609) (lf 936852082760745020) (lf 53332555800609) (lf 53332555800609)) (lf 3408183)) (node (node (lf 1400875) (lf 17046683760) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1153018271159943182) (lf 7047159881) (lf 7047159881)) (lf 811051) (lf 3359079))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 3959775243) (lf 8265096220299510841420) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 855762000834707470) (lf 14027399365) (lf 14027399365)) (lf 1941707)) (node (node (lf 9887797105876965343236) (lf 14362402902) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 891789698677653516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 1153049058022850582) (lf 123709085556881) (lf 123709085556881)) (lf 8121131061)) (node (node (lf 5972893719) (lf 138550143057966) (lf 5972893719) (lf 5972893719)) (node (lf 135802505339063) (lf 972867686110003236) (lf 135802505339063) (lf 135802505339063)) (node (lf 103972048106303450790821912) (lf 140748226527264) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 141304358953199)) (node (node (lf 11208532131) (lf 1144014369366933558) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148527) (lf 140753058463843) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600452128) (lf 103360401997884) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309881))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 1135019264605880396) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 7674539171474529533974) (lf 1663115) (lf 1663115)) (lf 2072813)) (node (node (lf 3288473615) (lf 17046757502) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 140754333843470) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569923) (lf 1153018271965249562) (lf 14698569923) (lf 14698569923)) (lf 8523800663)) (node (node (lf 6107127819) (lf 12080578612) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136309) (lf 96763667775536) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 1044926379995152422) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 12148088997) (lf 9298140900131284402234) (lf 12148088997) (lf 12148088997)) (node (lf 139650796011694) (lf 7231916387398939181068) (lf 139650796011694) (lf 139650796011694)) (node (lf 15906709701) (lf 972891874896052304) (lf 15906709701) (lf 15906709701)) (lf 3342661))) (node (node (node (lf 335889) (lf 3473789) (lf 335889) (lf 335889)) (node (lf 130304812884133) (lf 1035945569556414550) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 738672808569372694) (lf 114912724033677) (lf 114912724033677)) (lf 2089199)) (node (node (lf 14027071633) (lf 116559775957036) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 720660609418657818) (lf 12550824083) (lf 12550824083)) (node (lf 16443416773) (lf 7231916398394055458848) (lf 16443416773) (lf 16443416773)) (lf 113643491687329514818043960)) (node (node (lf 12684894349) (lf 9298140896832749518900) (lf 12684894349) (lf 12684894349)) (node (lf 1531963) (lf 882808887701962812) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 1153030368069730352) (lf 68725987057755) (lf 68725987057755)) (lf 3293453)) (node (node (lf 6715398561535624495238) (lf 14228062292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14295802051) (lf 6789077437138304417806) (lf 14295802051) (lf 14295802051)) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 900812294652559494) (lf 11678048302) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 91277957943850287122169894) (lf 138001058127928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855844003982) (lf 1153024868766679062) (lf 130855844003982) (lf 130855844003982)) (lf 811091)) (node (node (lf 1745049) (lf 9298167914032467279916) (lf 1745049) (lf 1745049)) (node (lf 16443187381) (lf 828750299010629664) (lf 16443187381) (lf 16443187381)) (node (lf 135804116066455) (lf 855771896439357472) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675216444)) (node (node (lf 4228079631) (lf 12214796342) (lf 4228079631) (lf 4228079631)) (node (lf 1548349) (lf 140750642503748) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 7969930289725995352120) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 11342766245) (lf 126458870415456) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 720654012013346830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108541313192) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 8265123241897275113548) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 972855591012335630) (lf 15638077641) (lf 15638077641)) (lf 1958059)) (node (node (lf 13758472331) (lf 15033171975) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688749) (lf 140746884407308) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 7231844337501482516506) (lf 6107603027) (lf 6107603027)) (lf 2072821)) (node (node (lf 1253527) (lf 981880383795314734) (lf 1253527) (lf 1253527)) (node (lf 100617327796375) (lf 828753597545512998) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764553) (lf 1153018272636338212) (lf 119311441764553) (lf 119311441764553)) (lf 1153061709118619886)) (node (node (lf 12013854883) (lf 119859250413626) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705583) (lf 6493893502061884063756) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1153035866567475262) (lf 123709622460577) (lf 123709622460577)) (lf 3440955))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 9298140914424935563348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 8559982887014198624278) (lf 44535388921869) (lf 44535388921869)) (lf 16980484269)) (node (node (lf 5435957261) (lf 123153356161031) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 747680008159674390) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076883) (lf 1153024869035114522) (lf 51133264076883) (lf 51133264076883)) (lf 7986667575)) (node (node (lf 12550627467) (lf 8265060178308352278580) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119897) (lf 846777891659677752) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961290) (lf 828759094768107568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3514795)) (node (node (lf 56628540203047) (lf 119860458373196) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1153018271025725452) (lf 13624713411) (lf 13624713411)) (node (lf 134156258181316) (lf 140751447769168) (lf 134156258181316) (lf 134156258181316)) (lf 3260743))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 8486511200076538052698) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 7010555464011580047382) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 62129454063665)) (node (node (lf 1237139) (lf 126455380754476) (lf 1237139) (lf 1237139)) (node (lf 33538930286629) (lf 828747000475746330) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 792721501656055840) (lf 52232775721031) (lf 52232775721031)) (lf 1040507)) (node (node (lf 2214813711) (lf 9371981916323250487348) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124558541550600218) (lf 103360737542204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767885) (lf 1153035865627951152) (lf 53332555767885) (lf 53332555767885)) (lf 3178785)) (node (node (lf 8486322024707295297670) (lf 123159664394326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284611965122) (lf 8559964868217642598414) (lf 954875284611965122) (lf 954875284611965122)) (lf 1108013067185733798) (lf 3473751))) (node (node (node (lf 9597722763) (lf 1144013269854748677) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 138004279394403) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 882787996645490710) (lf 62127843418185) (lf 62127843418185)) (lf 2023669)) (node (node (lf 5838921751) (lf 7527091332868290822190) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 972865487086747680) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 8560172043696106668064) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224653501)) (node (node (lf 6375530511) (lf 9298077847537477845046) (lf 6375530511) (lf 6375530511)) (node (lf 68723570810925) (lf 140754334302278) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051161) (lf 101161378742328) (lf 53332690051161) (lf 53332690051161)) (lf 3359023)) (node (node (lf 11879653541) (lf 139653010145376) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1153012773601722382) (lf 5973286983) (lf 5973286983)) (lf 893003) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 9298140910026889052236) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 140747018567694) (lf 6107521091) (lf 6107521091)) (lf 1126030764565676202)) (node (node (lf 918828891648401546) (lf 1106032) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695672337) (lf 738668410858405902) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 720660609083113498) (lf 6107586579) (lf 6107586579)) (lf 2007221)) (node (node (lf 1319065) (lf 8043618184630142189620) (lf 1319065) (lf 1319065)) (node (lf 7010591510958326464662) (lf 972868785621631014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 8560081975002093977638) (lf 123709622493385) (lf 123709622493385)) (lf 1148555360443678910)) (node (node (lf 10773096719422698307588) (lf 12483231802) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8523341871) (lf 6493947545257412608012) (lf 8523341871) (lf 8523341871)) (node (lf 123709555343520) (lf 104459913625662) (lf 123709555343520) (lf 123709555343520)) (lf 3277117))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 1135023662652325972) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458639373) (lf 7010483406417541988374) (lf 51132458639373) (lf 51132458639373)) (lf 8523751535)) (node (node (lf 9731956877) (lf 139646433427463) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 882787996981035030) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879364) (lf 1153035864151556122) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577781975)) (node (node (lf 1319067) (lf 9371864822732938641460) (lf 1319067) (lf 1319067)) (node (lf 101717107974313) (lf 972878681226281016) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825607806998102042) (lf 1153024870511509552) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227913)) (node (node (lf 88859811120685952352403462) (lf 13691191372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 945866985711370435) (lf 1153029266142167052) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 134156257886372) (lf 1153049062452035672) (lf 134156257886372) (lf 134156257886372)) (lf 3178833))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 9298194964217533874272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730823) (lf 792716004097916950) (lf 16040730823) (lf 16040730823)) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950764785700) (lf 972862188551864346) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151174) (lf 7969822190140798730272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089211)) (node (node (lf 4228128791) (lf 837769594302578742) (lf 4228128791) (lf 4228128791)) (node (lf 105016045559963) (lf 891817186468347966) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669900) (lf 96763332231216) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3293473)) (node (node (lf 3825541159) (lf 138552827412566) (lf 3825541159) (lf 3825541159)) (node (lf 12027736542807803314182) (lf 7010456380421731205134) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129454243913) (lf 3227993))) (node (node (node (lf 10403045515) (lf 12482723845) (lf 10403045515) (lf 10403045515)) (node (lf 131404458762415) (lf 720652912837263372) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226405969936) (lf 972859989058846742) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056439)) (node (node (lf 819738705199775878) (lf 112161863598126) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 30239992635415) (lf 140748226584608) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 936836689732173856) (lf 53332287348821) (lf 53332287348821)) (lf 1153060609606910140)) (node (node (lf 1318945) (lf 981884781841825846) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 118753900347480) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018337) (lf 1153029269363392572) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 15637815465) (lf 139653412798566) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 7969786151448175050766) (lf 7047028805) (lf 7047028805)) (lf 909387) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 9298167931624653324364) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 5903651740395191353366) (lf 14698520779) (lf 14698520779)) (lf 7584194605)) (node (node (lf 783705509597364358) (lf 16912449543) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 797232803100295312) (lf 846754801915494414) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916691) (lf 7231916395095520575514) (lf 14295916691) (lf 14295916691)) (lf 8121147495)) (node (node (lf 14563942553) (lf 119858847760436) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651826838) (lf 828759095103651888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638552) (lf 1153022670817132582) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 141304291885280)) (node (node (lf 11611185315) (lf 954865383100809274) (lf 11611185315) (lf 11611185315)) (node (lf 140200551833775) (lf 720652912501719052) (lf 140200551833775) (lf 140200551833775)) (node (lf 1153045214162190496) (lf 1153035866970128452) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195205))) (node (node (node (lf 335879) (lf 3375485) (lf 335879) (lf 335879)) (node (lf 130304007577765) (lf 981902374564741206) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 720658409925640214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735087)) (node (node (lf 10805715085) (lf 100067101294636) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 82470016630806) (lf 12550856883) (lf 12550856883)) (node (lf 14295916741) (lf 140747823890458) (lf 14295916741) (lf 14295916741)) (lf 66527500640313)) (node (node (lf 1548443) (lf 963869283820683316) (lf 1548443) (lf 1548443)) (node (lf 101717040857240) (lf 1044936275599843384) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126020317460381850) (lf 882802290162434096) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178765)) (node (node (lf 100617059360931) (lf 119860995244116) (lf 100617059360931) (lf 100617059360931)) (node (lf 11953868501719538221060) (lf 5682272792713718054926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 108203214782563847118798886) (lf 3342673))) (node (node (node (lf 1646737) (lf 1035922479140667399) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 137998239555598) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040648847) (lf 828744801116946454) (lf 16040648847) (lf 16040648847)) (lf 958515)) (node (node (lf 14161240211) (lf 8265096202707324796972) (lf 14161240211) (lf 14161240211)) (node (lf 12148170917) (lf 140747823931418) (lf 12148170917) (lf 12148170917)) (node (lf 119311441748119) (lf 7969840204539308245024) (lf 119311441748119) (lf 119311441748119)) (lf 68727329235005)) (node (node (lf 6375858209) (lf 119858981978166) (lf 6375858209) (lf 6375858209)) (node (lf 9224227824150620029082) (lf 891820485003231300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 1153024871048380472) (lf 69825498701911) (lf 69825498701911)) (lf 3227941)) (node (node (lf 7046766629) (lf 14630649946) (lf 7046766629) (lf 7046766629)) (node (lf 14430036163) (lf 6789122473134578204686) (lf 14430036163) (lf 14430036163)) (lf 13282160193960348811304) (lf 3391835))) (node (node (node (lf 13624369291) (lf 13690830855) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 828739303894351884) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 82469681070102) (lf 14027432081) (lf 14027432081)) (lf 1728691)) (node (node (lf 963870385950048390) (lf 123156980039726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957927) (lf 828752498033885220) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 972865486751203360) (lf 66526426865737) (lf 66526426865737)) (lf 14093884496544902529086)) (node (node (lf 15100813457) (lf 1035927977370370102) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 127550328954972) (lf 16980091061) (lf 16980091061)) (node (lf 53332555735073) (lf 1153035866433257532) (lf 53332555735073) (lf 53332555735073)) (lf 3424567)) (node (node (lf 3154485291) (lf 16912449656) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 828740402936217614) (lf 13490512069) (lf 13490512069)) (lf 614443) (lf 3408231))))) (node (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 954875278705459276) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1153025967741452302) (lf 14564270277) (lf 14564270277)) (lf 1941675)) (node (node (lf 9887797121270128132100) (lf 14630469637) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715618958) (lf 972854491970469900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229187940496) (lf 6493974574551758274586) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8389566549)) (node (node (lf 3825475609) (lf 139649654702126) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 90166598025252) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 1044923081460269088) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 141304358953151)) (node (node (lf 11476967587) (lf 112162668904506) (lf 11476967587) (lf 11476967587)) (node (lf 4228341815) (lf 140754334580840) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738332016672) (lf 140750105575484) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3326265))) (node (node (node (lf 565253) (lf 3473779) (lf 565253) (lf 565253)) (node (lf 59926403915789) (lf 8265123246295321624660) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698504387) (lf 7969687076654419230742) (lf 14698504387) (lf 14698504387)) (lf 1941709)) (node (node (lf 5435957263) (lf 112157702848519) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 693636812631130134) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 828747000005984282) (lf 14698569875) (lf 14698569875)) (lf 8523800631)) (node (node (lf 6107389979) (lf 138550545711156) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136297) (lf 96763667791920) (lf 66524279136297) (lf 66524279136297)) (node (lf 52233044189259) (lf 7231952435987167510576) (lf 52233044189259) (lf 52233044189259)) (lf 3195139)) (node (node (lf 12148121765) (lf 1135009369001164858) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 7674638245168773726220) (lf 1597507) (lf 1597507)) (node (lf 15906709669) (lf 972891875030270032) (lf 15906709669) (lf 15906709669)) (lf 3162439))) (node (node (node (lf 598033) (lf 3506557) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 1135024762163953750) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697860) (lf 7010510428015306260502) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 17114718383)) (node (node (lf 14027202705) (lf 117659287601196) (lf 14027202705) (lf 14027202705)) (node (lf 6863008549520194945170) (lf 738675007928172570) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098997070630109380) (lf 7674638256163890004000) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13872496543862660726840)) (node (node (lf 1548429) (lf 9371927873127721943092) (lf 1548429) (lf 1548429)) (node (lf 34638710399003) (lf 891816086956720188) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398294605) (lf 936845485690978352) (lf 51133398294605) (lf 51133398294605)) (lf 3326221)) (node (node (lf 8486285992611741450374) (lf 138552693194836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758963909) (lf 7969669057857863204878) (lf 13758963909) (lf 13758963909)) (lf 135805189808295) (lf 3359063))) (node (node (node (lf 1006739467) (lf 95665565057031) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 138001326563388) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855843971214) (lf 7969849206241004863510) (lf 130855843971214) (lf 130855843971214)) (lf 811059)) (node (node (lf 1745077) (lf 1144008871808729132) (lf 1745077) (lf 1745077)) (node (lf 12685058213) (lf 846764697520144416) (lf 12685058213) (lf 12685058213)) (node (lf 1108004270019068102) (lf 1153025968949411872) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14020088513050138345532)) (node (node (lf 6375563279) (lf 138550679928886) (lf 6375563279) (lf 6375563279)) (node (lf 33539064504365) (lf 972886377807675462) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523604059) (lf 936849883871707192) (lf 8523604059) (lf 8523604059)) (lf 3309863)) (node (node (lf 11879653543) (lf 15033303136) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 8560009904213916385294) (lf 1646665) (lf 1646665)) (lf 909421) (lf 3195229)))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 8486484170782192386124) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 972855591146553358) (lf 15638143177) (lf 15638143177)) (lf 2056395)) (node (node (lf 112711552835723) (lf 15033491552) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688745) (lf 675618016075104270) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 7674566195271317061658) (lf 6107619411) (lf 6107619411)) (lf 16980549845)) (node (node (lf 10805780631) (lf 100067638165556) (lf 10805780631) (lf 10805780631)) (node (lf 105015642742935) (lf 846767996055027750) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764505) (lf 1153024869706203172) (lf 119311441764505) (lf 119311441764505)) (lf 9445881521099734106302)) (node (node (lf 801734203301724323) (lf 123157785346106) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 8523341883) (lf 1152999579327774732) (lf 8523341883) (lf 8523341883)) (node (lf 141302345441441) (lf 972881979291402302) (lf 141302345441441) (lf 141302345441441)) (lf 3473723))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 8486511196778003169364) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140421) (lf 1153006177068728342) (lf 51132727140421) (lf 51132727140421)) (lf 15906480301)) (node (node (lf 3288604689) (lf 139647037456496) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 792716004433461270) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076869) (lf 7969849208440028119066) (lf 51133264076869) (lf 51133264076869)) (lf 17114783975)) (node (node (lf 14698111115) (lf 8486421107193269551156) (lf 14698111115) (lf 14698111115)) (node (lf 11511025036863824265240) (lf 855785090914435128) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 8560118009296671146032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 123158993305676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 1153024868095590412) (lf 14161584323) (lf 14161584323)) (node (lf 134156258181284) (lf 118753564786776) (lf 134156258181284) (lf 134156258181284)) (lf 3293511))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 9298167939321234718810) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027648652) (lf 7231916392896497319958) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13577312605488510992464)) (node (node (lf 1269907) (lf 11543642156) (lf 1269907) (lf 1269907)) (node (lf 93091568025198314593337380) (lf 846761398985261082) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 8560081971703559094304) (lf 52232775720983) (lf 52232775720983)) (lf 1007707)) (node (node (lf 4228128795) (lf 1135006070466281524) (lf 4228128795) (lf 4228128795)) (node (lf 94905178115550791936065562) (lf 103360737558588) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057749) (lf 972874282710007856) (lf 68725987057749) (lf 68725987057749)) (lf 3211553)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1153003977508569102) (lf 1630279) (lf 1630279)) (lf 1108016365720617126) (lf 3490135))) (node (node (node (lf 10403029131) (lf 12214919222) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 639588119544446988) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 1153029266813255702) (lf 62128917192781) (lf 62128917192781)) (lf 2056437)) (node (node (lf 84023517546404981246148614) (lf 8043600166933097791534) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 87967574753312) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270018969750) (lf 8560181050895361425440) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1153060609606975724)) (node (node (lf 6375858199) (lf 954863184077553718) (lf 6375858199) (lf 6375858199)) (node (lf 1423205656064114732) (lf 114355853819984) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332690051153) (lf 140749837140024) (lf 53332690051153) (lf 53332690051153)) (lf 3457327)) (node (node (lf 12416524453) (lf 15435956326) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 6789194530728616263694) (lf 7047028807) (lf 7047028807)) (lf 892971) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 9371927886321861476428) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 1044913185855619086) (lf 6107521035) (lf 6107521035)) (lf 1941613)) (node (node (lf 1171471) (lf 983047) (lf 1171471) (lf 1171471)) (node (lf 11215841098488869093392) (lf 747675610113163278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 8560009910810986151962) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 1515673) (lf 112162266251316) (lf 1515673) (lf 1515673)) (node (lf 9076653869361651925158) (lf 91266109636646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493337) (lf 1153018272770555942) (lf 123709622493337) (lf 123709622493337)) (lf 141304359002337)) (node (node (lf 10773132748219717271556) (lf 138550948364346) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 105015911309487) (lf 693631314737446924) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589619360) (lf 140750239793214) (lf 140752589619360) (lf 140752589619360)) (lf 3350935))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1144030862041284692) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 7231844335302459260950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584210991)) (node (node (lf 10805715087) (lf 95669054717996) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 891795196235792406) (lf 12550840499) (lf 12550840499)) (node (lf 12544308438262711230532) (lf 84668704325658) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 16577781943)) (node (node (lf 10805797005) (lf 954862084565925940) (lf 10805797005) (lf 10805797005)) (node (lf 101717107974297) (lf 101161714286648) (lf 101717107974297) (lf 101717107974297)) (node (lf 137453652033738) (lf 7969849220534656024624) (lf 137453652033738) (lf 137453652033738)) (lf 3260681)) (node (node (lf 96218610196643) (lf 138552156323916) (lf 96218610196643) (lf 96218610196643)) (node (lf 1613893) (lf 1153035863212032012) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 17180639324) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 1144037459111116896) (lf 1433647) (lf 1433647)) (node (lf 14027382927) (lf 1153018271696814102) (lf 14027382927) (lf 14027382927)) (lf 974965)) (node (node (lf 12013723795) (lf 918828889500385324) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 84669039869978) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 828750298675085344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056411)) (node (node (lf 6375612439) (lf 112162400469046) (lf 6375612439) (lf 6375612439)) (node (lf 103916399648923) (lf 972881979761164350) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 140749300269104) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)) (node (node (lf 7046766631) (lf 139652339056726) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 693632414249074702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454243881) (lf 3277145))) (node (node (node (lf 11476787339) (lf 12482723847) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 738667311346778124) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078722576) (lf 972859989193064470) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2023635)) (node (node (lf 963853893275631750) (lf 116559910174766) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 140754333990944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 8560226086891635212320) (lf 66526426882133) (lf 66526426882133)) (lf 1139548161054703804)) (node (node (lf 6509830161) (lf 981884782378696758) (lf 6509830161) (lf 6509830161)) (node (lf 12685107373) (lf 1044953867785887832) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 1153030368875036732) (lf 53332689952801) (lf 53332689952801)) (lf 3424565)) (node (node (lf 15637881001) (lf 983152) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 792711605917188110) (lf 5973352521) (lf 5973352521)) (lf 909355) (lf 3490145)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 9298194953222417596492) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 6493947550754970746902) (lf 13758980235) (lf 13758980235)) (lf 8389501005)) (node (node (lf 1187857) (lf 16912539772) (lf 1187857) (lf 1187857)) (node (lf 97318457409704) (lf 972855591482097678) (lf 97318457409704) (lf 97318457409704)) (node (lf 14698602707) (lf 7969786158045244817434) (lf 14698602707) (lf 14698602707)) (lf 8121147479)) (node (node (lf 14564139161) (lf 123157382692916) (lf 14564139161) (lf 14564139161)) (node (lf 9076653868811560468630) (lf 846773493613166640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 977398781112287384) (lf 1153024869840420902) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304291885280)) (node (node (lf 12148056227) (lf 954865383637680186) (lf 12148056227) (lf 12148056227)) (node (lf 105015844192430) (lf 8560009903114404757516) (lf 105015844192430) (lf 105015844192430)) (node (lf 843875) (lf 140750642446404) (lf 843875) (lf 843875)) (lf 3227973))) (node (node (node (lf 598023) (lf 3391869) (lf 598023) (lf 598023)) (node (lf 130304812916909) (lf 9298140915524447191126) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114897932) (lf 720658410059857942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718439)) (node (node (lf 11879456909) (lf 102266124582956) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 137998776385558) (lf 12282388643) (lf 12282388643)) (node (lf 134704738771141) (lf 1153049058291286042) (lf 134704738771141) (lf 134704738771141)) (lf 13872496543863466164312)) (node (node (lf 12684845197) (lf 9371909858729212428340) (lf 12684845197) (lf 12684845197)) (node (lf 833265998702641304) (lf 140749837197368) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020317460381850) (lf 882802290296651824) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195149)) (node (node (lf 127005338427555) (lf 123159530176596) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953868503918762827780) (lf 5903633721598635327502) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 108203214782563297027211302) (lf 3375445))) (node (node (node (lf 1384601) (lf 94565516541959) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 137999447515168) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855844004038) (lf 8560117995003019984918) (lf 130855844004038) (lf 130855844004038)) (lf 974947)) (node (node (lf 1482899) (lf 9298113870836938735660) (lf 1482899) (lf 1482899)) (node (lf 103916265447589) (lf 738678306463055904) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 846764697050382368) (lf 119311441649815) (lf 119311441649815)) (lf 68726792364093)) (node (node (lf 1812127759) (lf 123157516910646) (lf 1812127759) (lf 1812127759)) (node (lf 9224227824150619963546) (lf 972885278296047684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338135) (lf 7969849224932702535736) (lf 6510338135) (lf 6510338135)) (lf 3309861)) (node (node (lf 3825606697) (lf 14630715482) (lf 3825606697) (lf 3825606697)) (node (lf 15503777987) (lf 7010483402019495477262) (lf 15503777987) (lf 15503777987)) (lf 13282196222757367775272) (lf 3440987))) (node (node (node (lf 7453250302387237781643) (lf 13691314252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 846753702403866636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 140747555438614) (lf 15101206729) (lf 15101206729)) (lf 1126035163149123762)) (node (node (lf 1253401) (lf 126455514972206) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 846766896543399972) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 1153040262600785952) (lf 66526426865689) (lf 66526426865689)) (lf 14093884496544902398014)) (node (node (lf 123156108083344) (lf 1035927977907241014) (lf 123156108083344) (lf 123156108083344)) (node (lf 16980091053) (lf 17180680284) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 972880879779774524) (lf 53332287299617) (lf 53332287299617)) (lf 3178809)) (node (node (lf 3020251171) (lf 17046683768) (lf 3020251171) (lf 3020251171)) (node (lf 14027399367) (lf 828740403070435342) (lf 14027399367) (lf 14027399367)) (lf 109412288176133264657432618) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p29717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c2a48a04945b27b44ec8563139928764ec8549137d282e5168a0b143a151c5184a0b8a82150c5054a2d949e28542a68a2c9c87044c07a473f9c861cfa77ec3e508d11df6419877c9df720cc412c8250cd51f5641587d49df31edc77bc83b0e7d2e1e08e8b6d8186019258dcb87163616e45b64ef5818a0192779c3b709613bc63df84b29ddf1d6c3994737809e1cdc3eb4eeb9dd61cd2776c7d51dd720ac3dc475d90561d72774c0bb00c93b9e08f80649dcb08041b5834c9b9b373434385ed0dc1371e3698dc69dc70d343c985349dc30c7c18b80d5022203da76fc6d70c8a108c38a86770a6d3b7629e8615094e129476dc20d1db308240104dd586ee375273cc2c50586106a3ccc6d50c8e39e23c9c7930f321f9276bc6d50d5e18fc3874ed58da20e247444dfb8b0a1f6e6fd87da9c9b1b4c7264ed39b7a3b46061817e8f9720cc3e54ecf893214da766c6350ac61a944084ecb818e0192764c7990f25200640f88009c9f1b441c48e4e90971b44157838706911bf642587890d9a1bf433183489d8f380441e4ec58ca20a2c1404ec3891e155c2964ec18da2049c2ad85309d7f1a8c31c86fa9d7b070c1414e6b8fee39aa75dcdbd1d7307cc1a14eb78832111a75ac40900c9371620e84990a79370e36c8dc306c2371416182c51ce13ace1bc86d90d1e1c843794df78db21bcc37a86731bed3ac639b804e9b871b643098215042e370a3c0c75110561e02757c1f10bc91e163f687849d5b123c26b4e998a163a62755c6d907361c4a754c6351d21204e31a86fa8bff204c2ff4ea781da320a752c6b10e1924e636c89390a713a8e36c81310a7614e430989398cfa0d8a41fc68712711cae395883e9cc31b3c209861f1cc11cbe397883d0dc53a8610886149d3f106c30a4e9d8db208441cd86470e2a19e41b14e9b8796111a748c6cf0fee3a447354e879d0e1f2a74cc49709d53a5e36c82110736191c1ad86790e293a4e3178e929d2b082c1bb8e9381260942748c7db0df61cbc32b883d0dc13a3e42687da9cd71b3c298852f0bea39aa380c6cd0e013a361f18dc09d171a3c3794e898d4e1bfa3fbc6cb1096213c397872b107a1f74744472d8e5a1fda744c5310a5e17b432d86e08a3b035407e451989ea135a24dc51900c21472150c49b093a008214fc2a100b60a7a623c0ed072206b462344ef8d720c7a274c4ef0cee13a2743c83310a13a16212842100413a0e36686e11cae39fa740c3e30d6a173c234845f04fa02ec04e4e7f8d9a1a8c31c86fc8b7f167c2df4e7d8c820f8c35a85ce9cf7142c2ca4e658832399273cc39b0e1d39de1ce870e9ceb07ac0f285ae9023204437d480f8e5e203c2ff47e38e5a1f8a739c8410fb939c621484270041106e20f841b004139be37d8df99bf21f72736c7ff10a139ae33086fa8f67207c3d94e698ca2399e41f8841103139566e488168edb187472a86510eda213440b4e658c5e38c2731c48d0a8e14b2730c84f0e561f74425872f107a152c370865b0a59397e31a8e5d8d9a1bf272dc68d0c4a16ba72cc6291c61395e724884a8fff20cc3ff4e5583fa0a34132433d867a17fa729c5ff0fc2207c4094e518126094a727c2af06911bee36686fa9c9b1a3c3774e4b8fb63926426883c8edf207c3b74e47819a03a239bc8150e6d1706160867f01b20c62138c0350b8209c40e34e4586060ce2721c83b0e9d034e06980d10cfd390615b835a9c7f03d435c80f69b831adc6e04e3d8cf219f42734ccf9c7a33040f18cce9c7b077c0f08cd89c7712fc28f4e39822e019271bc5c30806388271ac36b0f1538ce71886150dae04ca674cce919da0fc467b4ce987f20fd46744e318db2082c30a4e2f8c8238b620c86149c4300d47104e2b806a07a40324e29873e191c1d04e2783be0cba712c2070c5e107430a4e2380ba016c0288e218392007c1f24d0b806e100c0324cf99a16193467c4e1f8daa1abc33f4e1d881a17923adc83b0eb538660f28e189c37046c0bf4e19806a06140e447a790721e9a241c48300c9385e3658e150a620d2c3ed865d0e5e20f43744e158d961e243c8872f0e5a20f43f1852f0a62196c2f686e88de31b4c312868d0de1384e36686a707261c0a708c40d00c9383e70686e9107a1cbc3c48821069217ec3354e0d8bd217bc33583491c172094419878c9c1312646f3c6d71bcd381e02c851a9c0b122c27a84d49c0719242344e01909a1e226ffc6cd055e1a9c1a88de30df937f66f685809bf721343f74df98e56213a6fbc60706b537d627a85809be71ae433f4df18dae107429e4def824e0d426f6cdc90fdd37ae1e180209bd31b5c24f8de7884614da29fc6d70a7d37961e585b49bbf1a24310836d0dc5376e3668de48f171b346ef872f107a376c3c5872b109e379637f87010cae179c3714ddb869619746ed4de3909e3786420878a9bbf1b343c4884b0696198c37f4ddd85560d226edc34d0bde1b8a6ecc4090bc9375e36687db0fba1cbc395883d109e1b842f386fa9bab082c1af4dd3824e080c297866906a1374615e83a48a7f108c24f853e902317fc427833d9082204219dc33d00be0cea6e7c6810c3e1b8a6e6c6cf091a15242964dcb8d9e049c1a64dc9909a212a6e3c68f0ded371629e867d06c1370e29e84a5094e00826e0c6430386173a6dfc6b30e2936f602c805f0549) (q (ReplayFast.packedGroup 6 0x69c7e1c6290b693f0602c85229f7f17b43704dc38262370a7dec41d1f393eee316837f0ded3ee632486149f6f1a9427a86ff1bda160a7dac5ef06a13ece15b867e9f630d8410883a49dd71e94259447587f2078c77584749f5f1f8c42a86fe9f5b1a6c3408dd69f57213c39586e09f53082c7204f93891a3e4a7d3c41d0a6d3e961f1845e9f471a1c35284f51f32160a7d0c3af07993e7e357863f0e193e7631780930895375e6eb852d0bda17d43708e570df53e6e3458efa9f271a1c2a48b6d1bae14b44278f929d0f3a1c26b4f998fe21fbc3958dc91f2f1b842f386fa9f2b37242968f938bea1bea7c8c5d1079e17227c7c7e30a5d3e1e2e485cd0c02190c73a8f8703893e3627986be9f17395c3714f89831206a23e2c7c5108d3e1e0c285ae9f0b0aac1b48f838dc63b1c1a54f818c7e1abc200840f0b913dfe24b84c69efb07ac0e24f7b908e1b827bcc11706713dde06a8e3e9eeb0ee43cb804e9ee713dc26a4f718c4a1a343774f6f8ff620b27b6c72b0f913dae411884e9e9718947a54f6980ea02727b3c72b105d3d9608880f49ec7047c2914f6184160d827afc37306c13d763ba87329eb7075c39a4f5984220d6a7abc2ab06953d560d382e89ea7392c3744f518c421ba25b6ce730e562db27a7c379073d3d3634985ac9e971a342d64f498796125c2858693098d3d1e23d8f4588323d0e3138e9a9e8311ec20c845e9e7f150c20988209e7b191c7524f0d8a863c3279dc6470e253ce63ed85829e6f154479ac61f0dc13cce3138693079616b2798cec11c961b92797c6251c993cb63408f2b8c3e152c78c8e4b0dc13ca63228ea49e4f13e46d94f2589f615042c04df58a9e37d2791c62b0ddd3c66247854b1e1b104c2964f0b97d205545e74f0781aa03d277ec68309f61afa772c4130a613b8e27484e7094603d2770c49f0a6d3b7627c86be9d9b080c1a84ec383ea1792744c6450e19118630584609d030eac1f24e7789ee1afa404c4131011398e3208e809ca3008c7854e458dae3b72707c6d11dc538363668ecc9ba70e2c6e94dff8d96383a6f7c0311e4537760068efc9b9b3c4c7704b6d8d9637323b6c28d0ed917ae2f58e0c909b1b446f74841871237fa41dc59f1e3120e636a8e7690671b6478648318da23772415c59f1e0d20a60f98b6c904f1b4477248218d9e3b0a40fc1111c8920763178e50902b1b3474448098d9e398a1a6c6d1069916ee2cf85ba832b00940ca4197804a065a0c9c02503250eee01383ba8773009c1dc43bd804e0ef2043c023010d020e0118082810b008c042408980460222077c02b01dd06c601681b0836700b40d941af805a06ba0dac02d03690efe01383be87ab00bc1ea43d7805e0f5a1e9c02f07a50f6601783d88dff1b3437f45bd8b3e16f23e0c8410f811ce642687388ff721343fd47c7909a1f1a3bcc84d0ef11d2e426874a8f4320543d04743902a1d0a403c81510111eee40a87ba8f5b20543d647f99056201a3cfc82b0f3d1d9641587648f5720ac3d547cf8ff21f3a3e2c7f90f8917fe40f85fe901b207c40e47c3906620c23bbc8330eed1e9641987c28f2f1e5c3d2480b8f2e20323dec7970f791ec63cb87b08fdb1fb440547758fda1dd23b3c7ed0ecd1d7e3f6875e8e4f20ec39347e790761f9a3cec83b0f391c9641c87248ec320e43b0466b905219aa39dc8270cd51ce6410866a809f1cec02747338e72013a398c733009d1ca6398804e80171ca400547278e4e002a3eec567071e049c1a586690d9a0d342fe86630bee1c0c42788410fba14d21a4c6d106910d46368835086971b441a5434f8da20d3a370c6cb0dc11ba636586e88dcf1b2c3734dcf8d96373a381c6cd0e0514c636785308a6b1b3c29a452d8d9e14b2297c6cf0a5d14ce36785329c8700cc7214e958c5e3a526eac6d91ba93aae3238eaa9d4b1b547524e3f806638fa138c1e704e13a2e3698e8a8a3b00cc28e4e418db2390271bc1eb1c6d071601a81c4838f00d40e341c9806a07220e6c03503990f9601b83e48e231b54388470f8daa1c3a389c6d50e251c3636a870c8e2b1b5438a4dbf8daa36fa0e5c035039514ee36b853a8a731b5c29c43638db20d8a29bc6d70a6d14f636b853c9d9f1b5c76746f38da61bca07bc03301ed03e601980f881fb00cc07e40fb806603ea04ec031013903d601980f486b71b641ad435d8db20d721afc6d906bd0d8636c83609bbf1b2c6ef46f78da61bda37ac6d30de91bbe36986ee9b8b1b5c6e24ba18446087c5d047258e4a002a791c09d00ee01e430a4f2193f2241414688d29e3f0f941d8867e9e3b085c10a867f1e37128425180209e3318e42de4f178ac2159c5274f15806e13a2690cc0704be348277ec019084a3bf2789c033006a0c7a397c6cb0e5d3c462cf863b0d5606b42de46fd8d961bf2371c6cb0dc51dae40f876a9a3306b468c46e58d961b926eec2031bb9392611886148dfb1b8c72486fc8f13158c37d472f8e5e1e22412c83309122092787c3f71e01382e705866a9e033c040274f0d84d609cc1b14f0b809e3c040444f098726254a783c6390b751cd64158735009d3bae775804e9ddf013c77781929e0b04440324b6d82362db2411c841104619aa781cf03117e0da445c4f0386d60db44894f019dee1cca77fc75102f128c62a28a30944f289c2a98a0c9463) (ReplayFast.packedGroup 6 0x171445ac42308c922a62cd8be9021e00cc0328c11005e302c2018897912e306a433c4e309ca19fa2cdcc11005a2fb40178c0b154a166c27184e50cfe0c340c68867039207ac0f48c1b1802225e35e889690cf00bc1f18c0a8b3730448af8175005a2fb40178c0b1152166c2e185c71836388418783070386301c76b8c010d7a219c1ca88b49c432a94456d0ef01f9166e0168bed005e302c5528e810b36386471b85b28b3700cc189830d1e3e0ffc2cd48ab80c2017c1f28e2107620c4c85948a9982222ac45484f71159457e2ba8c18a2bb38fc85980f49c8f0434723515b830a06a28acc68f1e45455e0f381f50b994556161821506b53df62e78f7d0b91454e2da81f10b59454631383c30b69453e3178252a29b02dc7b4514b883a14ea8a4c48f0a69451e1cc8dbea28b03b463e51438d4e397287ad0f510591a5e24b8696a28320b4361513f8d4a123c89d513d9f161bea89dc5451bad44e608780f6a26f392c29951358dc23d9c35f513387c6410489484f10b9e390c0f5801b0389446e88d864ea2630f3c235845ea25f1fec41e512d908a2034327512b80b203d2894c3e30d6a139a3c4c6a50f113bfe39a8efea24f18a412850458db24112892c8510f861afa891cec910ae39726f2c6931bc94486055829701063bdc3b8511f9cba17dc1a4511d8eee0b4288dc7c31035446615e835a8e7717fc39d5117a0ea397288ac2a90e71444e3f188470dcd44463f98580a21f1b54359910d856a19fa885c6350c364426237864ea20f08041a451058ba20a2c32851038ba23cca706c4131c1944060c281c4a1ff11ec75b50fd834e18a41265091a122214287dc11d21f303140bf50f79b92397287acdc90df543ce34483690dc5406e0988dc49ffb18a47fe48e58db2406a470c54f11bf1a1c37048dd8616390a46dc8dd11c2236c2a288de91c315042a788e291bb2374470854911c943c671783e4a1df036406b867ea1db106432490cca1d7006c00b80b7021e02740de80f4889f044c26f80f68893113c3028448a1d30b0c10a8360a1cf0674872c6290b5d438e0028084a1c304440f48307067d38b61e686271c59437e3038613089543762068486a1b70b8c07447498d2a16d2233c7b10e911186230846698e300bc0158c70a1b318fc38a47478f2e1d1a86bc5e500be148283bc06320ed43560638486a1a70164290505f80be417a868c41d1d9d433e300860b089543363179028a197040c72850c9823a1482863c64d1b7539a630c8e68a18b0fbc39a50c380c60a8a860c6b70c86070c2e550bf8c0a184c126431d8d221bda18ac31d0cf20c5285ec4b9097e19fa85dc4190895425605a9094a17308640d450b781b619fa85ac30905fe19fa859c30d0cfd42c60ca87458ebe1d12857c197215b06cc855c7610eb142a617981810365429e3148615046e16ba852c9ed1372154450050a38cbe199c850ce5d213f378c1a44e699cd21b82834ce8520d142762a285591fe9426e343854f0dc942660c08196a12f3c0c49388d306ce265a84ac06d012928be20c8f9c945327cc84a8a2f0a8a28a284ac54f0a922932849c49f09d542463e186c0a11f23441b58994a11b179c72e508b9c1620c2844c7391059421e1578dfea10b198c1a45083822e0b841a15081860603ea83fc6210d0e1b8a83ec6830d0a24ea83dcf670dc920ae3518e7f1cda20aa83cc6790cfa13aa83bc06106813a061fe8e80a0eb1f0c42841938302064a839c0b9053937b63808ded0b093ee636c82111f7141c636c82bd1be5417615e905ca0df122c259506d821e03ea835c6410382173a834c6410c29419e31e8702a0cb0af418c5063842240723ccc39b04221e6433c8362a0c31a0437250038916400a7a8c6871ea11c3e1ae835f0cf21834387505f80b20a8a82ec39704220d8a82dc69b0dfd416606a80f6a0af198482ac5f50a59414e15482f8a0a3082c1bb835aa09f03b417c504d8d660e64387504b8c1a0d8a824c2031b95411e1c78992a08b0af433f50438d36404234bc6970cfd40ee3f287e31d92215481d50418c821ad41f185c8a07f0e4c40a503d8bfa0d4281dc38f0e021bfc2fb866306a140de1ca9036a0730da441850378c7a1c0281ac6870dc920e63598647107140ce34e8efaa0630e2c101884ca05f0e2c10187e51d922132816c20704a140ae34a867ea053081c30a5027824e0d3a46bc61f11ad4096246852ea047191c1cd8714a0430dcc80fc2b71f623fda80ec3731c813fde1b98ff6a0370adc78e8e40a03307b4151501786ae19fa80ac4131d81404e6fc85309eab1a547aa50118dc2395c37f500f9e3a0d82806c6b50cfd402e23d900988323e963208fa4a00f17e42964ffb8d1218847fd4a1b8c3e286a802c6210dc1400e076900189ee135a7ffc10d01e93ff60d385ae91af188446b4ffb86da1ba27fcc59f0d563bea7fbc2b706b93fd63fb86fe9fe7085c1af4ff18ba2172a7f7c20106d6212a7f6c14b029e319a7f5c0fd0a3a035c1ae4fe98e7220f27f3c6650bfd3f9607686ad0a33122c28c4fe38d023cda7f0c0ed1d593f7e30982509fbb03b43568eac9fb70abc1a54fd99c2a0d2a7ebc11301f53f562e885ae9fa704742918fd180ba05fa7e7c5fd0a693f3602c84869ec30ddc7b04fcb98ee054c6074fc9848a18527e3c10f01e93dce2458f729f8b))) (q (q (ReplayFast.packedGroup 6 0x28be23d8a2ea4631b8c72b903ea45f377c72b9036a45b127c7d34f8b9f163972915c567145540e68798ec72071441e1558367220d48a619286a10d81403e36c900e9f5718647d547ab815a1eaa8c6c1d1231916e60eb85b885cb045c1724003805e000a7dbc55d1f6d3c7636c8f1c9e3f00dc78f4dd38da2374a891c6a7224545461bd9150a3cf1a6c8f350d7881e435a851c5f12145400e35690028edb18dc3b65221855e488290fc63f243d450e31a9142867f044419f520387f6480a77ac0331de92db62a48b6c9c43189c710423b817e08ea908c11324210c761be831ca34f04748d351b1821a46c20e4c1eb0391489e3589022832707440c952258c4a388286dc11721b5237606b88dca0d71adc83550818222420246bc61911ad20ee351883a941702d4505510183ca440201fc029007d436635790d89f8b1a547e252238c56371a891c3892246393a910c20107120d2290fc6af1ef948760a9815717fd434e1cc91189f573eac8a14ed98576434a73cc41b1cf204a41b04e4581261074722844d0c2a04ac09783c31db1486e1bf86f4a4333b2442486e4a42f38041a451518d2a069c40e9151041a082406f8020a143179c2f790a0a42b1adc2e75213881e148a773c1f31dcd08ee0f6823b0549484627080f8a41f208c3bd82f68f4315e43d051cfa39e0f32906c3f701661ca22d9c6930b65482e205851e8def18ac37b5209900e1f5a19fc309067d481e25e84c50cfd1d1e0c081948777013402280890e8e0eea902c60508c9480e08586bd0a11001e013879f0e6a001c1dc520181723da28ffc60d0c2611a239fc73f02f147f608e858d0a4547ee26081190a4538460fa8e1080fb01f403d8614a3f3114430a50d38572008277ac10f1de91e861f884af085e1e841dc4fb38db23eca143c05d21a509fe143860d04fd099e31b8266a3ef167c319880e9157189445551f58ce61bda8f9c6070ded47c60ce818ea3df189c22551ed857a3d628f5c5eb1f0547a630c90f2a3cf1a0489e51e5841a01fa8cec6010e291eae3d5919ca3c7044418180f4a3c31f5c28351df88c23a048e084190c8211928eec3cd23820eb422f51db81623bfa8eccef70f71475e8cb83e4a16f037485b51d58866474603391d09bcb189c6f251d380be016c0bf51d1814202128e7c6270b5d47360c081aea39705f4290446788560f3212ac4e10a3d02f620780bc8497092c303825481df03bc23383d6817b047405e47a18f42140a3d4c3d70f520ef20e4c5c30391472608f8340a353047c8d451c787520f4a8e2d0b30351470e203851ea0570ad481551c187560ff41e651bf880e146a8d2c0ad086202123dcc06901091ede3588a308f571ee43db87ab1dee46941f583d2a37b07dc03251bb823a02dc0bf51b98c0a11a28dbd0ef01ed46d62058520a3670c2c188867ea363033407b51af860a0bec33f51ad893214e28d5c6450e2546a60fb8342a34f102c2c68520a34b002404250c5805e43128d1c00f00c946860c482c6a33f0034032519d87d611ca8cdc43501090b9607482d905ca19fa8ccce81232f19042e5519580e201cc30a515b83ca456a8c9c11320b1464624b84f0817b02f4032445988a6116430a517d8816162c24347a98f3a1ea2518c6450e29289e230841908be433c505c64922f9280e5188a0b144e153c2a88a02946328c4505518f88b6117430a427784d609dc30a518d810e1d140c9518b803e0f7c0e351898e661e1419745b9805a0fbc2dc87330ece06ca8c3c0d51c85381e02e8e06a19304747e8cfd12191461600b809ca133074484c47ad83ee07bc2d740038f5a3ac400183d29c23031c7085183804e0fcc7584f099e1226641c389689e130e3c78451818816148a8bfc0b522fb01b404e517b815245e60348082a2ef045c1a04eef83023bba8bac0b904e60a8a8b9c5ff0f1e0d3a8b8c05b00b20d0a8b7c06100c60d0a8b6c0a11d6145ae2fe8532a2d3155c247852ea2cf1fb43994f5d9eba0a5a8b2c11f00ca07cc0f7824ea2c7071c18d516183ee0ce27fec7e51d920d2a76bc3830e2938861bf88ab8d1a1bda39bc12f025600822e3c6451b7d166e31a869b1cb9141634a8ffc807f00ac01f8bce83771cdc281403f954a00b45f6802f181622ac2e3916121de170c710859b007e30448af830d037642f48b1403f9c4200b45f690e118022a940178c0b1156171c8b090ef0b86306c2db803b007e00f435e85df1016201c3c387d70a0a3b5c07c82eb066522ae710859b005a2fb40178c0b00662a944558313061a45943498866a2cb1a4c0178c0b1d0200b45f68aa51e3e018c20191638b66456c859c6290b5922ae0168bed005e302c55290b30392006c0c6916110ce22ac07c51618d26166a8afc11309be03e2859c05f019a03d276bc59b095600ec01f810f02262fa4608915f0a1114162cd84ab005e302c01d803f0992137c2828c109c43039c2cdc59b11531a5472347a18f421f5a2cdc02f1816166c44bc11309be1716200851e8b3700b45f6859b03d207ac60088971821166e552802f181600b45f6859b17d222a42e28c01005a2fb4183810f068122a6087830f1dae03ea2e2c3210b362fa4087802d17da00bc6058aa51152017406285c51c423b5e2728e23a1de03d2710c0f91c46171c87745c580660c4c18685c110ce19fc78f83b10952) (ReplayFast.packedGroup 6 0x3eb27dfce730e563efc92d5235871e0da415590a1246a43ca9b1c61913cd3e4635987231d11135634f84f709161f2c3e184d51f2239da9b0c683091613dc34f8b4b1df541fe1b5907ea4330da490c535f8e463ca29aec2ab1fd243ca9adc1271c2a41229acce4b25d94d5e7009026a6ab0e2c81c53538c7e1852824c38b20914d460988f60a69f154c79a534d831219fa160c2bf05814d2e4288814a6931a342d753478d6219fa9a2d3251c523a929a1cec7104d49ee3918710a03f04c493d4f7d8262407a661c6b10e2931361f186b50c823df25f8ccc3189a054c5f8534186c619e438a533f908e3cd299ec7210de539be7378808a677049c2b3903b0a5d4ce63f18808a66f3bec803ce73200d19ae366866aa66b158c7c953339b92166a998c13122954cbe31a86191f1543de87b883ca23f1e3488f466ba14619ac77d8ec9223f214488f50a38bf6428a996c37323d9486690c8830a657300c0ad8ce0a6531a6c993c5671f250a760f3829c9d431b543238ea0a64b1ac438850c380ba430a991c6d50c8e3892990c79320494c7e15b83731eb14c761038e929c630dec1058e31103a066c73c531b824e49d298cc1910d1a3f5298bc645228d3ce62a08f3920493bce77987f30b114c5603b8468a5671044959531386f247b2988c11d02fd3d661cd8f58a22b1a8488a45c98c7e1722987c69f211239da814c62d20514c360938e52a6171a34945c6250b6949a6934928aa6133ecc15b84a1201e4a2c096819f1e354c1e35884e68fb71f6c4045305a2fa102c7e05303816e37ba980c5d120813bce34187a50f861b2436185d10cc23bcc2d652ffa2de3d8a6f8c4a71be14aae24592aaa003122c80052fd8ba239da97dc8430f86498a819c59f20654be627b92f79cee4ba697484b09e3b1ae478e52e5855e1a1c97252f588f61652979c6410b914bc61bd8f54a5cb122c97252ef88d61652976c5492049496e2a4925a9ebf0adc7af52eb8c921192827c6ad209d4ba62e883b70b594b9e0af8c12a5cb1ab46ff52e38ba24302970c035006e173a96fc613049d49fe319927ea10f1a8484352dd882610ea96dc13109093be677c8472a5b30ddc6e152d7a4ea054440445bd8c66174c34e85bca5ab0dcc6e152d38c5216c2968c1bf073d4b3e098853ea54b0aa495244b5804e12d2966c5d30d3a1b02825c2bd0732412c8a352538732494a965c38321b14b263b3800aa4870afc92152c7884614ea962d08924c54b0e24f867ea583007c1e1924885830b040104e778d0639da8ccd15b0d6e46642e652bf8c92108c214820f0c294af629992bb8bfa0d32931c68324c54ae632484230c294ade315831ca56b192422f4e778d3e39da959c46b088d4ac63c6853324e317e477d526d9b7a49b28a0cb3922813fc67e2927122a208248e08f7c84cb1dbc40682650ca206ac7f8514f8126038c8a752af8ba2141291dc2b92475394e246863704061b4430d92751ca6197c33392a6a55b18fc35785caa55713dc25952a98c8a49f2953c6d10fbe1f9477d8ec90bf60d42952c68322394a8e20383cc97fb35b40b38bfca4eb151c93a5271a2a249c2950c08b02914a7e36881271ca7151c2098e52a29f1834867914f0342120a5f3cd0717ce05b4620523b841248ea94ec6050c26094a93ec41924f94a6e1d7928ca4e318a47e2927125194a660678132a52f191c1ce8dbe811b47bc048808d01394a5631f85caa52706ac2e5442d885a194a945c749251616ba948cfc50a0a40ac947c3af2515400634f9000a51b3f14282928b88120f32944c01d026542de85b8132a50f04ec1255285817e0252729ce5324e94a0e09d8252a50333346438163186148760cd825297c330ec0b68be097c72f8c61e816d1a012f765e28cd7186605b45ee4bc5a43a31740ad8bc49913322466b816318653ea61b88fa89a7f35546a884af1a7d0d0602d8059068149fe2e98650a4fb11ec232527b8a7214ec33e861306c137ae34a8deaa4f30d8c30686130e2a49de33b853ca4eb123420985328ef30be43bc882ca4e7038c07a5271875a1852937c6010c16111a936c1f3068147ce8f98360a4d718dc3284deb8c4e16b46f585aea4d3067c01051ed872e47b2933c76f0c3a18dc0fe85ff04ce2b8c0ad8b26a4cb0eb41e64fb19f620d723dec04f0f7a11ca931c69f09ee1b0a930c5d1032216ba92fc11901d10f8601b83e100411fee3fd8816a4bb044c07b4b3996722cdc39c525b891a14ca92cd1c10b5a100c92a43b3876612a249cc9390c2614ea92bce3d1c8613c292ad1530bca16b2929d1190c1a36fa928c41b0895493e59a882f249b1b3c2468822a49716bc6ec85b49bd7067c6f552498b6a454c0d45247822203da922c1c30d6e430418b85d106421b02720c2111c81490e10781bd031d42fe2fb8e5c836f10a410482b90336063c1ce826d036e42fc8bb92388853129439b85390a76129c2148020a48307040c744a5894a109e2138536a47f18bc226523da2ee0ba290fc021006e487a1d8c01f0762487a91dc19b031d121615b8f60890712142415239a47219f429b52398a7614dc33884a505d2066c39b52378dc63b1c4255173a122166a869c6d122e54136826860d21a53b1632190c10386174476252359f16485e41e85f7242d48ce10591189c1f159c09387010dfe17dc2fa86611c1d)) (q (ReplayFast.packedGroup 6 0x17c472e505387124e0c82950038726400a977c6bf0c9e13cc97743c38c4e106c1e180208ef31a8419282a90ef1449e1059126a0a7400c49e43c38786111a731ce630576257a29ec68325f10aee15d853d26c20de43784fe1864a414a29ed36313da4bc41b289eb0d0614f44ec85491fc21b9229ec2bb0a7a4bc41aa936313da4d8493b536393d61a849b1932713b14d8e15d853d25e20d541c19363102a14fc2b489cca6c74bc41b282bb10a24dcc9c0891ea5e34e3c4f689eb0d064bc44ec85491fc24d8c3704fe1a6c2210c3e58fe11e5227329c7c9eb0576223c29e8683271e370c4ec538f870615249c7536185764d841bc8722a6c322ac3914c7589ee03b463a52f18576223c6e14e298d2a49a215dc2bb0a7a263c1c188ab06ca0dfc1be88cb123e31ee9ca9106857727ac4c786a10a7a0e0c3418c7b05760d9429e8e631c521c8c4f59393131e0e0c9a289cd25ca154c4d7841d210314dc7f7c6770e1931ee4ec848d0a924ac215dc53d1cc61c8c4f59393131e12ac9a2849b139a13dc0768fef1196279c30c8c7b254a420407e891f05764bc27f7c2af0da20dac7f793610f194e569c0878ca72714f473183a0a5731b5c95c5391a1423e2a87bc48d21ed393e41e85f71c02393a9c7cd6113cd1db62e981ad0ed94e261019388a0531924814538d8d6a3e1a926d24d0ddd4e2e15783509fc31a8427b85651fc14dd60079374a5630abc3678127254e4ac469b5277884649dc7445389a70a0d229c3c36b1fde4e1676386e8a697159484650f78a92319e63385e90be243dc37047798ef2498a801d0030ad21f2c9a552a5864a0da487992a510854a4e31f86af252537c607e851d1be14e0e1b4920ea5571a0c9555381864a4a929bfc6190dc14dd602980e8a6d707cc71c533787ba0ed297bc4f70d064bda962c325252b2cd49624f878b5a47047c3527ba6ea166a927c41d0dee49363388536a41f0c941c482af0d364a9488f51f58402448a801c569200537de2cf8df6a2d71c949064df78ba64c3a6b0c6351f5534de8b5835096b33b5499b88510be23bea472c20106d641fc76383488a7b14f45ac88e5165f0de480f48e591ca2d6429e83791bed23964ec872116b214f473184ab11ca126c4e684f71ac2257c1bc8d37165d35864e684f70956126c731895f0d421a0c15382b7123e0cec192924f24c534de7ac839111f92cbe4af8b2f056e4dfa597c9e71eb2414447e88cb053e0a3469b48e593ce23945ac8e6312be14f43128379072223f48fa8f5891cb398c4af853d111e1ac45ac88e5123e0aa4192833b091a1b3c3508683165e4934907882f035648a496685d1252a27925acc53d1cc6257c3508683131e1b44157927b13da0e249b589e70b362d6442887c31ac23bea9bfc91f06760c946af51878d6a0f8c894918709e135863128d60a6d749ec3904d618a7a398c4af86a10d060c7448f833b064a1b0c2568d60a6cb159c846527b931e398c4af90d913ca167c15786d113ce174c98787b7139949e60d685bca11b0e1c15786d1091a049c95385351f2717f42fc8e0b109914f629e89ed211a3e4c93c8569259e273293ccf930a7a27b42b389d89f2727ac731895f0d4214f44f68f9313b2423438e839326e6247c19d83251ac542364f5853d13da1c74731895f0d421a0c4c782af07122d649b58de913b215242468c678d96208c77d884f1086423229ec7b7139a14f44ec85650a7a27643db89cd09ee12ac24d89eb1cc6257c350868316da1f244178ead26fe364229ec53d131e49ec33c813124f114f63db89cd13d61b2c731895f0d420abc29e89d90a9243644f2859f26c914f673187b7139a13dc255849b24f619dc4e6895f01da0e1c63384230a3a14f29bfc2f10d854a9e1c382af024e4a9a113c5d30b75087610e82270bfd4df634d88129bf337e43c448e58d220dd4472537b8c6a1e2299bc6cf0df6214499b884ea61f1a0c245930ea5e71adc97952f989164be297bc7390f7e20b497b5377871e441a9b2c683091613dc39c8ef09f233bec3ef852c9cc7398c37c8f9124cf1c847b84e6393da3e4434185c707060e749b288fd0da2080c73189cd09161a7c9bb89d913ce4de448f82ab258e04841a8878f0f1a3bec2fc88ab244a04e4465829f051a499a9bcc37d11554dde34f848b0d06049c2b293150556247c95b89af1ca6279a98ac1270da240c4953878d24e214d2731c5c7073a23f49b28f911cc637a44ec4e638da20e0c44786d30d06123409389e71ca626bc32292b7083218ac48f82ab20621e3481989e507c6398c98a8e2e9987330c3058ee0a6eb213c6f09106a6d30dac9a18f50a6cb0e644c75235824e15246e587911d921f8c42486e90bda496a7c8c9eb1f224d949b48383246a0af41cb89ed11fa1a6c31e8e5d109e1cac9b9891f1bbe4d444655373911e4b5291acf9126e627b434d8683131e48d448f42518c1a09429b9cf9113da12ac9b984c909ee15a424d871d1b654dce9b286d7139a127c9b8c6b920554dbe0de8316a11b4234370536b8956126c38e936f13994da69b5936926ca4dc415e813126a227347fb905d119615a448f922f11f94dc69b593691f2212ac24d898f0e3a27341c7936f89ee364a9b6c68309fe0cb4361536b9bd24d929b4cf9113d94d967c89364a6cf18e42df536593b212342a489ed0ace) (ReplayFast.packedGroup 6 0xf3c36a86b10cfe13c471e87f38226388a2c4c4fb115e149c35884ab0d420bac31f8e210ba23bf43e187f30f1a0bac358863f1c42174415790d9070648842c08589241e05447da522188d611bc80489aca41f206c3f9878d0b02193c2c485f702a20d42710c6250d1a4d242e5938d03ca061495b8e21035144268298489115e149c4ee86830d4242344f08a23108a210c40087c32212276c31985d30b761afc1e784f3260d442645785270d420abc34190d907062394464910912a21afc957891ca21312242799128a11b1c5c7b85053915e149c4ee86a1055e414c15d908d0bf6167c2f485f113b64d7c45785270d421ac425582eb0d1a1894722878d103644244254e458c4a1a3427d86830f4a1f0c722510986ca1bdc7c389ad0ba24422846c6d10d0613ec77d873910861efc4168a2309623bf44f09087876e17447a55053915e149c4ee888b0d621b5434184ab0d420abc36882eb2282278430c8a23108a210c4068efb1ff217c44ed863f21b20e0c472908711920d941b4891d1fe3414c1038ff08a4f1a0c350848d0a4e15244734a238dc21b9479a90050c320da439dc8951246233c8a889b28a4f288c2a08e630a8e123434186a1055e1b448a089f9136e4234293900b145e27cc469859f0c66080430e873aa2831ac41a282eb0e2e3cf41cf8710a23723d414688c2a1ef446c77e507b924623a414688b89f1b0c944744a238d421a0c24688e692a31a84192836920f61b0a457c2d113c6319c45748e7870e4ac2457c2d112a222bc1688a0106ca123434186a1055e1b4447386e4915f0b444a888af0e36361a457c2d1115e25462a48a00915f123434182d10d420abc36888af1daa239c3708f350c32288a457c48d0d060b4435082af0da23b541b4836b115e186437088e790863bec38d8b7e915f22bc4a8915111cd3b561688a009d271ce441787bf1c8b4ba477e4c7b864a4502633c3870a5622ac168837f06fa24a463d88d48a570d94455441f84060d22168c41f0d0614ac16883890d42166c9b289dc92871ad49b0441f8a560e241688ed50b3648ac20f852b07120b4476a859b13ce15644ee48258d1e4cf236fc6051b8d14ae16883890d4239742fb86df0d0614aa36fc2d10712166c70489c28c630fec0dd452ba58e108c0908824883f15ac1c482d11cfe3b542cd8e0912850b4620f82d11155109e3388de6883f213c39583890d420abc1a2920f0d0248849cb841f1e06039c46290f7269e2324461922d2006231a20fc41f241e18c4340884f0e5621443e183890d420abc28285d10d820c8421386df0a5643dc44191511351109e1688426929f26bc27d89a88dbf26f4445934f22a226b2213cf550cfa109c7d3928c8c63107c907922106d21a04427872b10a6203416883890d420abc435891921ee4d3c48e89170dae10747de862f18ce11ac72286df0c1a18c4749922d0516194c4a7441fa41e48841b4868110a21f0c1c486a1055e18a4073886b274a14ac48b8de50796024c7c6819d089a107c15053a5a4420da49d1c0e72743382448e520fa41e4e844278389055e27542478563024e40f66f08e73207948a634990b2a41f483c9d086a1138e1a0c9b2520f899212ac9d1920f01ce249a907c84f1bc221443e1877d0eee0e2435082af064a1a14883922905f20bdc36183fb03ae041428187d9241e0b4a9d1d3a10df215ac38e855907120d1417583a11b314e864f093a11c12275480189c6a74337a44f0539f824214fa9cec46f0c36194a9cdc6350c9d236630d88d8a7331ddc1694c6787120abc63384890a6d44162a78db09f1b1a4c79983cb0ba23e3426350538a0a441487e503da07a14d2295c61f0a96404479a8c670a5620f46e48e0120a54e5e1b59220a72b182c22646918d221bca9c9c68524512d6636882010c3a17fa420c2af0da215042ac848d16b120961c482af0da20d4442085370f1a17c441250298da640a29c1d095250a109423253738a16164a907c1812705383e27c858092930fec39a47dd8fba378c70742d192924dcc90782d1068a08640738380a6e70d9491082d126e525261b2922112920b4449353819d92215c3c887e3091e158c38185f50a694dce1bd88d2a41f0b449078365138e488635086811c9d25263429372926f156478642d1926e0b443429396926f0d949108ec910ae3b542b0836524423b2442b8ed50402448c31c863505a21a14907837d126d250e4f789e713ba158c88f89d0926f24dc4a589491c12250c2b1893d223f125c9cc42d186ca0e2415786a1223e1ddc168939727020d943508389055e19ac1009395224618d431c9393091227bc4ee848f13a24e662859128a72f0df41bf88b8a72b0d949108ec910ae4e5476a856106ca0e2470789d8a72b0d949c9c6a107120abc9c7d3630cd54e069b99380a7071d7c0ca538186fa483c48c537386ca1a841c482af223e1ddc168c32505a14be63328532a41f483c1b2868325f21a8415783890cd612344f093638912379a907c37d0d060d941c486a1055e19ac907848d091624746f4891aa6c30f8c27852f98d42393a978c32517b9393e157838921421b8c7279390a417081c14150bf847a047c2cb423d8b2e482c2cc422f845e08f430a5053a17e0d42523c0cf24bd253e1c482af0d9a1a843419053129e291c192848b24c620bc41688231b92)))) (q (q (q (ReplayFast.packedGroup 6 0xabc35086c10ba2396c0c893990f1a212a5b7cb6f05a218b45004ff186d224a27f4c0e716dd1f761c787dc9c4b1b5c7124fc18c4e4b02775c559227d3b5635193669bef1a1c9a74d5f857e4902511c717144531ee3428eea8cab186c23787b3101a319c111865498cf104c2a1843a8c5b0dfc3168dc696df0aec16889c88d8b1ddc3e182cf26321b12511ca230dde4934336860b0e19288e3008605210114de33b85369423180475249518aa64b923f2c5490aa628423efc32512511de6316921a8a4f1f7c3f28efb1d9217ec1a743278c424e1a15dcb6f0a4e122c4a882bb14460c9c34186a1055e1b44175833b0ef2245c2a9892696df0aec7b849518a4e122c34186a1055e1b445b78951064e2dbc2a48c670576288c48e8fa70cee3a225b7c52709160aec51186830d420abc36882eb16de0c94931882f10460cec59f4b6f8576288c7b889268a4f288c2938fc10576149c7b889d492a30c94931882f0e56208c2f490f28ef30c949318b3f21110aee3bc8a23064e149c34184ab0d420abc36882eb0676319c4a8848b09ee2dbc15d849b0a9a4b1448b4b6f8a4e0c9c3bc8c6712a2288c7f88553122e3b544d94951935615342a989511cc51de6193852709560bac3bc82bb093613ec2a08df71be22dbc27d8c7a96df319c29384ab0ef2126c15d84fb064e15046fb8a2305d60cec1a2888512360c941c38d5f0e122dbc2144df794460bac19d85270d061a8415786d1123a272c192848b25291de663386d514460abc368908d083a3fa487b83870ef223944358923117210a46fb862f04124d4c49050f79fd2288c2938fc193a23f0448d508d94460c9c2938ff10a9224744e58ed513b93fc66338fe98e2e288c29389510ef2249a7e0c61925493b5619292fb23d11de61c380ed0ef1319e51185270d060b4435082af0da2275c494848b064a498c417872b104617a48798c671401288e1938a230576153c2a68ed526f226da76ac32714460aec2a7854109f6149c255849b05d64adc4ea89e11be231ee2af80ed18ed288e1938ed50aa61524511852709560abc3688c7b10fe26b44d589b3085237dc00f89b1251a4364461838311c931ee51183271daa149c34186a1055e3f048a58fa70242122463d8365070e47aa63dc6830a4e288c76a82af064e3f048a5841d094a04bc0958fe90da20d14175838711ca42346fb8c7b002221644489323243d31ee8a5812b025e10742148c7b1fe22332846d14b025604bc20e8895119e31ec2144ff18c7e2dbc86c4fe982420abc4e888850c3200841c388e51f06231c1b28c7a9f831524368888b139627746fb89db22a242344644ed59daa1a44511852713aa0abc3688f9f13e637dc4fc4ed59446149c34184ab0d420abc368834505d6254438b889f13f237dc4f9863f0d2a4d2c4f0842921b2129400b801b0572067c5b792690c0e4b440c74b6f8daa10743138615041e0e7a511cb6f064e149c1688e330aa6288c1a282eb13ae26e41d08df1070e03b46354e3396de1a4476a4c7ba29e18bc1048e3296df4de438d4a2385a20c9c4f185490a8e280495b89b8864f0c9c245848d0a4e4d8c4e541cd831607324a8c71713a9172638b89f8864f31ec29384ab064e126c5b886830b921a8436882af1df62542193c6830b920c9c4a8c84314450c9e34185c918f6254435086d1055e3fa429387a50f961f0c77d8ff9096a12c436186bf07ea0ca419385d11f8243dc5bf856b16e2162c2c78b6f23b62bba7e0c91b139e141488488c698f71a0c2e482af0d42149c7f484f718f617a43708845101a17c42cf86d509560bac4e88885139e18fc3579109118e3fc419d8fc112353fc61bd8ff0a2130abc846d2cb11c931ee3688efb10863cd4372900506d2221448d89ab22a2231a2e4d1410a4e12ac15786d1241e31ec15d849b211a27e43918df716f217244f9508d96e21a8415786d1221131ee8a08fe90d061a8415782eb211a488419d8c7b124d48867f49141211a1b4415789f9241e37dc4f9889d1136149c2559221136e17242b58b7116fe162c2c78f8116de2bbc28f847108da03fc08f8eff064e2cda2e4cfe90d5e1a0c35082af0da2208c98787c90ba217241e780ed09b148867f49141211a1b4415786a113f21a549078df713e6149c255862725ee2dc47c0851f022603b455d469186fa1a42907d1411fd2149c25586a1055e1b444ea868d0c4a423415d849b16e23a4a8a0c4fb1cc613dc7f48527211a2752884c68d0c4a3a4e27d868310463a4a87bc02f00561362829c7a50f8614f27f4c2d10da20abc35086830a4e275c245905314021c6c5118b7f1fd1414e168852713ae122c35082af0da20bac346862525ee0c7419d89291f830c9459b4fb58a9e26da722c05d1f81388e31985d321ed149e6f48526915f1fc42c045899c8a1f7a293c8af0b12388c2a78e630aa6149c35882af068a0bac44589dd135a18647da88fb070a40e4472891d11920dec8a7839f0e293ed671188af0a4e16242a989ad0a9e398c35882af0c8e1c541c188e5145e2322711c589115e149c34186a113c2388c15d84fb0a9a26b495b891d064a1b0c4178de1256e24741c39107244a2322711d141115d388635085d324f23dbc77e4589915e149c4ee905322124d7c15d8489115e149c35082eb0d1a16244ed86330ba63bf441a88010b76) (ReplayFast.packedGroup 6 0x117405c80bb18e6016c0168c4918e2062c0e385c3282a320222ec029179631c455f941308ba37ba332c6650c9a3152a0acc550c9a224aa09c029179600b46248c71157e09e48c7541184de0a8a332c02d189200a45e5826f03ce19928b6c023005245b2a07c21f027e318aa06c25f052d502e4839409871e23caa03ce47280b12ec261867ea8071acc74453d383be4f4aa00d041132101160c08047008a1d9c3af87ed0366426419285dea7ff02bc0bc51d9a3b21cc29fec1f71d694fee1fb84731dda140a9fcd3cd137d38e60fb8e38a7ef043c0bf53f586d61ba29f9c10f20b1474677c91d093372854093899a89db00cc01b84ec949b293450c854b14a94fc6281934b0a0d4fbe11093ed80d202ac04153eb85060e7a9f4c82f0d7d4f9e0338082a7cb04747684193844a064a9f1c1d505e606ba9f0c031006a0a22733c6511cce4b0a9efc06922413f66093855b0a8a3f629eed3d113f54f6e1108e50a7b34e944ff53d794024f567f88998a7a702bc19753d1920e0a3446a52158c820f8c90a53cf892e1a4c8384ee988163ba2736cebf1cda3b529e6ce6313d14f2e47d828d11914f263009204a3bb10248ee53c7a6961b0a298c55b0a6137ce1608df29e6b187c34085d3225a3cd29dfc66d0ce24efa8dcc601237144d634091348e07108c38153c58c8a106423448af8a8a22bc786ce730e563c3432d9380a78718fc35792e0a7831004205845ea77f00cc01b84f0a4af19e492b53bd8d720afc33f53bb9e22264a9dcc1310a7e27429dbc4cd09a2320a9dac45523f14ece17981b29fff03347ff52bb826237528c3c49f230d385e95d8e16a76311ec2c953818a963cd27f9c09d1ed23fca602c14d18091c0e322846886a3158c2479381207a0d4442785f70e0520ee73f8e6d10754ebe35285690e054eb632e86e2a757122c352866aa7531a8c3814b6f8c422dba7cdc63f1bff070490a472f891a3e6a332c0b90545197e397834e887f199432c865f0cce37fa21cc43f0bda10e296ec61f0a964b7284fc37d26791bf637e93a90cba427a9d4ce5d0cae1bf29d3c38922854b0e30c86e2a42f152c3744fd58c4a1c8a10ac2c3042a0d8a376c6ed1faa19426ebc48f0ac61a946eb4d19872234627d7cfaf0a61428636b92c294af42849c892170dc5292e9a58a5709ea292a9d2c53d12d14abe9578960883f3b1c20f5399a732258a4d3c9a713154e6615d8992934f0aec4ad498193020aec4d35397932e0aec4b34eef805a3bba9c6c39d14614e1e09390270cd214ba9b3c48f024e14d29b2c55b1ad93b7634f8edca6c70dac46a53618c7616ea7b9c69f1ee50a7605c826f05394d661c9895ca6a708b40558228a69f4d3c2c5858d1a114d3e6d6858f19e93e567478f94a69713ec731478187ba117a2cec4f308d61672197c10702f21e0419753499cae1c02837c4f520dd4d0e100838f06994cfe4a183e31f4a41ac0798e84a10b1c0437f85f721094cd602e806102fd12c624584b0a64719c433684f0896313d42585319852211c432948418d4e210297dc6a526694bde31a870084cf07f414682669e33159478c48e1a6b22382727c6a71c9d374e7478e011ba54ba62b088129c6318bc71852e58c322382899c64122654b4693a92cb9c9637da962d34320fd3efe2a48fbe9c63453c71844b7804e12da960c8e10ab64d6295cc3dd09e14ac630687149ecf3d9c6fb52af8576264289ac69d0c32174c89a512f8c3216f489786e0a54b0f3c2e9882aa52b0e4c4aa50918d3642449be52698b9215244ee5259a6fa11bc6fe524d8c8a117a920c6350ad21a9437d522b88be42de20083e48dbf46b4767813d0dbd427603e90b69ef7030c15247f789f236c22f3c7f71cd6427438087e30cae179c7bd522184462ee290fc075026546f620691bca43730640a98c82a41f15748f5c6a51025476e10792b8a2831c045b6884ea27f395c6fb511d823a0194884c40108161182852c3e324b1420673b90750f113bbe0e88eeea03708e48ad4c5b82c6316a7bec0bf05493d5624684b08a7b14f4500884b13323cae1bc88aa9d3718bc1058377103a024c1e5819d1cf2113229ec53d1096266478889e30a9626e4313853d109626647958f1113c615244e4854b137211ec20c8e9a9e571b6c4f690a50a8a153c4f1901b13913c4609892c68fbf0e94828453d8d02212c4cc86a105d614f44dc8f35108a210c41e88010f4a1f0c74789fb0fbe0dcc15b8f110642039c4e48f5511aa4aac4eb91091efa241c4f1821124ea04847af4f1193f61a0436086c3259a17444fa904113ae13dc8404b398aca3caa3efc6810d420bac19d87df12521b0436192cd055217444fa8f1109ee272470489e3091e2ce2788d04113ad14f6340911d10861f0c3d28f110ba227ec88185d30c4e27244fa904113ae14f493186950fbd4476370861913f53c46422884310021f0c313884b133210647dc93931252212c4cc86d905d6241c78889f51c5e085462689d71cee4202884c6810c6e49e414689f5260239a287bc7e3267d42361738de4a11320343c7508181ce27227f4ce0913c538ce20985fe90970b44157884b0d023fa43ef8ff1125227ec8f4911d10852dbe100836b246d212e1688e330fbe2dbc46a8929109628022e5ce5b22b6172a425c20106ce42044178de110954206342820106ce)) (q (ReplayFast.packedGroup 6 0x416c90a89f10e0218f437f86a5102a240c4b28e8d13a519a6334834aa42b18e49d44e53a87a48542ad8e530d6627cc38b8e88a87b156c72989e4a42b156c72989f10d663a2434086db0ab6394c3919215287a4a5c98b899113de23fc30c838b2072039c490543d8ab6394c4e05215a52e15244f788ff26fe191441e91471d1e38044c8931b209226c41b58a2f1199394e7298565242950ee0859188a42b50ec9e18f9f21b248541c1863f228e4a5c47c898b13a2274c09386190d0240e448d910f091244dc4d5841924fa45fc23d91eea26f104c9c0854b226d485690a83e32506128c0e0830f09d23a142c58fa4a8774a5ca1d4e539f3e4a5c2b28e530e2e50ee99f89cc9ca73e7c31f90d90706451c94b890513d6265c4ea85c9024e4a0c24b900b13fa271c4db86831ca54cfe35b864125c248541f1904103824a0c33d8f1b084a3e9423480bb1bde189c86e5283a08248540f581c107c61adc32092e1267e139c4a180f302263a147748468890b00b496491cc834f0dc4242820b0c52069c941526b851a49aa719c6cf1c654a76049929d1f3910e60118027087110f630f843c896b1a1c2a484b50f8a4dfa743c1ef067138de2b480ed1d0e38da069c0d324bd1d5e40587569c6f15a4709443d8046009c209854b087910e62378438896b123425a4d3d930e0da448b4ba9975238dc6a384311a7938de21a8e3697532ea45d3842f174950e65d782211a1d44569c9911510594d1e36a9346a86f0a1c8be543586e60ba29a4d34925853b2e2058eca9e173c2c0b5815918851cbe367872ea83b046ca0e473f81521cfaa06c0a528194e16155938486a31a941a852578cfa495a777c0251ddd420631a9080841b150c1065409872a50229fac62127e93f762b28fdca25f1a048974fbf8d0e3efa7d1c55d1f45471e1f491c680ff109403f4b93872e2e4a8e6c1d123994cde25093369f671a547d9510f8d2a443a174c69505d100e60158038a86719bc338866d09860b9298ac38b2629388e34e8e22a46b1a1c91a51338d6a44ca90cc689243144563429114a50f0dec943514f86f6453a8b9c69b22e544ee2ac913a9f47153c7d15431881e07d45c3501b85ce406a9c3c431000e1d04042800500124e1aa17c5a9285b170c78f542ba856339c684817117d150aea158d9902b23062a15c15d02b6301aa14c72b1bc20aac87985ef0691491e18f831701b2491a717c62b1c5d509e08481070d8550962bc8cf4a84711ec7a084611416433aa10d2e51cae483aa0fc30b0cfd44ae06a912b1ed150768b8817e9d3f170474f4697856a1a5aa0dc0b91ed2106413b46978d721a5a8ecc02323b150661d483e90779505e2d4867e85b307a408b82d90671470e2608119238550562608119080e148aa09c05d00b61792a07cdbd1c2120fe3408689107d4a4e112918c9c1f1edc13e8e029bbb1f0c3be86a1064a4e4c17b85d125251fbe03a8ddc841b11bc79f85571d1e1fbc707408f8c5e0834047824ea7e704e408780d501ea4fcc8a6807523da37a4099473f8e7e45ea03fc213013601fa9c8c7911d921f8c42485330bda1b9a9c4c21105013c160198f049ea71a1c2a48f5324b54e1e013843107e23dd2129c6010c1a094a6e7cec71b9d2e260a98b88a70b1a241b49388a5971a249bf512d8c324d52890c61921270e1481c507382b205ac6184fab8aca3cb27b3c48f0a65343669a8bad044a3432736c6010e1938de2198d3a9bf715442378daa9b9b1a942ae913c8dfb0dac37e4c71a5962022636c81318c7395c9bf4c498c6a0e4c7d54c458c6a19425dfc6350c3244f2167c32505520b3a5c9d05d057a3a340e186b71b992afe3308812914f11bc896489389f21a7c36148639bf63cfa430c6190dcd217e76085fd270d21760b3815f187d216e5f28163177d1dd635890928eab1a742e98efc8ccb3d9c73b422385561a2c2a9861f0445117635c8695056a4282111c369270a0d2a0e3c6191d0502561c782ab06d24e4201ec0350062184c30582888073071c3138029179631c422e8039190219941114039812a00f45c98039038e00a45e5802d189207ac2d285a718da3114218885b044241cc62a4223807a2e4c453843318f9025631481c6807b00a45e5917f007300e404a8b92807300f410c803900522f2c0168c4904de31541108c45043f0b9c8ad4095828e00e201ec039038e00a45e5885f172602d40368249043e025201cc02d189200a45e5826f18aa095c002803d18c6088c01c9121172500e601c8141187d087e0168c49043e070c94b81c7005e18bc4318e6d10b900e60168c4900522f2c1378c550072088e0e38029179608641118b930c4e425201cc029179600b4624826f18aa095c6388039007600f414b87750eaa05e422b8c730afa31f210fc029179600b4624827d18d209bc4498e19043e2afc125813b0282218255fc21f038e09245c9821910bf00a45e5802d189209bc62a8257000a00f4890421f805a31244498e19188a00a45e5827d18d209bc62a885f0442087c5c98c63281e0514430cc2b029e30fa42fc89300522f2c0168c4904fa071c3008c7110ba217c55f88630e2a1ac44308e370ba6320255fc02d005e39b2449cc71005a31242e18c8100522f2c1378c551126193422ec45718e5071e0148bcb08ba02640148bcb18e22afc8c780291796) (ReplayFast.packedGroup 6 0x8de94b917e80e308dc7a38070846f01c4391868f028e1bda05acc2502960544639407180e2425431687230a2a145c26084c301c2191484a86d5006202d47e18247046e0664a424bc1986219346204b91999619346814071a21201c20c6d22922b501ce0158bc080e32e442c5850b00e21914232846108420a24302861300e600dc0c690d8977b056c5de418d8c8a1b5426184bb01c2387c83482c1058606349f54caf8bca07c49454b91972204640a385210d6234ba5c8c72301821c240a392051b8d01c605f917d17224364038862d0e46142c144c64508ca118421083e480e33df414f928503ce191c0388288972302fc8be87090e0e32bc31687230a16145ca298b91198e1192612ccb302ae3092663c42128bd32be38480bf22fa4e0a13bc277053d289e0488a26983f307c0a88c549943052c0aa81571961327601b8460991f0d642148132984331740a88c20987330e49a78163191d313e38b835307012e9e322934086a71b5438383530cfd2e969a38f891cb52e460fa9464800f001c6a08735804e1cd43a08435233600247ba43bfa8e227aa002c3f1005600145c88c51077e313a1f8c3f119412e560838ba9174a009c0038f750e8200245ca8085174d2e560839387195e2e525d2cba523b23272662cb99198a30c46748d4b198d35063a090e287f3379c09943f187e20fe46a04cd99982193466c42c7858e04caa42ce850c292f06016802917812e260a58b88a69b07b49a691c4a8a700d40f38064a34b039c48f4f0b816e4fda657cb9902962e42603cf0b180e339c0a98c6a877f10c48d287410f3e0efa613cc2702aa32ba6a5c103270d34ee01894529943352c1fa8d3a98a7314c0af8ca0a907058c60c5481a90202a40588ba6a9032e640568cc6a8ff3a147014b8d971a2f6c0508b98a8fb32645f4815f188551ee62b81571ab12fe6a3d815302ae2fe2a3dcbc302b631526a3d47b1aaa15dc6a3547b8afa15c46a440b5806202d40324bd390ba2f4aa3cc6d501f603dca3086b30b8151de3408994a8eb2f6c618816d19992e3605480a3171951ce0bd817d00c9399e30c86811ccd46560b18d5880ff465403e807e9bf751c46fd8545135951c64d7854b13b151be2a28db6a8db180c307844aa87b50f4461546b851a240aa34c865051a2162a33c28d28ce23ac15788f29b9f519c45f88c3116e23441018dcea8cf0a34a1e88f3120608046e754658bca4f0c0325463806e0ff403245d58bb617544f84c979882325c0b18d06a8c31b5407b870721dd517e8eb84609c37031470d4f01844202225c5c10907f63c02052c0a501562e2aa1cc16d17d1509e0ad81531901507e44885d311314eb6465828d11f946761be8722818303042434d2f8e461c848ce8dc69a37100426f81130a413456a03869517950b7634a82dd0cfd344e68a8d1303c2074c68d4d139a2a344c0eb8d2e9a2b07540f181df1a29347668e81d31a613c7615e8f1c9c6f1a9471b525789f23f72809c2c524ad23b61ca839311d93e3e2468f8e9b3f1564809942686530ca417c81050d8536762cf85d322292f2e26e941e90bb216c42e814b02a22f2a42dcd9d10ba216a6cecbd1183a05b464a4bb982861bca5dacd9d1b3e2ee42178bb49b3f10c42198d9e9b3b36745db84351b5534361f89386974334345d09438a643150499050158a864052407c203101d0f061e08020a37b10142434dcf9b9e0d3a843c36b040218849d683489f9f049c7478e011f9e372a473c6ad091e152c47344378c3620343d98437210e193a886c6950d6e443282ac11b018a46f281ac48f0aca14ba7a8c2071cd718a430a47018ace39ac2a4848d16da40d4427883d0e023a3c82a4e6b8ace12342a48fad07260e3c1ca932725f640d4351883d1d1e39ac090890312ca41744c88e8d1315392e2a492ed1c963d4237ec2010df9448e100836b224551761b891ec9dd300c4774545ba52e1c82a2cc1ed04720a920c3c1870351515e339867d098d4d768779138990f1b2c9ae485d829a21725e9cbd3190e054c60f4dfd89ea483c2ae8dfca8ab158c40442c7802e0b1aa29c0b900c929065208a2ca8a318042e74315806600d418a42c7802a0b1a990c55b024e4c84813544f806a07ac032538b84024e2aa26c48108fe0192a25c6050c0200c401b8468997f0abc100884c996b329465a864d197d29062b0855f0ab629029f0c6070c024f8217bc6a705ed4f1e615815317ad09ee13d84530c29393e34483691c9d4eae2b092f68bcf0e3c2b081270bcd4e160ef8efe8b771a541ba933c89971a7c3ff87c3206616ec26586bea5f31a0c9e34f39a6963ce23edc7db1e49203e31b880e867b187436781fd0c6e0a3432988191ce64be419e51138a9a49627e6c68b05564eaa030c0611f99245630f91131e7d0e161c29384917722ec1b5891498c7318c907544988de26b2a23c55d0ac6293aa21d443137a51162a589a8a88715242a989aca3e308248f854418d721adc740543f844245eaa14c1f303de092a216c61b101a10b42ff54278d36156437d518786d250a27c8c49f0a7e4a0c8c3447581621b0c35f942708e917c62fa85f11f2150f64d9828d11e94ea601a818508513e3e40a85591f1d4ce640a85592671415e2ac88150dfe1c043f19056a42b0ad417451bf823213048df5067871a419a40ac55910aa))) (q (q (ReplayFast.packedGroup 6 0x37ba5c6cba9192d05b66288d4902da2fca128c25104962e7c0d18e591d9e2e52052c0a5171930be61781571979307e60f928099672ed45d088c2830f061c30a4ca38d2618a484e4c8d814602a45c74c6f9812054c63744a9876212a23f7c7ef136d0ebe1d784a89903271c2a289bc98e7062c0e240a5815e0292629c101020e3182627c64d1b3530de3009394890b06042424bf791960db448f4bcd891e4c525ddcc5317ed2ede5d68bbb0c9a2eda3a4d443138e26dc2a389e08b8b36ac6ab864d1b7108eea3e823b17b2054c61745b18816121a28dc1f11f1108ee0a6814b179d033e67c8cd080f332dc0a58c7c802f0464002851b000a2e4408c8645002e033c09e85c508c2117c03a8f6908463a5c0994017800a2e442d881190c8a08ec39182490b8a147c2c78f4108c2117c2078407212a005c302814907020b9c3a440179d3a19148a38bcd013a1c1c00c801700f207149e091d708bd2f3636a8e9d2682181c6f749158a8a245230bc54f0a82278228dc40b0b16146a2d8c71709350f0622490df0832101c71683ab08bd0eb64898919121e0aec4924247a84e0eb45e6418988360f040c4423b848e024c11d43f1a72e271a11dc24707e2001424d81190b8a118411b86450276147c7c08407081e1c5c2c786d50a0a42cc61b823b1c8e19cc1c18f610b6225442e98617192d254695789c081fb033407e45b1924a27f44e989c5136a26544b2895113fa0da44ca423b847608cc96985b11cd530e634f869d139d30de36a87150cda30dc8594c17982e26bc7da89a8986f16c48534c17982e27ac2a989be982f15342a889c6848f001462781190a3e103c1238c17019e14140744c178b1e05225e0c26d05452e661398e02848f04f41234735a52e458a2d8c40724c90eb60ab8c168493018c6464247848e001439a4247848e024c12382490486313c002858b0b62101c8e083cd075a49325c8c05d00b2147a123c005048e1cd62078ca2848f313c0028c730c521a542c7858b04320464723851f0b8a0f9c203916f0b6208e430b82470ad6333c5c88735187230dc5e0864d19b210bc01590cb173131ce0028c730d5e323c6404ca38232147a647c40f0bca323602f851e9903001408c851f080e42ca639c0050daa0dec06946179752185c60f4c59880e0ebc8e74c4f800a126a60fcc1f02ae052c6514c41847e39225c8cb9119e530c618791d6984b07d469d40f7823e03da5f7c419247d2e7e3028fde8e6b341c5cf8cf71a061cd467742518c0209425e5c68510464fa211ac2351f911b26317844a8d8f1b1c32b86c8974b08048694ba391a222f442588be973751ac4684b95a346467c09948d98d264392231c36d11850a0e323828285133a142314005851200142c7811d01ce05fc02d88d9092e250c39194130d1e18b45d248d9800a04742c78fd08fdf150c4f047ab926624ac2a2892c8b4f0e64832451792ae11bc4af43f988363e721dac90f06da22f21c2c60525bd0a26002811d0b1e346c0bf80c5016e1182122cd2d1936059c5f740f7a2de1482002c0e701ee001419d86b3060628c20c4c02105420ed207bc0f7000a039c144818902261a4ca3084970a162e5207bc0050226091426180e101ee142c61242898f6e0014070925c848b001408984070312091438b87b70a41091600284bf022651e42858722831b186430e88d8831312fc08986d50e0e51848778bcb1c8503264db846f13d502d634492c2800b039c1c28005023e07bc1a14071802e145a002c38500e2039c260818921b20d4c0c684c30976046407085a70a16162c28a87ab000a04f407390d9016a382432282890fde04cc6468f68816b016c06491c500ea45541fc40058b16344c2558245016a0012122c2471a2630c46748c39178200ac12247aba1b207b46394735988210cc3d545a789820e140c490d906a63d2c3914353881e3aba0c4c4c1070a01c407384c3097603845ca858b0a2a0622122ccd917222f043268103173e1cd467641898e2e1c1c38486d50cfe0624122814906b2468494b83530b4e07c42f2807d2786323a1a9c6d50e0e19fc1ac812103120a9c224934d2166471402d8f6918b1091636a87070cfe06241a98381046a091492a93c320d12e5638386d50cfe0624391862d0c4a49221f8c58b286d091e6278b9a800b313c00283f1172a34a41238c4f19022e8a646c13d1d2d317e742845e8f57134c3d5424798be091a5d1cd27270e2e8a62fc101020e312c3268c5e9903313c0028b94986f32346758163186d31ce69d8288800f10d40034c4f815e52025cdd481016602ac5cd4c2d80324a2205acc2d016930c66679481198a3302616c64d17532ea40a5815119012ea661681571975185e32680b4880311842008288870b01c407386931bca30c486c8c4f0b16145438b84c10b6616d47e18ec30bca180430286070c2e07ac6df87151d9e0a0433c838506c604f41ad4385870205240908c7317523c849e58f0328ce152c45f88b7117a0e1445c4c7391ea26dc4ab89872126245a627cc3121b21edc39190d71cb530c66f2869300e21b54073870718621c5c25d84c101c219fc2da8fc3054e18146278ecf029204841ac8c73252e0a7c099807518b331645fccbf928e931ce1ac82c698b33c847818dce98631a4c2608c259faa16d228bc01b0265091e080810718b1) (ReplayFast.packedGroup 6 0x28b46c4461793d6263c1b4891e8c1f0b4415d8a368bab143c4fb45c593ee258c19289228a1f4e644e1450d98fa4b9c65b44bf8fde15142a889ac889b351c66544318c2e3202210c9970a8a263220dc6210402197a1fcc38b24310f764c9884b12c50f062188bf0874f00c464e41c1838200821abce8508c90a662ac8db684ef0e3c4cb426b8d9a1a8c7b58ebe842b04845d2413f9bc6419a05cca110ddd005e1e083a70f6e1c7c00b93e504ee04fc286850f01ce50ac01880b91a76514c0f6821500ea48041358079070204a41ab818f07ba062210ac0170a1e14349f287b70e3e50ac69d81ed184a00c40738299013601e41c08833042a324c16283dd87ba008214cc8d9053d04fe1d387b70e3e005c9f2827707f204fc14c8de9140634146cb815d1b6d0fe61d387b70e3e005c9f283f50a7e0e9c3db871f002e09dc26f83f90c92117c20c8a03176d0fe614f837b1c8d0e9e00b93e504ee1c8c79483a704e6118426f808e853718647544277802e102c86a841904ee0a6c315841b0f6e0fe43908f2288371b4c20d826984d209d430a429b9b7a40a482f4277802e102c86a8de921f60a6c3db8277018e108422b844d18a23ccc628871f07ea4804662826f1452148c58d90ed1b79113635a8e7d22ae5042210c7b70e3e301a14dc277002e102c86a87230536017c6de811d20be45d42ea90ec86ff2f8c5528c7d02a6304a14dc0170816435406381e71cfa46046288f3284ef005c20590d50832137c14d86d30c560dfc14f82771c05106e1bf829e87f31a3c291429b802e102c08984df09c2137486a841907f20a7c701841b0a46039c1c08c93053620ca20dc66f0ce61a54a0343f9a1f6005c1fc87b70e3e044c0198ecb03da384411f823108361164a15441b8cde16ba1fcc4df002e102c86a841917320a7c1fc86d51e521c2462043f997320e9e14f837707450c660b38bde84bb348412e826117d908d64f48e631409062674292b481a71e9c1eb40cf90ba216c9e381571779023e0478b9e818334143758c14811f2fcc90d4017828e04f465a8113002e023c0c480c10a1a346c27084dd01a6033c29c8d1b0226033426084c3046a2ed43078af6846b1b4c7268caf22ba51420c4c13d01a6005c65a8d1b0632033e8dd8460818332d40898017011e346c0698a2722b2044c27084dd00661124a3684bf217a43bc64980f50d2e4ef41fc8380811f034c7e992130a4617140678251080e15c44f48e63063204fc2248bb51409005e65a8d1b011e16c405d860901a63ca420580c10226148c1d38de921f600cc073801701aa50ac1aa83a300e251fa00bc4dd006613042108fff098641c46f980170701023e0a38cb50226102c29180e701a6346c1d384dd006613042268c371ffe03342619071277a0e040c4841b046a023a1d3d1590d1e0e9c2d84cb5828632d2663c627217532d609e8cb4998b36dc682815718fd32d606983f48783034c7b843a78dde02ec8dc4319819e32d40a8825085830b0418c40d3874e1c848ce83c10daa1ac40694cc1815a343265fc635269132ee33e924697e30fac5f84c5986f638c25e0d283226512e625c8c5883cf079c5e04c9981563c0264bc5411f1d2176090885c99270af480945e78a8a179a647c387197d321630e926a98df074ca064c4f83a242a22d3c6b30b4d1d1e0e887468843108499b4c3d862a3a7a132c63704c91b1631286c4985f0dcc98446ed8d1a1bb2616c37b247130a605491d890bf156c42f4bf1815a474204ac68901292f6e3198f3497871b5c95f4bb98c2639e25dbcdb7197205a46cb4ba99a7232945d0c1691ab12bde6db8d0502a232e2561cbf120e62f0c0aa8bda954b055c0ad8bc8943b313c6c646eb82b636da326d40b28120e2c4cc460f9bf626da304c6090c1e11a2226c6030c1e1132278cfa1238213c22eacaf71586054c5524521943a27aa212c7b70e410f063758722874f0014390429b8db2405a14cd0bb219e180c1e042519b5a431c6ac41a39cbe395462241338346236203cc29b0532019200bc42523c9003600b8f9f02323a24322866d001a323c28f8407278218142d6400d802e46c41d3800d02760fd2039c07300f205440ab8c2880e7324c61e81631a01003607380171d121acc07083a71c1246c408c8f9f0c9a04f40068073081e504c1a98c5104a23da45d0833b1172234497888bc80e7005c70480e10c9a0034260807324520a7a006cf9f1d56487c616813300e242dc006947e814b02ec7b440738c9a039c00b8e890d660cec1d384c10c8a46c408c8f9f1e9a16cc3028e19278214842b5859909023da405280730ba9193600b83a723620fd61fa8401985e052c0a88c8287eb326462181631a110e9e70484c1002e3a24359866d235646c408c8f9f234e10045d48031016e026c13e8eab04e604d40a090c90a2a039c0708143177201941d383530496112465943a7867632d40fc83a708922ed44cd8f0318de34d43268d7c874f2edc2558219033200841d3806908922ed4043899b0e8234f43cf8d751b160fd41dc46f38de61bd43368e6c98df36ec0b18c848bab2f745cf8c6f020e009c2ea4c51881e3b0a5f9c15b02ae2f3a5f3c0a9010917565fc8247173e07842ea8efe975319148d38401016e027400c84252455091e1238be6973f310ca1c8d08972b44d44a8427b84f6)) (q (ReplayFast.packedGroup 6 0x29265288565149133961c99142909727f44b3884b132d336e1ca890291df0e4c4774ccb94a225d416889a2933b1a049bf88430f8621144068619226a44bc5ed927f259a00b40e984711339328620986190d964dfc89b8fe71089322e2b386568ff71a742e987fb26c132066658be098471a049bf88430f861b2c31985d3190244ba5f0c69d044d26760858d0c92df159c14d460f92de183c4ce42278c66089a5e3cc2317c2056c0ab8bc698473f2c67e4be59bee26ca5e5c59f0ba62f2a5efd13f24812f5e0f08f5c97ab108c9754bd18726259a57bccdb118d0c660cc8bdf15ee3284611417182ba2bda0b2c31902ca05a40ae817117a1059618c8bd7192a05945f2431999ca2f5418c8c8a97ab05440ad8bd499cb2f5c6724dbba3660e8265dc38f1311218e2a18862996b016c65a45358ac614d25d2c369174929062798a4080db00c403644fb89f6444a0c4c3a703112f7e0a88bde986f020461b4c2f818e46f2606c55f1fc912e633b8cba85fb19c425c42d985fa0b62220c4411819195e2a58e611026195c209866121ee14b20dbc37b036d1b1634286c48e6b1a5461745f38d661cd2194c6a1065117c62f985f09b7315ac79c42c7880650ba06dc0db058d1bf631086fc890b009424240d381a61ca26d5d45b053d281e063840b1dcd1f960fb9082897f10bc3f243bf897e0efa3f2ca070fca28826d4c87910d60da444f4da583e20ba268ec05700a2121a61dc107187530fe61f8d1c9877040c0858c3a803f396c7a581a9003e0f326c7c017001935fe34d91170d8535ee6bc93d898df346c48b477393fa249c19289668ecb074c12f8c6f03621d943b946318af618c2697c4eb1a5e19f48074a3593d228d448f4d798d361a9c4b24d4b9a42244a6a3c11722c12e6e5cd89f69a83008478d92b89a5f19b433884ea9a5323ac7c689029a4f08840ca4b9982122e62283c3f708e63bb42834a35864a257a4c0c981146934864ca832512a5346e4da832512ad34361fb81ba8a0f0fdc2834d079d321c8a0c3c1f10c4e061a18ac05500a60d0c18a48638aae11bc43148118d9a18f40fe88109a071a6c3408c6c99ff4f2c4ee4243879637941218bee8a6b123c29a4cfb93664df44da4cf9891e12344dd4cf792322714192895899e34df467889de99e70a3447b4cf1a6f64df44e94cef810208aa676c5d11ccd18ee2cf863b1c6533ae48e895d064a277a4b9c6a512e533a6196920c98bf048489b43dfa89a317a0e0c6b725e6465c1ef81c099c71a049bf49738d4e25ca66fc0ad0f79269e4dd89a713a533764ae89bd0576277a66dc28d11f133665c885948457187414681fd045509ae2cf826a99973dbc9664cb583ce07d49564cb1a0be3842657c9a90576255a64ec6810d7d25ce34d897287130e244ae43f187e227f2648c6d105561a2c8454bcb85562f2a2e7c643037e173a3fdc7fb24fd321e1548ddc8cd319a495e4c81a59a0bb42654c698c4e31a2248c5a109223bea63ec7fb0c9d31a61e5869324911cbe428884f200e1cba267cd8318ca133c6c4435185560d42293c2ab0d0a1b442934c638ba6399a628c689190d3106340848f226d0e3635682af1df504fe1c6813f106130763f1884710c128de8338de3146d2126764884910c12c6e3099340943b287469c4199963606646724af797be322c0b78c1c85830c541604a41948215b457b4c3f83aa077c68b4c37991a02845f44c358a9a150c4de4c3380c243e2615c9d513160da448d4c278e3a271a5decbbd1922338c0b08c3a982710147d04c0d880a4992035c06900d62e3a036c06d22fe06f40104b1b83322c6a57bcaf71aa9301e204944e980b361c9108d56944f289c6c74bf3871e261a5f8c26907452f5e5eb814f18092f5e658815917ad06660cc8ca1185605746114a1b8c32286a5f1c0c721b92f7e0b181691869282627c84f5141106660a7814b18d1063e0cc818e977b3fb46134bb79b3205546414ba58d120aac32f4b99820a2e625cfc01b01d12e660858c32963732540b08c3e95ef35442bd8ccc954b0a346664a419aaa353c2ba8cca946f0e347664a2d8c923d42514c54f18c5289e606815919f5284634090428afb1a6c87a86c0853322ac14c45358c6a37e429a45778afa15da42ec85d137613ec4e94a0592461fde237854d1bf9108621087f690bb13e427a89c485330a646e1885d139a263c4f689eb13ce1a9431a80950dd6247a42ec71f0cdd1c76462836b131119be337871c90b7213c6f0872b210d1fde6bf8cdf0afe35ea2bbc7f710ba15d42bb8da48fef33ec680857319e515f642d87f6884310842bd857d1af121766d4857f1b5d1fde3fb942519f9216e2b685710ade33c23fbc57b0afa369a14cc2990e3e1c7438f8a2d1b6d1c766828db10aea36da14cc2990e3e29046c442998e3a0a6438f87f710ba216c1df485d939a27644f688cb25f60db48d289be90b71b6474a80930c5e05248d8941b011d1fde4f5871d8e3a19be3fb866e906724741b688c88cdf34242bd8db2884333742bc8cda853319bc14c84208fef15b42b88cfe8843275450094470e3a3c9c4fe42998cde108414c89d70e3a1fdc4ff429988420a644e5871d0fee277a14cc4210e3a0a62210c4210e3a15144ef8431139613e46c183690fdf039c48e466f8cde1bae4f48e6301ce26fa337c71d0c2e) (ReplayFast.packedGroup 6 0x25260198949179d2cae43582cd80662f3c1668be9129304d4269d48317b10b3602a82c900220b345f581a926ea18b4269803500661aec4a48c031b5221bc9e78884929300cc5e7813d11bb052c5ec42cd80660b346018143027a08ea269c033179e00dc60584d3183122ee01a8bed030200cc5e7805100aa4dd416490990eb21d743b0874127c6326412b82a3049522a61fb810b0e6522360168f5a84970cbc668824b111a315a26fc11923623ffc0668e471c7e1374815434782122522125c24b026a329426f8f0b17f6050c69a87e71a720d1c454830d057a345c13f826311e522a60668fc68fcf0c2c7ff44df89be34c459580cd021e1f9c89c8fff1c7e050468a830f175a354c6ab8d17187e042c0168023021e092c9fb90f9013e02dc6a68bfb1e1e47523f3c1351751137e09a8ca5019a478c5d08d3884973bfc62b824b0fce354c0858d31019a478c26f8ba88fcf137c5d48eff18ae23748d88eff18ae2cac28584e109ba1f9a26fc4df026a334226fcbb904950f9e26e82e484973dbc1258d530b1a3bfc62b83e709be22a465293f308c122a60908eff18ae092c6a983e709ba13842858b2b175223743f3c8a90cfd0f9e77f91b118ad092e77f8c5723623bfc62b8f75026a13cc7b584c91aae32946ac85290b2615ac3f3850307ce0fec1f983ed1dea356c6a18d4503e23d1425e84c509ca3dc477f8c57026a14fc08680cd01ea05040a180e7208a092c45d8d348fcf3bfc62b8b2b026a3dac6ab8ca51ab214a408680cd0ad61f4c3f3855501ea38fc0a08bad086a350c7a2920706162ea27bbc40d289d3dd627985969edf0cbc6684f6b8956355c6a984af1a863d161978cd1026a3bfc62b80cd1ffe391c0a185931752101477a91e3034b069490a4eff865e3344446c135232a3292197d47b177205d45958f451aa635640a8857502ba329469c80d523c634c47ff91b102760bac35c830f06162eb42cb8c3f004602a44468eff065e0fcc1648d43240e391a7a2cf451a72044c5958d5902a232947838f7720b23d2e1858d149e8b05746ac4bb99656042408381011aa634c462b881d9ffe03348d8830905fe50cc26e867e84eb39943058377177245547ce8e9504ea0ddc105881d03da031c1514bb99e2a3a6c5dc4f15858a04a47b04bb986ee2ee474a862f0db23d146ea82691e293d1674a86d921da04a478ad05f01d139d60fe828d04c938ee09c8e9699cf3cb44924c7d8c6e174c63e92788b3b214c428880d0f86193c2ce86be98e7190473e86151cea31ca63cc56513552f361b18139223114861c98ce6886310c42904bb1823e38ec8d7494589a6133463c46bb97da0bcc5e742f985f21aec26b48e38c8a3fbc6f348c18aca2f3245dc8e311760db41b488c091c72694471836712892e760198f14972f2e745cb814f17613ce624b868f268d37467b08dd11ba91cbe1968d0c8be317c43974f3587963dfa797c127091a159c81e4cfb935615a467d884f1bc23cac9bc9225130e245c9bb88c297e7230c4c38bf324f51f3e27a85410f9d0706979803703813c9e340869b265d3c8e2a2885e9e070804155836726413ab683a8efc97971a745e547cf8fc61cb43e791690b06052c7564f01907a4b0a706c48f0aca3f3a12ec25d1a7137f631086e2842b3c0410a88ab1e560d944c987dd1c12277232cce0912b9085645583651e56039c7808f2f0b161a3c7dd850b1e8a19644688925136a274c4ca82ab042a0e3c85142158402187431a8e0d13be3b3c8d6841104291966797858b1e8a1894795868f0cb2174426085ac8cb33c0434d80e71e5e1c5c28584f30cb2244c34286bf105a372478146599e021a6c31a80e70d1e3eec2798f2310a621443e186bf0cb21a1448b88b91bfa080471993a09e473c0479787170a163c0e9be8e0914913c0679787170d1e3eec28589ff27b2039c7808f2b1e062662780cf0113f53c0e3478f2f0e2e039c49482ab1f7623541b3820113fe1a1428589d70d3e13cc35f882f1bc2409c7f44f018c4a17442e98e5b0b5a46644fa4eed8d6e465a766d2e313211bb68d7833a832306443764ec3931a262c79689869d5f26341b588c89d534d8c4cc4df39be60fd273cd03711f129260cc8e7913c528ee51d8a489d3f159c73cc5691395339e1c389989477159c2b48a3a98d73664673815718d50c668db831a8333159c2b289d682e306640b883189cdb0da448e4e678d2a48f272fc95113e11e0674287810041062625181bf031123be1ca88ee99bb0e3c94a438987122632515ccdd131925d651589a313ee0aec4ba4e598d02271272bc3e31f4a3b8c230860500b237ba72ac39511f539262b38d029bff19047d2912907c637fc2518e8498bf0dcc62f4e198d423f82404c5671c322022718c1270d0e0aac1b486e91ea620f42fe93569c5b0e5447a4e198fc6215497b4c5f8d2a0adc7d9900f0912317a709c6352281380e2e885d3280132be65789869bfb186c31188ce8c1f183c4fb4caf995e26d26fdc6671c6537e624b9306902f4ccc40b4df39ed2023a6f1c0a5011d377631a937d1c26260a4b4c39112d10bb63e186190d0e18cc93f912f226a4b342e9903303a600b427e864f05da3772665cccb13ed3776059943a9b9f402c4c84dc39cae4bda397c72f1c250d5e32283569b7f201c8f04a51822238aa4c0c98113ed))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512c18e46f3874e091c2cb813928961bd2123c58b048d1bbe3b98cf70a9233aa267c86f1b82219219cc031006604d41bf4247842a2f7ca2586ee807b229401e83a711ba16449e1805780aa015c2f2803100662254a0f824685070db442c403d914a0154141803d179e4f0c01b80350066015c4328891112a21bc0d68f290bca507c442800d1a462514692403d873600f2141c28306720d94267838128064f0c01a8031113e224444a887910de21ac319912110ca191c905828b18c6226219cc339099f500c43c886f01ce220c15d88988673500c9a282831b520154029833900661bcc4398871001a133a379c0350066319468f82f31ab90a0e3bc805100aa0a9401b8035006246ac8ff94030de60a0c7a74bdf80a6015c5ef4beb8d0e1a2444180e710d52f3e3598399179d00f601e93e11d412fa60fe863a97bf4efc28f4bd9a13242ac8e64bcf857a3c4a276c49709d92ee69be869b1d592eb62098d9e948f04c48d64943948e052233dd32b1b11182634d91250b3516d664485139842055c0a58ca887bf144c820840f1cfa07ac35a864125c216d44a1811300ca0f7c230809917810f7e2da8943022641049098e7d03d60f7c77486090d2606a22dad041092e484c24b84a30ce2410473e86b50c824b841ef827908be40248ee86051d0a06142da42798cf619c473e864100c2106431384690c2a09e4639451387be41042078e7d03d61ad432092e1223e3d04289944d00ca117c23091dd0c0a02645e091010ce216d21efd0411cfa07ac35a864125c241ac94181810946144c1ef4b9da08239f40f58b9d01e251346ff4ba9853e4f741254ba1800a2e3e5208d4f1aa215c46644b2b8a8236ba55fd29b1f8928a62e889230a0a233a45dc41901ce134c45d42a3996a0a8a4a4c6951db219fa46ec031006e0e9c9e28d1c91773ccc0c38de48be340e42f88192909308041b58849069121a6704898c9083246c4ad832513a51cc631b939c894f382425285e70dae27f44fc8927113e265c1f889c7252e24142118de71bd2191476f8489094e275400683830d3e13dc6488b4b10820e022f3d0971b521cc421482090bcd1cc630b873090833b6c735463d8c7a4eba3f9c11b0671185e30b93d50c8a108c6d490970dae10a41048e6a8c2f17c41b48689212e1fcc69e8de9145e38246158617131228a44c947f38be20da44c984230be20da47048ee113122f7c61547318e62425c36b879f884628b2398c5f1132e4f5c1558905258e37a40908c2b0d4a15a451b463187461b5c20e862f17e24c722f8c6311232249c41f89130be23fc449184ef123a425c3988de9145e246c51486168e6313bc48e84230c6224644938d3d1bee20f46e48913124e17c47f8892309de24749208ee112351aee2af8df48c6313bc9d045e78dae179a2f8c4ef123a1b5c4359097085208242f3c4230c8a39aa2e7c6af0b9e3e6c1cf44ef9226249c31885f10c2e13bc2f3891b26be24a22f8c9270c62185c2a28913107e246424685f11fe2375c89d884112361a8c4878181124117c6493883f0c62185c2a2891312464dfc41e8e8f0d763ca42f8891a8d7718c439146518ab6374a318c913124e425c5178d3d024e18c496889188c6312ac4939097145e34f42a5856b10d213bc48d911f124224944ce892289df249c84b84ef0c2e28bc69e856519cd17c6093916889df425c493855709a6339c69e44d381260f2c5f744678ab21f844298abf0a590c461888f4b2361107e08380af27090fa609390150f264e2a1f3c55f1d4d02e624b868f0da61ac405c800509d63ffc8d987b68777077c0f1865087731e4c80a43a99736092a166c387132508ee345848d0d4e0aa42f84225931e1f744f641a98fe613847eb4193883e1b8a0c0ce8d267d03e62fc91488113104c29a408781aa3f1a035c86709dd00fe06680f924220f9a008c011180600cc01f8139011d00fe01984d3179d00460448be902820042009cf21049500460448be9006e302c01a8bed00662f3c0088055007e2e3c011813517b2305403580cb002630241f483a9086a064c9ba84ab07721e6c3cf87250e82060404390b917d5064e5c7808917d230540098c09086a04d45ec806b059a300401a8bed05920b8c9498bea802702245f4813517b201ac5c782cd180200d45f6801300ae064c16482e301ce2fac1e68225085646320c9c2cd1802014c02a83428113022411d8beb08ce2e3c646802300aa00440d4821900662f3c0808037181600d45f6803f26ea12ac0c98c090b56130460d8c151822075c2688630832700dc60593750d7612ac011803f075250643ce873103260eea11dc23b08cf00cc45d8bce847708ec604803517da0744012808900662f3c0808037181600fc646937509561aec2608c15182213442bd81ba847700d45f681d100662f3c0808037181600fc1f4823b171e32341128e51032710d460a4089859200cc5e78101059a300401b8c0b006a2fb4009805705c6039c5f588dd04762e3c11281931dde1d741f487411812119c044423b806605d409d823a91bb00cc5e78c8d117704ec46e42cd80662f3c1668141027623745f446bb87d20fb460484c118210b365c78023165600dc605801300ae039c4a48c37059a0fbc1f48c1b18120f342d5842b11762faa166c2cd006a00cc35d8bed03aa2f3c081803f2311) (ReplayFast.packedGroup 6 0x501a020ca6701ce137a01fca67103900ee53385a30b3e012401d8ae70212041c0808b4b165a2acc01f82eb05fe0c1c1849407161e42b4180403f80762b9c0808ab3019a041c59681091696012c07f8a670b42167c07e803f22be132425584c1168e1ea45a2403b826a2b3c1728043008200ec2d185a102822d3453f80691ffe2acc08280cb16961c9439e919b010a2d1421994150b1a2d22180c5a30e4d0b9602180490b46167c1758301169604140858ab3165a04d406682ff060e0c245678b0f03661d8c77b82e48e4f0b241718ce685cb299c0a08b4d14fe01a4042919b085610cc5a28b49240e304c172430185d6010401d80490b4616842cf8cd115660c0458781b30ec604d4393430199a22acc0818b2d06022d0c09a8161159d1c9e56780cb0e4e01a40a08a7e99cf065c57f4cd1819a0bac025804901fe299c2d185a10b3e44e42278e3f099213745a3902b07ae1ebc3b381b3161e0c34a034cb585920cc2658c9cd0ad227b2655d1b3073d32960738916991b3ecc81583a09913189c11d4c87a4fe3b3263ac0b1000531ce3228e648dfb0e3c37e4c638e7220b497c4c5f8e3e2ea262cc5491c61315e20a84170e4930ee2b293669847150441049a187be44a221bc56b0c6a104c2a3843708cd22b614f824b06bf33cc462423b88323ee210bc567047506fe10b812d06bd01560df89a1115a01542af898a80ab268494b88ad00aa10ac4c989951316254c237800d09f203b46d38c7700c203ea4d0c8ad1bd226344d089930172264c4ca89890fb711bc3ed49a18ab62632456c055131d06fe02a8723134101564d0871718764a5c4d0871700aa1ac43578991132a0fc44a989931312262c2a98c2280ab268438b8647131226541f889930d0237dc2a988451086203462b89130d2a06fc3658875132a01546f489911456123417641bf92a61b54006898b115a31d202ac3df1cfa0f8c8948e0f037e128c02a4c578f86254c4ca8d21259a264476b8c86934b13d44c445478a86151c4df49a193423dc44cb49a18db6238c4ca899713423eac62b49a198ae132441c842b134a31644d0855f1d85316661d8a2a98af3ca44c54c3b932e30dc4c58e09187630fe344868101ce249261dcb39131930de24b850b0d6213ac94b8ffe8eeb142c7ff877497831a5484f42798c7e1b5435a83e307be06045e08ee304f2395a616c54911bd09ae2378e228373123c2b1826a831f06e40c74c21833a47c46af81b92495306e1c789949823082490e4c0b80c215da291d0c320be435476885230aed302694c8148980311bc5fdc55b0fb52fc61c793aa84db09b41264bef866a068490a4bed85563a4a5f5ccfb13712f7e08790f8979f3aeca0e8cc884f702ec13d4bc38ab626f25cec12705560da47fe9148886f150c209846f086d20a64148274970f0f8c1ef8b9d09d128de14f824a87bf0f8c1ef4a07907e4b0a4a4c60d0c0e02ec6f74945822621ba46ec3c5004114d62e88534914b0abc1a4400f801e252213ac00f04e9227e0078c5e9133003c76d4781801e1e021abc00f06ad22560078a069123003c82a4289801e0a22447c00f1a81222e0078d2e910b003c6584883801e4daa14cc00f053101e6007807890ff003c9284879801e51ca439c00f289921c600793fc90df003c765486b801e50c2432c00f281d21660078e389053003c62c4779801e447239bc00f1d350f0e00783c28e6b003c71446f5801e39c2379c00f1e391b8600787348c5b003c96c45ff801e4b5229ac00f1bd5120e007848289db003c5e144cf801e453a0dbc00f036d10a600784288777003c61643a7801e454219cc00f1dcd02f600780bc862b003c39b42a5801e3842150c00f22c90a0e0078eb4848f003c8344227801e403a0c1c00f1e3501960078b8680af003c4144055801e3a12029c00f05410086007802080a3003c032403d98762e6466a40378832191436a8f331bca090c8468186806b1a0430c86e110861f0c422880d1002167c31985d3225e44d434e927f259a00cc1dd864f0216104490685ff0ec209640c181ae806718cc2e982272262193a018c61d1ce9003e007888500620e9c19c8057006e00cc274858d019d00466d993b71b45003e0088053001e00d437a80e8806b00d401e8011113e220c97d888a806b015c9634011848e0ce401e8011068a227c44a86190c6a2fac073886b1b52393c01a886f110a1ae428584ec806b1a942b4913c8023091c01e86f900a6014401a803100aa1c6c44f8899112a1a0430c869b0c6a039c1a1886b00220a94141824b1f1651a41c1827e802321e402b8f61057a21bc1928031002200cc655815f18c1091e795887926f218b47958247062a0e0c01e889910d6216493d88948673015c1d38053006200cc87c80ce848f00f4437887905a2226202bc03d0672015c4478247113e133c441854d0a8221fc44592b7249e48b4098886b06ca221443c838f1f99133e19c8057111e091c44f803d1c12222c2a1887f24460d941bc87dd10f1091e2a2854f0aa2222c44190d110fd015e19c83a700ae227c12384cf1c12220a267c057113e0ce41d38553099d091e445854b099d015e090803d074e00dc01982470de613a42c88885112a1bd44358057111614d420984cf88f621fa02bc03d0d4a226409080370262015c43c856905a20aac51b84ce8deb)) (q (ReplayFast.packedGroup 6 0x4642d0859f0152041c02787b110160f5c0c284c90b162d942608248807f00f408c886f03da073c20580c728a609bc2d0859f14fa2a0c53c8a77098204f48fe8a7314ea041c01f8a8507de01141eb84c9237e012e2c58a8c808b0094016859f0f5e1e9c0228728807f225c0a58a70807b09bc02580a7007a29f45438a83058e2a1408580410d7a0fec4038a890fae15ec28484ab238211ec4f4403d82860b7401e80c7014215aca2c813d007e00ec35e830c807f078c0ee8afc80770fec2cf85df10161e1c186810b007e00ec26484ab01fa391c1758cb4861b2b9459d81511599028616e803d07f60434011830d02160ecc13880a901420c4c57543b3818e00b41d98b5d16261014a2943b3805200b406383ff08ae514c54b430d818e51645988b3315ca2bf42028c2f08ae0c040ee842b027a03fc6148acc85bb2dd40a18aed027a054456a403d8286008c01e8b6716662adc57583fb173200ac05482dc807b008c1868aa915da2b9401e802b04e20284189c45715250c36180830d06262ae2198c57116e90c4e0a98457153d0c360548023061a2ac422b815315350c36138802b00520c2622b8a8e860f2cdc55d802b04e10a265668ad504e30fec16e40a78286029a0ebcac102ae2e02036c02b0046168c2d0806c814f2bcc09e8adb02a22e02025c26f018e029c5458b6316ee2cf401184050216075c02580a902862bca0ebc1db03aa2c2480d8b1880970fb401785a30b3e1ccc02582630ece1324560810d01fa514c17581b31631029e13780c70b4616842cf83ef04e2101414480a714fa2a1c0f1804110061e9c3b083d701a61324538810d01fa514c17581b314f1029e18083ef005e031c01180a9014e0b7418381d703ba2c3480d8afc860f00bc1f782dd0b46012c13184c91562043407e945305d616e458640a78152008c18083ef005e2cd40f180a70e510c06083810916690b960a18ae485bb078c8b38040858f050c53a42898512050c576428987de16842cf814315ca010440187a707ae1334578427187de16842cf8b3116be010440187a707ae13345b0426f818e168c09e82e1110622540f98f79080a0ffc5af82eb15062d8c5698b5d0046050c57480a90212052c2dc8ab5060e2c42131c02b09a2012a0fac57b27fd07261f680d2836b168c11081950eba1d0464c40a78f4e029a0c2c59f0bba005c8da406583da0192089c147000d03fe016802b00522a3c54d8a51152d03c60a88b6081b307640ca40a787de029a05fc0c71105001e05f8ae7000e2acc09a8acf02c62d3a069c5a10b3e13441eb40bf800e2acc0ab8b4e814f16842cf83d480db01a40658724800f001c7ff404b8b42167c1f680d2809311542d281c9031647e201fc6bd07f636fc020403b808248249014027880a031c7824007804e2d1401d830905fe001c58782eb14ce168c2cf80cd240e391c86d82c915fe0744857402780760c0c5a18111000e2c3c01f8b4b05d6168c2d0859f07e6033401381d103ae074c57f8b51163e436c25583bd0f461e6c3b387a7036a098c54e8c250806012201dc03f16962cb417585a30b3e001c58781d503661da4405804116a21d843a687631dee04340138b4508122d3401d8ae7026a05045678a7f0046012c0fa81f1163e4fbc57f404b85d6168c2cf8007161e07540d98767005a00fc5a580511dea027c4548b48807700ec2bd93ff02f22c7c04f81f50505009e17585a30b3e001c58781b30ec61e7401f8b4b0b420fcc1de84af1699001e01f8b4b14ce16842cf8307061a0c4c59680270956481c5a283f3077a1e8c3cd87ed0f4e01045a880070b5219fc24b82c700932d1c1eb84cd169d001e01f8b4b060e2cb401384ab0b420c341898a67240e2d141f983bd0f461fb40208b51021a0c3c5a18aff03b6001c0248ae6800f00ec0a08b4d14fe001c660809f1eee2d22020c59f0d7a078c1fd85de804f0c1c596803f16960bac01d859f004e2d4435e81e307f6177c40587870665009e1898a67030a0c4c1868a670ce2012c089806d163e01040f58307165a009c5a480b3017d009e01f8b4b07da00bc01d840d1dea2b9c0578027168a4a3c2d5842b088a2bfc9ed8a7e809701b458f8307165a00fc5a582eb007616842cf84c909c62d1c1f683d70f5e1e140258e2680db03fc07980f1054a2d2413784e309422d1c06c80a7015a2a740368a7e84df03fc533822fa6e2391a07fc31314ce03fc0c2d02b1c8d03fe189830d14ce19c407f80d902272d1c201942c81ff0c4c53380ff169202c49ae8ae681ff07ac2068ef515ce02a40518a7f153a09bc8bf40d980820c1c59680bf804e2d142d592151c8d009e01f8b4b07da00bc175803b0b42167c0139183009e1e0c3d8879707ae0ef427b833100970b247234041860e2cb4189830d14ce01040ed81df01b22bfc58f81850b5609c45a280bf058e012c08682a5053a0a2205fc03f169600ec2d084c901e20a945a487a11699012e11786f5076501260ae8b4e8083299c0ea81e303b62c3c5a88aff061a0c4ca0b403f808200fc596811314ce073c0ef81d503c6076c58f8b0f16a22bfc437830d062601242d5840f05ba2d245a280511a7612ec26e80bf1c0e2a741638a7f0ad60f045a34041819a0bac53385a30b3e010472384ab09822d140248b0f03661d8c3ce9419089e2d1a024c30d0626) (ReplayFast.packedGroup 6 0xb4000814301d600ec025804f009a115c03d8041158501ee54a815b160d013e0ed81df15f5013605480230206098c59080411605012e08c8b23160a077c020403b823216ac000802d028600ec0548023020603ac190804b0eb21e9c036804d04c605545348b5500930124568404d81d60c8402681db01a6298456380491605012e04f81db007b0554580402d801600040a1810306422b842d58adf03b600f402c811915da00b457181e7009e1d64025404f94be03ac3d3806d158a01240e48aea80930eac22a80490b4a01f4a2082c0805b16ac56f85a3005900f62d58adf0b460a94571802d844206543ac806d00d10006005840d14f207ac0008a75018a04540284001801629e40f58001150e0464774813d171100060ba800b14f216ac53b81db004a296c081802d14f6031c0f38a8105e2000402380a314de0a7411f8231007a463c3ac8a850f4e034a016ca5b020602bc1318001150a0bac024400189e616842cf802d150a0fb413184d1000203ba016ca5b01d6170c22a80490b4a3a042289441029618542758a7300f6062c0c1400b820600ac20681d505e600b43b0877f0e9a0284005814314ea02bc19980ff150e16ac53b8025020a1ca2005c02d0ece1034027800b00d1032e6938ac680d304f40a18ac48017008c01585a30b4201a4065800a809f008c016876103aa040c01580ab0e521d343bf82f3066603fc09e810301d6013c082c50127fd03fe8fd856b27fd02860508a7b020a03fc011840d018a01440f88afb026a06145654105822a03fe57180f1829604f456540a1805a1d8c3ad81d50b460a9408c81150142219410c8239032a2c12050c02d0ec61d6c0ea809f8206012e432803d8b46086411f82310472065453b8adf14c2008c0548263276a2c0a016c1d50b46167c9d9401d800e0074014c14315d203c409e8ad2803b001c089803d003a2a2c53d8029005a29f40a18a75151202bc04f402d828604f453982e114b629d40a58a711c8e131425e80fe805310140898a87009647ea00ec405000e044c01e8029003a00b40508b3523f6162c59f40a185c2391c26284bd098229ac07f402d821a13cc0a180a1027a0b8472384c5097a00b45368b2915e6095456d90b502124ffc3a78ef7287e3a1c584402d85c2391c25e84c5019a00b453190b51ec900b61708e47097a1314016810914be03fe85a833a805b00b41378aef0ada2bc2016c1e101560fec72384bd098a12ac01180ff14be42d407e84c9037600bc0168aeb15c20b6443340ff83c202ac1fd802321c24ffc3a88753218a22348b68b1308ae2a5a050c4f3080a050c0868b1d167a2b941fd81e10602028402880bb153645b43a980fe81432b9405581e109e60c04011840500b603fc3a88347218a028207fcb3715ca15ec279830127fd028607f84571665007600e8143027a02845718acb02962aba050c02301562e341fd81e1008a00ac082872900da2b140ab8ad8808b2aa40508aa6803b050c022813d003a144c572401d880a47ec2c584c1027a0464170925f003a4a8c22184830f5a42fc9918457019d011655c8aed007704f40224029800e044c01e8029021600ec279814300462b8c0558aa900560772085c0070076042c1908023015206d4054809f03ad07963588e98836b0c1c5be4041820e02a42d18221036a0654215875b0e9e05e42b58060807700ec09e8041009f2ae4022c14b15a9010609e840523f6162c200403b8642008c09e8143158a333c5798ae315da2aa4034806d0156130401581030e7a1ca404283ef085647045754029807600a42028143009e2bb2014c045021a008c202810b027a050c5628af315c60104055880504e23bdc01491791526088405d8adf03ca014201fc02f07da107a01dc045027a00fc01d821f04de0cc45b8426f8af615d45bd425596ee15ec5be421f820e02a40bc874f0ea23bdc3fc825500822b6ca1f873f043e2c2212acad5287e1cfc582821f8432087a01dc17506422c8c5948b250af61af40f1803a807f130472382e7007d06ce08385a327a605e4175874f24221d6c33f819714c10116202804516162c64055814315c2041c09e8ac9162e027c58a84c123f6391c2b582e70e7e088457c409f820e15ec020875702f101161908d13004600b404f82e71c8e04f40a184c5097a13040228ae301560772022c02d021a033419080230152041c02281b3051209c40fcca6b03da053c5ab41eda3663ffa0d9c1070b46167c5bb857b02f21d343b080a783660bac07a409f805a04341908023080a07e40288ef5013e02ec01f80a703bb2bcc576810b04e1029e01680230b46167c08381dd04e22ca458480a7154507762d1859f16462c1454f80a784421d92022cb7d04e22dc201fc4c11c8e1a542d7860309bd00f601e840b007e2d8c8fd858b170900fe01e8143023221bc0f6840b018e514c137803f004601140538aeb15ca2ba45708adf098204f444b8ac5155206160348184814f00f40538b5d03ba2ad40ab8b6083bb03342274185805a168c2d0859f189e032c96440a7881647ec09e858b15ba102c8fd858b0982052c050889716d502860a88abc808b00fc01e8143023221bc0f6840b04de01145988a6515ca130417e813d159a052c5588e470d2a0b6c12a867e808b102c0228ae9009f47ec2c58af4808b0fbc0178023039e))) (q (q (ReplayFast.packedGroup 6 0x1ad477180592309009634983c9238a16ca004c0f501f6128c06b934680070024021800318ca058c6c4400999c2362401d8003a36200fc6708d89008200a46c18575279a000c6ba80251afa362401f8ce10052360c2ba8109016213249fd842f1b0d000e0018d771b1200fc67080291b0615d402084c9004e10ac01680091af900b608480b127f6398c2834027800635dc1d583fd09ca00fc67080291b0604246c4857509922d4c1e68693095643bc0128d7d01624fec0228027212a2264314918e804f2ebc2198d86804b000c6bb803f001333846c4845702b6300a001c03f19c200a46c181091b1215d402084c907da4fc43e887d30f4e3bdc8e383d31aea002401e8d7d004a000c4f4402599c210ac2228be7175d000e01e8d7d099200a46c183ed007e338408480411b1215d49f887d10f4e471c6ba83d90fae009400180af0152028c69a8baf005a300a012c1cf0bb200940138d8b049616ac0ec8d0e807b13240148d8307da00fc6708109008236242ba93f10fa21e9c1ec85b7238e35d43eb87bb016231d423b81cf0bae37646c54029807e33846c4802909ba13845a986930cfe43bc721815d0079011601f867a805300fc6708d8900524fe4020c03f008a165a01fc135195a01046c1803f1afa0fdc6c485730282361c5d78433015a3be43dc403f97be00fc021c135195900fe8d881210a7e361c6c48529008600fc4de80cd1b1214a40878b5302822ebc71f8047240e35d421a89ac808f36243f38048807f361c0208d8316a612ac2578d75080a3e8401f4043821e120c0218e471ffe0cd40d24043885636240208d83236215ac6c38529099212ac2aa87e90fd61f543a180430f7205045d74043808e010c281404982d235ca022c50b16a6137a020cfff1b122d4c18881351ae605a4656403fa36208bc7ff40259aba076c0128d0e807b0c2c6b9403b82ae3192016d09516a608cc1208458805315c46c340259aba078c2d58d8a803b221443290ed17c5002e206847d00a1001e31386930796454c7998e1d1d6d00060898007003a00a40008025021a0a940058b1d14c60b840fb833f1c8e481c17f9160801700940168a7d05ca043401d8a9b01760a0c0f88afd0016010201dc03b0156019c04187410eba01142d180d880770884022402d881a04f41708859112207dc05d802d103e00ec5688159152100ee1708e47097a13140869161216a053452e402d85c2391c25e84c514be42d46a34025881a00b4012803b027a21644488ac50176057c549403b8076168c2cf8a7d15ca031408a8f7705062c340e781f115fa08840ca87590ec201b40d88acd04ae097c8a68a9a807700ec58e8ae5022a0a9201dc11711220a945714025805a103401d803d004a00fc022c5ab15f900fe08b82a50b562bea01eca7b017e29f2012c175081a009409e811710b20a9405d8bd2804b02a4012810114ca2c741528119166a054c54d84571666098c0e88b0d053a169411884588077168c057803b03b200f4110800b032a1d743a0803f008304f4566403f881a04f442c80bb008900f609e814b14e500ee09e814b0b562b1a016c40d156204f442c8891154e02ec554814d151d002e2d181d9044242c4a1f400180520004005802d02862aa2016c10d054a00b40a18ae2805b168c0ef82c700d216ac0168221032a1d149f6402d82862b7a005c40d020e002c53880cd021a0a9453d803b005a29e460380bb14de04f40a68a7280771d843a68a8901fe07d4543402d83be00fa005c00b005a00ec08682a5007a2c9c09e8151159500f6083803d0af64ffc3a6874f0ec23bdc024813d159250fc020404983be0434066803f8b46167c053403d827a2dec0a88ad68077002c55681d500762abc55d81d50046041c2d1859f0af64ffc01f874d156e1d840d8825f061100ee2d18865043200ec11c8195155500ee2d1859f0eb21d840d88257110900b600580a9020e168c2d5802d00762aac01e8aaf157615ec0bc874f0eb6065410c8864807b16ac555802d0b4608840ca875d0e8245ec09e8aa6807702a42d1810d054a301c05d803b027a00f411081950eba1d048bd8045a7ce2a4201eca99029a2b2a01dc10d180e02ec2d58a95029a00f2016c1db009e2aac08682a48017002c0e781db0b56013c55589451609002e00584c5097a130455c813d03f22b52005c13d081a002c8fd8a6b15aa2ae40868e47054a1a54173837b06fa2c8c0a78b0516e22d5c8d8822111b6127c0f6400b888202a42b5800b154e2b54066810d1c8e0a94164869505ce0b6c29d802d1595002e2b5810700162ae40868e47054a0b9c5918b0504421cfa005c56b088205d408c858b054a14ec02280a9019a391c164869505ce0b6c0058afb005b06cc26e83ae8017168c0cb875d0e8250fc19740018052002c0168001007501062d58af88077052c09e8ac8800300a4000802d0076040c2d58049009e07ac020814b0152008c131804b02ae2c9c9ff874f0eb604f42d180cb1595012e2bd81531542115c5b4404182960102024c0c703cd010609e8ad502323ba40a98a90807b04f4563403b8b560004016803b054a301c02780bb01e200f4054802301d60c8420685a3044206543ac875b00da1d3c3b88297009605540208a690091012e081804b04c203fc54f404b827a2b42020c10304c605545aa403b8b56) (ReplayFast.packedGroup 6 0x5c400c80230b8a005401d80770e2e3b7c3db800d0b2a4bd4240813d1d2e3fcc0c24023802a00ec03b87170f6e01640118f69014a16540738b9080b31edc76f81212552418c7d4829f17f201645cd403b802a033c00a8ba71d3a01dc00a86d50c1a1c5433681a90b2a00ec0b24077802a164403b812902fa04e48aa8e971fe60d5a03bc0770139006600a80871fee04d400c40878032021c825813924a5021e00c8015011a3f1c836808701ae1ac49588362811b006419d80150b1e16440468e9d127201dc06a860d0e0a0d8c33e84eb1baa061a06ac9391d3a1c549a086b10416061a04ec6451636119203bce9d016e02743228077268102360468e3b22990236094813922aa0d5a02ccf21008e33fc620943c8033023400a805900322f74067c7b7262e1472046c059002a059202cc039002a0164825808d0b2a1edc7eb8170811b00ec5d34059802a1edc00c8039002a01642d3807521b202740528edf00b616540e5800d12c6023407680cf18ba15944ed40cf81da346462e8565121902364858d191489016698b912a80733a5c09e8e9c8033006498b833a8033005401c8019056e016498b94350682418c7b440598072006415b80150e2e0164a1a80d51eca0dcc92940599f522f7402c8ea31f520a7c5618f2106fe33fc2a480e7032901661088647050a4a5c9364039802a0064011901d0c1a451c38a86b10a3a039c1718bdd007633647b44023802a418a00ccff7002b0e641cd8059002a006401c8fff067616d200cc01500b20e6c1cc801906ee008a00cc01500b20e6c1cc801900730dcc011c1491ffe45fc0674019802a01641cc87170b8a006400680050a7e1bbc7ff807280331c5c1cc8773002a01641cd8595258e33ac7ff829f00e6307c2a5847b2879005602c839b07321c1c38487170daa15ac2c8858f02f605f4046917f26064b1c04e86050c0e006400a845f1ebe3f1c19d818302d233ac3b980231082341c074402387321b541cd9303013a00547e3860508be050c3038f5f0aca0e6c14f809d002a45fc1b080e9187e515ca3181cf1672008c313943c804700e462a8d491aa22eac08183f70046337a0c1c39b06ee449c44590c305460f920b4c605053e060c7908cff02d2152c8f7943c8307326c6968163189502362c8805907360e643848717031602340c181791ebe184c2324179853e0cec1228f21287a05e42a5855319fe46b40c7408d8b22016404681839e2a0ddc8748356811b062c046819f1e220e6c14f805907321c5c67f8ceb032e2eea046c18b00b20e6c1cc87070e2e060c7908b9b287a1a042a58b39008e227c2e28fff0a1a02340b181671791060e0c1819f87323ffa0c1c39b053e062c02c83990e2e2eec0c1805907360a7c5dd852503161c5c0cbc0e70e91062e384927c830f0a7c1228cff008e15946548bff02be317202cc13500b1023638b8773011a33dc0f28c3f1a5218dc637854b167232840fe88c6811b1c5c3b992d118dd016636a870707320e6c1ac8059011a061c7ff829f02621c5c1bf8bf919fe062c790854b2879062e1cd86d50e121c1c1ac805924fa023609480a501ce02ac2ca4059811a0e640968355030e3ffc1cd812906b204c4383818b00b2065614f8bf9031f0d7c4e1418b8e2e062a046c39906aa3ffc098839b0e2e12ac046818b831645fc05289430b29062e19d837f0dde2f72046c39b030e0a7c094835906aa04b409883990e0e1c5c939818b011a0dfc5fc8f210a9233fa046d17f014a4bd404691c30891062e2558717022e01667b480a500ba016c02c85951cce147c0cf888e830f04a41ac835502620e6c1cc87090e2e39940c380e724e6045c8bf9201224d061e38386d501561c5c2ca80a51ffe061619d837f17ba33ac0c1c7730a9631ba0bccbfd194d05a66538c5b1ad9056e09e829882b30e544b44157a6961504341869b0ab212347ca8ef0802f005c24d41538826028a005c00b1e8501fe324807e82a3383441e414d8aba13e492c414b9f3a024c1c24119970e39f41f183df189a118427490eb0b29045e3a4837e822707dc6d2410f866a0cdc028410d8a0a21c47e2410b878a022c01041078f6a11ca082c497268d040634d86850c3a174c0dc927f259a4e6c35f829505261cba07fc6a3227503ee34d854d091a162449b40f188f64aa420c823723dd023623d92a90832489c046406fa45a01ba077c84310a23e5a037c4230dae189c8a58fa721fe508c23d844b094a01bc06e83c721e20f0c8ef820f22fd036615f936e81a7336c4ff40cd87423af41d140cb84fe282c14040bfa69e36dc25f8da081771524a2240b18282449a057c0a918f2285a056d3bb147502aea02925e815315a44d540a78e32000a042d353010a08b2051cec10f26409a050c20106d6156c0938e151e460d3c3f1865d108e4fd204fc1270ab64184041ce15107a3a3c791407d8d02214442787c30e563f8c23a407b851e0a44758400788323ccc6f28243030e19040034013853e004a036d15b1f1216a418c40698702425c001406784d20a7a027c95d01da272a026d403073d012e368838c80931b44407404795ee2742022ca23094d010e1c383e880830e3c797402580c6009201fc685059d00f636d8616807718444a4402d8412063a014c6d31c5d009e8208e7d03d60f8c1ef84e9061e1904234827d038a)) (q (ReplayFast.packedGroup 6 0x30ec24792a6806700c44e28f470e2e27f400a89950062271470489df024e00644b283870c8a0abc4fb89b50a96212446880330aca274c3db8c37073d00ce4ef854b0daa365465b8707194500c600c80150e2e12ac1f88687006600c44b2899516de0e1c4688045145e28ac6578de9258e154c4d3851d228900c600c80150c8a00cc25585d50e2e0fc40188a2b16da1f243fe803b18e232ba01dc4ab1e820f3c7b98be1134e402c4a840319bd200c2019c01500321c5c25583f10baa1864343864500761edc6f48383073e28ac2a4848d26fe211441e8801101a3a3c700803d008a254c02a86a1195e1064805803312a1011600a80190e2e12ac1f88549091a1a1c2ea937f107a3a3c700803d0576049c98d8827195e28bc45e403d92ca265415781271a6d00ee00a80190e2e12ac1f885d50c321a1c4d3856514563b7c9638383073e04840188965132a2dbc15788d11f0606dc01e40319bce4b1c06e80191dbe147400a8717073e129425585d5001a269c1f884f7006201d4010803b026a165201dc4ab08f6115c65785cf0aa62e52018cbd50b222f1a00cc0150e2e1b543598019007601642e489fd132e271c4ea800d0d3e13dc245804913c2129402292970d2a0ad4482838b0c8a4b1c07881030b2211fc0528703178e0f3c78f80eb251a136446980310f9901264e386830d66012404940598d664e34046803b0032005402c898b13a623e44dd8681020a049c03b41058292272a02cc019011a003401d86b3002a1c5c0b4810500b228c407883830e9236bc0bd8183138a26f47d589a883071a1c27b89df261a26d20bdc99509ee262202cc05911e50416252816900320234006803b0d661b543228a31258e379c07881030ce219f42358591182611fc24080a50e063c7c151814911ee240c47a8d3f0cca192c08241499bce19f400c808d001a1914081847f0ce21b5435992c7014a1c0c78f848101ba108c01d80150c6e05244c489c5225a2464087812f077605ea0b4c019011a003401d86b3002a1b542b281691312271447b89bd225a18dc32292c71bce108c48c810301ba19c433e847f09020294097810f0e060eec78f817b86be1c7467681c082d3159404686190d9600ec35982eb002a1c5c36a8169131a277c444888711f619140788203225a0e2c4d68749123a37dc01a884513b6099494893ca82d300ec3598015029223cc51892c71bce03c41c1812111ea4b1411188b7157e23a20a4c08d0c6e129400c800d0d66005436a864514624b1c6f380f107060484338867d020611ac2c8847f090202943818f1f020a0a8c4c3912d258a245c461842903364a1a082c6190aa637dc422880d0c9e0dfc2e88c3082074b1c2ca914d1169035e31b9318811b00ec00c801513ee264c4e889c3252e24041c5808d13ba4b1c078812113664b141118a290cc902362a485651ba61efc955403b80321acc00a803b13ee17244c989d10d021a7c04680cfa71a2402046c0cf13ba2ce44d98127071623041558923221e127404688cf06d6209c7638dfc819f1acc36a849921a24a5c81589b31202248c30f93548077382401d801501ae265461f80ce81af005400c803b0d02033c4c5898d167203567a38986819f006401d8717002a4a5c067861926aa1fbc06b883d1c02035482440d78fde005438b92c301ab039c27740cf9e8e23e447d8b3911e902760738c2a80771acc38b803b01274e34482403b8e2e00644ea801513fa039c34f8997124e129c15586851182278200cc0150e2e1b5494b803b00321a5c2858df9079e024c04e89fd120a249c25382ab13c240c43c7880117c22e1c4f9409d8a1637e41e7809d120623a415591e906d2211441e88011c022f8447f90d907060d2c09081270a7e23ea04ec619071644b449286810be20a9c349810481271b5400c86970e2e005401d92970b92240449193550c3e3d244d940198e2e005401d92970032172448089c30716024c4ee9269024e4b4490c93691366248c467910f09460232049c53f245a117409089b30446248a00cc03b252e00644fe8905138e1a0c02489e108ba0112024c38b138e4c3407889b6803300643438e58803300ec94b804900b244b431b838b04061b4400c8127123a443c0788749135a4dfc422876b157e23247578cff045610fc216408d86f62fbc011c0e30045006694b8059225a023448c89bd221e122489b8018811b4a5c02c8637040602344ef8549194203c44da408d87164b148968077119224741bd8bef221e038c25184a100464a3203bd12d0da215242468fbf096a4dfc40c8843107a0bb47298dd280b323ec47b812725a203c447a40498c324a5c661853f1dc211742f383830242104441f8a071f0620f433382ab009223a201dc9971326265402c898900ee00ec043cde9131900ee340929711e618dc2a48e690ba600ea03bc9970d024a5c47986370c3221dc43a856b05220a3c5c389910ba637a44c6854926fe44d4897884509fe13f412c880d0c761ef43274059a52e23cc4ca8993132e1b5434b891300b20a445c3850b1bf20f3c25586810c6e1864264856b1322382434e85d317c232044c687fd0ffe2004196872b103620d49c0864f27f61afa02cc50b1bf20f3c94b88f3132618644ca87fb00772e1c4c840238c5e024c2418c1110fd006607889a8802b4c5c03b80150076) (ReplayFast.packedGroup 6 0x3366db8dad085e3682037c635102e193a000c0011ee101ae14f8cff0495011e15a910d1b82070c03584b8800322ac1bc80cd00020d94037922511921f7445f400182020004014c3791329000606681230ace0404075861d0c6a000406e869b0d064df47378853101a011c98980f9024a261c0fd81ff070600a4762927f1321049606681230ace03ac31a80010d36011c9be8853101a39bc34181010c3a0374989898701f207ec0ff8029190e068a014c87510ee095c9be88510f86214c40688010d3618741758293052a00a44c885d30b7a4b3435f939b035e1d9c45440f9800203ac06686350246159c34d8e6f0202011c06e931326f2244c9be88510f864db443a887710a62034341861d0ad603e41498295024a26446e090c1080617442f1887925dd04969be88510f86214c40688010d36174c5f086bf27360fb43de4047819a03ac9be88530202086431a837911e6011c14680f8824704040378379131904061b280cd00de03ac0808ec910ae0e3c3ee859b13bd045e10c8b9b01f104069bc8365019a01bc3ee93771239033600084ab00de4de406e800913fe24a483e89e311560d9491288d51e5626641558201019903e630e83650ed620340c88228819b12343678009204e1e343c890330fc627d402c8b8713ad000679580f9022e261c4c49225117e01bc4c6841301d6186c4ca937912261a1400489990d3618d4366887510ee0374369856726fa214c4288801101a1ddc3e18625115600044c58089024604940808667054e0ab44088e3311e607ec0a38991248a43043218dc10706174430a845b03460a2c06641478d0a1a6c2e98be10b7a49fc966939b0d7e0f440e9832d22d5040603780f9131a00244cc80eb022e261c06e9379122626243668635132a1a142099225117e159c9be885310a21ddc4558001131602240928123091e1f0c406861b0d3621d443b856b0202124477d89910b461adc39286410b961744848939b188a1afc0ef8ce880030d94347821500121b4c35c84971efe050c09e81470cfe0edc15390791cf60b546dd8001043a2e5a07cc625001203ac9bc80f91b8e0524004922511aa08049bc8929055627fc342806f13c60d9434782150da2037436990270f1a1e443f1805913ae1ae424b8f7f028604f490390791cf638f46dd845702c905266e38365244a01bc9bc814901d503e691280f8822f057408b898882bb0024075922526f2045c07c4149871e1f7448e89df24f6232208bd22326f21b4c00341059b8a04f491140f99392271448c88c5197649ea037c0f9165e48949bc80eb001201bc916891713722fcc4da406f81f200240378bea82074bdc9be8c1a81f337a436f84a5085603e495183cd115610142ca8139258d03e659780dd0012379c07c83a309724ea498540f98c4a13b2037ce0900dd03c65c989c081d74de491288cf1e56264c00489fb12460d9c07587dd13b903ae49189f70d0a48944678f2b13260d9c155800913f61a6c1c7938e807f1f0c3bb939324c200fa06ecf2b001203ac29088ab06ca03741ee80f110a21df49ec82d10206262c0768e1901f1040e00480eb11560d9406e83dd01e221443e193d905a2380c9c980f9a6f2244a078d3d90a42166a075c0eb26f2243a075c00911560d9406e83dd244a254c5d193d91e1249ea06ed3d9132a25944fb863523ea489446840d9932a25945c989f081ab07dc8e440a58e360024391409d833a47c433990e4812703642e08c3d04260082046c38f024e0d4203bc161069d017e15486850d9e1a84076848f1c321dec73980f91045016634f848f24e230ea023c1fd040622fa022d1930b2d00f6323901904a500ce10482bf184100c60188bb71a1100c60b7815d1885008e37286e70cb619742f79391069d0066023824a802b01544794009803200c401e8959002a2624157871707e2175430c80330d020e1c004891906d201147c180ed0242049c4d3853f14550026018803d002a006438b83f11312256401986810baa2dbc462856b06f6016421480df0012008c1f886cb0d0225643508989145600ec4d38127110232bc3a49137133a12244d089c0801300c401e801500321c5c1f8898912b200cc3408b6f118a0dec03b80df0d961a8402c8429145600ec4d386b10d2a017c0d0800905d219f4275858b0b1e4a7408b8749243e01ca03bc019007a005438b83f100661a04018895913122dbc462834100ee017c0864077803245da02cc2b92476066c17481e91ccd00f60198019002a1c5c01e80e7132e259c36886a1124e129c34289e1007601dc4ea403d8066006400a803d12c601dc4ad805901ce243a02cc69f12a61a0436591e9055620f432c80499d1e123c61d85f90e7100f60198019002a01241c382af00b2024c01e81e501d6011404687ee807b272c093803c812700cc00a8019009201641578387235a1dd4090803c811b01640198015003201241578387024e00f403bcfff03c9016600a8019006601241c386a10d021b2c076804500b243443f7803b855e0e1c01d40598066005400c8049070e03b40228ca500660e1c07680450d02239c9d1404990d201241cf8055130e3d244c5856501da3ffc073833b12260c9462e404980921edc4c540498aca3cb406a4045a30e1dec70c403b891e3e4c01d403d80661a0400a871713a2186404e8f828077)))) (q (q (q (ReplayFast.packedGroup 6 0x37a407c82c90092132403b8059018e051c94b86b100021b4c91280b90c4a1a3432287b7262e4f2c14f89bd213a4d2c60f8cc909ba32aa049c001012634246f48ceb244a4a5c6d593cb1999024e00091d3244a02e47bd8fd31bd2000467589bd252e4d2c9e58d5080ef01641928049018e03e4000855b0172489403b8fd3019e3cac00088c50c3a1edc1c18093252e06044c4835f13820d9c1008dcb211249fa067c00126962caa03bcf290c8a48942ad86b1000201dc04992971b5633341af85411a01024e2ad895912a6049c6dc4077a28e408c45e88eb053e2a9202cc2c901f2031c0249225000202e403b80590ab6335c680833b1d764bfc2a0929706be2e3a02cc2c901f2031c0248de90172489400089bd26963cac4558a2b1b1e4a5c9e5805880ef0b2407c80c7009201dc3158de9017248940008fd3012626f49a58f2b00b228ac94b93ca8127031c00091d3244a3dec02480f901723f4c164941d1bd21ac4369855b1ad234b49a5835f0d1a3cac4c48647213a049c6544077859203e406380491bd202e40008077283a3f4c61980930ab6359c6b4846f129d024e00089ad137a11bc9a58d6480ef0b2400080771c8a45c466a8cd726962f0a03bc2c9000201dc049846f186a033c2ad89bd269618943468ef2819f000466b8cf522de121a049c001135226b49a5855b19f901de00092ff0b62335c669855b289101660008bcf19aa3b4c695404980b203e4049804913764894463807713963c0c795898a80ef4894463885d05922cbc4c589a705560d9c35980770f861b143638c390ba218fc2e540778f1a441c1c18ede8093024c42e80590d0a1a7c2af86c3105e20b441b8de10f8e012459780cf1312489415588c500ee0d9c10084d7069e122408040cf81f2031c049869f10ba016434286c3105a1f1c41b882f1bc20124597855f001a122c60685191c0a0f3c06792250d0a000445f86d105562dd463140cf81f21b4c03b89530c4a1acc322842314621c0c13d924c80931f1c2af869f0d0a01244de92250a32232403b8f2b131901de1558367040201dc88340498abe01243e78f2b13110126367804880db4894911862b0d1e1b4c0364093819e488c31580f901261acc34782c90da64894036cf330fca01b2067c0cf244a231c4d588ab1e560d9406d898b1396048c155820102a5033e02c80c701f2003434282c9000213e434f855f0d8620dc39680cf0b0e35a40ba916f22e2121c2bb40cf88de38240ae409380b2031c07c800d05920cec06780931c12272c0919364819f0b2419d868f00b2031c07c800d0c56488c1b2809312b648940828379118e272c4c58c8f007e1e32049c4f90abe35a202cc0c70d0a0b2419292250126210445e869f019e0524082922319d60d941bc86cf091e01644a941498592210468d820d0249033e00082c9012621042af84f9064a031c4ac80cf0a2e346c2a686250d1a414c88840cf8592024c420848b0abe13e49128325117a031c07c800d019e33ac5978df112a61b441558bcb06ce08044b0863f0d5e13542e5878d0ba20d241a7930f02c22ae2067d225064a22f47818f2b1a41024e0a4868d0dee0de406380f9001a024c0a4816510ba2dcc5b8862b019e05bc4e589bd131a1a7c2458bec82df00340b4416d851a23ca0b2c1490c5603e4359922506420b24369868f00d9024e0a4862b019e03e435992250642031c16486d30d1a1bdc1b28379012601b679983cb1bca454c072806c812718ac35982c90da621740b289cb119226f44c68fc10abe080424586d105562f2c4ed863f09aa172c3c6881b0ba20d246428383012623ea0b2c6850d9e150467c89bb118a262434f805882931a3406792250642031c07c814902ca13e435e89ab1396231c0b7816d1ee105be2ad846f0d661b4c0ba935d0b0a169c3fa87f1131619547398de110bd05b60009225252e36ac57b8a4082cb031c07c800d02ca272c0b4c55b1b5d05962af8dae8293033c09184f9029205764d688ab091e1b3c91288c30d3e1a141b28379130e01661558201024e01620a4c0cf01f2031c2a18f71115648940068001028646c409e8bbd073a36ac9e58b8e824726ac2a189ca819f033c704885c81b7126409e8538819f03e406380db084e033c9128de709321acc00680010da6108c94b85230a76048c5c78d5126ba30cc8a6856f02d9048e1af854d2879036e21386f7027a452a067d225018e03e4006800101b6041442e8db11b5e4a5c6d580ce81b700340008e0910ba36bc94b8523019f157c57b8d4e80930aac02440c7818e03e43429225119e033c4ee86cf01b6274434f848f1e56264c155812704020d9c02cc34f0a4e01643c640db81b63cac4c940db9e720a9c24b89dd0ab64894467868f05921b4c1a2812704020d9c1a787910fc640544d981231e720cec2e280db1951033e70480c781f2000406389c313ba4894597934b119e17544c983670d6637a424d89d10d3e157c24580cf07162dd464840c78002031c9a589c2818f489407c89c3119e3c0c4c9837924a60b2407c89c30a8248944678f031326031c2ad85c51ad9031e1bc800122e20ceca0e92ff26260e647f98a26803b031c3698001003a22aca2c8e5a828f33ac6f48840824b38246754123a77a31a2080c1210a7103e6000926681d70004759403b8d9e00ea06ec6b312e9) (ReplayFast.packedGroup 6 0x1d54075402f801e4adc017400f80024f340078029006e00bc1be84ab00ee272c4d68a2b0c461b4c9b884a3094201dc4ef89ad09561894378873500da277413589db00021b4c03f827880db000439040378052003c000802f06fa1a5403b89cb006e4cf2017c077000e2472007c00f018e00bc31184ab000200a49fc9313019e0e643db811713a5003e036800f01f600040038157124903ee00780fb01a5003e03680fb0052000400789d702ae274a007c0c700da03ec06786d326e2128435c84ab0c4a01fc00740cfa44a000439080cf02ae2ea207dc0fb00d9006614f801881f7031c017802901f6274c311811793a209ac72987da81f700bc07d81170c4609ac06f41178b3e188c4fb89950c66080494f40fb818e000401780fb030227c2082c007124903ee72987db01bf189418e80ea818f00bc31184ab00da037c06381051cbe12ac13585d4818f031c07d80df00da00bc0148117006f1ac401b41178c46274c4e7826b13a103ee017806d01f64f6201bc4ab006d003e00784a30e69037e017806d018e03ec06f84ab020a3004287410592ca010c4ca40df89564f643128695056e387c1ba8f590d5e01dc082822701be12a2082c375056e3d6434a8e1f076204a4096873481f712ac21b80fb13ed031e075806d005e11bc0038bfb124901b6255800127f100de31286e0805f00bc01489ab0956000411a80370956000411a8541136a32bc4c389b913661edc1ce818111ea26c42ad8dd3105a1d52017c007122e000425582350a8200ba01bc157136900be15b869506f2000411a92250d2216ec8f9931f026a0a7ca1e844d260a2e3a014c00100521bac0364029805e4de403b8007123a155c48c8541099200a2017c00700ee1fbc347802f26f2034c06380370ded031e0038923122e0834492402f8d1e001c264802f102a1f8c79f8cfb0dee4adc1b283790fba244a017c007005e039c1ca88e8805f1be434784c9000200bc5f58f3f0fc6427c352855710aa204c075402f8df2001c31592b70476031a015c02f0056136a080c55f0ab628f2075c0071245036e91288b880db000403640d9859a258a063c0c701a7001c4944077800e00046f480771c12238c9fc9225165e4de4000885d0936246c1d6855f252e36ac83d8d5080ef108c29d813101a6193421180770a75034e2118ecf1bd2001c000842923b618ac5f58bc10002247c494891b140a2462067c001053e2e6c390824a818f0e3c4894077800e00045e089251bd204845979225012622e4494891320b6213c6f0852b268501b64f4803f123d01261c489e2803f1514093855b0ca220f49bf865b0cba40bc29740078002499c0008007009200fc4e291d3244a23444f4801f0d5e3dec03b89df00da4b1a03bc55b0a823c0c6aa899520462e6a00fc03f000201244e2800700ee474c91288d113d20b2479588ab132a04e42f28f03003e452c4ef4049800200fc00380c713fe27dc36f89df0172274c0ba89e910c601244da40c780021be40758825132a0d9409c87dd235a277a038c59f0c7238ca00ec7211b6d001e0038de9007e0004912800713d210a4704849b0c4a15dc8ed801d17362e3a014c001093621746d740078d1a00fc00089df00e2031c0038029132a033c4e289e90ab6489437b89b525ae1f843f1880d10aa036c4ff821726723afc06c80d281b700044f48e9712062e6c39889f6819f00044f49225104a3a2c74b829f17362e844fb4029800e000401f89e90ab6489446883671b09001e000803f13d2489446882c90da60d9401482ab04023c0c05189c50826001c4da40c78002489401f88d113d2150c2a0857b136a271431592231c9a0d9401482ab0fba080481389ff0f1e1e343c887cb0fc627dc05c89d31fba30ec4b285f5252e045a038c001007e27a44ef855b244a0b2406385430a8226d44e2922300520de40938c9500e231a2063c001007e27a42ad8d00816f156c2b089e2812732c42af856113ad01669a585411ea900fe000803f27f2382402c8001007e4fe4075809306ca0164000803f13b20004112409380b2000401f882527f10166000803f00b2279a03bc001266901b609c88aa80b3000401f93f900b20b240368c3301ca050c0bf8dc7016e4f22036c00127f202e4912806d00ee4a5c9d6829f2362307a03bc00100ed01b600093f90c4a04f46e34059807e00049fc9223027a000401f82c900b201b403bc33b146a3ffc2da406d800200fc9fc82c901721acc0364059800200fc9fc80498286488a01fc0491bd2016407c8049018e0b2491280b900ee0cec01f87b70126489c515855b019e33dc4c48d2d024e36f41398ca91e0e2f12049c0f9009201dc3db8f2b073d00fe03b804901f2031c05c92250126489c51580cf118a25644c48c8f06ce1e34312868d007d033e2ad86cf091a033c78182bb1179033e164833b1a42380c4a98b3b2229024e02480c701f200041af93cb04f212343678093051a23ac6ce88fe812722f44668e21116d01de02480f9018e02e4912805900024a5c03b835f27964d2c24686cf03024c5c04988bf17962332049cf0302d901de0009225252e0a7c0ba8b8f1b1e22aa02cc0f900921ac426480c705920004369805900ee024c0a39297019e474c91280b91ef63f4c6f493cb137a18943468645262e4d2c981909d17ea059c64f40cf8092)) (q (ReplayFast.packedGroup 6 0x3f627c896481d31acc358867901d20a1c8288fd721921c1c1cd8df281d303a435886b31fae0a1c8648eab1be503a635986b10e0e037403281970936039c7eb90c91d4622f40b8812112ba151481a87e3108e377c48740dd80ca1acc35880dd0e0e03f41f340dd814a46aa068c545106502fe2a2854f137902be052800680ef0734623406580ca01dc35889cc80ef01dc3588679015e0e6c82888c6815f1ac447c86b10d5e00243598077118e31cc4d5803712b6273c4e989d1035a44bc471854b139502ae00491aa80ef01dc35986af0d62256c4e789d311f20e443b689d080ef0e6c03286b1139a002479d40658d661abc358867900ca273c4e9868100ee231c05588f91eb20d946fe88430f860dcc42092cd13a102ae358807704ae006203bc0650d62274c35789cf0d66256c34c80ab11f201dc4e840ab8cf20e6c82840778ba6186493c8c7d035a200489788350af23272032c6b1006d0066052801880bb104c2a58c1d1ecd00f603b8118803715642a28c6c8003000402e8115239500060a081352622006c2c79277001a00048e1858d089204540ba80e70a3e103c01e8bb513563a2406e8565017d00f634a8f5f0c0e16b200dc00123864c442c7858d026a039c2248bb5135626a44dc819f25f64b1c4d64001828604d498891c30b1a11242c78115041207fc00d80e9098612ec068820d00ca1c3c00080b11ec200f433c870c8003163c0068e890cf2163c09a87990e1e413436c80ab06c21c2c30393030b8a0002032c51510f2052403280ae841b1b6419d86ed03770af41ae40af8b1a11242c780af03e232ca057c58d0892163c1258bb5287a02bc82e82510b8a35c2032c51510d601942d94149816201e46e840d18b1a11242c781bb0b1a11242c7800d176a34f40a4401ba362470c00d80e101a2092428f8343041a083c0068f9f0be61752107c4490377079474f8bb5197a34f40dd420d86c2183430993c084134c442c7800283ff46b45cf842883fb34f40cf41fb876a065a0fcd01f03c507d62a280a0836706cc51b41818c0618441264179970e0602028c40f023e0142000c00102f1029e00080a6817f000405f41ed800229320f5c0011301079e0008c5e83cb00049eb41e38002179a0eec00109dd076e000877283b3000421841d780022f420eac00104ed07460008ddc839f00041f841cb8002425a0e4c001077d07160008748831b00040c641c380021eaa064c001019106ee000899a837300049af41b78002280a0dac0011e2d06ce0008f208363000445841af800222ca0d4c0010e3d0696000889a83430004469419f800226da0cdc0011139065e0008966832b00044bc4191800224120c5c001144906260008a4e830f00045294185800228fa0c1c00112f505ee00089f282df000452a416d8002290a0b4c0011305059e0008a5882cb00044cb4161800228020aec00113f1055e000838082a700044934149800228820a3c001142904f6000896c8247000449941178002287a082c001147103ee000897081f300044e340f5800228ca075c98b134a263a06fc2c50041029600080a481b700044f540d380022782067c00113f9031e35980b980123a22016c2bf0059019e0048f28807b182c30086d500ce030c01e407fa5ca3db46064049875a0aac1b4848b0d1601fc34f80c7009202e2063c5ef0bf6314205cc6cb0cbe0d3c2f48e0a80930124025c121258d0126025807f0d3e0eb415583690d96122c34580b90bd217ac77d88430dca152402440b9809601fc34f83ad05560da424590f318a220f42fd8e010692012497d93d8809701fc15d84f70d3e012c9fc83ad0916132400480b900020eb4264868b0916012c9fc807f0d3e13dc15d80c706d20aac36585e91df6208c421882f0dca1bbc93140c780120aac1b480b90bd60e0c38987110c1614da05ccf9f18a2167c5bc800d12f901fe02593f9075a122c03f80091f3e031c35680b918a2167c72f40c7891625fc2cf86a918a202e630c89f680ff0eb4155836909161a2c03f89850d4a3374335407f875a393c9ec404b875a0da4245868b099215ac27a854f2136126c421807f01722dc402540b9899202e434c8973130a1b5406383831461031e1b4909b107a380474782ab069220c447285fd11e222f4611879f12ed02e61b4909b1086153c27a82ab0d96122c3458b711df501fe1d6854f06d2426c421848b09ea31ea03bc9a11cfa0f8c0c4406d801204c493b40698002309a02cc0011d522802021c00100d100fe000884a806f00044ea402f8002305a014c12d1ec1004e18780f4801f000438f8012800f0a7c1d4400181be001c000800f01b50006007922501ce231495b80e7005200049fc800f244a00bc60088d0805f003c91288c28053003c91280771191003e003802f001e01dc0008029137e24644de8f2b1312272495b89a90826151c4e1846f024e010c19e8959252e23da014c007005e00a401b80e7123602e4069403780ee000436980eb13f6279c4ee89d1256e1ac424b869713663ecc4b18043132500be37c80f8801f003c95b81050052003c00093cd005e00fc01b869d0d424d2c2a084ab11564adc0008059002e05a202cc93d122206044a540378d061504246862b000200dc41788371ce61f043968059076e156c29692b31e4900de95b8efd0ba200fc48d90411242) (ReplayFast.packedGroup 6 0x277463880e901421cea077c0ef1bd22742084c0ef13a202b42ad8de913b903fe084890101de2744056815d0d0e489c4fd92cf13ba123407f913b13de1a9c1094109815a04244ee855b02ba2db4427903713f603bc087c9d1021b02947944109a77203be07780ad09ea157c0ae854f13f604244ee8c7116da26cc3e48fdd12c64c5c4c980e90142248c1d388ce821303bc0ae80ad13f613d42af854f0d0e04243728843108e1e943e5872d096230342c083b712c611ac98b8993021a10743138446821b02b427a815d0a9e1a1c37288470e5a160423588430f9626cc30f84230b8e493494b8383079e240470286630325042605680ef02ba27ec2a78687021226cc79b88430f4a1f2c2588c0d076e258c98b899303c63f140ad410986ca057480f899303c60e9c0ad40ef815a13d42af848b02ba153c34386f91f461a947758f9901de37d44ee87cb08d6135c0aa90110c42187c4678fbd043903561c78170815b04344fd811d0d4a02b40ae932713b902b608680d502120d14056810f13f605743438131203e18b41b288cf0c4248c44b1905d120104264c9810d13f604743528569071e057408488cf10b61bfa084c10d13f604743528569021e240408689fb071e279c0ae81710dfe248c427872b1bee04244d9410f821a27ec4f38395021e047431e884f1bc205040ae92c7145e048441388ce828304344fd811d072a18f4427872b17ca057208ec0d513a1043e08689fb01aa02b40ae89930bfe18b4491922f119d04364f38077001212aca0185d48213133c71240e9824e31641b482ab0bde17b41a7879324b5035606a89fb02ba37a44ee8549091a159c7d689f681ab019c4f3400b8832379479981f101ca002a066c6d9092e3ccc6f286931e6a1cdc1a9851b2019032e82e8dd10365030e5a0810918a635ac05ec3111ffd018e84780ce80b721dc0938888800305fc0be805b06721444000405b817a05fc2c7805b0006018c08780e90b1a047406191a9019a45bc06540cd83c607943268d99143a159c0698e6d1345032e103817d10f238ac0659428818703a408e817f02fa043205ec06300b6043c07483a3040e02f487e80e900b605fc031810f074602f498e83a1060a0c0c2c780030b1a07f40f281e30186142c28884f102822ed2061c2fb060a3a7c5c180cd080e42f47d08bb0817b05fc0be81f322ea1de2031c05b01d202c4061833922de41dca2e90c280b703a408e805b06f63ae202dc0e9023a03540f481ef00b6043c05e817f0b1e1634074818f06ee05140a580630c0e18441038def0c9a0e8c50e8d8d1b2e2ecc12e84331211018e074814500b6018c31482a0831f016c03180e90c0218340a282a081ab0dec1a140bd81d205fc2c6886b03ee46a406a80bd00a20b7c16b83850d92504c35b8fc50c52093c30890bd2521043e0bf8067000103a60bf858f0002142c28880e900ae05f408781eb0156010c96782bd179a08440c741eb80ce010c9678397031f063c0d98ba900d64ca400340e982fe144402b850b0b1e16346f480d5067603a403383a1026a4082074c0ab01d23c2450e8d970c1e07ac2a48cca831f063c125417f823a50740bf80e71c8908764d9819f284226e210ac0f9006e1fdc06d415b86d6233a088c36b083503ce34d86cd0916400493182ef1045026e09a815a802715ac4d083e31cfa0f7c01384a309d2004c20c8fc71815026632486b908f649f47a0809901360f3c1ed8ed503560c5c18f8111021e0d0c07981ef24861e02018c03118d5084e5c9896282c731fc6db8163197100960738042804318a40d38f151e9a04cc01283c510f2008409692a0833b18a410582c322aa06748f8826d0fbd083e0e1854b0aa22502106c92d13524b9449842099b864b920ffcdf7270226f20e9c2f50b7d07360ee891c809b02ac004804c838f229c79b40b38c321b2c34e85d30c661a142cd883b038e068c03791730c12073442881d30af202cc19682cb099634320e6c6cb0ba61a142cd81c722e6182442884ad059640ca0d6c801101a16f493f81ab05164e220b8d187109e0da48428ec71bb505ae008815f814a3a220a4c3b9109903062098530815f02bc060862d13bd03060608925019e02bc1bb80a505163a544da81432596211448186370c320ddc1458b7f1c66096c60a917f224d050e2a5901f13bd030605783710516029474a80e725b6071489380b122fe030208cc219015d04562b08dec81fb0e6c05540dd97ee036a03bc011017101b6076832518c1004635886b300ee002406e839b0022165c7eb859900cb378c1fa4011826a01dc03680dd0d661ac4836839b00ee00240328679022a003407e804f0aca32f4008815f1832115c2c9411592c603b407ecc830aca3d8403540e9826a3fda06ec0ab00ef03749fc80650d66257c07680770e0e38244ec85651ffe320a03bc6af01ba279435989e901d21a0433c9051119601dc1b283731bfa28d442187c3259a279a03bc6af01ba2794359895f00ca1ac433c8f5906b63fac03b88fc81d3036c06ec0dd0d660454074806501fa1acc45e80650abe04641b28db30cf23d6435986b10e0e36441ae8feb18ee05540b58cfd229a303a08cc0650abe1acc35786991b020dcc4b2819712c2243c6ef88430f8632742e98962822b03a406e80650cf2414438381150abe36ca08ac0650d66))) (q (q (ReplayFast.packedGroup 6 0x9d41bb801b00a2174401089ae80a318d42b3857c809705ac13a89b8801b05ac13a89b920a20e0c01480ff04ea00340b5827506ee07240e28011033a42442e88020801b3c9c0e2887d10f602cc34989b100661adc0299044800b00346f4800d00121b5400287b7017a012c0048d8f0daa05ac00687b7017a00140288075181202848bf405183b201ca025c1d906fd00b6025811b018a002c05283831c3611fc23d887300ae38ac0f78051066a031c125802d00c20e5c05880af031a446c03593d10366159c2a58a1080c30e8c02186492416081c229806103023d42030c1450c52093a016cf11085200b40214051814a014478888e3074101460258e1b08f6029419d813501ce07140b1404b8096014403180612302012c02893f9014a19ba031c04b00a24fe405284791ec619ba028c04b014a023c1fa806508ae014424b9191264619d407386ec80a3039c19d80f7073a026a025c0a50b2e047c23d804b047a37a40e28cc4809702942cb811f10e607bc240805101ce0cec6f9839711b20092023c55b01062182020c1b31072058431a804100860e5c15e905d02422e4c098817b01a61a8c2b386fb10a6213c4008e73008e00dc9e780f91cde40940cf809903b1011e0448c89033d01060d9883902c218d4020817b172600940234041836620e40b080410096418c0ea404b836620e40b086a30b6e0b240d0861d034a066c12b82eb1cfe214c4288801101a1f0c06785d324fe01bc2de8be11b360a4c14a83eb17b234441a98d9328761b046b1868305be03e47208024808306840d9883902c2066c0d28383072e059401280f90082034c73f884f1bc2018c025934280c706cc22e8037072e20e40b083831cfe21443e1802501f2018c73b80ce8083167c31a8e7f10a62d644068201109e1a8c30e8071024e1f740208c9700c60acc158882b03464e6c62b83eb052a041a023c83902c205941c780f90c8643046e0804701c61b5c069848d0121038e35b816102ca0e3c07c8c8d0912024422e8037275e15a442884d5019d02460b282b502c2034c99d87dd03b207141b280e30226342c2418091198d011e5ad804680c7174c0314141851a22fa092c98f131250844c540fd8d0e4b943e2906e8197029406540e180a6038446e84c6813f1a942b18689177d0046008812500ef033404f806702962104055838303b603fc03b8d4b1c1a3c0400540d98016003406c409f946a033436a801103b63824675855b0a8a03f4637815121da05ac0ed81411a96027c0fa88d082a300447048ceb03b634a40a8814126b6352a0a8c16b019903f606680111c1233ac209816b03b6151407f81411e62352a066c0fd019a002a07ed3d90022159c09240cda7b200440ed80ff01fa0564675814b0cae05040668c6e81fb35e45df40498c3e485a008c15d02a200446f48155108203f4024401180220e0c67b81db146a056c1d681e30092348484d8841107a38049cf8f5682bb33ac0ad8cf703b60eb40748d2082b705ac0a8401182a202ac0088425264900460a888410022012667b81db075a0124690415986ca07e20a8c15127b233dc0ed8ceb1af64c9a0aac04d02a337a442093d902a215a469483a502b202946cc415188461b5c51680a51e22010a0a5c14103b621040a58925121e1a040a88c6f02aa28d42a292570f921cac13a9005117105560a0807703b621040a5890f01da1594492868102a21a7c24793d9227640fc51a88510f96136c1e7942318dd054659c81da829705040ed8689029609d459c8c6e8297076c1b688d1064a07ea0a0c1db03ba0da4690411d8a8a415a087c41908f6508c8f7917f08ca1904740926e81bf0b0c06f4011802228c2084c19725ca2562058c377016103fe61f883e8073049c01c409f8a8a027a019c629006503be0f181cc81b300249d840c18a86030206bc64508c9013603b804c815b186c06b40478d2a011a050c0a1037101460fb80508147002475240a180123cf201cce15069a17bc70b40198aae1f3a009d01f0c61002e05089c30032264c005810f06e60472005c019001605744fd8923132601dc34493170146279c42280d906ee233c056801300722402009c14b02ba050400589fb021e24545f489d113de004c3db40d9821e0472051c10f0282057437286e30a8a042200cc01901ce0504093810f001605744fd80ff124602ac033868905560e0c4e88f830bda2e7200cc00b0146248c00c89fa8147043c0a0815d055603642f785ed0212151405140d982ba050408790f3107a3a3c7008f2313cd006608780d9023a0dec36a86970d6605040ae80a5187e1c4441c80ef0706054400c411d814a000a06cc141068a043c0ae896301b20abc7ec89e6821f0504050815d021e0d141b489c301ce0772087c0ff023a264c03b931713ce043c0aa87c912c6050492b89f682ab02844e1814102ba3c340a5411d801627ea07fc1410aca156c00589fb13ce019c4e8400b8142270c005814101fe1f744c940ff8016411c0a085670a4a05744c9817101ce0732005c1410ace05740058e610295002e00581410ace40dc75f811c801703fc4b1800b0282159c0ae903f1cc226ca056c0ad02b9052e00589b28283277470480fe823b27bc5c98900821305740058a1a81ff02844e140ef82ba1b8c056c00b11ad02860ae80ad0a9e03fc4c9810901de) (ReplayFast.packedGroup 6 0x18c0b8892520b6213c395820c80cb018c01589ab00ba1be422e8065036e0072032c05d00c600ac4d586f90d2e06a45c1406380ba00ac4d589870ac24fe403181791431018e0cf8e7f109e461c073892c805715a4352819f0dfe214442a87a50f961cb403189a90d0e122c01593f9141250842a78df51f6e12dc03e89b480c701740cf898702e21a9437f89af10a21f0c073892501fe3b7477585d1125646b4095812f038224bc2e9800a80bb01744ab405f800226b202ec98705a226d202bc5ed18ae1cf4042400f922e118c0cf400782d61c84006800f00d6079c00385591a05014e36a8647219901464c7912d11f9012e6f380458cee057a018c6b302bd00b607f86e2800300046f386770ce24b1c2118ee10dae02940228135006100066f38677017219f433884231dc210a478892c71c121b5c05283a3074206f4022831b217e00b40004045a6ba0112000c0010b2500ee2b28127091e1a7c157803b01da0e1c81e877b0f920be2014c10d019e00a44f489df0a8a040430c816b00a2049c02388e1009501460b589948053277c0b5899513a615940558383001200a4067816b00a2012c5178c71136901460018e0d06f620f405a89248097006c07389c48053234405280cf13be274c08c8029009627a40b5883912aa01fc012899e809705ac02a80d9130d00a64e985650c3207d4093836b040227a402e8ba51c96249407380d91351008607f86e480370da4077400d834e002c0b5800d003600849a8401b82d600344f18275005203fc0b5800d0036012c09093a5137222849c0854b16724b4441e89d71d1e03044ce817913e9012e0b5800d1ec2008615e93d8803705ac4ff400d805203fc30c82750c6a0034010801b07064aec6ea8121072625ac4bb85670a963a4200dc377003600860b58377057a47b46e889b502864d44090896f13bd006e4da81431ac22592006c377005203fc00d91ed0042166c427872b26fe407c006854b1fc601440ff402180360ddc8f6838325764d646ea8121257618d401486190ace3a4432b800c803700a41bb804b00360e0c91992bb191623ba00dc04b0d3618d40108377005203fc30c8f270b36213c39593811fc6407c0ff80a513b2222444380b30036276c2e885e30bc221e42ce4051802227648b985d10035012e01480ff04ea0ddc025859b109e1cac9bf901f0019012e1bb8383246623b2014c275033e0ddc105805122320e0c02b804b0c5a05ac0658121019e0084342856b0c36034c4048089005245cc0378609065a0cac23881a503363432014c04b0c5a015c028837701a6082c88c8383019e202415e80291e2a17442e981c10ba20192028c057009618b413a8051030e062c0b480530ace1744353862d030e18d4737801b0209014e010805102d20aa402b86a704ea062c30d81b1035e012c31681870c6a08642b383931cde1bec0d1810510a62144057880d0efa095c9cd846b08da11c402981df06463d72029c393209e017c4e9405180ae18b40108685002201442e8801100c6015c025862d004209d40298071001a04f410b801b1351014e2e8862d1e2a065415483930c52006c2cd89bd00a6214480180290efa061417b86b50356173404e83e080e3176c2e8869b0d0a18d42b582190ace4df473788510eee1df43e186c300e20aa41c9904f05ee0ca428187d90ebe1d1c1694071803603ea028c05122e60e4c0ca4065803603d2031c05700421a1400881d722e601862e9817a80bf02949b9404b8096015e0b58160809709d40cf837704ea0084316804b0c36015c9e689bf0312104c02f838300c2032403740619e2a082c36c85d10ba605bc314869321ce091a02fc1890d361a141bb92331baa06d40c18121064a0e4c02f91731f5e05b42e885d3208207b202bc37704ea18b4025805720a248cc6ea81bf036a048406f81d109f6214c427880d1ce6442c06085d1137a0f14914405788de186c1bb82750c5a012c34d86351e2a0e0c72e806f10a61744406939d0516015c0db86932452449c873810a80af18d41bb8275004218b4025869b07063974429880d273a1ecc30d846f00de176c0b58721014e10e402b80610196034c0908bac80c318d434d8e5d10a21f0c3be85db0d0a0d1410c836f0f2a05ac3ef81910336065c153832900f5015e1c1863506ee086412b91ed00220cec08a81770186066c5eb404b82d6059c0c3818b13d218d420985430c3611bc23387b3101a319c9ce80810516449a010c153124a05ac13a804b0c5a008400689351c9224aa025c92502d609d41bb804b203e083c671883d1b92166c494404b82d60ddc025402182d60ddc010804b870648cc4948393121d008607f816b04ea00840ff883d1d1e37242cd894712762ce493a8629127e04847b08c930ce64292010c56b02d612ac010886d128e152c59c899d127e447c4a640218b36213c39593811239006e349837721ce0082006c275001a1a043428122801b012c13a801b057a26b42b38917001a067a00dc01104ea26b4025863504ea01442e885d3003602ec4d481170c52014c82883831afe13dc82089aa80a719cc33c82bd1f0d006e02580510ba23c54349801b2452439c01488dc803718a402582751e2a082c36c82bd0586006c0a38123027a0c9402885d3048e045a00dc04b04ea245c15e82751a3609d44d682c30d36)) (q (ReplayFast.packedGroup 6 0x3394920895d279e272a019c02f005a0074007801913c6272446a854b01ce24a4344836d1ff62114421883d10021ddc7478e0100663c644eb93cf27b100be016801d001e006430c800d005e278c4e489990a96039c00d89290d121ba44228843107a20043bb8e8f1c0200ce4cc82ab001e104c61d885f024e412481389d713da14cc33485f7040a125c285911f0cc2124c24a8f09070e27d435c84e705aa0f3c24285be805f0034016801d003218640178033137a24744c690f3107a37245f880d5071e276474f8e7f223e276a019c0191916003a017c019005a007400780e7191626f2016c02d0032003c2a9801d0c321b2c46f8845107a1ecc4068e8f005e00cc638927508264b7409080351492159c98d8b87133227d415e863323ee3d84329821b11a900d60078019006631c42b393d88067006430c800f0aa6237c41e8dc9003a278c01a80190c32003c2a988df108a00bc00e803313b62f6c4ef4033901a006430c801d13c64c049cd402f803a00bc4f1800f08d6006430c855311be20f46e4802d006600f401ad241139500ce00e802f13c6006430c800f0aa6237c422868713b63a0c1c180190c320e3c72a898d0c9206b44ef402f801e00bc00c8c71096a104c30c855311be21144068801107a00b400e89ff27b200cc4fa8b87149100ce29e88a30032186436585bd23ee00d493f82590c92241a017c00f0032159c638402d89564fe400c801d016e1c8400785531b6d007600e8e090096272400c800113da003c237802f0c3227fc71189f51f2203f44eb402183c24f7a00ece09000200bc007801d137e37a44dd814d138900766f4800f0df2000404980191bee20f46e48845101a18d48f586fb1d7e273435389cf2216256c2e890c11cf10066052801902d60074a0181ce803b006437c816b004202942698024803302940678161003200b402f8853101a00dc020801d2216011200ec01d0992033c2e885d3006500de0678161003a00b402f88510f86132400c80e702a61a1401b402d803a1324067801901ce054c34281610d3618d405280db0002034c2b386fb10a21f0c016800d008200de0cb801127264b342e88033808e05ea016c0cf02c21a6c31a80a5003a006406d800101a6159c37d884f1bc2142c073815302ca00fc01282ab0fba40c41b281910d2618a40728f7f00660f240708079011640b200ec019019e058401b801d01b6039c0a980a50002034c0168041032e0cec7ff806c805b00340468164803b00dc067801901ce054c34281610d36029427c920f10a2213c3e18e730d26224c00e8edd019a003c2e885d3008200cc016817b235a04cc18a8eed2182462c979401982c2033c07c805b01b6018401b80190aba17445dc406181f2033c02d80db02c21a6c02f88510f863bf43aa85d1208205ea02fc69b25d1016e067816100b64df4000856701a5016e07c816110a21f0c02f805b006d017e07c80cf25fa006202dc00101a6033c341869b014a016c27983df00c21afa02dc6350ace39bc9d8800e803303e40b086350992016c00c800f042a018c4278e7328aa017a031c78900bf0004069405b81f2033c27b84c9014a42046da80d30002126a00cc0f9019e13dc24581610c6a029400c93f900b600340208e37032d016e052803f145e010200cc0cf0ba605ec07c84f709161324341869b0d9a02942b5855d241e126c428884f10aa2de43e587c31df61cac0798019054e0424069804121820e9c9a8819102a6078c09f8164808f410401b401d81ce054c34291030d7d004e0098047003a153c05f922d137500762b5801c808f18642b5872121a236dc2a289e30c6a011c8f389de808f1514073805a802718642b58721008e36dc00980e721a21fbc4f186890c6a373402dc0d11cda1cdc4c640138ad61c846db854f099202fc4e4914b266204840928cbb1c6a36643c588c506ca004a023c56b0e4251ba022c4d3001d00ee31b855b108e1cb441e8e8f108a20343d986190a8a1494237843d1dca4b74056939d115e1614327805b22f60a3c5c5403181ce001c2a2815703960a7c2ad802311e6050469940078ad614942a280068047049c2a28083004500860b08031004100b601b8f3f01a5008602580d3004200dc0cb81650076033a010c6b1017237a43db81650142034c00781910706186c101863701b640540a48dfb0fc1003e0cf800f1372017c4ab80c70042261c02289ad024e00b400d800b135e0724023405f8042261c02289ad024e00b448b8689001618641c38f84808b00b47048917001e26e40108987135203a402589ac805b003c4dc80450059017630c92c0805b039c00789b9221e32bc010c00f02d626e2007c00b033e00840078383072638b4831891712ae1a248f6905d17260d9409889b1135a1a8c2b38bbe801f01744d48021148e017c97b884f0e5601744d480e7033e1864010800d001e00b202fc05d135200842b08567015228349e7850b223e3ffc2748a0f254a284a02ec19f0c6a01742b0802b135a00049e6405d833e1a1c0108e13197e0d9480f89ac8057159c8a04021804200ac0008567135900ae4c3819f0056049c06a903b25da32944d4402b80be00864c3838f00ca261c02e802b13561ae40cf806302e2249482d884f0e5601bc34981fd124a1a6c0cf80ff0042295c0e182a7214101be032819f130e) (ReplayFast.packedGroup 6 0xb014a00040049331000a00040018009191201aa002c00d000300240088001043200141d38014800b00640048005000e005c916800f01aa004c0494015802a2462008c009000e48b400c84ab002e003c002838f0026024c10493f88003006400b8011000e0094021801b08ba007446288c72842000200ec019002e18d437e80048037006400b8011004a18d4002801b118a448c4ac401b8036213c3958019000e001483f92e500030004465401b8032005c31a8005274e1bf445e4017801e4f64007801313da00440048007003227fc00d90d1074e27240f1934b0a9e029c00b8db08037003c00989ed0022001c00c8059004a010c05389c908ba005c5259104802700040034011800e003c0008720800f003c00189e30c6a001400c89df0d360254001800f123a278c00c8635000a001c37e88c8801f1b54004800f0c8a22ea007c00f0032000c02589bd0d0e1b54002800921da23245b7802e801f000c025800f014a01aa007c0050006012c47d80190c324d5448e8007874e0022002c003131a012c00280070006263400c899900020492003c003010d00164348003801200440028003131e001c0078998800f00140088003131e002400c80071316004c4c493270d46373a009c0110006001c4c58009000a3d244c740078ace006431a8009000a0044001898f003e186435292fb227a26240738a2f0395000e0098567000e000c9e7801a8007000c0528077067635c200dc003003220fc0048275002618d430c856700361524380802b053631241b28383024206ec0fd401b907e2464462836d245e44f491888f70d4603c44ac400386e60adc0738019002618d4003816b000a002430c80a527f20034001801b1af200748318fb10706159c9938121025204b409a92f71fea271436e85350b39007607393271159006e00680a506e6039c34a8635265a1bcc88c88ad070600aa009c16b000a00244f68829002602949ec932d1751001e0b585250012006400d801d04ea008400388c71236377c41e8dc9149233c2003c00904ea006431a92fb0f12213c01180071231008e39580191bbe001c4624021803200144e680dd013e247a00ec01900360014073801d139a4bec4df401d8012106423d91ef021e084409d8f5e803705ac00c861913ae004c07389c90a9230b442187a50035004e0b58009000a27b451788d508f600644948ddf108a1dac009401ba55627fa009c16b00120064494862719120db485d8cef120d001e7a38008800b00642a280110ab600142fa8633003a006c4c8883d1d1e14b441084891342262a002c0190a8a001400980070ad605ac39080210ab6002436c90ed0422186468291d31da6008c7af87f300ee35ba011c121026e04e47488c0511a9008682e91ed02723412009c0050ab600642a2800900361064423872d0b0a11ac7ce855b003620f46e480110026040c4cc4013802222fc2ad80050032151400d88470e5a16142358583107a1d2c42288010ede210c0048419003e15ac36586450026039c4c480eb091a035c3db80970706009c22f826702e626441e788f3073a254c7fc86ab03a5004e0e581571b09001600c8545002200240ba801308d615fc00e801b003e1064421883d0f4a37240108999000a262424684b2800b039c7ce80250396055c0028420804315144b7814f0239004e2ad8019001200840b580128043156c00c80110c32006c4228847101a1cb432785d100423c944ca4021802200247998988803f51dc00c401b802200642a2801a803b05ac00c855b0026002200dd2e526fe30fc4c440158012134c45c4011801210642928019024e0044073801503b225bc00d805d003e07d44e488f700a6231200dc01101ce4fe400ac01101ce049c1a28009003228bc007801500d201642a4896e802b002400880e700321864007847b145e049c21587dd1142228c46a89c9040241fc3438f531c9648d47df9237108a197c2fa8415082e06641c587fd0ed6198c15882b32846402402b8485079e16fc4fa4011824e0d14004801900360054008868905560074517800f0fba044446a401d80320d1400d80150022002420c8019002a0aac3448127068a00243ee8051022227b402988ca8023004448f40158ab6008a008c009003228bc45c800f125218d437e400f8c8a028c06c40098032003c016816b0052039c004854b0022005400d801d123e02ac03383831236159401c401d824e152c3448049107a3a3c700866907060e1c05585c712bd0056008800f005a05ac02a804d131d004600780190012152c01480e7005a05ac0088055002a244c01892cb043200ea008c019001e00242a5802901ce00b40b5801b10c220f47479014801300a4073802d003a00844ec80670012031c8d8804f00220cec6304021805a006400e80290fde1a24073816b131a39b4007855107f223ec010802fa52e2572010cf37107a3804422880d0f6611bc2a88619070e0c9c4528fdb0bee17f49ce81c7004210ea014c02d003a00bc4de801900522764972800f08de211c39686bb021a272a017c02d0052003c00c80a527f23ca4237855b10ba22ba014c02d02d600740078019005e031c01489a71f5628aa017c067005b00640198635005e00b400e800f191626f43f788c91bbe1bf441e898d1b92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29717 : (runProg 6 (evenMask 217) (s29717,get4 s29717 0) p29717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h96 h103 h110 h111 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29717 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1032 53),(R (R Z5652 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z6991 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2737 117)⟩,⟨⟨Z228,(R (R Z4429 u32 32) u96 96),Z228,Z228⟩,⟨Z1177,Z5993,Z1177,Z1177⟩,⟨(R u103 Z2065 103),(R Z7290 u111 111),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,Z6365,Z1372,Z1372⟩,⟨Z2259,(R (R Z7483 u110 110) u111 111),Z2259,Z2259⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z5504 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),(R Z6701 u111 111),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2475 u64 64),(R Z7760 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3583⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3833,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1088,(R Z5703 u120 120),Z1088,Z1088⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7177,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4465 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6085 u110 110),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z7339 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3003 57)⟩,⟨⟨Z599,(R (R Z5347 u32 32) u96 96),Z599,Z599⟩,⟨Z1394,Z6465,Z1394,Z1394⟩,⟨(R Z2293 u124 124),(R Z7604 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z901,Z5559,Z901,Z901⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6805 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7816 u64 64) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1118,Z5795,Z1118,Z1118⟩,⟨Z1951,Z7200,Z1951,Z1951⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u68 Z373 68),Z5107,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),Z6225,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2177 74),Z7423,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z5390,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6532 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2349,Z7665,Z2349,Z2349⟩,Z3375⟩,⟨⟨Z958,(R (R Z5612 u32 32) u96 96),Z958,Z958⟩,⟨Z1743,Z6904,Z1743,Z1743⟩,Z2646,Z3708⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4179 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,Z5898,Z1137,Z1137⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7247 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 (R u74 Z473 74) 78),Z5165,(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨(R u74 Z1326 74),Z6297,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2225,(R Z7452 u64 64),Z2225,Z2225⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z717 15),(R (R Z5438 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1498,(R Z6617 u111 111),Z1498,Z1498⟩,⟨(R u15 Z2411 15),(R Z7701 u110 110),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3498⟩,⟨⟨(R u4 Z989 4),(R (R Z5630 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,Z6941,Z1805,Z1805⟩,(R u114 Z2695 114),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3797,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5669 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R Z7015 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2743 117)⟩,⟨⟨(R Z254 u14 14),(R (R Z4439 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1181,(R Z6013 u110 110),Z1181,Z1181⟩,⟨Z2083,Z7296,Z2083,Z2083⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z564 4),(R Z5254 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1377,Z6393,Z1377,Z1377⟩,⟨Z2268,(R (R Z7487 u64 64) u111 111),Z2268,Z2268⟩,Z3246⟩,⟨⟨(R u65 Z845 65),(R (R Z5511 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1566,Z6715,Z1566,Z1566⟩,⟨(R Z2480 u64 64),(R (R Z7767 u64 64) u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z5763,Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R Z7184 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u4 Z345 4),Z4563,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),Z6173,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,(R Z7350 u111 111),Z2131,Z2131⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z5351 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1404,Z6485,Z1404,Z1404⟩,⟨Z2299,Z7637,Z2299,Z2299⟩,Z3325⟩,⟨⟨(R Z911 u66 66),(R (R Z5588 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u1 Z1663 1),(R Z6825 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2601 114),(R (R Z7837 u110 110) u111 111),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3879,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1122,(R Z5813 u120 120),Z1122,Z1122⟩,⟨(R Z1972 u110 110),(R Z7224 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z384,(R (R Z5119 u32 32) u96 96),Z384,Z384⟩,⟨Z1288,Z6241,Z1288,Z1288⟩,⟨Z2189,Z7429,Z2189,Z2189⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5399 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1469,Z6545,Z1469,Z1469⟩,⟨Z2354,(R Z7675 u111 111),Z2354,Z2354⟩,Z3430⟩,⟨⟨Z967,(R (R Z5616 u32 32) u96 96),Z967,Z967⟩,⟨(R u114 Z1752 114),(R Z6913 u110 110),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R Z2660 u113 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4261 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1157,Z5918,Z1157,Z1157⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7262 u111 111),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R (R Z5195 u32 32) u96 96),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1336,Z6317,Z1336,Z1336⟩,⟨(R Z2237 u111 111),Z7462,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3183⟩,⟨⟨(R u15 Z721 15),(R (R Z5442 u32 32) u96 96),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1507,(R Z6637 u110 110),Z1507,Z1507⟩,⟨(R u15 Z2420 15),(R Z7724 u111 111),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3506⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z6945 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2722 53),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z5683 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z7030 u64 64),Z1871,Z1871⟩,(R u117 Z2750 117)⟩,⟨⟨(R u78 Z269 78),(R (R Z4452 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1192,Z6037,Z1192,Z1192⟩,⟨(R u57 Z2097 57),Z7302,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z580 68),(R Z5323 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1386,Z6417,Z1386,Z1386⟩,⟨Z2273,(R Z7538 u64 64),Z2273,Z2273⟩,(R Z3260 u111 111)⟩,⟨⟨Z864,(R (R Z5516 u32 32) u96 96),Z864,Z864⟩,⟨(R u15 Z1570 15),Z6752,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2500,(R Z7788 u111 111),Z2500,Z2500⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,Z5772,Z1104,Z1104⟩,⟨Z1937,Z7190,Z1937,Z1937⟩,Z2806⟩,⟨⟨(R u4 Z352 4),(R Z4721 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),Z6189,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2157,(R Z7367 u111 111),Z2157,Z2157⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z635 78),(R Z5359 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1418,Z6501,Z1418,Z1418⟩,⟨Z2319,(R Z7642 u64 64),Z2319,Z2319⟩,Z3351⟩,⟨⟨Z940,(R (R Z5593 u32 32) u96 96),Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z6853 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7845 u64 64) u110 110),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,(R Z5834 u120 120),Z1126,Z1126⟩,⟨(R u103 Z2004 103),Z7232,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1311 u10 10),Z6257,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2198,(R Z7433 u64 64),Z2198,Z2198⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z709 15),(R Z5414 u120 120),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1473,Z6561,Z1473,Z1473⟩,⟨Z2362,(R Z7679 u111 111),Z2362,Z2362⟩,Z3471⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1779,Z6917,Z1779,Z1779⟩,Z2666,Z3725⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4336,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1162,Z5961,Z1162,Z1162⟩,⟨Z2046,(R Z7275 u111 111),Z2046,Z2046⟩,(R u121 Z2933 121)⟩,⟨⟨Z529,(R Z5219 u124 124),Z529,Z529⟩,⟨Z1347,(R Z6337 u111 111),Z1347,Z1347⟩,⟨(R Z2241 u111 111),Z7474,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3206⟩,⟨⟨(R u15 Z725 15),Z5471,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1531,(R Z6673 u110 110),Z1531,Z1531⟩,⟨Z2458,(R (R Z7731 u64 64) u111 111),Z2458,Z2458⟩,Z3546⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z6973,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2726 53),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5688,Z1076,Z1076⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z7035 u64 64) u111 111),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u103 Z317 103),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1209,Z6053,Z1209,Z1209⟩,⟨(R u121 Z2115 121),(R Z7306 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2999⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z5342 u32 32) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1390,Z6441,Z1390,Z1390⟩,⟨(R Z2289 u124 124),Z7579,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z891,(R (R Z5520 u32 32) u96 96),Z891,Z891⟩,⟨Z1592,Z6781,Z1592,Z1592⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z7795 u64 64) u111 111),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3866,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1113,(R Z5786 u124 124),Z1113,Z1113⟩,⟨Z1946,Z7196,Z1946,Z1946⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z5075 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z6213,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R (R Z7394 u64 64) u110 110),Z2164,Z2164⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z681 78),(R Z5379 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1441 u96 96),(R Z6519 u110 110),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7659 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3357⟩,⟨⟨Z945,(R (R Z5597 u32 32) u96 96),Z945,Z945⟩,⟨Z1734,(R (R Z6880 u64 64) u110 110),Z1734,Z1734⟩,⟨Z2623,(R (R Z7851 u64 64) u110 110),Z2623,Z2623⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4140 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1130,(R Z5872 u124 124),Z1130,Z1130⟩,⟨(R u103 Z2013 103),Z7242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z428 65),Z5136,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u74 Z1317 74),(R Z6281 u111 111),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2213,Z7442,Z2213,Z2213⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z713 15),(R (R Z5433 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1485,(R Z6597 u64 64),Z1485,Z1485⟩,⟨Z2404,(R (R Z7686 u64 64) u111 111),Z2404,Z2404⟩,Z3488⟩,⟨⟨(R u4 Z982 4),(R (R Z5625 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1790 u39 39),(R Z6931 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2675,Z3730⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4372 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1167,Z5977,Z1167,Z1167⟩,⟨(R u103 Z2057 103),Z7285,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2938 121)⟩,⟨⟨Z543,(R (R Z5238 u32 32) u96 96),Z543,Z543⟩,⟨Z1364,Z6349,Z1364,Z1364⟩,⟨Z2248,(R Z7478 u64 64),Z2248,Z2248⟩,Z3211⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5486,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1536 78),(R Z6685 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2465,Z7754,Z2465,Z2465⟩,Z3572⟩,⟨⟨Z1018,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1018,Z1018⟩,⟨(R u4 Z1837 4),(R Z6979 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2731 53),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),Z5664,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z7000 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2739 117)⟩,⟨⟨(R Z249 u14 14),(R (R Z4432 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1178,Z5997,Z1178,Z1178⟩,⟨Z2067,(R (R Z7291 u64 64) u111 111),Z2067,Z2067⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,Z6373,Z1373,Z1373⟩,⟨Z2264,(R Z7484 u110 110),Z2264,Z2264⟩,Z3237⟩,⟨⟨(R u1 Z823 1),(R Z5506 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1553,(R (R Z6708 u64 64) u111 111),Z1553,Z1553⟩,⟨(R Z2477 u64 64),(R Z7762 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3835,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z5704 u120 120),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7179,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u4 Z339 4),(R (R Z4467 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6093,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z7340 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z612 15),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1397,Z6473,Z1397,Z1397⟩,⟨(R Z2294 u124 124),Z7616,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u114 Z903 114),(R Z5562 u120 120),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6818,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7831 u64 64) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1119,Z5800,Z1119,Z1119⟩,⟨Z1962,(R Z7201 u64 64),Z1962,Z1962⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z377 68),(R (R Z5115 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z6232 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2178 74),Z7425,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R Z5393 u120 120),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6533,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2350,(R Z7666 u64 64),Z2350,Z2350⟩,Z3376⟩,⟨⟨Z961,(R (R (R Z5613 u32 32) u96 96) u120 120),Z961,Z961⟩,⟨(R u114 Z1744 114),Z6905,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2649,Z3710⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4187,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5906,Z1146,Z1146⟩,⟨(R u103 Z2026 103),(R Z7254 u111 111),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z5170,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨(R u74 Z1328 74),Z6301,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2230,Z7456,Z2230,Z2230⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1499,Z6621,Z1499,Z1499⟩,⟨Z2413,(R Z7704 u64 64),Z2413,Z2413⟩,Z3500⟩,⟨⟨(R u4 Z990 4),(R (R Z5631 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1808 103),(R Z6942 u110 110),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u114 Z2696 114),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z5670,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z7021 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u78 Z262 78),(R (R Z4440 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1182,Z6021,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z7298,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z566 4),(R Z5281 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1379,Z6401,Z1379,Z1379⟩,⟨Z2269,(R Z7488 u64 64),Z2269,Z2269⟩,Z3255⟩,⟨⟨(R u65 Z849 65),(R (R Z5512 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1567 15),Z6716,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2497,(R Z7768 u64 64),Z2497,Z2497⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R Z5764 u120 120),Z1100,Z1100⟩,⟨Z1924,(R Z7185 u111 111),Z1924,Z1924⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z346 4),Z4595,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z6177,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z7352 u64 64),Z2136,Z2136⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z632 78),Z5355,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1409,(R Z6492 u64 64),Z1409,Z1409⟩,⟨Z2308,Z7638,Z2308,Z2308⟩,Z3331⟩,⟨⟨Z917,(R (R Z5589 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1689 65),(R Z6826 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2602 114),(R (R Z7839 u64 64) u110 110),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3880,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R Z5815 u124 124),Z1123,Z1123⟩,⟨(R Z1974 u110 110),Z7227,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2866⟩,⟨⟨(R u1 Z398 1),(R (R Z5120 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1289,Z6245,Z1289,Z1289⟩,⟨Z2191,(R Z7430 u110 110),Z2191,Z2191⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z706 15),(R Z5408 u120 120),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1470,Z6549,Z1470,Z1470⟩,⟨Z2356,Z7676,Z2356,Z2356⟩,Z3460⟩,⟨⟨Z968,(R (R Z5617 u32 32) u96 96),Z968,Z968⟩,⟨(R u114 Z1755 114),(R Z6914 u111 111),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R Z2661 u113 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4264 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,Z5934,Z1158,Z1158⟩,⟨Z2030,(R Z7264 u64 64),Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨Z493,(R (R Z5209 u32 32) u96 96),Z493,Z493⟩,⟨Z1341,Z6321,Z1341,Z1341⟩,⟨(R Z2238 u111 111),(R Z7465 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3197⟩,⟨⟨(R u15 Z722 15),(R Z5451 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1509,(R Z6649 u64 64),Z1509,Z1509⟩,⟨Z2454,(R Z7726 u64 64),Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u68 Z1006 68),(R (R Z5636 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z6958 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2723 53),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z5684 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R (R Z7031 u110 110) u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1195,Z6041,Z1195,Z1195⟩,⟨(R u57 Z2100 57),(R Z7303 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z5327 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1387,Z6421,Z1387,Z1387⟩,⟨Z2275,Z7567,Z2275,Z2275⟩,(R Z3261 u111 111)⟩,⟨⟨Z885,(R (R (R Z5517 u32 32) u96 96) u120 120),Z885,Z885⟩,⟨(R u15 Z1572 15),(R Z6761 u111 111),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7790 u64 64),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,Z5781,Z1105,Z1105⟩,⟨Z1939,Z7191,Z1939,Z1939⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z353 4),(R Z4723 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),Z6193,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2159 u10 10),(R Z7385 u111 111),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z651 u79 79),Z5361,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1419 u32 32),Z6505,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2320,(R Z7648 u110 110),Z2320,Z2320⟩,Z3352⟩,⟨⟨Z941,(R (R (R Z5594 u32 32) u96 96) u120 120),Z941,Z941⟩,⟨(R u65 Z1703 65),(R Z6855 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z7847 u64 64) u111 111),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R Z5835 u124 124),Z1127,Z1127⟩,⟨(R u103 Z2007 103),(R Z7234 u110 110),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5125 u32 32) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1312 u10 10),Z6261,(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2207,Z7438,Z2207,Z2207⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z710 15),(R (R Z5418 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1474,(R Z6568 u64 64),Z1474,Z1474⟩,⟨Z2365,(R Z7681 u64 64),Z2365,Z2365⟩,Z3472⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u39 39),Z6920,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2671,Z3726⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4356 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,Z5965,Z1163,Z1163⟩,⟨(R Z2052 u39 39),(R Z7280 u111 111),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2934 121)⟩,⟨⟨Z535,(R (R Z5222 u32 32) u96 96),Z535,Z535⟩,⟨Z1349,Z6341,Z1349,Z1349⟩,⟨Z2242,(R Z7475 u110 110),Z2242,Z2242⟩,(R Z3207 u110 110)⟩,⟨⟨(R u15 Z730 15),(R Z5478 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u78 Z1532 78),(R Z6675 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2459,(R Z7740 u64 64),Z2459,Z2459⟩,Z3547⟩,⟨⟨(R u68 Z1013 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z6976,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2727 53),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5689 u120 120),Z1079,Z1079⟩,⟨(R u117 Z1903 117),(R Z7036 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u103 Z323 103),(R (R Z4461 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1211,Z6057,Z1211,Z1211⟩,⟨(R u121 Z2117 121),Z7332,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z5343 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1391,(R Z6448 u64 64),Z1391,Z1391⟩,⟨Z2290,Z7586,Z2290,Z2290⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z895,Z5530,Z895,Z895⟩,⟨Z1594,Z6787,Z1594,Z1594⟩,⟨(R Z2505 u111 111),(R Z7796 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3868,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1114,(R Z5792 u120 120),Z1114,Z1114⟩,⟨Z1948,Z7197,Z1948,Z1948⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z367 68),Z5080,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z6217 u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u74 Z2166 74),(R Z7395 u111 111),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3068⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5381,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6521 u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7661,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3359⟩,⟨⟨Z952,(R (R Z5608 u32 32) u96 96),Z952,Z952⟩,⟨(R Z1735 u50 50),(R Z6883 u64 64),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2634,(R (R Z7852 u64 64) u111 111),Z2634,Z2634⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4143,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1132,Z5874,Z1132,Z1132⟩,⟨(R u103 Z2016 103),(R Z7244 u110 110),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z430 65),Z5149,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u74 Z1320 74),Z6285,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2215,Z7447,Z2215,Z2215⟩,Z3158⟩,⟨⟨(R u15 Z714 15),(R (R Z5434 u32 32) u96 96),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1495,(R Z6600 u64 64),Z1495,Z1495⟩,⟨(R u15 Z2405 15),(R Z7687 u64 64),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3489⟩,⟨⟨(R u4 Z984 4),(R (R Z5627 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1796 103),Z6934,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2683,Z3733⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4421 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1169,Z5981,Z1169,Z1169⟩,⟨(R u103 Z2058 103),(R Z7286 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z544 u79 79),(R (R Z5239 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1368,Z6353,Z1368,Z1368⟩,⟨Z2254,(R Z7479 u110 110),Z2254,Z2254⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z797 78),Z5492,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1543 78),(R (R Z6689 u110 110) u111 111),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2467,(R Z7755 u110 110),Z2467,Z2467⟩,Z3574⟩,⟨⟨Z1023,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z6981 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2732 53),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),Z5665,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),(R Z7006 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2740 117)⟩,⟨⟨(R Z250 u14 14),(R (R Z4436 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1179,Z6001,Z1179,Z1179⟩,⟨Z2071,(R Z7292 u64 64),Z2071,Z2071⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z5245 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1374,Z6381,Z1374,Z1374⟩,⟨Z2266,(R (R Z7485 u64 64) u110 110),Z2266,Z2266⟩,Z3242⟩,⟨⟨(R u65 Z840 65),(R Z5507 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1564,(R Z6709 u64 64),Z1564,Z1564⟩,⟨(R Z2478 u64 64),(R (R Z7763 u110 110) u111 111),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5705 u124 124),Z1093,Z1093⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7182,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u4 Z340 4),(R (R Z4468 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6100 u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R Z7342 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z614 15),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1398,(R Z6477 u110 110),Z1398,Z1398⟩,⟨Z2295,(R Z7630 u111 111),Z2295,Z2295⟩,Z3317⟩,⟨⟨(R u114 Z905 114),Z5564,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6821,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u114 Z2598 114),(R Z7833 u110 110),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1120,(R Z5807 u120 120),Z1120,Z1120⟩,⟨Z1963,(R Z7212 u111 111),Z1963,Z1963⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u68 Z378 68),(R (R Z5117 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z6233,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u74 Z2182 74),Z7426,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3076⟩,⟨⟨(R u78 Z692 78),Z5395,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1447,Z6537,Z1447,Z1447⟩,⟨Z2351,(R Z7672 u64 64),Z2351,Z2351⟩,Z3378⟩,⟨⟨Z964,(R (R (R Z5614 u32 32) u96 96) u124 124),Z964,Z964⟩,⟨(R u114 Z1746 114),Z6906,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2658,Z3713⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z4204 u32 32) u96 96),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1151,Z5910,Z1151,Z1151⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7256 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 (R u74 Z479 74) 78),Z5176,(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨(R u74 Z1330 74),Z6305,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2235,(R Z7458 u111 111),Z2235,Z2235⟩,(R Z3181 u64 64)⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1500,(R Z6625 u64 64),Z1500,Z1500⟩,⟨(R u15 Z2414 15),Z7718,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3501⟩,⟨⟨(R u68 Z999 68),(R (R Z5633 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R Z6943 u111 111),Z1815,Z1815⟩,(R (R Z2717 u120 120) u124 124),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5680,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z7027 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u78 Z263 78),(R (R Z4443 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1186,(R Z6025 u64 64),Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z7299,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z5288 u120 120),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1381,Z6405,Z1381,Z1381⟩,⟨Z2270,(R Z7511 u64 64),Z2270,Z2270⟩,(R Z3258 u111 111)⟩,⟨⟨(R u65 Z851 65),(R (R Z5513 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1568,Z6719,Z1568,Z1568⟩,⟨Z2498,(R Z7786 u64 64),Z2498,Z2498⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,Z5766,Z1101,Z1101⟩,⟨Z1928,Z7186,Z1928,Z1928⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z347 4),(R Z4663 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),Z6181,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2137,(R Z7361 u64 64),Z2137,Z2137⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z633 78),Z5356,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1410,Z6493,Z1410,Z1410⟩,⟨Z2316,(R Z7640 u111 111),Z2316,Z2316⟩,Z3337⟩,⟨⟨Z935,(R (R Z5590 u32 32) u96 96),Z935,Z935⟩,⟨(R u65 Z1692 65),(R Z6828 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R (R Z7841 u64 64) u111 111),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,Z5818,Z1124,Z1124⟩,⟨(R Z1975 u110 110),Z7229,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2878⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5122 u32 32) u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1299,Z6249,Z1299,Z1299⟩,⟨Z2194,(R Z7431 u111 111),Z2194,Z2194⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z707 15),Z5411,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1471,(R Z6553 u110 110),Z1471,Z1471⟩,⟨Z2359,(R Z7677 u64 64),Z2359,Z2359⟩,Z3469⟩,⟨⟨Z969,(R (R Z5618 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1760 u66 66),Z6915,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R Z2663 u113 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4309,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,Z5946,Z1160,Z1160⟩,⟨Z2042,(R Z7269 u111 111),Z2042,Z2042⟩,(R u121 Z2930 121)⟩,⟨⟨(R u15 Z512 15),Z5210,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1343,Z6329,Z1343,Z1343⟩,⟨Z2239,Z7466,Z2239,Z2239⟩,Z3199⟩,⟨⟨(R u15 Z723 15),Z5452,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1518,(R Z6652 u64 64),Z1518,Z1518⟩,⟨Z2455,(R (R Z7727 u110 110) u111 111),Z2455,Z2455⟩,Z3536⟩,⟨⟨(R u68 Z1008 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z6970 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2724 53),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),Z5685,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),(R (R Z7033 u64 64) u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R Z277 u66 66),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1198,Z6045,Z1198,Z1198⟩,⟨(R u57 Z2102 57),(R Z7304 u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z5332,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1388,Z6429,Z1388,Z1388⟩,⟨Z2279,Z7576,Z2279,Z2279⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z887 u50 50),(R (R (R Z5518 u32 32) u96 96) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u15 Z1573 15),Z6767,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7791 u110 110) u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R Z5784 u120 120),Z1107,Z1107⟩,⟨Z1942,Z7193,Z1942,Z1942⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z361 68),(R Z4727 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),Z6201,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2161 u10 10),(R Z7387 u64 64),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z5362,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1422,Z6513,Z1422,Z1422⟩,⟨Z2321,(R Z7651 u64 64),Z2321,Z2321⟩,Z3353⟩,⟨⟨Z943,(R (R (R Z5595 u32 32) u96 96) u124 124),Z943,Z943⟩,⟨(R Z1706 u113 113),(R Z6862 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7848 u64 64),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,Z5845,Z1128,Z1128⟩,⟨(R u103 Z2009 103),(R Z7235 u111 111),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5126 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1313 u10 10),Z6273,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2210,Z7439,Z2210,Z2210⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z711 15),(R Z5428 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1476,Z6573,Z1476,Z1476⟩,⟨(R Z2370 u14 14),(R (R Z7682 u110 110) u111 111),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3473⟩,⟨⟨(R u4 Z978 4),(R (R Z5623 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1788 u39 39),Z6923,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2672,Z3727⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4369 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1164,Z5969,Z1164,Z1164⟩,⟨(R Z2053 u39 39),(R Z7283 u110 110),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z540 u79 79),(R (R Z5235 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1355,(R Z6345 u64 64),Z1355,Z1355⟩,⟨Z2243,(R Z7476 u111 111),Z2243,Z2243⟩,(R Z3208 u110 110)⟩,⟨⟨Z758,(R Z5484 u120 120),Z758,Z758⟩,⟨Z1533,(R Z6677 u111 111),Z1533,Z1533⟩,⟨Z2461,(R Z7747 u64 64),Z2461,Z2461⟩,Z3550⟩,⟨⟨(R u68 Z1015 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z6977,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2728 53),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,Z5691,Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z7173,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2757 53)⟩,⟨⟨(R Z328 u79 79),(R (R Z4463 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1229 u96 96),Z6061,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2119 121),Z7335,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z5344 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1392,Z6449,Z1392,Z1392⟩,⟨(R Z2291 u124 124),(R Z7587 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u114 Z897 114),(R Z5547 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1597,(R Z6790 u111 111),Z1597,Z1597⟩,⟨(R Z2506 u110 110),(R Z7807 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3873,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1115,(R Z5793 u124 124),Z1115,Z1115⟩,⟨Z1949,(R Z7198 u110 110),Z1949,Z1949⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z5089 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z6221 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u74 Z2171 74),(R (R Z7396 u64 64) u111 111),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3072⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z5386 u120 120),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6525,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),(R Z7663 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3372⟩,⟨⟨Z954,(R (R Z5609 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1736 u50 50),Z6901,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2635,Z3696⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4171,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,Z5878,Z1134,Z1134⟩,⟨(R u103 Z2022 103),(R Z7245 u111 111),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z431 65),Z5150,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u74 Z1322 74),(R Z6289 u64 64),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2219,Z7448,Z2219,Z2219⟩,Z3177⟩,⟨⟨(R u15 Z715 15),(R (R Z5435 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1496,Z6601,Z1496,Z1496⟩,⟨Z2407,(R Z7696 u64 64),Z2407,Z2407⟩,Z3491⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1802 103),Z6935,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R Z2689 u50 50),Z3735⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4423 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1172,Z5985,Z1172,Z1172⟩,⟨(R u103 Z2060 103),(R (R Z7287 u110 110) u111 111),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z545 u79 79),(R (R Z5240 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1369,Z6357,Z1369,Z1369⟩,⟨Z2256,(R Z7480 u111 111),Z2256,Z2256⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z799 78),(R Z5499 u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1545 78),(R Z6693 u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2469,(R Z7758 u64 64),Z2469,Z2469⟩,Z3575⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R Z6988 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2735 53),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1053 117),(R Z5668 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z7008 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2741 117)⟩,⟨⟨(R Z253 u14 14),(R (R Z4437 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1180,Z6009,Z1180,Z1180⟩,⟨(R Z2082 u120 120),Z7295,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z5246 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,(R Z6389 u111 111),Z1375,Z1375⟩,⟨Z2267,(R Z7486 u111 111),Z2267,Z2267⟩,Z3244⟩,⟨⟨(R u65 Z843 65),(R (R Z5509 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1565 15),(R Z6712 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2479 u64 64),(R (R Z7765 u64 64) u110 110),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3839,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1095,Z5761,Z1095,Z1095⟩,⟨(R u117 Z1914 117),Z7183,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u4 Z341 4),(R Z4499 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,Z6169,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z7349 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u15 Z615 15),(R (R Z5350 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1403,(R Z6481 u111 111),Z1403,Z1403⟩,⟨Z2297,Z7635,Z2297,Z2297⟩,Z3319⟩,⟨⟨(R u114 Z908 114),(R Z5582 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1659,Z6823,Z1659,Z1659⟩,⟨(R u114 Z2599 114),(R Z7834 u111 111),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,(R Z5812 u120 120),Z1121,Z1121⟩,⟨(R Z1971 u110 110),Z7218,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z5118 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1282,Z6237,Z1282,Z1282⟩,⟨(R Z2183 u110 110),Z7428,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z5396,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1450,Z6541,Z1450,Z1450⟩,⟨Z2353,(R Z7674 u110 110),Z2353,Z2353⟩,Z3380⟩,⟨⟨Z966,(R (R Z5615 u32 32) u96 96),Z966,Z966⟩,⟨(R u114 Z1750 114),Z6912,(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2659,Z3716⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4243 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1153,Z5914,Z1153,Z1153⟩,⟨(R (R u103 Z2028 103) u111 111),Z7260,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 (R u74 Z485 74) 78),(R Z5189 u120 120),(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨(R u74 Z1331 74),Z6309,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2236 u111 111),(R Z7460 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u15 Z720 15),(R (R Z5441 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1505,Z6633,Z1505,Z1505⟩,⟨(R u15 Z2417 15),(R Z7720 u111 111),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3505⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6944,Z1818,Z1818⟩,(R u53 Z2721 53),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z5682,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z7028 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2749 117)⟩,⟨⟨Z264,(R (R Z4444 u32 32) u96 96),Z264,Z264⟩,⟨Z1189,Z6033,Z1189,Z1189⟩,⟨(R u57 Z2095 57),Z7301,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z5314 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1384,Z6409,Z1384,Z1384⟩,⟨Z2272,(R Z7530 u64 64),Z2272,Z2272⟩,Z3259⟩,⟨⟨(R Z859 u113 113),(R (R Z5514 u32 32) u96 96),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u15 Z1569 15),(R Z6730 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2499,(R Z7787 u110 110),Z2499,Z2499⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,Z5769,Z1103,Z1103⟩,⟨Z1935,(R Z7187 u64 64),Z1935,Z1935⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z351 4),(R Z4720 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),Z6185,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2147,Z7365,Z2147,Z2147⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z634 78),Z5358,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1415 u32 32),Z6497,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,Z7641,Z2318,Z2318⟩,Z3341⟩,⟨⟨Z938,(R (R Z5591 u32 32) u96 96),Z938,Z938⟩,⟨(R u65 Z1694 65),(R Z6847 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z7843 u110 110) u111 111),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,Z5821,Z1125,Z1125⟩,⟨(R Z1976 u110 110),Z7230,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1310,Z6253,Z1310,Z1310⟩,⟨Z2196,Z7432,Z2196,Z2196⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z708 15),(R Z5413 u120 120),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1472,(R Z6557 u111 111),Z1472,Z1472⟩,⟨Z2360,(R Z7678 u110 110),Z2360,Z2360⟩,Z3470⟩,⟨⟨Z970,(R (R Z5620 u32 32) u96 96),Z970,Z970⟩,⟨Z1765,(R Z6916 u64 64),Z1765,Z1765⟩,(R Z2665 u113 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4320 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,Z5953,Z1161,Z1161⟩,⟨Z2044,(R Z7271 u64 64),Z2044,Z2044⟩,(R u121 Z2931 121)⟩,⟨⟨Z517,Z5214,Z517,Z517⟩,⟨Z1344,(R Z6333 u110 110),Z1344,Z1344⟩,⟨(R Z2240 u111 111),Z7472,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u15 Z724 15),(R Z5469 u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6657 u110 110),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2456,(R (R Z7729 u64 64) u110 110),Z2456,Z2456⟩,Z3540⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6971,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2725 53),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),Z5686,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),(R Z7034 u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2753⟩,⟨⟨Z281,(R (R (R Z4459 u32 32) u96 96) u124 124),Z281,Z281⟩,⟨(R Z1203 u32 32),Z6049,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2112 121),Z7305,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z5340 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1389,(R Z6433 u110 110),Z1389,Z1389⟩,⟨Z2281,(R Z7577 u64 64),Z2281,Z2281⟩,Z3293⟩,⟨⟨(R Z888 u50 50),(R (R Z5519 u32 32) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1590,(R Z6776 u111 111),Z1590,Z1590⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z7793 u64 64) u110 110),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z5785 u120 120),Z1108,Z1108⟩,⟨Z1945,Z7194,Z1945,Z1945⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z5060 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z6205,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u10 10),(R (R Z7392 u110 110) u111 111),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z680 78),(R Z5378 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1423,(R Z6517 u110 110),Z1423,Z1423⟩,⟨(R (R Z2342 u110 110) u111 111),Z7655,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3355⟩,⟨⟨Z944,(R (R Z5596 u32 32) u96 96),Z944,Z944⟩,⟨Z1712,(R Z6873 u64 64),Z1712,Z1712⟩,⟨Z2613,(R (R (R Z7850 u64 64) u110 110) u111 111),Z2613,Z2613⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R Z5851 u124 124),Z1129,Z1129⟩,⟨(R u103 Z2010 103),(R Z7237 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z427 65),(R Z5134 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1315,(R Z6277 u110 110),Z1315,Z1315⟩,⟨Z2212,(R Z7441 u111 111),Z2212,Z2212⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z712 15),(R (R Z5431 u32 32) u96 96),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1479,Z6581,Z1479,Z1479⟩,⟨Z2402,(R (R Z7684 u64 64) u110 110),Z2402,Z2402⟩,Z3475⟩,⟨⟨(R u4 Z980 4),(R (R Z5624 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,(R Z6929 u111 111),Z1789,Z1789⟩,Z2673,Z3729⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4371 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,Z5973,Z1165,Z1165⟩,⟨(R Z2055 u39 39),(R Z7284 u111 111),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z541 u79 79),(R (R Z5237 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1363,(R Z6348 u64 64),Z1363,Z1363⟩,⟨Z2245,Z7477,Z2245,Z2245⟩,(R Z3209 u110 110)⟩,⟨⟨(R u15 Z767 15),(R Z5485 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u78 Z1534 78),Z6681,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2463,(R Z7753 u64 64),Z2463,Z2463⟩,Z3566⟩,⟨⟨(R u68 Z1016 68),(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z6978 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2729 53),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,Z5700,Z1087,Z1087⟩,⟨(R u117 Z1907 117),Z7176,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2761 53)⟩,⟨⟨Z334,(R (R Z4464 u32 32) u96 96),Z334,Z334⟩,⟨(R (R Z1230 u96 96) u120 120),Z6081,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2121 121),Z7338,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z5345 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1393,Z6453,Z1393,Z1393⟩,⟨(R Z2292 u124 124),(R Z7596 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u114 Z899 114),(R Z5548 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6791,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7814 u64 64) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3874,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1117,Z5794,Z1117,Z1117⟩,⟨Z1950,(R Z7199 u111 111),Z1950,Z1950⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z5102 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R Z6224 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2176,(R Z7397 u64 64),Z2176,Z2176⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z686 78),Z5389,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1444 u124 124),(R Z6529 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2347 u111 111),(R Z7664 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3373⟩,⟨⟨Z956,(R (R Z5610 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1738 u50 50),Z6902,(R Z1738 u50 50),(R Z1738 u50 50)⟩,Z2639,Z3707⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4175 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,Z5894,Z1135,Z1135⟩,⟨(R (R u103 Z2024 103) u111 111),Z7246,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z5155,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨Z1325,Z6293,Z1325,Z1325⟩,⟨Z2224,(R Z7449 u110 110),Z2224,Z2224⟩,Z3178⟩,⟨⟨(R u15 Z716 15),(R (R Z5436 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1497,Z6609,Z1497,Z1497⟩,⟨(R u15 Z2408 15),Z7700,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3495⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1803 103),Z6937,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R Z2690 u50 50),Z3737⟩⟩,⟨⟨⟨Z225,(R (R Z4424 u32 32) u96 96),Z225,Z225⟩,⟨Z1176,Z5989,Z1176,Z1176⟩,⟨(R u103 Z2061 103),(R (R Z7289 u64 64) u110 110),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨Z546,(R (R Z5242 u32 32) u96 96),Z546,Z546⟩,⟨Z1370,Z6361,Z1370,Z1370⟩,⟨Z2258,(R Z7482 u64 64),Z2258,Z2258⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5500 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u78 Z1546 78),(R (R Z6697 u64 64) u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2472,(R Z7759 u110 110),Z2472,Z2472⟩,Z3581⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1851 68),(R Z6989 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2736 53),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29717 ok29717)
