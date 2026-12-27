import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s26277 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1134993975838441502) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161584323) (lf 1080980466855444564) (lf 14161584323) (lf 14161584323)) (node (lf 1859755) (lf 7010438369321756573716) (lf 1859755) (lf 1859755))) (node (node (lf 7379454317793767374980) (lf 981871589245796382) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 8855274923874838855732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458688581) (lf 1022398488803180558) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056439) (lf 846761398515499034) (lf 2056439) (lf 2056439))) (node (node (lf 10182836929063844724740) (lf 116557293224020) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 8412697182392592056374) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 846766896543399972) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852565098911132447113276) (lf 891817185998585918) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120409073868947) (lf 9371720695450234617886) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124085) (lf 9371873843126332932172) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076771388835266596) (lf 6051207673089068548108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 8412553061706957799468) (lf 3288670245) (lf 3288670245)) (node (lf 7822338331541218279556) (lf 1135024762164019286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177933) (lf 855765298966937620) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887652990688889487364) (lf 954862085975212084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731369638) (lf 9371900851529957670964) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1504262753983479822) (lf 124804502126612) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8389566565) (lf 882806686598234144) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517438318590189256710) (lf 119855693889626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407757334) (lf 7822338323837052616762) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108003719927611542) (lf 1022418282294476848) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1040505)) (node (node (lf 34636831121435) (lf 8486322015906839314462) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685058221) (lf 981896877006602316) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777095) (lf 5682263785514463297550) (lf 131407277777095) (lf 131407277777095)) (lf 3359031))) (node (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 9371900847131911159852) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 1080989262948466788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 882787994900365334) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671480971) (lf 927843786880041018) (lf 10671480971) (lf 10671480971)) (node (lf 3691421747) (lf 9298239976024551850036) (lf 3691421747) (lf 3691421747)) (node (lf 1695945) (lf 1022418280549646358) (lf 1695945) (lf 1695945)) (node (lf 8121147479) (lf 127550328864800) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 1135033558256893957) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 9298113878533520130106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 855787289937690684) (lf 68725718605901) (lf 68725718605901)) (lf 3227913)) (node (node (lf 12819095703) (lf 8412634118803669221406) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 8043735292514105196622) (lf 105015911309471) (lf 105015911309471)) (node (lf 132506789404901) (lf 6789095451536813932558) (lf 132506789404901) (lf 132506789404901)) (lf 3227973))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 1135001672419835948) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 138001326563388) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 855766398747000854) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 1144026464464650316) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8855355989767643299894) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916739) (lf 124805575901216) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 855780692398161968) (lf 8121032793) (lf 8121032793))) (node (node (lf 50029859659787) (lf 139646433427463) (lf 50029859659787) (lf 50029859659787)) (node (lf 1531963) (lf 8855464078357723643962) (lf 1531963) (lf 1531963)) (node (lf 1144034166482518174) (lf 124807723810884) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3162391)) (node (node (lf 88255274414891845003001860) (lf 9298122870339612098590) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516129) (lf 9371909876321398472788) (lf 516129) (lf 516129)) (node (lf 909387) (lf 7231916388498450808846) (lf 909387) (lf 909387)) (lf 3457359)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 100616656707747) (lf 6862999537914772619308) (lf 100616656707747) (lf 100616656707747)) (node (lf 8338874188302428700867) (lf 1144030862041350228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 792714901499150356) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 1134993976576671774) (lf 1812062219) (lf 1812062219)) (node (lf 11879669903) (lf 7822338320538517733428) (lf 11879669903) (lf 11879669903)) (node (lf 12249124504285601153036) (lf 1022407284896333838) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056419) (lf 792723697592205344) (lf 2056419) (lf 2056419))) (node (node (lf 12147925139) (lf 1144030862041055239) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 9371927874227233570870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154714497172) (lf 124805576327204) (lf 134154714497172) (lf 134154714497172)) (lf 139105000063164)) (node (node (lf 12684845205) (lf 7822230222052832739358) (lf 12684845205) (lf 12684845205)) (node (lf 68723570860085) (lf 8855392030659290234956) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 828739301008474124) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 9371783753541599313964) (lf 7046832169) (lf 7046832169)) (node (lf 8412670172896167501956) (lf 8855464095949909688410) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676909) (lf 6789095455934860443670) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988683) (lf 1035926879402246196) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176328683662) (lf 9371909858729212428340) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1695947) (lf 846758100450377748) (lf 1695947) (lf 1695947)) (node (lf 7852564533) (lf 103359999082528) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985504407) (lf 1035953265466703877) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 9298077849736501100602) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601361141784) (lf 1022424879364341808) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 1024113)) (node (node (lf 17044242358287) (lf 7527109338470707314718) (lf 17044242358287) (lf 17044242358287)) (node (lf 1135011022429913260) (lf 1026932873280389196) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394278) (lf 675618011578810382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522871))) (node (node (node (lf 1171591) (lf 3473779) (lf 1171591) (lf 1171591)) (node (lf 3959775243) (lf 963864886311043116) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 1144039658134372452) (lf 4899528773) (lf 4899528773)) (node (lf 1958119) (lf 1044917583901622294) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 981886982408585274) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 9372080995515052818484) (lf 12282405043) (lf 12282405043)) (node (lf 1679505) (lf 1022424877619511318) (lf 1679505) (lf 1679505)) (node (lf 8523800631) (lf 7231970443788607258660) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 1144040758250029158) (lf 3825410069) (lf 3825410069)) (node (lf 8120639543) (lf 8486466146488078221370) (lf 8120639543) (lf 8120639543)) (node (lf 1794263) (lf 103360737509436) (lf 1794263) (lf 1794263)) (lf 3178765)) (node (node (lf 1297054836638023696) (lf 7822347315643144585246) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12819292319) (lf 981897976518230094) (lf 12819292319) (lf 12819292319)) (node (lf 1080992019110461640) (lf 7305604285601620901902) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162439))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 103915728511147) (lf 7822239241346715402292) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107521035) (lf 1022401787203895308) (lf 6107521035) (lf 6107521035)) (node (lf 974947) (lf 82469546819606) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 981897977524863054) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 8412643139197063512118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 103360737280032) (lf 14430134419) (lf 14430134419)) (node (lf 113643491687329514818043960) (lf 8560136028093227171896) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671579283) (lf 1144052852273938439) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550600218) (lf 8855473085556978401338) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811043) (lf 124807858061382) (lf 811043) (lf 811043)) (lf 3293463)) (node (node (lf 125906229436579) (lf 9298140884738121613342) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094042145) (lf 981901275053113428) (lf 4094042145) (lf 4094042145)) (node (lf 1007659) (lf 7231952417295469838350) (lf 1007659) (lf 1007659)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 9371756731943835041836) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042054213) (lf 9298140915524447191126) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501029) (lf 81369766297620) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 981879285827190828) (lf 13624254603) (lf 13624254603)) (node (lf 12819243151) (lf 7896134304032744914996) (lf 12819243151) (lf 12819243151)) (node (lf 112713566560397) (lf 846754801915494414) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 91265370996768) (lf 1859763) (lf 1859763))) (node (node (lf 14295670933) (lf 1035945571099918422) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 9371972910223507357750) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 846767996055027750) (lf 1761367) (lf 1761367)) (lf 8523735103)) (node (node (lf 10335977612) (lf 810734802398773278) (lf 10335977612) (lf 10335977612)) (node (lf 8389107757) (lf 8043744298613848326220) (lf 8389107757) (lf 8389107757)) (node (lf 9003074083391570215076) (lf 6789140486433576091660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440941))) (node (node (node (lf 106501) (lf 3309929) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 9371864818334892130348) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 9298239996915272777818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 7305604289999667413014) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 837769595174993974) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 9371927873127721943092) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 124804502618132) (lf 13893165199) (lf 13893165199)) (node (lf 16980549813) (lf 891817184522125344) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782210711) (lf 125353252028516) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 9298086856935755857978) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696388745191309338) (lf 855785090914435128) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3227907)) (node (node (lf 10551816850933027127318) (lf 8043618172535514284062) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8523341883) (lf 1035940072535146572) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 6936651389728249266190) (lf 62129454243941) (lf 62129454243941)) (lf 3473723))) (node (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 981879284820557868) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 9372026979807314968678) (lf 7047028805) (lf 7047028805)) (node (lf 7584161841) (lf 6936804516513626652694) (lf 7584161841) (lf 7584161841))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1044959918186889238) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 7231970444888118886438) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1144046255204073477) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974313) (lf 9371909862027747311674) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761487) (lf 1044938474623098940) (lf 1761487) (lf 1761487)) (lf 3326221)) (node (node (lf 12013838499) (lf 8043735266125826129950) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298398) (lf 9372026966613175435342) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1080992019110232232) (lf 828740400520101902) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3293511))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 819754096281436212) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1022413881831981068) (lf 13758980235) (lf 13758980235)) (node (lf 811059) (lf 855768595756744730) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 963886877550231636) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8855392018564662329398) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 124807857881120) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 882806687940509752) (lf 1007675) (lf 1007675))) (node (node (lf 12550627475) (lf 7527046288075924013086) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1080966173204283450) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 127558583386204) (lf 1859747) (lf 1859747)) (lf 3178785)) (node (node (lf 125906229502117) (lf 1026907584512950302) (lf 125906229502117) (lf 125906229502117)) (node (lf 466993) (lf 8855464092651374805076) (lf 466993) (lf 466993)) (node (lf 1941731) (lf 7231979438893234110478) (lf 1941731) (lf 1941731)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 819749698234925100) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311491) (lf 9371972927815693402198) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389500973) (lf 7010591491709087449108) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 1135001673158066220) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 7896161325630509187124) (lf 12819161231) (lf 12819161231)) (node (lf 130305886822541) (lf 1022425976594284558) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389599349) (lf 96762929217568) (lf 8389599349) (lf 8389599349))) (node (node (lf 47830836387863) (lf 117656804851798) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 9372026953419035902006) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 1022425978204897318) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523849849)) (node (node (lf 12617678988) (lf 7600878300367170224158) (lf 12617678988) (lf 12617678988)) (node (lf 139100906021045) (lf 963882478497087564) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273252903) (lf 828739303156154380) (lf 57731273252903) (lf 57731273252903)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3457387) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 9371873825534146887724) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 9372081016405773746266) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927759) (lf 792716001010778134) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961376916589078724614) (lf 981884783251111990) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 132503030833321) (lf 9371972909123995729972) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893197967) (lf 1022407285433204758) (lf 13893197967) (lf 13893197967)) (node (lf 1135041811574325428) (lf 107758314094624) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026205551489900678) (lf 1080990361923141637) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 8412670162993851039802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698504347) (lf 101161714286648) (lf 14698504347) (lf 14698504347)) (lf 3514795)) (node (node (lf 10671579279) (lf 9297996769550045495326) (lf 10671579279) (lf 10671579279)) (node (lf 34638576148511) (lf 9372026965513663807564) (lf 34638576148511) (lf 34638576148511)) (node (lf 66528037642341) (lf 675618015336906766) (lf 66528037642341) (lf 66528037642341)) (lf 3547567))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 9371972904725949218860) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1135039055815180400) (lf 15638012103) (lf 15638012103)) (node (lf 132507057856689) (lf 846759199223808022) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187983) (lf 112159112495180) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 9297996782744185028662) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1022425977399590938) (lf 6107586627) (lf 6107586627)) (node (lf 16577650871) (lf 7305739412282139934768) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338640532) (lf 138547391594616) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717040857240) (lf 981886981401952314) (lf 101717040857240) (lf 101717040857240)) (node (lf 1695903) (lf 124807321157694) (lf 1695903) (lf 1695903)) (lf 3178773)) (node (node (lf 29140078338083) (lf 9298113863140357341214) (lf 29140078338083) (lf 29140078338083)) (node (lf 4228325409) (lf 8043744303011894837332) (lf 4228325409) (lf 4228325409)) (node (lf 1007725) (lf 891790796242812942) (lf 1007725) (lf 1007725)) (lf 3457357))) (node (node (node (lf 1646737) (lf 126452897726469) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 7822257255745224917044) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1022424876948422668) (lf 14698504387) (lf 14698504387)) (node (lf 2056437) (lf 84668569616410) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 1035944469373550597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 8412679167994082541622) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 127558583386144) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 1044936275599786040) (lf 2056379) (lf 2056379))) (node (node (lf 14698373275) (lf 8412490003615593103390) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 1144016568390189114) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 639588118806249484) (lf 57731139018789) (lf 57731139018789)) (lf 3359011)) (node (node (lf 8412526040113556504708) (lf 9298194927933650157598) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 8855473099850629562452) (lf 4765294659) (lf 4765294659)) (node (lf 1958115) (lf 891790797451083790) (lf 1958115) (lf 1958115)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1144001175227400222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624729795) (lf 9298239993616737894484) (lf 13624729795) (lf 13624729795)) (node (lf 2056363) (lf 675621313871790100) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 1035914784774340638) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 837768494790950964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 1022399588314824718) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023651) (lf 855768597501820954) (lf 2023651) (lf 2023651))) (node (node (lf 10182981044251920580612) (lf 1135023663390621780) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702859460773) (lf 8855419040162426601526) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1022420480512458788) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105000128748) (lf 104459779375166) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 120409073868939) (lf 6715425577628246376478) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 7896161338824648720460) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132933) (lf 675616915825278988) (lf 130307766132933) (lf 130307766132933)) (lf 3309861))) (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 8855274919476792344620) (lf 3825541157) (lf 3825541157)) (node (lf 8412634141899923931268) (lf 1144031961552978006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177901) (lf 882786896999645204) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887797105876965343236) (lf 963869285364187188) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071953479747289230) (lf 8043744285419708792884) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1504262753983447054) (lf 1022407285298987028) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8389566549) (lf 891813885987192864) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517546404981246148614) (lf 119855828107354) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 7896125300132025040954) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 846773493613166640) (lf 66526426882133) (lf 66526426882133)) (lf 1040497)) (node (node (lf 18144022421519) (lf 8855256897381701435422) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 9298140910026889052236) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805324288167) (lf 666610812324053006) (lf 135805324288167) (lf 135805324288167)) (lf 3408183))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 8043744281021662281772) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 9298240002412830916708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974511) (lf 891795194289324054) (lf 1974511) (lf 1974511))) (node (node (lf 13892837519) (lf 954865384510095418) (lf 13892837519) (lf 13892837519)) (node (lf 3959857203) (lf 9372026952319524274228) (lf 3959857203) (lf 3959857203)) (node (lf 1974479) (lf 846759199962005526) (lf 1974479) (lf 1974479)) (node (lf 8121147447) (lf 7010591500505180471332) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 1135033558995271782) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9371900854828492554298) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 882808887701962812) (lf 68725718556749) (lf 68725718556749)) (lf 3260681)) (node (node (lf 12819095695) (lf 918821193455861790) (lf 12819095695) (lf 12819095695)) (node (lf 140200551866551) (lf 954876378753957966) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789404841) (lf 6936669404126758780942) (lf 132506789404841) (lf 132506789404841)) (lf 3260741))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 1144008871808794668) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 1022395190134030348) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 8560145016600784257046) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 1144026463994478599) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 918834387595395126) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916691) (lf 124805710135328) (lf 14295916691) (lf 14295916691)) (node (lf 8121032761) (lf 7010609525898806263864) (lf 8121032761) (lf 8121032761))) (node (node (lf 50031738740763) (lf 139647037456504) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 1026922977675739194) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 124807723843652) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 95119098552483) (lf 8412697169198452523038) (lf 95119098552483) (lf 95119098552483)) (node (lf 4094107697) (lf 8412697198885266473044) (lf 4094107697) (lf 4094107697)) (node (lf 909355) (lf 792711605917188110) (lf 909355) (lf 909355)) (lf 3490127)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 12282306727) (lf 7822230229749414133804) (lf 12282306727) (lf 12282306727)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 7584194661) (lf 828743699054985236) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 810742499986800684) (lf 9597722763) (lf 9597722763)) (node (lf 12819243175) (lf 7896125296833490157620) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939107644646129676) (lf 1022408384407977998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056403) (lf 882795691481792544) (lf 2056403) (lf 2056403))) (node (node (lf 14295408787) (lf 1144030862645379156) (lf 14295408787) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 8855464076158700388406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 124805576359972) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1139548161054703804)) (node (node (lf 12684845197) (lf 7896017198347805163550) (lf 12684845197) (lf 12684845197)) (node (lf 68723570860077) (lf 954875279242330188) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229092) (lf 882782497342226444) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 7822338316140471222316) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 1026940569861783642) (lf 1630279) (lf 1630279)) (node (lf 16980484301) (lf 6936669408524805292054) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 98964972961844) (lf 13758472331) (lf 13758472331)) (node (lf 1450033) (lf 8855419039062914973748) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 1022420479438716948) (lf 13893197967) (lf 13893197967)) (node (lf 7852433461) (lf 103360267517984) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 1035953267547095140) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 9371864826031473524794) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1044959919931719728) (lf 1794139) (lf 1794139)) (lf 991345)) (node (node (lf 34636696870935) (lf 7600896314765679738910) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564735) (lf 9298185946023162839116) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 6124994650483552600078) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359035))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 1417387) (lf 9371909854331165917228) (lf 1417387) (lf 1417387)) (node (lf 5973286983) (lf 9372081021903331885156) (lf 5973286983) (lf 5973286983)) (node (lf 2089199) (lf 6789140491931134230550) (lf 2089199) (lf 2089199))) (node (node (lf 2214731791) (lf 102263507845178) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 7527109351664846848054) (lf 12550840499) (lf 12550840499)) (node (lf 1974473) (lf 1022425977131155478) (lf 1974473) (lf 1974473)) (node (lf 7986798679) (lf 846766896073637924) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 131950321795184) (lf 5972893717) (lf 5972893717)) (node (lf 3825639465) (lf 8855401027962940342330) (lf 3825639465) (lf 3825639465)) (node (lf 1794255) (lf 124807186939964) (lf 1794255) (lf 1794255)) (lf 3195149)) (node (node (lf 2617548835) (lf 927828392710619166) (lf 2617548835) (lf 2617548835)) (node (lf 17114325175) (lf 1026933972792016974) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110461608) (lf 693632413846421518) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211591))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 97318390292621) (lf 7896026217641687826484) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 124803965255692) (lf 13893214411) (lf 13893214411)) (node (lf 974931) (lf 792718200034033690) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 113258758340686) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 8855364996966898057270) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569923) (lf 124807186710560) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 855785090176237624) (lf 1024123) (lf 1024123))) (node (node (lf 10671579275) (lf 1144052852877934716) (lf 10671579275) (lf 10671579275)) (node (lf 94905178115550791936065562) (lf 1035930176930496570) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (lf 3326231)) (node (node (lf 99517413531813) (lf 9371927861033094037534) (lf 99517413531813) (lf 99517413531813)) (node (lf 499761) (lf 9298140914424935563348) (lf 499761) (lf 499761)) (node (lf 614443) (lf 828740402936217614) (lf 614443) (lf 614443)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 6863008545114027376684) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 8486529212276024311894) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 81370034733076) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 1035922479140667397) (lf 10403045515) (lf 10403045515)) (node (lf 16040583345) (lf 927840487338524724) (lf 16040583345) (lf 16040583345)) (node (lf 15906480325) (lf 1022420479036063758) (lf 15906480325) (lf 15906480325)) (node (lf 1728691) (lf 828759092217905184) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 1080981567373705302) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930791) (lf 8855473083357955145782) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1022420480646676518) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529086)) (node (node (lf 12617728148) (lf 9297969747952281223198) (lf 12617728148) (lf 12617728148)) (node (lf 68723570810925) (lf 8412679180088710447180) (lf 68723570810925) (lf 68723570810925)) (node (lf 65428391796839) (lf 7231862344203410636812) (lf 65428391796839) (lf 65428391796839)) (lf 3457325))) (node (node (node (lf 172037) (lf 3342697) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 7896134299634698403884) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 9372026973210245202010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523751535) (lf 693636811892932630) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 837769595309211702) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 8486529193584326639668) (lf 16174686381) (lf 16174686381)) (node (lf 1695887) (lf 1044959918052671508) (lf 1695887) (lf 1695887)) (node (lf 16443547861) (lf 104459510726688) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 125353386246244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 9371873833230728282170) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 1022421581366280248) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260675)) (node (node (lf 10551816850382935736334) (lf 8412553054010376405022) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 9298194953222417596492) (lf 4228309023) (lf 4228309023)) (node (lf 66527500755045) (lf 7010438366023221690382) (lf 66527500755045) (lf 66527500755045)) (lf 3506491))) (node (node (node (lf 139269) (lf 3408249) (lf 139269) (lf 139269)) (node (lf 1400995) (lf 9371927868729675431980) (lf 1400995) (lf 1400995)) (node (lf 7047159881) (lf 1135033558257041510) (lf 7047159881) (lf 7047159881)) (node (lf 16175194345) (lf 7010591492808599076886) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288604689) (lf 963882479503720524) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 8412553067204515938358) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 124804904779802) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 6936804530807277813808) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893333) (lf 1144046255673950320) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 8412697184591615311930) (lf 101717107974297) (lf 101717107974297)) (node (lf 2089175) (lf 1044959920737026108) (lf 2089175) (lf 2089175)) (lf 3162383)) (node (node (lf 11476983971) (lf 8412670147600688250910) (lf 11476983971) (lf 11476983971)) (node (lf 4228358177) (lf 1135020364117508174) (lf 4228358177) (lf 4228358177)) (node (lf 1080992018976014504) (lf 846754799298019342) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342663))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 9297978767246163886132) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 846753702403866636) (lf 13893198019) (lf 13893198019)) (node (lf 679987) (lf 882790193923620890) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 981901275925528660) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 954863184614424630) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995625029) (lf 15234433056) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072827) (lf 882806688208945208) (lf 2072827) (lf 2072827))) (node (node (lf 14698111123) (lf 7822194193255813709854) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 9298239979323086733370) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 639588115048153100) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 6641602578041397330052) (lf 9298185920734395400222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 466977) (lf 1026937271326900308) (lf 466977) (lf 466977)) (node (lf 2056429) (lf 855762000432054286) (lf 2056429) (lf 2056429)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 9371765739143089799212) (lf 3288670247) (lf 3288670247)) (node (lf 125908377182403) (lf 1035945570093285462) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315497005) (lf 7231952420594004721684) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 1144008872278605868) (lf 13624369291) (lf 13624369291)) (node (lf 16040386703) (lf 8043735278220454035508) (lf 16040386703) (lf 16040386703)) (node (lf 1062962225558880396) (lf 124804099932174) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121131109) (lf 96763197653024) (lf 8121131109) (lf 8121131109))) (node (node (lf 47830836371475) (lf 1135024762902249558) (lf 47830836371475) (lf 47830836371475)) (node (lf 65425170161703) (lf 1135007169977974838) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134423) (lf 124805710544934) (lf 14430134423) (lf 14430134423)) (lf 8523849841)) (node (node (lf 1302559) (lf 7896026205547059920926) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 9298122895628379537484) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 8560117989505461846028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473717))) (node (node (node (lf 1220741) (lf 3506539) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 7896161321232462676012) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 1035953266674679908) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735119) (lf 828744798566613014) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 1035927976698888197) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 1035926878395613236) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893165199) (lf 1022408384944848918) (lf 13893165199) (lf 13893165199)) (node (lf 2023543) (lf 108857557303328) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1080990363466727526) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8486457139288823463994) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 124806918537272) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 12819095707) (lf 7822338308443889827870) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705567) (lf 1135019264605880396) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500738633) (lf 675618015605342222) (lf 66527500738633) (lf 66527500738633)) (lf 3490115))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 9371981911925203976236) (lf 12550758539) (lf 12550758539)) (node (lf 1646789) (lf 1144046255204139120) (lf 1646789) (lf 1646789)) (node (lf 16175177905) (lf 846759199492243478) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879456909) (lf 112159246712908) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 9371783759039157452854) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 124804905271322) (lf 6107586579) (lf 6107586579)) (node (lf 66528440295513) (lf 828759094633889840) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269787) (lf 138547525812344) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 9298140900131284402234) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2089119) (lf 138001460723774) (lf 2089119) (lf 2089119)) (lf 3195157)) (node (node (lf 55528357437477) (lf 9371900839435329765406) (lf 55528357437477) (lf 55528357437477)) (node (lf 516153) (lf 8412679184486756958292) (lf 516153) (lf 516153)) (node (lf 893003) (lf 78071231414286) (lf 893003) (lf 893003)) (lf 3490125))) (node (node (node (lf 1384601) (lf 819742002525945886) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 7896044232040197341236) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504331) (lf 1022425976460066828) (lf 14698504331) (lf 14698504331)) (node (lf 2007267) (lf 1044919782924877850) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1035944471588290644) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 8855401025763917086774) (lf 134702859493557) (lf 134702859493557)) (node (lf 51132995510293) (lf 1022408385884373028) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 855787289467928636) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776339) (lf 8855211861385427648542) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224218816401005428890) (lf 9372080998813587701818) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 639588119074684940) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424547)) (node (node (lf 8412526040113757855876) (lf 1080950780041494558) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97322144410151951708749891) (lf 1035944470581657684) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1958091) (lf 5682272796012252938260) (lf 1958091) (lf 1958091)) (lf 3178841))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 10847144912192706764806) (lf 9372080983420424912926) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14161600707) (lf 9372026969911710318676) (lf 14161600707) (lf 14161600707)) (node (lf 1663147) (lf 693635708623208468) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 86870345056286) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 9297996781644673400884) (lf 11879669927) (lf 11879669927)) (node (lf 12249124504285601153092) (lf 1022401787338113038) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2023635) (lf 882790195266093082) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645284720644) (lf 1144030862041055237) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 6936804533563976614036) (lf 981884782378696758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134154714497220) (lf 1022421580024102948) (lf 134154714497220) (lf 134154714497220)) (lf 1139548161054703804)) (node (node (lf 8043618172539877081226) (lf 6862999530218191224862) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107771) (lf 8412670172889455689804) (lf 8389107771) (lf 8389107771)) (node (lf 134705812644005) (lf 738667307118886924) (lf 134705812644005) (lf 134705812644005)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 837764096744439852) (lf 7046766629) (lf 7046766629)) (node (lf 8412670170696942895236) (lf 9372081014206750490710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980484325) (lf 693636808134836246) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017446539126980612) (lf 981883683873701940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731369614) (lf 8855401024664405458996) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12322920480632667160590) (lf 1022413882368851988) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566517) (lf 101161244229664) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546408279848181766) (lf 1135026961925505114) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 8486421110491804434490) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691760790363645214744) (lf 1022420481317765168) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 8389599345)) (node (node (lf 34636831121431) (lf 819742001653530654) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091061) (lf 9371927886321861476428) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 7010429358823966933006) (lf 128108608413863) (lf 128108608413863)) (lf 3424567))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 8412679162496524402732) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 9372026978707803340900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114718439) (lf 82469277925398) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600770206283894702214) (lf 963872583764852794) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959873587) (lf 1135006070466347060) (lf 3959873587) (lf 3959873587)) (node (lf 1679561) (lf 1022420479572934678) (lf 1679561) (lf 1679561)) (node (lf 8523800679) (lf 7231952429390097743908) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 1144040757645852677) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 8043744288718243676218) (lf 3825655861) (lf 3825655861)) (node (lf 1567320846287716428) (lf 1022424880169648188) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3293449)) (node (node (lf 855771350710796430) (lf 9298077834343338311710) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 9298113889528636407886) (lf 12819325087) (lf 12819325087)) (node (lf 132506789388489) (lf 7010456380421731205134) (lf 132506789388489) (lf 132506789388489)) (lf 3293509))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 9372080991117006307372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 1022398488668962828) (lf 6107537483) (lf 6107537483)) (node (lf 958515) (lf 882787996242837526) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 1144026464598868044) (lf 1812111379) (lf 1812111379)) (node (lf 93089501971846011145191444) (lf 9298077847537477845046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14698602707) (lf 124806381305888) (lf 14698602707) (lf 14698602707)) (node (lf 8120901689) (lf 846777890921480248) (lf 8120901689) (lf 8120901689))) (node (node (lf 50031738707987) (lf 1144052852273938437) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 9298185936127558189114) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 1044959921273897028) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 99517145063587) (lf 8855419026968287068190) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094107681) (lf 8486484175180238897236) (lf 4094107681) (lf 4094107681)) (node (lf 811083) (lf 6936804512115580141582) (lf 811083) (lf 811083)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 127005875314855) (lf 810742498980167724) (lf 127005875314855) (lf 127005875314855)) (node (lf 55530505150531) (lf 8412697199984778100822) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584194637) (lf 855765297221861396) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 954857687928700972) (lf 10403029131) (lf 10403029131)) (node (lf 11879637135) (lf 918833288083767348) (lf 11879637135) (lf 11879637135)) (node (lf 13758980293) (lf 1022413881966198798) (lf 13758980293) (lf 13758980293)) (node (lf 2056371) (lf 90166127788064) (lf 2056371) (lf 2056371))) (node (node (lf 12147957909) (lf 981902375571374166) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 1026920778652483638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 1044959919126413348) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087)) (node (node (lf 12684796045) (lf 8043591150937750011934) (lf 12684796045) (lf 12684796045)) (node (lf 4094074925) (lf 9298113888429124780108) (lf 4094074925) (lf 4094074925)) (node (lf 8707908163813707907236) (lf 76971719786508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326247))) (node (node (node (lf 1597603) (lf 3211625) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 7896125292435443646508) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 9371972930014716657754) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 7010456384819777716246) (lf 16980484269) (lf 16980484269))) (node (node (lf 11611021453) (lf 1144013270325116980) (lf 11611021453) (lf 11611021453)) (node (lf 3288703017) (lf 981883682867068980) (lf 3288703017) (lf 3288703017)) (node (lf 1695943) (lf 1022424877485293588) (lf 1695943) (lf 1695943)) (node (lf 16980549861) (lf 1044938474622779424) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782161559) (lf 1035953267681312868) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 8043708259921224646714) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191374922) (lf 846777891659677752) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3162371)) (node (node (lf 34636696870927) (lf 7822257243650597011486) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 9371972922318135263308) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 6493929531958414721038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 8412697176895033917484) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 1080990362460094566) (lf 7047028807) (lf 7047028807)) (node (lf 1958095) (lf 7231916392896497319958) (lf 1958095) (lf 1958095))) (node (node (lf 3288473615) (lf 1135009369739460666) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 7822257256844736544822) (lf 12148170915) (lf 12148170915)) (node (lf 1974417) (lf 124804636803094) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 882795692824231972) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 131950456012912) (lf 3825475609) (lf 3825475609)) (node (lf 3825639449) (lf 963872582892437562) (lf 3825639449) (lf 3825639449)) (node (lf 2089179) (lf 103360737542204) (lf 2089179) (lf 2089179)) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 9298086841542593069086) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200551833759) (lf 9371972923417646891086) (lf 140200551833759) (lf 140200551833759)) (node (lf 8855486620552901755048) (lf 693632414114856974) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227975))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 8043600170231632674868) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 1022407284762116108) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 828746997589868570) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1135020364855738446) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 927841586850152502) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 124807320944672) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 855785090444673080) (lf 1040507) (lf 1040507))) (node (node (lf 12550660251) (lf 6715389548831227346974) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 9298194943326812946490) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 15234465880) (lf 1892579) (lf 1892579)) (lf 3408159)) (node (node (lf 125905692598437) (lf 8486529181489698734110) (lf 125905692598437) (lf 125905692598437)) (node (lf 499745) (lf 9371927890719907987540) (lf 499745) (lf 499745)) (node (lf 109412288176133264657432618) (lf 846754801177296910) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 8043600165833586163756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 8855464093750886432854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 6936714443421567451156) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 1035922481355735084) (lf 11476787339) (lf 11476787339)) (node (lf 16040468623) (lf 9298086853637220974644) (lf 16040468623) (lf 16040468623)) (node (lf 13758931085) (lf 1022421578547707918) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056518695862450) (lf 846773490995822624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 117655797940229) (lf 1237015) (lf 1237015)) (node (lf 65425170178103) (lf 1080963974181027894) (lf 65425170178103) (lf 65425170178103)) (node (lf 12618104419557713788998) (lf 1022421580158320678) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17114783935)) (node (node (lf 12617728140) (lf 9371756724247253647390) (lf 12617728140) (lf 12617728140)) (node (lf 103916399665325) (lf 8486466156383682871372) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616103) (lf 7010591487311040937996) (lf 61029942616103) (lf 61029942616103)) (lf 3375413))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 8412643133699505373228) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768226848774) (lf 1135026961187274842) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584211023) (lf 693636812161368086) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789811215) (lf 954863185486839862) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 8855464075059188760628) (lf 16174686377) (lf 16174686377)) (node (lf 16040714383) (lf 1022401787874983958) (lf 16040714383) (lf 16040714383)) (node (lf 16443547829) (lf 104459779162144) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 1135032459483644004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 7896161328929044070458) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 1022424879901212728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293443)) (node (node (lf 87421577519247) (lf 8855274911780210950174) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341879) (lf 9371981929517390020684) (lf 8523341879) (lf 8523341879)) (node (lf 57731273498697) (lf 7231799294908138962958) (lf 57731273498697) (lf 57731273498697)) (lf 3522875))) (node (node (node (lf 335877) (lf 3424633) (lf 335877) (lf 335877)) (node (lf 1532075) (lf 8486529189186280128556) (lf 1532075) (lf 1532075)) (node (lf 13490512069) (lf 1144040757646000230) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 828744800714293270) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731956877) (lf 1035940071326973957) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 8855274924974350483510) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 846761398985261082) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 7010591507102250238000) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1144046255204073479) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 8486484160886587736122) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1761439) (lf 1022424880303865918) (lf 1761439) (lf 1761439)) (lf 3211535)) (node (node (lf 8338730055520019054755) (lf 8486457123895660675102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516157) (lf 1144027563506466894) (lf 516157) (lf 516157)) (node (lf 909421) (lf 855761998686978062) (lf 909421) (lf 909421)) (lf 3375437))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 9371765743541136310324) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 1022420478901846028) (lf 14698537163) (lf 14698537163)) (node (lf 111830139851395718072385586) (lf 891797393312579610) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 1026937272199315540) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 9298113876334496874550) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076869) (lf 15234465824) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089211) (lf 8560172056890246201400) (lf 2089211) (lf 2089211))) (node (node (lf 12550627467) (lf 7895981169550786134046) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 9372026955618059157562) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930430971973) (lf 6051171644292049518604) (lf 59930430971973) (lf 59930430971973)) (lf 3244321)) (node (node (lf 8412490009117514285188) (lf 9371972897029367824414) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 401441) (lf 9298185950421209350228) (lf 401441) (lf 401441)) (node (lf 1941707) (lf 855762000700489742) (lf 1941707) (lf 1941707)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 7896044227642150830124) (lf 3825541159) (lf 3825541159)) (node (lf 125908377215173) (lf 1080981566367072342) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177957) (lf 828743701202665492) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 1144008872412823596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 8412670159695316156468) (lf 16040583311) (lf 16040583311)) (node (lf 1695823) (lf 124804099964942) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 846777889042399264) (lf 8121131093) (lf 8121131093))) (node (node (lf 47832447049751) (lf 1035947767908483077) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 1144014369366933558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430036119) (lf 124805710577702) (lf 14430036119) (lf 14430036119)) (lf 1040509)) (node (node (lf 18144022454295) (lf 8043600158137004769310) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 9371909871923351961676) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 882782498953134092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506485))) (node (node (node (lf 1351813) (lf 3539307) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 8043735273822407524396) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 9298194966416557129828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194343) (lf 846759197344530454) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 100064484589622) (lf 9731956875) (lf 9731956875)) (node (lf 1080961228892078224) (lf 9371981916323250487348) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1695949) (lf 1022413882503069718) (lf 1695949) (lf 1695949)) (node (lf 8523817079) (lf 108857825738784) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 126451891093509) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 8855392020763685584954) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398294605) (lf 101163324899384) (lf 51133398294605) (lf 51133398294605)) (lf 3178761)) (node (node (lf 105014031999119) (lf 7896125284738862252062) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 1144026463994839116) (lf 69823216672799) (lf 69823216672799)) (node (lf 108807751456828358694338600) (lf 693632410088325134) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 1080958476622889004) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 9372081028500401651824) (lf 15638012101) (lf 15638012101)) (node (lf 16175145137) (lf 7231979443291280621590) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187981) (lf 1135019265344110668) (lf 1187981) (lf 1187981)) (node (lf 33538930286629) (lf 7822338321638029361206) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 137999044804634) (lf 14430150867) (lf 14430150867)) (node (lf 66528440295481) (lf 7010609521500759752752) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 32437673615379) (lf 139646433427461) (lf 32437673615379) (lf 32437673615379)) (node (lf 101717040758936) (lf 9371927876426256826426) (lf 101717040758936) (lf 101717040758936)) (node (lf 17114554527) (lf 1044959920871243838) (lf 17114554527) (lf 17114554527)) (lf 3277077)) (node (node (lf 55528894341157) (lf 8412679154799943008286) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228259873) (lf 963886876543598676) (lf 4228259873) (lf 4228259873)) (node (lf 892971) (lf 78071499849742) (lf 892971) (lf 892971)) (lf 3408207))) (node (node (node (lf 1646745) (lf 837756401035460638) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 8043618184630142189620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 124803965714444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 6936804518712649908250) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 1080980467862077524) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 963870383869182006) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 1022413883442593828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389501021) (lf 8560172059089269456956) (lf 8389501021) (lf 8389501021))) (node (node (lf 102815008776331) (lf 774706005379743774) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227823600260169882) (lf 927853681478058060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 666609716838957068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457315)) (node (node (lf 1368103) (lf 9298239963929923944478) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 9298194957620464107604) (lf 13356277955) (lf 13356277955)) (node (lf 1958059) (lf 675621310113693716) (lf 1958059) (lf 1958059)) (lf 3211609))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 6715425585324827770924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14161633475) (lf 1135023662652391508) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023323630321834) (lf 693635712381304852) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 86870479274014) (lf 1812045835) (lf 1812045835)) (node (lf 12819243179) (lf 9371783757939645825076) (lf 12819243179) (lf 12819243179)) (node (lf 12249124496039062568972) (lf 124804099473422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023603) (lf 84668570075162) (lf 2023603) (lf 2023603))) (node (node (lf 10268876947) (lf 1144030862511161428) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759972) (lf 9298140897932261146678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112082825364) (lf 1022424878559035428) (lf 117112082825364) (lf 117112082825364)) (lf 139105000128700)) (node (node (lf 10403094669) (lf 7527082316872943042590) (lf 10403094669) (lf 10403094669)) (node (lf 33539064504365) (lf 8486457149184428113996) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 792710503452639244) (lf 128108474179749) (lf 128108474179749)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 9297996777246626889772) (lf 3825606697) (lf 3825606697)) (node (lf 8412670172895966150788) (lf 8486529214475047567450) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 6493947550754970746902) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797121270128132100) (lf 1035926877187244037) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176731336846) (lf 963869284357554228) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 13893198023) (lf 1022418280415428628) (lf 13893198023) (lf 13893198023)) (node (lf 7852564565) (lf 855787287454646304) (lf 7852564565) (lf 7852564565))) (node (node (lf 118207768879251) (lf 1144034161046044762) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 918836586618650682) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601495359512) (lf 1022421580829409328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1024121)) (node (node (lf 34636831121423) (lf 9297978755151535980574) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091053) (lf 8486529206778466173004) (lf 16980091053) (lf 16980091053)) (node (lf 9076870068535266394310) (lf 5682272792713718054926) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506487))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 8855401020266358947884) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 1135032458745413732) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 82469546360854) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 963872583899070522) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 1144013269855305780) (lf 3959840803) (lf 3959840803)) (node (lf 1974477) (lf 1022421579084578838) (lf 1974477) (lf 1974477)) (node (lf 8523800663) (lf 828752497564123172) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 1144040758115811430) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136309) (lf 8412679170193105797178) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846287667276) (lf 891816086956720188) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3326217)) (node (node (lf 2214846481) (lf 9371864810638310735902) (lf 2214846481) (lf 2214846481)) (node (lf 17114325179) (lf 963883578008715342) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388457) (lf 7231817309306648477710) (lf 132506789388457) (lf 132506789388457)) (lf 3342661))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 7600878312461798129716) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 1022399588180606988) (lf 6107553867) (lf 6107553867)) (node (lf 1007735) (lf 891795195497594902) (lf 1007735) (lf 1007735))) (node (node (lf 5570207763) (lf 963883579015348302) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 9371864823832450269238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 124806918242336) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 846777891189915704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707979) (lf 1144052852743716988) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 9371972912422530613306) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 811075) (lf 124807858028614) (lf 811075) (lf 811075)) (lf 3277079)) (node (node (lf 99517413499043) (lf 981871588239163422) (lf 99517413499043) (lf 99517413499043)) (node (lf 499769) (lf 8855419056655101018196) (lf 499769) (lf 499769)) (node (lf 811051) (lf 7010591488410552565774) (lf 811051) (lf 811051)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3539291) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 9297969755648862617644) (lf 12282290339) (lf 12282290339)) (node (lf 55531042021443) (lf 981902374564741206) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584194605) (lf 882786895388737556) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 963864887317676076) (lf 11476770955) (lf 11476770955)) (node (lf 16040468647) (lf 9371864822732938641460) (lf 16040468647) (lf 16040468647)) (node (lf 13758980237) (lf 1022418280012775438) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 882796790993436704) (lf 1859795) (lf 1859795))) (node (node (lf 14295441557) (lf 1026938371845161046) (lf 14295441557) (lf 14295441557)) (node (lf 9002857885867424645268) (lf 9298185933928534933558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154714382484) (lf 1022413883576811558) (lf 134154714382484) (lf 134154714382484)) (lf 8523800687)) (node (node (lf 103364428988556) (lf 8855247890182446678046) (lf 103364428988556) (lf 103364428988556)) (node (lf 8389107765) (lf 9371900864724097204300) (lf 8389107765) (lf 8389107765)) (node (lf 9003056068993060733092) (lf 76971988221964) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375405))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 918828890037256236) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 1080983765390327898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 7231817313704694988822) (lf 15906480301) (lf 15906480301))) (node (node (lf 13758734477) (lf 1144013270459334708) (lf 13758734477) (lf 13758734477)) (node (lf 3288702993) (lf 9298140896832749518900) (lf 3288702993) (lf 3288702993)) (node (lf 16040714439) (lf 124804502585364) (lf 16040714439) (lf 16040714439)) (node (lf 16980549845) (lf 882809985133166624) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782145171) (lf 1080989263955099748) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 927843785873408058) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388745191374874) (lf 1022420481854636088) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3195139)) (node (node (lf 34636696838159) (lf 7896044219945569435678) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 8855473095452583051340) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 6789077437138304417806) (lf 1908841) (lf 1908841)) (lf 3440955))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 8855419034664868462636) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 9298240003512342544486) (lf 5973286981) (lf 5973286981)) (node (lf 1974385) (lf 792716003963699222) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1144016568860000314) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 7896044233139708969014) (lf 12148170899) (lf 12148170899)) (node (lf 1080977173958426768) (lf 124804636835862) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 17114783975) (lf 882795693092667428) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 1135039056553410672) (lf 5972959257) (lf 5972959257)) (node (lf 8120639541) (lf 9298122885732774887482) (lf 8120639541) (lf 8120639541)) (node (lf 1794207) (lf 124807186972732) (lf 1794207) (lf 1794207)) (lf 3260685)) (node (node (lf 11208532131) (lf 7896161313535881281566) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 1080977168320561230) (lf 17114325151) (lf 17114325151)) (node (lf 1049465172316979368) (lf 792711602964267022) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260743))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 8855256909476329340980) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 1022408384273760268) (lf 14698520779) (lf 14698520779)) (node (lf 811091) (lf 846761396367786010) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 963886877416013908) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 8412670160794827784246) (lf 103916265447603) (lf 103916265447603)) (node (lf 8043744303020015894674) (lf 124807723647008) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007707) (lf 8560145035292481929272) (lf 1007707) (lf 1007707))) (node (node (lf 14698143899) (lf 6862963501421172195358) (lf 14698143899) (lf 14698143899)) (node (lf 105016045559987) (lf 9371981919621785370682) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 127558583386200) (lf 1859779) (lf 1859779)) (lf 3522847)) (node (node (lf 125906229469349) (lf 8855464062964560855070) (lf 125906229469349) (lf 125906229469349)) (node (lf 3825606689) (lf 8486529211176512684116) (lf 3825606689) (lf 3825606689)) (node (lf 1958125) (lf 846754801445732366) (lf 1958125) (lf 1958125)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 8412535047308448284716) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 1026938370838528086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501005) (lf 7231862348601457147924) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 94566926450732) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 9371873829932193398836) (lf 12819193999) (lf 12819193999)) (node (lf 15906480269) (lf 1022424877082640398) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 855780690384781344) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 117656670634070) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 9298239977124063477814) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 1022424878693253158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1148555360443678910)) (node (node (lf 103364428988556) (lf 7527091324072197799966) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107381) (lf 8855401037858544992332) (lf 12685107381) (lf 12685107381)) (node (lf 65427989127207) (lf 7231952416195958210572) (lf 65427989127207) (lf 65427989127207)) (lf 3391797))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 927836089292013612) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 1144034160576233562) (lf 127007486173379) (lf 127007486173379)) (node (lf 8523735143) (lf 738672804677025814) (lf 8523735143) (lf 8523735143))) (node (node (lf 43432789794827) (lf 963870384741597238) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686353) (lf 1026919679140855860) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 124804636344342) (lf 13893198023) (lf 13893198023)) (node (lf 16443416757) (lf 107758045659168) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026202252887867526) (lf 1144039658604183652) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 8043735281518988918842) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569883) (lf 124806918504504) (lf 14698569883) (lf 14698569883)) (lf 3416479)) (node (node (lf 10671579287) (lf 837756400163045406) (lf 10671579287) (lf 10671579287)) (node (lf 8523341855) (lf 1080976068808933452) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642343) (lf 7305586271203111387150) (lf 66528037642343) (lf 66528037642343)) (lf 3350935))) (node (node (node (lf 598021) (lf 3449251) (lf 598021) (lf 598021)) (node (lf 1400971) (lf 1026915281094344748) (lf 1400971) (lf 1400971)) (node (lf 1646791) (lf 9372081023002843512934) (lf 1646791) (lf 1646791)) (node (lf 16175177961) (lf 8560117995003019984918) (lf 16175177961) (lf 16175177961))) (node (node (lf 11879456911) (lf 1035940073541779532) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 837769594302578742) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022424877887946778) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7231952435987167510576) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 1144046255808168048) (lf 12416393365) (lf 12416393365)) (node (lf 101717040857256) (lf 8855419042361449857082) (lf 101717040857256) (lf 101717040857256)) (node (lf 2089167) (lf 1022425979815510078) (lf 2089167) (lf 2089167)) (lf 3244303)) (node (node (lf 1351717) (lf 954849990474891294) (lf 1351717) (lf 1351717)) (node (lf 4228325425) (lf 9372081009808703979598) (lf 4228325425) (lf 4228325425)) (node (lf 893027) (lf 882783596853854222) (lf 893027) (lf 893027)) (lf 3440973))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 7527109350565335220276) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 1022421578413490188) (lf 13893197963) (lf 13893197963)) (node (lf 2023669) (lf 84668301180954) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1026937272333533268) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 9371900852629469298742) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076821) (lf 16845078560) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056411) (lf 101161244491832) (lf 2056411) (lf 2056411))) (node (node (lf 14698111115) (lf 8043555122140730982430) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 1135009369001230394) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971941) (lf 6493893502061884063756) (lf 59930430971941) (lf 59930430971941)) (lf 3277089)) (node (node (lf 8412526037914533249156) (lf 1035914783767707678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 9371972926716181774420) (lf 1597507) (lf 1597507)) (node (lf 1941675) (lf 882783598196326414) (lf 1941675) (lf 1941675)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 8043618180232095678508) (lf 7046766631) (lf 7046766631)) (node (lf 125908377247941) (lf 9298239994716249522262) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980517101) (lf 828743701471100948) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 819754097153851444) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 954862085102796852) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1504262753983479878) (lf 1044959917650018318) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 8121131061) (lf 855785088431357984) (lf 8121131061) (lf 8121131061))) (node (node (lf 84022336846697872777953286) (lf 1035947770123173978) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 9372080996614564446262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650839) (lf 1044959919260631078) (lf 16577650839) (lf 16577650839)) (lf 8523817073)) (node (node (lf 18144022454287) (lf 8412535039611866890270) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091067) (lf 8486484170782192386124) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 5534689832924518449166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522869))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 954857687056285740) (lf 15637881001) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 9371981942711529554020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114734831) (lf 855766396733489174) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671497359) (lf 1144014369836744758) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 1080962874669400116) (lf 1466419) (lf 1466419)) (node (lf 16174932173) (lf 828744801452490774) (lf 16174932173) (lf 16174932173)) (node (lf 8121147495) (lf 6174736416) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 126452897874022) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 954865383637680186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 1044959920468590648) (lf 68725718605909) (lf 68725718605909)) (lf 3211529)) (node (node (lf 10671546511) (lf 8043699237328807100446) (lf 10671546511) (lf 10671546511)) (node (lf 12819325111) (lf 9372081008709192351820) (lf 12819325111) (lf 12819325111)) (node (lf 108807751488355205353373736) (lf 6493947546356924235790) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195205))) (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 26941055082509) (lf 9372026947921477763116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1908937) (lf 1144052852273938552) (lf 1908937) (lf 1908937)) (node (lf 1085498367919587504) (lf 855766398478565398) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1450129) (lf 1144026463994478597) (lf 1450129) (lf 1450129)) (node (lf 33538930286613) (lf 7896125297933001785398) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698586323) (lf 1044959918455324698) (lf 14698586323) (lf 14698586323)) (node (lf 8121131113) (lf 8560136023695180660784) (lf 8121131113) (lf 8121131113))) (node (node (lf 32437673615371) (lf 139646903238776) (lf 32437673615371) (lf 32437673615371)) (node (lf 101716906541208) (lf 8486529196882861523002) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114521759) (lf 1022425980218163268) (lf 17114521759) (lf 17114521759)) (lf 3326229)) (node (node (lf 88255274378863047984037892) (lf 963857189729648670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516145) (lf 9298122900026426048596) (lf 516145) (lf 516145)) (node (lf 909411) (lf 1044913185855111182) (lf 909411) (lf 909411)) (lf 3440975))) (node (node (node (lf 1646761) (lf 954849991347306526) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 8412553066105004310580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1044959917515800588) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 7010591495007622332442) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 116557159006292) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 9298122883533751631926) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 1022418281489170468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389369917) (lf 1044938474623008828) (lf 8389369917) (lf 8389369917))) (node (node (lf 120409073901723) (lf 9297933719155262193694) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 9298086866831360507980) (lf 1548349) (lf 1548349)) (node (lf 107598678058756990325784612) (lf 675616912067182604) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178789)) (node (node (lf 10846928731713944436742) (lf 9372026940224896368670) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13624713411) (lf 9371981933915436531796) (lf 13624713411) (lf 13624713411)) (node (lf 1859787) (lf 6789077440436839301140) (lf 1859787) (lf 1859787)) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p26277 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e42c87529fab1ffc3bac84f0ee93f4e1d883b515b13dc636585151ee2166a7e8c53d177d3f3e42d874a9f9b14a43a1c0630e8620027e5c04905513eee26680809f6b09141c583689f370acc7cbc64305493c2e3798f0a9ee70da4435853489cb1394202843c8a1f0d0419c80ef02aa04d2283c5070cfa143a7b6c40507fa14127b3c2d705aa3e22789c6f50c963e5a435c7b50f72203a402c6f50d9e191438b43238d9a0c8a3f1c6f71ecd1f663798f668abb17dc2ae8a830fc62ab440287d9158920163948abf0c463e6c40248399f6a1c5a406c8090a321fce42b87f2900b1f8c556855d150620345638553154e135c2ab8a9308ce1bbc3108f13151a2174435886d100a14b23f1c55d150620343eec54d158d18ce31a85f38bda1f7424f455f902e1f8a2aec55d158a18b450682450c4a2adc2b1862b151a187c55f86f10c12157c55685f3158e18cc2a785490a9626445538a9307761b1c2318f150e2517ce38d855f8aba2b143168a0d048a189455b85630c562a3430f8abf0de218242f984650abe14f454f8fa306fe1c8c5638f6d0ab617b44c8883d1ee620de3dc87b48abf1574562862b151a11943168a0d048a189455b85630c3e2afc37886090abe2b1c31985ed1072210440585310a5a058c26b88371321157e2ae8ac50c562a34232862d141a09143128ab70ac6187c55f86f10c123db42f688391082202c298852d02c6135c4c8855f154d3db631a88298aae2a4a2aec55d141a188c7b64711908220a22aec6f107161574436885d0e222b1c7898f6d8e522afa789c6090c4218745468ab70d421c04435c5410e371534556471187621574436885d048a0e2c37886090bea17cc38d8abf0c4218745468ab70ac61a8438085410a862ab454f84df0a9614ec549815b0c76118c1b485ed1eda1ec22aec24507161bc43d5886b0e222ab42ae8ac71e2626441dd83650cda1c4c31d8f958a962a4a789c7110a9e2ab22aecf130aba2642789c2450be617bc41a8a710da63e5241ac6f1058a0ee41b247118f5609141c586f10be617bc388899102c63c3c7e58f1307562b1c53886d30e2d1c46388855b158d1c4612286f11f9a20d4304871b0e222afc310861d151a2adc2328fba9f9b20143d5824507161bc41b286730e362afc3108a8d08ca15042964fcb87763c3a7c0cf2d10b93dae37883ad1ed53ce637883af02c63dcc1b385eb1e713dce1d78f0e8fb3189455b862d141a187c55f862b151a203456385571526119c37786f9073e3e8c7c08a9f0fb23dcc7be4f758aca3dd27e4c0d701893f1e2ff868f0a750c8e08e83229f8b10b42cd4fc3873e1be43844fc18b963efe11d835e9f7b11740404fbb8ac617b27c5c6f91e0e0dec78482d505ae3e2a7dcc74300c53c1e37c860504b2096c78348378aaa2a9a3eec83710c21f727dbc4d70a2d1cee39d878e9f6b1a1c1ba4fb3907217b27d8c62308ea11da7d7c6430541217e38e8ac68e6f1cdc42f4fad84aa181a7d5c67f0d2614227d4c62f015e0a027d3c86d10093e9621d8f049f471abc3834fa1873e1be479043778df20dda7cfc0ef02753e7627084e3005d3e6e1c88a0c9f331b64098834088ef1904303447388ee11cc017459f8aca167a7cbc3c70e2d3e561e587169f2708cc116858a9f231cec41a85ec901b203438e839f1589203637c8723157e1c74562861f0e111ce639c880c9f1f02bc1414f8d90c2201a7c5c47b1f15060604d81811f1711e40174f8988e211b40174f2b9e56201a7c3c09b080e03dc0174f779eee21c27c2c56f0ae200ba7c1c8410fb13e0637c8f21151a118c30787070cfe1abc1bd8a9f02f2104c5568f7f8a7a12127bec4d50a7a14b27bdc25505493de62b586291ea13dde42b882686b30d642f64f75885a167a7b9c84110153dc641488410fe93dbe2f6880b1edb210441c4f6b858a0d927b4c4d30a293d9e35787029ecb201443687d49ec72014436885c9ec303ac0894743907e1d0a7afc3fd087d0c3e01e822d039e07da182c3050cfe0c3a7aec75b1eb7216c3b94f5985960dd2782c6d71e093d5e01d815701013d1e2d284591e8d3d560e781f49ea715ac2b78422896f12dc201843c9ea31be412786069e8b092c7a24f47809a3d1a7a7c04d046202027a6c5390c0d3d2e125862f1e9311bc3034f47842a00b42204f458c920a8a7a1c56d0dea1b3c34a478190b61e0200bc04d002d3d06116804d039e085200bc215002e02023e4c8590f913cfe26280809e7b1bac79d853106ce2014332873b10ba1c0279dc6eb0f561ecc39d873910ba203429785310cc6176c3804f398ce614ca79bc6f30c4a1ab43824f358dda1b241de87129e67117c0404f318bae1c0442e873b0f56210c1b285e70ce9175e2eb85dd0cea0d94797c84710ae1eba796c86d0f553cae39b886e9e2f158c35486151e2d1c2e40284d508261cec3f284fc8b1315ac2c4437786ee0de433f85f70e153ca636c86949e4f075c792c2ab04c53c8e08881929e4318ac3844f1f82c60db278ec11d03613c6e43787ad90c21eb278cc5631e2f07742c04f158bda21bc1acc861106d0d5e1ac807b06ad3c4e162836a9e231bbc26a853f0a593c3e377816306d13c36436886a9e171abc3854f098a761a4c1bd4f078a7613ac276802e9e0b15b432482130b59172e03a807b057917262e4807f0b95) (q (ReplayFast.packedGroup 6 0x414e28a87f31011414610f8740a09f154c816504d84aa0dd2825cf630a611ed61dd87b5205d3b0616183669d233a442cc8ec0a09316cc436c61310d93c7e29e8f1f103540b68168b14a08f21bc822cf8d10353d8e7b18700a0871864380504189be40fe20f8504a07b107c26e86b30a0940ee3128702a073119c26a881b0a6a2b840b1901f1e4140de0498fc8a06b024c062502d8e422c6280fc39f15a940062bd84fd0fd620827f8c6250fb13f163578af09f6b1f844054fb38c561c127c7c62b0e053df626b854108ca14b27b9c23503f53dc631286ad0e053d6e26a8f3188ce14b278fc4fd0fce2022784c0ef026521b6209857a90c31844380485b847a174242cc7df0fe6145208dc3fd0881046608c811b0e5a1cca40dc4651035215e3788f728c67118c31948558dd63cc2427c245205917662b28f708a1f39e428745d78bb2175a426c6cb1f8920e637a883890971be478448498de23c7a421c565203d210637a9000907f1be47f8483d80863d6a297c6ed0a5d20ee3788fb4905f18bc7c7481b8dde3df21b4c6f106d115ee2b1857a820300cc080459b8aca166a0efc03503bd078601a81e0882b00dc20a4417806e105a052c0310149029e01880a6814300c405040a38062028a091c043024504860218120824b010c092411f8086047a05cc0410171080602282008407011410141ff808a07fa103c045040d04160198104840b011410241038066040a218c047086110ce0238432885f011c2174435808e10d22cec5650b39205e430881a8ef721b43bd474590da1d123f7c86d0fdd1e8643687a0802320fc00847c3907e1f0a3a7c83f0e9d1f3e41f882e8f9b20fc3e74731909e1cc23e0c84f0f811e2642787888f73213c3e647a98f721ea23cfc7b90f3d1dbe3dc876e87f7205c1fd47f7902e1fda3f5c8170fd51f6e40b87da906721047d941cd908207323a3c8570e8d207642b88548f33215c3cc47e790ae1f9a409c85710391ede3db88128f8f1edc3e348318f6e20ca3e9c7b70fa5205640a88308f1720543c54783902a1e0a397c85b0e5d1efe42d87be8e5b2164396478590b21e1233ac84d0ce91eee42586748efb212433a477b908619d22f6c83d0bd91de641d85ec87f71eec1fd41cd8efa07323a3c77b03991d163bc81cc80c71d1c031473f8e8a018a39ec73f00c51cce39e806280231ccc00847358e6a0042398c73100211cbe3978010a067104c30986a70916027c14181d70b011ed63da87b9206321dc389502f8776058c1b386730dda0da42f5866d0bc61c4c403c86f10c2201c29a43658de20d921b6c6f106d90d9e378836686d71bc41b547018dd61c02389c6ed0e2514c637785308a6b1bbc29a452d8dde14b2299c6ef0a6515f62b1857c8aff158c2bf45818ac61602253c04f094d406e024901a9fd31bd47f44fc980923f227f3c56d1fcd139602784e49f37092c7cd4fa38de63e8a7c9c56b1f253d8601d8f609ebf013c7af4f9f80963e7a790c6f31e413d6637c8f58896f013c25b4f55845a3d527a3c2331e8d085602682148883013c2204445809e111221fc04f087d10f6027843c8887013c22147178dea1c5a0fac03d03e90df637c837c8a771bdc29d47078de61c1a0eac57103a910262b784088b5b15b42d64135809604d209bc04b026d04ee025813a8273012c09c40c580920312058c0390161044e01d81128267012c099458b8ad6162a2c7c56b0b1d16ae2b685aa8b5315b42d445a78ada169a0f9c03d03e507ee01e81fa83ef00f40fb41f9807a07e2211c03f0845108601f8420884f00fc2134425807e1092214c03f08510dd637c837486f31be41bc437b8df20dea2c6c56b0b1916462b585908e131bcc38447058de61c12381c6f30e054076024901ca02f1bac80b50138dd6404a807c03d201d3fde3118ff69f8f1bdc7e34f53807e3d4a816c38b02c63cec787472d8e5a0042815c0970c0d40a6220856f080a1a5212dc60104b6096434a84e989ce13a401750278c0217fc04e8f849da73b4c74e83f11d293b4e1f983f51da54096254854d08f9408e015802308f940860cc8193011a02c280fc6370b39407606c84ab2035129e2538403087d406e04b80c4850b0a1c1428338a03309541df82a4a02f1bbc3788b5aa02b18540ee8262a0271bbc3768c38a0230fcc74d500f80d2007c0fb4e79809601341a04e739bae39040d48e728f5739e472381a91bb91cee39d87aaa01b1a8430885630dd620643ca885d0b020bb427d8700a017150468550098f361e4e4208792a00f0fc4173500588ce3c42801ce3b1ba206a4736426984d2181a800c3c31fd114be26b852e8fc321043f04ffd83ba3ff27ffc2c305cd3ff630a85630d520e3416083450afa3fee173881f903e21043cd4ff9848a0e0c7b54ff7807200f4159824b04fd3fd640e88570f213cbe79786749fe7086468f4ff185120a441be4fef8c8609541df82a89fdb0e6c1414feb8c86197a7f4c63f0e2d3f9e31e85a8904f209c42b87de9fcb210440f40bb808202ea3a0c84f0e82018a7f1c81d10ae218a7f0c155010121163fd876190b21d823bac861108a19d23b2c1c90eea1d927efc7fd0eb7216c3ad4fdd889e14a27edc049009a0a8a7adc0e302411d2e7ad874a8f4b215c3d24fd98d52211e42b88470ce91e5e43087968fff213c3ff4fd78ee2) (ReplayFast.packedGroup 6 0x466e2f58532a33315ac2b8823903ed400630984132001465e67784f919e54656259910c9ea715ac2b7842522de3d4a8c9c45b0845464615c823f0cbd45fe01d917ea31f15e45f944f3908e13cc2bd518d842a0a828c5c23703ed4626354857905cd461e8c28ce707e233928c2c3f307ea34828c1c2b30cbd4606209842d1abd45fe076808d1f0945f633d8702a2f70e9c3568704a2f305dc0b9802ea12b1ad484a47438e8614928bbc5ef0bee0a923e6c7cd100145d61fe8424a2e708c410a4f6182a63d828b8c1cf03e545be3578f8e86eb0b5412c8374a2db164411c8588a2d718bc14151438d36450a8b4c65b0caa181a8b3c4d70a694596209915883f708dc0fd50cb8ada1b5484cc4dd21953df67be85412131458e0ee9088909b1594426511185821b343bd4f8b8a6e3e2a128c24d04a24442429c8530af9458615882629fff0d3c7ff515f8dc213f28aec8330ef9422688382c12111456e7f2880aa2b315ec8abc48522ab1f6c4105153847207ea8a8c2c10ef5453e0b190dea29b10b42ec514b8dea1b4c8a4c2c90d29451e12283649e3b0ef478e514583e218a413e51438b7215ea429c81710a545061678109061144fe26f9086a27b044428350958c524252078c0f301e21a5285cc46b0c9a42e2896c2d504b20dea20ac44907f2040c89684148fa7166410044358b32080421a87d30f1944ee3c281fe8b07160c24984228ca7195c3298606a2730bf408951378d6a16423b5c7d30ed5440e07d82e109f2142c1858a9c8eff440c3bf5135882a1f1c3a8513380fe44c603e835ca17318bc85c512f9f9e029a896c7c70ebd306e2d88c1aa2571b5c32482130b5144a62fa860504f9449e31690c2892f123c24b8606867f01340a980eb0102082c0994337867e1a1c19b41238296038c2898122a24b1c443be51038f0a080206ac0d52205448e2c3842481eb03d434a512181c6040a0e8c1d103ed16162c281f6a23f040400380a0a23b0394081511b895a147421e51198ec61d6c0815117800e028a88ac1e104061e143bf5113862e072c10147559f9e1d52888c2cf005d443e04280baa21b022c06a80c4a2171a44341833ca21308d40fb510785820d141734fbd807e3ef2882c5870851283e5428383141d289e1c68381144d440e04580b0a1e71a9c354869b153d43c687890f2a203135c2698beaa1ff055c17c835e9c2f00cc01b80351c2d43f60ab830ca1f7359c68d85991add43e627b8102a1ef0ca409c45bf8e7e20542df50f5a1e22984879c385144943c61c8838316ed046e22a811a84e309c40fa50ef99660b8c68650ed87220e141c78a08a1ab093c87690d49e531be41688f28a1db19fc1bd50dd85a243726eac1a91ba943ae2fb837aa1af0ecc86b50e984aa429a84fc6a3213d439e1e382551e261a1c1be50e589a64272821c6a32085438e30990aca1c31d3c3ae50df85860e041b350dd877e436e12a837ca1b3119424550d7823a1b348674839878e20e286ac62d073a1c12869c213068143460778134a19f0d14160831ea19b047418f43c38da60f0c38b50cb8d6e1a5221dc6470daa10ec2d350c983ba1aa42be50c78582211a862c5eb06d919b63368712a1871ac438250c18d7e211a85fc5dd0e0142f61258280a177092c15250b98496181a85bc6d3079642d63258716a167058c1b550b183ba0b9a857c72718b542b62098580a15707c418650a9872e0b2c81c50a7872e3d62852c4730c0d19d63d4867484b7096c1bd50938d4a186484950a3811600ba850c63b1e69427e30b8700a13b047428bc5230a2d426e36686c31839426630b8f62a12f054c099509583e2162a849c3930e01424635b81110a15423e122838b10692c4e58985169f6f04747db508d858a0d9a845cf3b06cd42263cf86749073192c12a8838a10f1adc0888508a10b1acc22a8422a107142428390818d66108a83fc5eb0a6941f626e8508a0f70b2c18450638736418a833c4d320cd41e60f886290b2141de1d38704a0eb0e0c1228368a0e71934303507186e20f42827c46f0a7540ee1658694a07309541bd4377873e0dda816c24f1eb1407e0f3827c9f8b10042104405880a155c8164f6d8d56211a581cfe50af52bee21585148fdf104c30986a709a613f43f487e51fca1fbc2bd85150b5e10ac2d34af182f20dea202c40520592bae0bc8f8a880b15342024ae187fa10f2537c41309fa268e2428f830fd110165758b03209e2bec2028b151eda268c58a86c10d2e135c37786b10d5e3f143568a6f15e22024585852315c2158c42382c3203d101658a84051edb1c9c58b4b138fee1eea202cb13209e158432286cf1606268c81d840508be115c2d34f438d36135c2918f1e880b2c54585869b0ac62bec36084d715d61bbc838843d080a3d0c15f8847101240e47b68af0a0e3191436785ad0b4e08cc2e94fc5a0723f12837c4dd0a0941b612b80bd054941ae2118504a0d310543e38062a0cf148c28a4ae19e423cdc5708b0b1e3f104c78f5065847e1732831c24f06f5418611f85d0a0b30e5c1bd4b139626268c8278afb205a1b2c2b2854d0aae2c0c5758639085a20ac4268b150e4e16cc82c8b169057119c26b882510563e342af87f70a6a12940d48518a0bf202c82ec7e1093d416e39f878b03fd41667b88b0aa0af19dc3428508a0ab0a9415382530429))) (q (q (ReplayFast.packedGroup 6 0xaf27e4c2a11f920aa27c9cf930429167e31c842d1056167a940c02709dd29ce1a78a72a4ff0d74185516d8b2245b40f943c185a20f041be527d84aa0f141be45d3847e11642e9501f849a407a93dc7270e3a302293cc155026949de12a8f58a4eb03ac09a5273858a058c26b8f2f211949c632182b30c46197c13e85af03ae49b2937c253041e0752272d12b1e0a116427284b70a7549b630886a10af943f687e8306a4d7079c0ea48fb8ada23ec7c24f3f8596418a264c4c91e7d49a63119267849e09f2932c61f1fd219dc38251b78de246da931c38103ba451c8d48ffea4c30e0430591610e76451a771c345075a3b8a8b0c1dd048a458292fc24b0c46181a92ecf05225610f622c843ca21318bc8b591090501412e232854120953eee2658fbaa28f0b0c1c39146a4b71aa43d887af1fca1e642be86e305cd2fbe2dc8bee8233010c08c51df8aca477a12dc6f904b547ae0a091ea85e3055c1784f5d828e3d7284ec6cd213940a602790288c671834319523988a648e28fac0e923e9480e10f92028f87112c3e150e58d9a4392878c6fb21e10cfe01d833e9e3f1a9c78f52598c3e493a905c4532415029606880a4896b114425a51d3828a474a8c8c6232321495e0a381028fa7087c3e947478ad21d1a0e6c56903991d162b4874487f7159c1fd46278c4e45ea91dc2392475160e22f8582895f116425750c3874a430a2c2c2390b09476622e91d8a3ff08cc8ff51438c16450a8e1c5f1238544e60ab9138909b18e4426511b88ae446a86ac39d21a9443e064910e84e308d413850f782aa43da421c6c5108520f609f883c90831b4c420517588aa45d283cc6b520f148ce3158f0a95c3115457044a788ae129a7afc4551ebd3d5601e8f548c9b193406182a8859f0b3c91952559f123d9c0b8837aa4a71ecc39c85329fff1a7c7ff525182b6418a7efc14b1fbd42f615990bca49f0e9c384524da3f6169a925cf2b0e25492636b85aca48f19242d552458846009c058458f8d66163a921c5010a061a523e6c7cd0a49490602181450e8148fe0e581de8537095c14d902aa47b036425981b9837240d2882c45d220948ee2c381f6a1f303940a590f8a47308ac0a8c1510e81482e0a8920aa39b067c8e6521581ba4852799c23d1e6548de04d80990c0d48d63599216a10b094c01745a189ba4212257c5a1095e10fa3bfc1cb0efe473a919c2cd005d48c63a980baa45f00b40fa522d8c8211ac3108606a10b415c2848507210a1482915c61708ca1504242503b8df240ea1e7c64b079e1c5a914d0631ea2489e0ba81711f09489623184848ccf115c21f42a78c3e1f6214fc2a70bfa0a7a2f6c6690cce17b2911c67f0e0948862fb87049e6b21dc79a521f9fca160290ec2d12099486e2b7856b0849176621685b30bb1448609f9120a433055419481328a4f200429352178c3a162a90ac495016110d6062849d086903d607b80f4a427021406480a2a423072c0ff474b8e96028a907c32b06b948360df9194a4171b9c29452098dc2149a903cfb90eee0722902c4b301b20312901c5990409480636b85ce8f8713e41fc81230f86105a8ffc5a5042947f622b84ad087947ee1fe8455084147e685b864b100a45cc15051f7810e028a8fac141033a1d9409051f3847e02028f8c4df0a7547be3698716a3db1dcc0e44335865e0cd434a51eb81c63d728f4c3c52219479e3938c2ea3cb005400e8080a26b004c00d80809a3f3f3c68f400d801a001c24191350145478e24180a2a3c30ffc21151df8eea20942cf45cb8496172a17fc23f0b9d0bc608982f105fe1a528eec6470b5144760a3911ca3b7023c0488606a3b3161c211512388ba448a8ebc6ff0a8d45c61169170a24f01dc03f80b1004e108225ac3f90b3210c2255c4ab096a181a1d1c3a3224d3f467e88c38852b0a2414a8606a3ab039427d8414a3a7144c090448f81ba123c04880b0814b097c0524fd583923f5429251d1805a00a4212807d02253f7e0818fdf0a4912e625c901aa39f08640e581e09ebb07247ae81029e67037c79951cd811202e283bc62d0cf641da8e5c51319a1349640b88249a430f741e98d2487d30fa469283ef1a5d0fa61f283e91a4147260498f84a1df43bc6a951c38c02470a8e3c04b009a442a04ec0c10139471602580ef1f0a05ac0994ca785ba33fc69782e3194d470e1418c1b050146c6650814b19e52fbe2db8bee976304fc071811e975f15b45d791b108262edc2d88bb0975f16e42d98baf08262fe288fc56b0ada2acc55b85b715693fce88f8ff31a1947060a78147195d46fe3ae8102a37b00f401c8282a377033c8d6c0870141306e2b5857122112aee2b5856d183a306c60b42dfa35a2aea16ec2df19560b7465142df85be0b8468150fd86ae43f41ae511f844a087c67d4d2b806e00d46834d1f8eb6447a17ec2fd2315343e6878d2b0436347a687c229043e343a8dcc65d20c946de41987b106d546d603b807506bd46ce03e807f06bd46c62b5856d18022fee5f985b117f546be5c58b870b662e12422c121108a14928d6c5b1157d1d2e3a581c8a35715ac2b6823f0b9e01f41af518b8ad615c48c551a99e5a1e528d3c57919dd46960a081208f871f0c3b351a3808e010c66551a18d061a3c2b6856f0a42467e256843ea33b467437086e31a6d467669f86e51add) (ReplayFast.packedGroup 6 0x2c0e3be86e116054e3695287b0a71718ec389538984960a8a139c5f50bf6197a133c26704e6181a9c3c2391f754e160fe842b0b5e18f42d547bb8ac6104c3dd40ab815605ac0ca52c182a604da822d2c1208a1fc28a1c69d0ac6450a3d4c7a9063d457e34e915ea5831b0c2918fb6a3370b14377816326de4b048cd508f8c46197a7c0cf8106c90e2e1c5908f1f033e0438050858c7a4212279c56309e54e0e089807b03ed4e0633e85f50a754dfe3cc82e6a6fb10e42d6529584763d5a8a1d29522854dee33b8fe8a6f3187c356924ca6ef03c409d5375853e08cc82a50858c3a4212827c15b209d45161259144a337466c1b6437984aa0de29b9c79505d10de61cf816d06f14a96378824508c64a92824c69d20914dc61dc82c50de213540b1936f0a6a3cbe2f585e51e5e21229b7c3b9058a058c94b47798c2a1de29b6cff52029191e36b8646a6d7207c17651a9858609140ee836b23520bb29a4c39f2691496e1618387228e077492d515f8826457c43653698c3e430a9b3c6b10e0d4d9630f8708a6c702cc15453619e5a20629afc6b1074a1c1a842c5c10cbd410e32186f70c42421241dc38b1076410a434c1630a7e3c3c3d988370e7221a438085db25094d7630e8588a6b7188c13f5359841e3f229abc62305014b462b292d0a6ab16cc86450b39e5a42ca9a9c193033202340c252f18b5e4bc427e535182f23cfa938c24b24e14d3e302847908f646f4017534d8c3e1c0a41dcf8110754d2e16290e509a64c1e99387f086b31eb49838358a6931c1c33e867f02f20dec9a3c6050a754d1601e803b06194d0e7969146a4eb054c93a5033a06640b2926c63d249944de3149136a49b17049268588a5c70ebc97153418c264a54856533f8c26104c232933d9036202c99dcf8309094c9e37887ad264d4ce636b8fe69e971bdc3218f4a9e573cac79853378c2a457299ac7af21bd3eb63218faca66705a407c525f8c86497a998c56508ce4b42997c56325c14cb631590c2a657091441751ef82f23c1a1e6c3cd23dd4ca63d686f107020b0c1d79327a60e1dd28a7c3af229d4c961d78364a64705b486e5321875e0da2842c46f209e3f1c27584ed210a181a98fc2cb072e413298ecdf51cc2068c75a531b8566092c7d4482f88ce058c1d7885683cf0e84165824f245220bc0f39254a633116c214531782c640b298ac3ad24c54c4e1cf921ca09b0f1c82651518d864542988c2c9021a0d4c18452b38c8a169a929c24507060ebc929526b89aa49aa81dc03f007a164212dc56b04b5139e1e3927684b740ec16584e704b64acc0ba81e909d13c7e26a8f1ea3bf18e421691de8a2f134c28b41819f92083c0c0530f82f242a2860c5c122553c9e2b290c08b173c9c2c552c38b662ed289bc1f1226e4b0c855530d82aa3efa985c5430a7e2e92262c4c509354bee16286a325f54c2607d81908c8f191c2d353078bce19c41b252fb89a64bea942c53f250941661659058a60b19f429d53039d6a0dc4755522588264892866c6cd21994c061e28378a5ff118c41952fd8f12080a97dc6cd10a94be61a282e8a5ef16bc8954f399e5a3e9c1c2853f1e714bd6026804f0b594bce2d792f1881616328b5c4d522d54bbe2328488a5db0e6c57552eb872e2baa7ebcfd703911d2e04380cf0e954ba6019803709fd4b9e0b1929e9c3b159470e52e58f161cd2937c2d324dd4b8e0b1902d10d6437a3cec7eb0f39421612b9084a5c31bc41628ff90d9a3cba96fc3c921a54b760948158a5b713e475f52d9875a423286cd15521b14b5e1a9810d259d16760fe859c8f7713f43f587baa5ab186c1c0869d03ba104c7ff881f0b014b4e2b2863910654b4631c8f90a1b314f486c52cf825a0562966c2450702098c8048ffea59717ac1b551438826450a964c3811ffd4b1e1098338a58b1b5c109833c8ba744ac2e98f04a587102c07d84fea5831ebc29985e5108d4afe69c8f2ea4d74a5c8164e1d8d96211a264c0af1c3a1322166c2cd24d54af632286cf0b514a5e3788809101e211c41b85e706d940b629e92969c3f058c42b482b885a20ac4264e1d874204348164e1b9c3a386c70f516b88ce14ca264c62f0bfa45ac8de81eb099149ae126926aa57744340ca52b9a502061295bc18501da0662929c4d502c614f423292531e1d4ace89b92b30b15145e3608516898b131421252b5a0f24254959c45d08414ac60158184a55f03d40c252ad93720e0c4bf50ab8d6a42aa7a4c6211e914a4e29e9292a18f1b0c86352aba3f61632727c6d51fcd378e6f181a31c9d4aa606d80b0a54f148c61252a58c3620ca951c0ef24310ffe1ff847c9c3b387c27b84fb1de1386e70d84f51c3940b60578198872b0e5481652a1833a394a94fc4d508ce14d294ec07700ea0d72539ca73158a0d1458d4a73869229ca627c25506f1310e62c8c430b66313a94dc5b918a5126624884990c0d436e1e390daa5331e8c18f52938d4e104c949929789aa4a5a819c80b1fca3e0c819529788ca14ca94ac77b10314a4e8ad8580a5230ffc213528f84760d72910d22106f54a360cc80db2041396e6f78eab0346396a90ec3bf24394a2e1ff8420a5130f1493b5287a50e2b1c1a28b1c8873013c21c802ea1a71b5c8694d3d9a7a34e43bd4e1f9dee387c27c8ef2a50f0d3c1a48a74a50b1354299528381be)) (q (ReplayFast.packedGroup 6 0x10d610f84349a6313cc3908c0b09ba0d84188925b27262b241ab83811a620ea4771855507a134c61c0864312d6259c31182b30cbe27946088c4b0b8e4e7c0878fba9823188c32182b30cbe16bc22f824b08fe15cc5c881d704fe06342848507230e19e48f0925e97230e047ff881f272d27961598ed2903b13cc390881d0c3e1f648618aa1075a493c7b889e51481207627987210c52290c7d18f71074a20743958b908c531cac60241f18c520e84088907903e20a0c855841b01520b3a5c8c72115864c5452f4b038c2a43240ee8ffa95f719bc8db4aa38c42197a521c3a713ff18b478549e5a4c62fda4e0c4dd207d025e04b83fe906b25c492d89c109aa14f479b87bb103b1cac62244f38e4e20d440e84f30aa6153460883490ab627a49cc83b909a61b0c162831f0f4e1fdc84e498d8e56307a41ac72109e6207461c869d0d860d841888349075a26341ab854f07a228146988834931b1c84279925b131a207461c83ad06921b0c162914514ca3fe43d787a5063e153c502811d12ed278e76b83f51d41263627987211896158c40e8c39075a0d2434e86c30a9e281441ac83512ef15246124835858a1bc4269811d276513ce40e924f26be20d47b8855b0aa615344f2861f269a1c2433b837f1fd20eac27989772696290a4bbc9e3131a4b544bb44f389e626fc9a58b90906b1c844ff861f21860d24188835709e61a741b08f71249e1c247ed837f1546153c1e88afb077234c42a4883509a6306452592d5155120d61dc87210d860b143789327108e1e8c3d7831f106a04741228a4a95f71c84983899495472ac461692d514a527fe390935f27463dc492789710a9e1cac4ff49718e5630ca3ddc69d0f7520765518b0312e2135434e86c3058a1bc42a9926b0a7a450c95f89e10692148c40d88090fe6207479386e913f216bc57d52bf8ab62c0a935c4f30d3a1b0c9b8855b138925c630f90c309e61a743618f71269a496433b8fe90ab60eac9b889710a7a4cfc40d8979130f203c41b8ff892e325c44c34b0389e61a7439086c3058a4afc1dc816324d62c0c5df52bf95461354279869d0e421b0c16286f1160628145df8349075a155440d8c251012148c3d287f3103a3c9c18e85150dd24e1462b514587424512581c4d509e61a7436182c50de20c449af8f71249e0d5c7ed853d257e1eee2b187bb0826184c58152bf8e421b0c16286f114b20d2495f8ff89fb71c845478bad262a28c2551c69d0d864dc455149c18e562ee24b8c97126fe2702551caa31fb6156c9974fdb9ee2493c7ed855b27513f6e9af855b27712a8e26a872124b64d7c9d18f71249e1bc416286c30e4213cc7ed83870d3a2a8a927c62d249d4e8e3958ac289e71c9c2794aaf89aa14fc8a144f3898e4eac55793b51e423dc41d393a7155e13cc16c854d13cb27941dc872b2745279639589e4a757131c9d3932f274e13cc34e86c31ee23c841d3937127531cac4f7931512f54ace36792b2a74f156c557c7270e424ea47908f71074e1cac2798aaf098e27fa983c72113ea4c544c049ff8e4227fc6228a5f0772498a557caaf09e61c842a78c391ee23c841d68c2d074e4dfc5294aaf8e424ea42638aaea4b71cac62e4aaf89aa13cc34e87210d860b147908f7106fe0e9c551c3ad0bae1cac622925b14bd262e404880f108e20dc2f3836a89e71c9c27993ab260e1a7436182c50a9a154c4c58aaf131a2a8c7908349075a134c08e837f264e4a624c5c4c727564c1c34e86c326e24ee2279d30706220d5c9d5898b0d3a1c8436182c50de20d84564899507a23c847b883b906921cac69883a715722b0c50886151ff21ec43d78fe50f4a211c279831d09a616bc2d981fd274e2aa29d5d30713161c849d5853f0a9e156c55853ab8ab64c1c34e87210d860b143788ac91e423dc41d38ab91422158c7fc87af0a9e211c26a8ab0a60f4c1c9d5534b87721a74361934aa7571c9c99693ab098e1cac997854d18614cbe34e86c30e5614ac9d753078e4e156c9d5498b8e4e131c99793ad1316134c34e86c3058a4edc790837f27720ee4983909ca7731cac4c753b78e562b02997c55b275a262c269869d0e424cbc9d8c72715914cbe7908f71074e2ae49978a10a75b1c9c9d6898b098e4ec499693b58a9a1cac61853b38cea0c7a9d8c4d30d3a1b0c8a184c7265a156c39589fca75b1c9c9d5d32d2755262e9d693b10e422aa434e86c30a9a156c551937113154ec62a987210e56131c56153af93fa4dc461853ada65a4eb4393872b098e307a1c5c61907154eb699685530e4e4eae39093a98e56131c62e4afb8d9e2bec959503b8c4a40ea9d3ce4f15791cee39d8364a74b17d438253879d66068c6f94735902a1cd28a1c3b923353f6e52f8a59228628c2606c62324be092c7fb82b31fb6197c9c391289487187c8618f7124b2154c5518a4324c630329d1cc29149e4dfc5555145856645129d0c38105cd460e1fe8422a18b1eb47c690c4a14b188c32191828c8319048524845828a21129cfc6b30a1143168628534a5ff185c97f539d8bf6126a9bfc69b058a0d1c0ee9147070e4dfc3d7460f8de209143078832a73740747cd5047a08e1c4a795cf2b27154e664f4811d18214e5e34d86130af94e56125864305660a829c9c4dd210d4e4641b88770f661ce426b87130bc214d29c7c6430545) (ReplayFast.packedGroup 6 0x154c85b8c2116363d2e36693709e931ac4419854d18bd2fe6358883318be19dc7894af189aa104c29e84fe906720cc2638b6c90671ac45b486b7180e2bc45dd8bf91e9228044198bd31822152c61a48338c261bb42b1863b08c63e44419881910e621b485087130b5e2c6c362912b18a53d263588bbb16d21adc6038c110a9e30d2336c6ed0c76118c41987b110e619b41b24bf98d622fe41d88b7697f31ac435b8b6917f23d249878c349e93301c6088bba9a730e5c9444c1188ca14f4309841326792fe612a8b6d0c861ac435b8c070cf619e49168f4917a630d431d846709aa3042578c6b10d6e301c12185e30bd62bc461a84d517f229841228b7718230e5c8749059243a0eac0ad8b1b0a6a1b249254bf987422db435882b30c461adc6038af1186a17741218b6904fa0a040eb809f17de3ea45dd4bef882643647ed4af18d622fbc5bb83970d622fbc5bb867f04862bc25f7c5eb0bba090c35886b7180e2db45b4867b0cf2091453086231e96497c1598bbb08262fbc894828103ae027c81f88210fb6121a5f7c6b1048a0e845304b6d96da1c745b686b10e4631625b6cb6d17de30443948bce97df2fbc33b8bf91ece3c4c5b84bf996d22db430886971a722fe429f90050e72219c809c3850e012fe65f78bf91ecf1ca45b64d399a722db25fdc5b110992c4e37882c5023a1b34589482b8d9620aa5b6c6b117f630d43588b6d14022fbc35886b7180e1a5c33b8f13216e2ddc58d93710d9a154c6104f2781be133a69cc6b70e523002608c55717dd2fee2a68bee97f315346174bef8d622fba5fac54310da3f8c3804b6d8d622db45f7cc5b0e52317a2e9c5d309912db633b83ce96d32da435a8b6d17de30ac38e854d18912fbe35a8b6d16d22fbc5f8c71d18912fbe5b486b70d6a2db45f9853f09aa1a5c33b872918823fa41d585530ab6305c4f883cb1e262c345b186cd2335079e31781e6899319fc33b92c683cf13240f34b6f89e62d4a5b6c72716d12dae3108fac96d31ad43588b6918962dac85b8b0e96d71ac435a86b717ea311c5b48c4b0cee13cc7898b6496d31ad43588721188d2d7e5f88c010b662fe25aacbef17f52d269b78534967716dc2d88c46964b2db47b88b5f1a722cec6088b6916d61c845b7854d0aa62d545a48f43098e2c92792c81b22b63f6a771c349063d3b6691b92ae9d47043c2834d399a722db269ec45f23e534e61538b6918231cac5b54b6d96da1c9c5b549ff810a02e24f2c0cf240d25de5028727140523961cd89c0873b0e744ff47f98816141a3ddd3b10b222a8415393a28f530e7c7d145918f761ea42c88251073e2a1a3ddc7a90b220944395837f0d3a0e7c1d38b7514523dc45b381dd220e1e6c2638fe51fb62caa3d4c7270b220c441ab825115920b0492d87bb1872152461283490d86153c4728a050ff20ecc08e87a891cb1524612854f21ca28123ddcb7b073629941bf883506921eec3708ffd189618742638bbf0a7a186c69c88e48f771eec428c4c7177d1eee37782c10d3a0d24361853d0f7634f469c8c4b0fca2144844861d09fa1ba40eb92f291cb119437782c10d3a0d24361915121121e543ea87e510a2075c174884b25e21ba2425c4f9090920d626a84d312ee30e22c8c8350e4e2b24160896b12ce09445bd925b06220d5c1a486c315d630e480984d5098e2efc29e87bb189618742c889e505660fac1f68e928b23259c1288b7b12d62bac61c8bbf0a7a119426a90130d3a0d243618a65071a186c6969089218e075c3eb8809205a056c81c867f0b22102c2424835906a1c2430f93a2906b239416082510d8620d438485f70c3e212c5d2c72b16e920d641a87090c3e25c241ac47f0dde1bec384861f1069239634e82510d8630447908f37165623844728bad15d6493c2b18ba514621bbc26a8d31871a458a608c251150e3e84547439987324d9a5c8d1ef1095270612a816d26012076310927d0d223d9c7d646df84aa41ca2ebc4d71e61000e42280030e85162e30e90850b82162a221c62320f1094639082c50de20d8436183110e4e0eb41a4825108860d5c864881d12ce2b2453283a907021a7c9bf91471dc634b462587af07a2211c359879917220ba47698c2501f62704946444384a20d241d687270e420b1427986c305b2110c35b862924b629949c983831ff230943d887af0f261c443d2831f063a04745028b9109862f5c0fe8c250bae1a6c36f8c4b0c3a213462b85c10b122b8492345d7848a1bc442385d71e4e158c62b877f18963c948424b9189ae153c61c4629874a3e8a221d35f1815094627987210c52188c18890ab06ae0d2439386430566197c22f90c914862b2426184c7177e34c41288c4b210a110a128ca430702279439386230c860acc2638bbf0cbe117c2d7824b0ae62e440eb827f031a141c1288c10888730945eb8c57088610b476c83f51d45432639084f3103a302a314c72b0e4e31745218628a1571c9c39084f30746496c6058623074625ac4b390798742092c1598281203e02a47ce908684a3138421141f18742044483c81f12156106c12850ad9f0648aa3bfc2190efd427630a9354a0831bbc9984fad8df23eb281fc6a721593d2637b8f489fff1acc8204ffb8d8e4e2a7edc6a721c521b6353886c9daf1854864484b873e05e41bd867f274a212a1a1c3432205)))) (q (q (ReplayFast.packedGroup 6 0x1f243dc87fb0eae14a4887853d091102ee225800b07f202ec24287570a7a1ffc2944c5b929630bc23284bd176d203662d8f6716e23dd460e90b7162a426c4a689fb216e2c5408e83c7129630bc26b90e7100a155c0ad8c4d179e119c216880d0a693dd62a98c5a9ecf316c7b390b716293d9e4a689fb075e252c617816318b60b142a98557183a426c5e784d7023a119c862876d0f4614d40d8831f101e0f9441b908c929b25347b34f458d8e4e424a6cf6d129a2dc47ba838107063d127bac94d16e20ec47ba935f249e2afc8a38a5c9eeb1ebc3cc87b10f2625345b8935f1ee2493c55f8c4114ba0b0c354824503ba401c80a494d929a3d9e2ad8c5a929b3db41bcc3c506f1252e7b38c590a9a316c2a58bcf0a9230742a789fb129a252c5c88b7107764d7c55f8b07249e29727b6c71d18b13d9e2a6871d18b53d1652e83a3157d3cfe7cc8fc89e37119c2eb8fb509490db626b9391218a0db443785e30e25110622b84409da30b0c3528f8096d316bc42648518d9621425a4c6c50e252c4e1f9831e960f451c57acf1b1ff5215626a8f6c8ce317b49c546618cde1984334867110a92b962b6856b0b9d26c630b854125dd1de64328fe51dad174630986a10b1f1504380443d8ac61bc41228778880716b42d484030879116620d86b303e645b42c785f50c3a174422c840886b708fc1ad49af847207d212cc2d504b20df24cec46d16d5266e6f281a31ca125a620d850c90a318e47ba453188ce14c2425c08d005d1ade1dd87128d6302f401e803b0615176605e8071007a00ec037927e897f26bc279899a83cf376c0d78e4482bf18e42ec40bd897e079c39380bd0cee3c4c0f380bd1096057c35b84d30a462da42b186b10d2e153442889e916b62c4c58348518e561f6c7b38851098e2b92428c4f3098e2ca2425c55b01791ade25f815f017a079c35886770aa61c9c35b4833936213cc4ce46b58d6a2bfa3edcb1709e62dca35bcaff1e261ad62798b4e897f42dc05e43038b6621320afd01302bd0bee26b81630a6905760ae853482bf02f42a686b10d6e19dc05e815f079e079c34b8303178a0bec3618beb08ce2d044ec81630aa62f7c8808b488607155c05e42fba16e2bd20afd31f01790576407876f036502f635b88330d6202f4097d27b181502f60f3872710661ac405e8bd7025e152c61c412f90661ac43ed8a05025e2da40af8bbf10da20647d3902d262e212c0ae415f8d6220cc05e8bd703ce12fc92d415d82b6058c82c8b7a817b1ac4419900118ba2da40f380bd18723d9c42840bd8d6220cc8008c5d098e1ac4419900118ba1f6c09781e716d21ad433d8679177e184c436841308c620644108f3f16f613cc3218b1f017a090c1228a6524be0acc85284cb203a0a8c10582130b9d02f63588833163e1bc4796849d140a259c4b586b50d6e19fc33b92d118ae3c148ba815d06fe0bec1819321258a49bc0ad80bd09c9057658f8c571e0a10ac1098a0512ca25a40ae8a65056640cc8868f4482bb0ebc1c1907506ca3b440af815d0ce60b1c1fd92e5040d40ce31190bca0031cac0f3484b84aa2dea3edc1e70e4e153c097883316d21ac434b8c3909aa40cc5df861310da119429e882120021f6c3f5884b15e140ce263883303ce1ac4809925a825f079c393812e906b1b04833412f96d220cc35881e70b7231742638bbf0d6e19dc2d785b318ae3f9c605867d025e2da435b88330d62302c2638bbf0c26130c5eb92250fae1f9c40981e722be1adc41986b1106a302a097c53d18722db45bd84f304262c7a05ed12b0b863c1422c82130c7a04b4097808126fa0adc05e82570545404e39381e69fd3099406882629f53084c9ca4f6790363c7c40586e11fca21b279fc67d16db05e49a3905890671c840f3438b8e3e300a0f3c8330e3a3d9c1c5895f12c62de40f392eb186d079e7b3838b16f2258c4af86b718122da4419861116da1a5c29f8fa90e020dfc1c88a630c46093c79f81e702b62ef423290329f5321747d3838b16da20cc35b8c09200a130c5ea4f6787162da4419861116da1adc34b83851ece3ea46048c370a7e1c0443288631f061f9c26a84c7177a11942098af1109613f27d4c71d10653d9e419871d16da0e2c7b38f6b898e2ef27b3c6b707163024419838516d2184434b854308261c044328f831ece17ac2424f678d2e2da435b838b181220cc308838517ea150c380886510ba3cb42d786eb0ac63dac58e912b18aa152c5ea863925fd213e29f854117150e2e34b86b716d22db4419855b0a9a155c1c5884e97f3401429f8f62909f18444eb89cb13ce401429f880b0e723f94433870106fe0e44938897c871719dc7898b6d0a9a20cc5b486b70d2e213c5ac838b14a20e845fc438b97d2131c5d08543071642dc5824bf997d249c4409886317f23d262638ba097f318442a19012909f42dc5b686771fd20eac2ab855316d220cc30886b70d2e2fe42338f4917ba2d34802853f02c6202c4278f3d1fca29241bf92709e931a5c35b8b6d0aa619dc2ab8bf908ce3fa41d584d71e922cfc5798163058a1b3494b85349e931a5c35b8b6d0aa6155c5fc8b6910661844802853f10161ce47f288670e020dfc93890f097f32f0c5e38b2f1e962bb2419c6b11066317c33b8bf9079e28025fcc6b11066317c35b8c070d2e2fe45bb8f49186a) (q (ReplayFast.packedGroup 6 0x49ea3dcc5f90bfe1a442f88a87115e48a45084283898a09fe11f87b884c315c42b584c511c209fc1a8826103ea0bdc8198b7084c31314470827f06a20b741418c5b21fe1ee41304cfd8e4e2ef2649c385072228a2130cc7f1a1a354c1308a65070a28a262dc8e104fe324c62d4cfb88ba173a649c68f210e116c90d4c5b8d1e238413f9091098a0d4c1a882dd16e21ee46598d6f1aca13e44858c018bc63eea141c8e104fe18042f883a105052fd63088bf484ff131416e8b710c0217c48c591ab04fe0ea460090ed1aa523865b886830d220efc86e8e7911c2489c493cff7113523863418691077e39e486e84c516e218042b590a702f2489c263918b115a259c49b892711c207748054c4d98d6339412f8ce0913b0a0c44e889b244d13162629186901b32d464281a319a51316262880d19ce0f9c675480d87da2032262cb71056613148e386910cf631341d486b106160624084818d14ba409a626c37f238e0b745b8868f0c0215ac33d83bf21ba429c0c49227098e00fc4b388ad126e238428686a50c222fd44834c018ad629945648b7b070630046814c1ba1da29941c18b7a9297489c1bd49478446089c67e44c596e215ac2b884c5046a0acc0fa480d87e634ba1f2cc87191e0f9464944c596e2316c11c87b889131254211442799f615e468b42dd8ad6363c2b5856d05ba1dbc62a42dd89123a34620856d128e471c5b886910cf60b7460d826f046a0c240a98fba85bb0b742b68c4d09121a442b5867b084e0c1c681838f0e1d109e16e8c4d09123a342b68947238e2dc42ff86910ad617c42b7867b084e0acc1d4830b0222063462c84c51a162c549854427891215b44a391c7244e437216ec4890b66471c348867b03ae0b744a5856d128e17e42ff86910ad617c438781dd2452298a16ec57903ae31342448e8d0b6615b46208947238e2dc42ff86910ad617c42b7867b16f20e1416e82b307520c2c0c68111162a3164262930b084e358a16ec1d70ada251c30086910ad617c433d83071a5e1c3c0ee82dd14c603ac40682829d1b16bc5b88c5b8bf217c432f4947928e16cc4af4949a5862ef2244c5af16e217e42f8865f047631345b886830d1e15ac2b6856f1d1a25243b7848918aa130c7dd84cb098e10fc5ea835302aa108c5de8c5b0a4249ec8c08c229d1b15ac6c7c56d0ede31224a4c9490b66258a62dc68f0cf63efc0ab850898b32ffc2d98c08989b15ac2b68c4b18ae16cc62f4c418d061a4419d828b221530be8d38ce0983b06f4813427f856609fa600cc4b03ba299258ac5710ade2c525e7c5f122f92ede161838905cd2dc62f8867b0e0617b258ad1791f8d2afe0c4810b031a409a52ec6830d220a44146833887d30fa46758ce707c63392137c56b0ae209bc4fdc23503e9253619882a492970e5c183473b83ba297a1ecc24505860fbc1ec873b2029212616186a9048a077480a900905cd203e0039256901b02a47c247ff81de47222eac56b0ba91ee622f8ae48edf1dbc3938c568edf16cc3938c4a8e1f2b1c55c85b315791bf63948c048c8b17dc2fe865e8bdb17b492d8c5e8bdb1ca485745e38912259a2f0cc05181216e45fb438b8716301a2efc6432031175626e86b31e5114d67468e9b04be363a1e0c16d07811226393895e877b1c8438e895886ab0be41aa439d8c8a1b3c97a43998e4e02ea1b6c317040506ce075909682bb07f49b140bb817605745b840bb891231649af8abf101a25344fd83b7129630bc0d98c0109aa058c16190df0f6620dc39c85350bd6176c05d41b3901a25344fd894b185e06cc55f836d16e2058c1dd9393183a1b1c9c8902f20ea0e1452e8a4318b10db60d98abf09120e6462c41b3836620344a689fb02ba2dc41dd82c306da31645218a5d048a451c41b80bb0c121f621b6c2c3101a25344fd83bb129630bc1c4908b205e1ecc41b86fd0e7202ec2f185eb0f6a19ac29a40bb90ee20344a689fb077602ec58a894b185e0e74389836d271618dc60e8bcf1f4a31321cec0bb162a20344a58c2f0e1e1b1436385ed189a30742338fa5179d057605d8b15243a057440641b3929630bc4a689fb101a058c5b8815d129a27ec4a58c2f02c62dc40ad80bb162a0b44406837b0bee3c2c7b640bb929630bc4a689fb101a0ef436480bb179e4284233887110de1e947c681b316e217541ce8c1d09ae047429a815b2152433c55f45d583662dc4406894d13f602ec5e790a110de3e3431d86c9077a252c6179005253e411c62c815b176e18ac1cf922320710e760d98b71101a25344fd80bb179e42844398fe5180213742448c590d5e14141ce840b14ba175455f839f1e163cdc3048c410d523c622eac48918b206cc1cc8b7089131c7440641b3901a25344fd80bb179e428443787ad1f1a18ec36483bd129630bc0b182c525ce1ed41b68849180230741228a5d2726290c55f838918b102ee05d8551183905761cf8f6c81772034364894d13f60ef44a58c2f0dde135c08e80bb02b6058c5b8825520b22afc1608345063e1e8c3d288710e261c742ef8c590eea0e7c34b8706817725344fd811d129630bc26b880d077a02ec0d9815d0ede178479a40bb929a27ec08e894b185e135c24e880d0d920ef462d85351016202440787391f061fcc3b788751f6e146478e8713029e032c2ea8637097a2edc22580bb0862) (ReplayFast.packedGroup 6 0x111c01985f90c02051c1aa87411f721d5c3b389ff19260bdc1544123872a04f462d8d6505fe003c3ad80490246024c683822519de051c08080e101c63e14664806f036a0d54099828d0622259c68b413d827a0e560678cee827b0bfc0078fcf027a0284042923d192d04f616c918b1a0e316c6b28225088e00cc12e81dd1e32193c1ca813d1ac20d5437085be872b0b647df42ff99de335c17f8c7901ca003c3ad8fcf028e46ec1ca810104ba351416c835721ba2f3c1d44447808a300421f8d16872b0394007875b02020b64171918b1a0d0bfe66b80e5001e1d6c677814702020b648c58d0705c6351417f8d2906ae2f3c47042ff87ea33ba17bc19b129a067c66492a319ad07fe17181008247012411d800f1f9e15ac2b8803d231607d413882d904ba31e468f91ad027e335c3ff8cc8801f17e43008763001e10fc195832719260c446648d5517620bfc152400f83fe0e546648d170f0e1f2c091845708be35846af8d650a261f4c2cc800f0865048e68b81ff199204fc6638033008a1d8c1ca873d01c61a0c34886890ada19ec6b091a12052357c09191d3063235544a682f71a510e562b6856f088e09fc6b2844d233e357a17fc1ab194d07fe17f81ff1a510bfe17b8d1704360114019856b0ada33bc0a3873d088e0bfa17bc0d319dd07fe11d815506ba345c65181ff028e33ba0ffc3291aaa0c443c380330ad615c4663827f1aca0d5464681ff0396341c01e918b046e07d417b83951a8a33fc64b80cd019233ea67fc04b0ada15bc3ff8cd706c62c942cc8d5f097614742224cfb98f209c46944cc78432086c6838d2904de2f8217fc35505fe3592651c3110ec633245d88cc71946325a663ccef033a329e91e8cd6929b2534651c1a319dd324e11d856d0ae20854145832b051a0c446aa8cc9192e06bc5d84c8d808a087c39e4c01808a010c68b832b19912f866a283ed19dd259e0228d071a56072c82d494d8522325a44ec04b204d1eee0b58f848d6317e4300894d0d611ee606580d319191dbe01d8be085bb16cc2d880ba84c322740ce819f1905027604e83db013a0b741f08ce6813b0274130876f179e2c7a3b7c261013a1c9c58e409d8f762f3c3dc85ed013a09bc16e86910cf60acc15a83a90616043432e876f12c630023ddcbcf0f7217b404e826f05ba15ac4b38c930ede0acc5318ca30f751dbe16e856b0ada1dbc1a48d3e9927312c3938c4892cf1ee45e7865d0bd923462b68571045e08520bec17d009a17e430083c51f9605f23ddc3970f762b1a0bec69102f9227665b81a9190d226e01d85710ade024c076802e8f730b748c346b18ada15c41198214813b027416e8d2f07e633aa04ec2dd0ad617c404e86b1003a019c80788af194e044c785896b07260e2444e88d08d63027435890770f7222b4508838312962a1a3dcc38d0702226c4a58a288d631ac44b38ac90702252c5bd46b1871e0e441c288ad0f710fa665d8cd10b32332a04ec2610ada19ec16e8691060e3d042fc86010ad615c404e8069009207d41519077056617b204ec2dd0d2219ec184860119fe0dec04e8385192633ec81982818e522dd204ec6910c0233fc1bd867b05ba0c1c04e8b7b20ee0a0c1f4409d99fe19ec2f883830e0a0b7434886b10cf645047c282610ada0c1c7a083090bfe18042f88a650152409c140809d052206cc6998d15062e331a67fc2dd0d221ac433d830901da3e14130856d060e3d0404982610bf218049138e7899470d140ee8cfe93f71c9460442dd93f609842b5856f05ba328c2f684c71e6a01f42114cab8aaa06ca651c2dd1ea609848994427884e33c25b8c44d089635ba213cce30b3233e21aac45108a6358216ec2dd04c22dc4213815706a92dc65b889fb0bf217c46c74be1957e3d8221fc56d0ae245ca213c2610be20d5c861856d04c215c44fd85f116e217e432f823b042a0b74137913317c215ac2b78cab0ede312462a84c31946109c2cc843f1abd32ae5f0868f0cf6142c7b34ca38af2342427c8ca285bb2f845b889fb04c217e4347856b0be215b433d865f0e0a131c16e928f02ae142c7b3876f1892104c67783ed19553d9e2b5856d18b22fda79ac5f90be24a3c32f417d82fa49f278ecaf704a230225f0c9fb0be22dc42fc865f047609848998d650d1e15b42b7867b1ade0d74261815702aa10fc659850b19a246846b584f90a262f8278cc23b25053a6e8cb8ca0985f30bc67c4e8d87d60fb4672417d82f605f47c24e7982d60f44154489d8c021a442f8837b030e2272655cd4b1a8a13e46554bf58d4e2fd2686c6fd18151cee622873b1585252e30086911295316e2b5856d08be46e24fdc56d0ad608fc13091310b9d143676b9361228d13162fc85f10cbe09fc8c3423d847a2b9216ec56b0ada25245d642838ad615c44fd4261979e0a0c286896b04c2131416e8b710bf215ac2f885710cbe08ec1388c0106a6055c56488e121dd143613084c505ba2dc4286856b0ada343411f91ab0b9e316c87f806b19f6352c6a287270222302427a8d4e9a1b17e42f88d0d1b1f08ec32f4d0d82ae180434890ff06be354c1c28cfb11a2061c1bd4cfb80721804348917f06f6324c05481091f091436286845b0a1a1a3c33d85092435316e2b5856d047e33ea470c275031643741d4450d85060b746b28cb30d1e19ec2868d7109f6))) (q (q (ReplayFast.packedGroup 6 0x116c0da921b0a12043c085811b009602ac39e805f018e034c067808118c631c411d8a5c80bf003c01f81b50d1e19ec22d921b0a12043c085811b0e7a0c44055856f0ae2012c01780830ad6108c23f81510ada05a402f814f0d62326c63e82fd065612240518d091a3643ec3a681cb25f905a6007803f036a1a3c33d845b24361424087810b02361cf4055856f0ae2012c01780830ad6108c23f908709e20f9418082f702d2327c64d8c6324ea114c05185110ca21492180c56f001e00fc025856b08b6108c23f868f0cf6486c28481b502a21a0c2fc86010d2215b481380d9091202043db821706020cfc19c823b05410c062b5819b0e860c3c1809207008e33643a58c7a8e871a0c348833905fa0c043a792068e7b012c8e28133037e409a1f2c04b001e116c90d810b021e06d401f83e5238a307409943e58096003c22d921b021606d401f832907ca409c148918687cb0bdc0c483e48157003c22d921b0d1e19ec284810b0ade15c401f811b009600bc041856b084611fc087908709e206d40a8856d01661dbc81391c3015647140fc92750a221d0c39e87bb0f6d1cf618080cb00821cf4909874d0e921d043a9814f0d624a8c6ac81a701711d0e02585f9042e3fcc040833101be41b239ec30118fe31f4636814f0e85046e007845b24361a3c33d85090216043c843856b0ade108c0da803f0c0215c439e80b3023607e48078abf2211046e0a880cb0ada003c22d91a102361edc3bb91a3243613c40da83010ec631fc63e8c6718f631b42898743844a1d0a3b1c00f036a0c040a880cb0ad615bc22d842308fe00fc2fc856d0ae20214909874d0e921d043a982171fe6013410a802f010202e406f906d0346251c1938cc08e7b15b4007845b2342046c90d868f0cf61424085810f210e13c40da81510ad615c439e82f703121d8c8e181f88e7b054400781b508b6486c278868f0cf614242b691a102361edc470803f0ad61cf43b1900f204d1cf60a880cf006215b4007845b2342046c8d1856b0ade108c23f81b5007e15c402480d9005e020404182170e7923866318c7d18ce31ec17b851318d207de0ce81f6908b034c0678c708e7b1ddc39e47b796e2359c2298d6a8eef053c0a08ccc8e7b3ee439e87771f9e07240518c67033a31a23b1c3012346327c64d8c8918c6320c64c8453029e089406787518a261d0a3a7c047008a34621aac3551ad11ac60a7814d1a6d0c0601a803118d90a0e0cf8fd7239907fe6b791cb1ad507de074884482d733b4670828d19c6072c0708ca10d1e1a4465b80f90632062c89d8ceb0eb207fa0a8c16b001e1a3c2b5856f0cf6321c22d81b52436108c63584f108fe054467c81f705060974679850905ee0bf46698ce7010e0c0490546518e9e2002141ccf90bf215ac2f8857103ea0a0c11b8ce50cbe339c32886b083ef33840a88cf90ad615bc22d842308fe486c27881b518d60364024803f0d1e15b433d8cf30a121b8417b8cd3097a131c0438f5f0176421c087865103ee0204672822f0476109c6738c3b24160774180d12f0ff905460da8c6b006215ac2b7845b084611fc90d84f119ea0364024868f0ada19ec11e8ce501a21d8c679850905ee334c8d6874d0ea21edc8eb8ceb09663d7c678804706023384110815119ce227611f8f5686030c048cc47638ad615c412e89af18991ac637180ba891312c47af42df8e4602ea0fbc56d05be447a0b5c00f0ec615b424e8f5f19e215ac2b7845b084611fc0da8c6b24261d3490d868f0cf614240da8c6b019200c422d921b007e15ac2b8811119e6112c0b58cb72482085c0fb8ce115ca089467c416b8222042c087878918d6032401880b30ad615c40258abf1f0a409c8e1816b238a07e4244831119c233e411e86b119ca338c11092108f7712f47af416982d21eea3b1c763001d226e347867b0a11054622581508ec715ac2b7845b036a108c635847f010a032405192310e9110fe195843e891311343c480410d1e19ec91c850919ce0bf46708225248232dc0d983110656480c67143559ada144c66741018d1e1a0c2908d69020235b20dac56b0ade116c2444123809603bc09141019ae2333c37085131575003e0078cad020206345f04101913633bc0078cad007631e406781b5199203ac44e800f195a226c33d868f0a0a33bc63c80cf036a33247b085ff0be2126c66b853b218604046b1860106a906d644d8cd719de35840da91f486ab3d840df90590ec504066778c79019e226c0ca8cd71ac2053c33d868f0a0a003c656856f03360d540d08cc91aaa446c0a980eb1ec204cc90c83311abe0c041888d351a2e112c0808966913733bc0078cad03120fb46a247638ec61d9c4ec884b8a8227423b3c53d0a8627a23b1c763137e14fc4dd476397462ca40b189c4836b144428981b4888f1a0c347804b009e1482220c04921450e565928b4d085a2cba1aac00f195a06740d18cd705ee325a17fc0eb1f090bde024889a836b357c09ec56d0ade1102091c5710ade00e4425400f99de003c1f98d34820315ac2b682170456089c6b28d290cba117c2e640a18c264562007c00f19de0fd4694400f85fe003c3ad856b0ae2028463c8039011a09c40c58d071a8a0b8c6778147020203840718f8500963322050ccef072a003c7e78123192e0214050825d0506341c62d8d65044a) (ReplayFast.packedGroup 6 0x130633b867f067612d6145833c80db11fc0368073099d1226390801288af0ef4009445584aa43741688fa504261b5c326850e802710fc00944418ac63f6221fc03b007e141a217c61720950f0e1e188ab068a22f21e1c349069e227a01cce711baa38fa00bceb925b6384a009c013002e02f44af85e30e564d344a9401780720dfc00b8013119e257c456834f0bc61cac1a18953126e249c93183df109100e601d8039033104de1a78e1a8027005c09b80150026156c2a68184826f005c1e188c3216e22d416288ff0d8601bc00a85530ab604dc477887f077204742a688f309ae058c71990c50dca4a621e1d0b70786232c45e85530ab6245c44286cd085e25643518aaf0a9a2482217c3430a9a24c449086a71e950f0e85b803b007e154c2ad83c309e622dc43d85230a9a22e40b18e851c0e13ec74343c380de005409b803b007e22c4462887d0a4604747018e6509f639a200bc42f21ce0f1c1e1864b04aa01bc036801300e201cc0b68805002e155c7e443c38c960f0a217c42f2626178a217c907117e257c2c8895f117e176412882cb119d109e2b18f910f1e40521fcced7070e4db21f4c54310750f962098f1686c73ce4434885d217d0d0e356903a84e30e9413841c7874e071a138c0bd05924d120e3c24b0c5a46f20bdc04d009218142fd82a882d711548c1413d82f60b5c93e40f98c26459202cc05100b232da02fc71d0e422b1202cc05100be01642b8856b027a09c40c3818d19d617c433d870519ea003c205823d185e03e41e986ff19a609842b5856d13e630f40e2828b084d03e62b8856b04e2003c205823d185e1a440c38601031a0dec67585f10cf61c142b6828d06c603e42138109164a2acc1c48c3c827b017c02c8051031a3a34675405980be0d0c0b583e500a201640078cf31942334c27c80e304c2040c3ac81c7027a1d848e98cf087cb15c42b582710d1e003c205867b0a160144348818b19e632846708ceb061a13e41718a9d047a30ba0b5c57100be15ac138805100b2016c1b1829102d50d0e0288ce519e6328406680e3190e03e4678851306850d8e01c85710ade11021a1c05d001e13e47ef41c78d061a3c0e3405f8d061a3c02f81c78a42154422b405f80be014409e834319e6071c65b4343801e102c19fc5ff0be2126a0e3c0d10192014402c805d001e15ac2b68c8719ca33c411e828d07f2144c2138433172a304c3e484130ff61492098c48309ea2e0a02fcc6b00a3017400780cf01960cfc0288c63047a0a3463f8c6f01f231ec1fc859900be319c91e8c6901d2067409884330ed64692098c0f918f6144c63e405f819e014419f823d18fe032c631828d18de03e463d8599026201243ff805e8263003c2b5856d007a04c4495405f80a2033c19f80cb18c60a34637823d18fe03e463d85990c021a442b68c6900be31d41bd8b2506c60a4463b41318af231b202fc1310076017c02880cf067e032c631828d18de08f463f80f918f61664007856b0ada09bc6368579068606f40e389ec868731a42b5856d18ee068406089ec8263033c0288c69067e032c631828d18de08f463f80f918f61664007856b0ada063c1378c6d0af20a4463b81a1037e27b2028c571067e15ac13880cb001e08f40288c9f191215e41e98c990686326c1f4804d11a20a2c1888c95085e048c21f8c85191e0f940d086e7179627c42168131182d10be64a8c9b1932003c341868f0ad6320c29085130f86069464089dd22fe07121f4c0cb00a2326c1e98c99001e0cfc11e8c9f0ae215ac1388c890af215b46458599187608f43708c9e87cb326c64f856b0ada323c3738c3a868700e40288571067e15ac13880cb19120f4c1f2804b093a3264007823d193e15e402e80c708161a3c348867b193613041f48c8b045e10fc0408c8f02a60d0c64043e9801e0fe42bc84b50f961e043df91cf082e0b6427884f91ec232021f2c49d0196326426080cb1906003c1fc833f047a327c2bc805d018e15ac2b68c9b2342144c2178c13121e1f2c2cc87bf1916105c468822f09f23104040815719010f4e256845681f312c422b4051a47a012401c808b1f0a0cfc146823d0ae215ac13880510d2203e4259883f07ca115c90680e1001e17fc347856d196a32e465d8ccb07d2072c1fc87d3164a14ec1e9878688af15b42b7866687cb0cfc07c823d241a33421e9c00f006e15ac2b681cb0af21cbc0b38c26847b117c11e40f987ca0cfc045804900723e143478691022a03e414883d301c20cfc1468059234a047c288813d08ae0c646ab91d31ab1115e0708d1923a6346a1e9c33f05220634024828d0ae215ac138805b0ed21e2c24484571a2a0f4c68944578ae215ac138803900b6031c18c83171a0a34cc0e5823b18b6055c10080811aba115c2cc8d5689131e2c24483d31a0a484468a44899a26484468143e58336465219fc0d30f72211419f9195009200e40458f8507ca070c69343e59a420f940c68ca487cb0454347869101f64cca19fd20d19790c067e7875b101e028a17fc0cf223a43848fb42fd81ca067c7ae41b5834647aa0b4c56b0ae2343c1388ff282a3035c0dc411b847e3ef2055c22b1a75020e2b5856d0b7216dc496405f80960bfa007c05f001e11742b5856f084615b404184c720c9020e007845d047a46140a8405f82a2003c01f868f0cf6)) (q (ReplayFast.packedGroup 6 0x19360648fd70e7908d611a83068c6f19cc1b3462996c62a0c76b8a248c4f18dc5a44625a3b602c2106c20d0b864ce2305c69b10a61ba22d1c5a31e810f6635481dd07b21ddc32683dd26861e52204c46d081115fe22d84ce883f184442c882a85d71ca405d42e585ca2514390893c85cb0bac453857f05c90bae45c8941083e4d9a172c8b912820bac48e841f1e6e24a443c88b1164a00d401b803305860e04172879b1fca3c5c45f88930c16496449c457f868a42dc45d42eb917225042bf88f9127a0bac1cf8b2509e61c8445d90b712890bae45c894105d615fc47c853d1e4223522bfc8b912823e8c20fc8b91282107c1d288a6883f22e44a0841f0d5215fa20fc37f1172250401a8033083e0bb4161839f1649107e45c89410f363f9420f857f9ee224a220fc8b9128200dc78b83a711250bae45c8941006a00dc0198627164a18a445382c30c4a235420f89290d520bac47c8a432466224c1bf936b1e2d0bae31488a7083e24a435485630c4e2c9416186ef006a00dc01984d525d21fa43f287ed1fca1dec3cf857f05d61b7449e441f9172250431288d50c4e2c9431488a7058600d40198f3706fe198c20f88f909aa1aac974879d05d9198e0188037006636740c68e228c4b189c5928629114e0b0c45c8941006200dc23286ad09161f5c40987e70f32198c45f89290c4a230c35587d911f1230e45c8941006a00cc97482ed11f20dfc78548bf806a00dc35485808cc700c401b84650d5a122c3eb87991026189c5928629114e0b0c45c8941006a00cc331858105da24a41bf8f368d5b22e44a086090c26186c494917b112518a645c8941074a18a2313c8bf117225043568a43049e0e7c01880370066230c46a80af0c4e35f46ce91d12211230e45c89410d5a290c47c839f006200d43a58f3712511ab645c8941073e00c401b8893117e229c46188f909aa1aac97487e91fca3e0c78b89290d5a3ecc46a84650c36122a461c8b9128200c401b8f0b24663cdc30488d51252119424591551e2d22fe45c8941073e18a645c8941265a235401880351e6e18a4494874b11f122f6176900904c921667f1885891731c9c49e4859806a00dc350858082fb1b2c216863908ce135c42c849e8027004c0be48b78026252a45ac01316292076009881c9163004c5c841f1802607c2221c013088519060098640915b004c821425b8026096a455c01325d910e600984389143004c946489f802623ea44bc0131f7522360099254859f004c167488580262baa43fc01322f121f60098f3290f7004c7c544e9802613a2434c013204121860098f8690ab004c7834473802611ca424c0131f1121160098f9c907f004c7a7402f802600ba040c01301011d460a287509077026c23e482b8d422182413c8511eee3fea407c5630d520b043ba47ff8d1e1a14345867d26ed10a603f8495224e07b421447d38dde2152004c22100110c06067830087b30e0c1ec438b8e3a0e2a3e5c3891da11f0e30992248f771b0c77147b98d462fe2328c6150ca11b7e37c86de8eef0e1c424476f8d4a2eda201c5fb08051ade31d86b68ed31a9c57847638c7220aa3a5c61317dd178e1c385e28e93184c949448981b2122222ac3bf08a91d0e10c92108adf15bc4ce473d819227fa382c0bd26211ae605e907a8d6302f48a54307817a0c1a186c0bd06190c2605e83088ccf02f435c4585817a1612226c6f124e510d622684348ca30e048b0464d85864e82300c6a91605178e35491a88bc317d49a745d98c3a49322dbc69f22a1166e34f90c688eb2ebc007408f81ba4aa424782bd011e45a20c1d2ad070a0e444b740f386820ce407992788303004c0c185fb08ea06022b8c19f1b75143e33b867d0a41128623180b509410c2e05e830a8a170b2428541df802634f2052c0d7018a11ac14a400984be029400481de8a171b6484c44b1833a048217ec0cb05f90a0e0658282891312c40624457894e45a221fc6c10c6a10b42db84278b36209c24f43f987963ea2155c4630c6a127a131cbf705860f0c1fc8bf71812178462c863d181616bc0ee86a9084e0e1c12281dd0c2a1e6c3cc8fe50f26218c78b826304ca424c155848315462e3a213c6e3176d0fe62d7838717ee30242f08c590c3e18f432f82ab0dc621221e1c6a9070e09141fc8b0307ae14321dec24507064c921a1c2c1068e01c2182c3bf0c86095415042718026012c7f041c78d4614fc7b19284826b0b8474440738e520e62038c6a9216101be30f863f0cbd01b630a8426807f0b04220403d8a7e1a8c30b8f63103500562098543002900ee26a8f2a802b424c7f18f168027004c22b848900d9004e00983bd002a00f4244803f03ba10fc00988d9071a00ec037839f119501be1d89261098e02ea01fc48911b24cb4455403d868601bc009403b91fe00ec01e803f1d92385427d8eca802b115c1a18013002a01be3908930802b004c2448015112e3fdc16f401589120054039841300e201bc1ae803d007e04d41e188ab03ba3b1209ac03b007a0e941824073887e004c39088fe802b10fc00a88ff068623d400981c7262609c444688c311420ec49314015802600541388721068624c445589211e4a0774036c1c7112d006620981dd1d9d0056138807100de01cc1a180150032152c2a78549026a49742e7835f00da190c30f865f0e06) (ReplayFast.packedGroup 6 0x6b655f81ad1d65304e22d8fc4981b116c94541ad957e39dc0d68dda852b407432d8294939f141c22d908286130b2418441e7939e079a600ce6d035a3a7a5fcc19f033a36c20f1c1e303a92afe55f8e83033e37ca55fc1a1034e372a50bcabf142e4c725fbce65034637da5f7c0cf019635ea5f0c0bd2291273e0d281a71b7112fe4e784bf13bd023606e808c976f1a8c35086a515392ec65bb8c47158a178c5304baf9c8e3af42898ebe97470b0c1c0932688831bc42204b9587020e0c5084b91822621a25b8c9b90702264a5a4ce59034637b259dc035008211461128450966313d48c74b158dee3ec2589c0dd0c492c0e2338807271511de311847695772aec86f449781ba125a578c64326ea197a150c24b214a190c1504aeb9c5237040d18e6c957f2afc0d281a31be92afe73081a71b752aee3d7879925912ace1a4834f14cd2abe62f8b7b04a22c7a54ac211005d0dce16b83730c810aee15a82b701010ae615c82bb0101297613c83f107ea400a1b1c6a30a7e0ebc1b140bf8c8602fc85d46698c76186c12291470cda20dc33490308eab406c14a473da4261d5439e4293850e0a4c30347538ea61cf252cc7c90865295e52b8dd91c8606a473a4a5794ae37240d18e3094af067c0ce8db694ab3d541d0830e82431dc43b987611f9e445c09044b181d212c2079c69301e51c2e29e870a89630504258459f8d96167a49ec2192225051e0a3893c909308e44244a4d843248fa12dc39704b5000e0a2800288b3138422c488d8c863032213c639084d1816302888c854308cc150494b9afe097c71b44999452094450d42978816003c14e82970931230e46191f091df2cc41c08a94819b252c47740c9819a0322477c8ef1da5074617a823903a1291685b8214946b308408e8b1a933b14dc95c480d900a42dc4ce426184c22032066c0d3019926fe2f7939c92f3377c73d81a91c9123be1f683e71d25212e395872914011eae7398979033e06746da45718ae2276442589ba8ae31d9c4df87670a7e271213cc8ef04f2067c0ce8dac84f3373c0d48e38822b09e408a85710f5528861f083f31da9285e72381af1bb9023604680b0812b02540624301860247b24ffc0eb2581034602180d084f3045471a426984ee09a2135c26b04f2181a4b4d1b50d624a720a6c84512d104fe0a6813e93db0d1457649dd848a46da4b4c6b312d200ba4d7d1e5226a061204ac025012a46324cec64b20a90da60b1836884eb064413a8192826b382409a8e9282872cec94d8c3c8053009401440d1808e034209fc13f1bfa050c7054907804e4ac201cc907007100a6014818492bf010c4af49799b8e068c71748ff8e4e272a01cc03911fe36f40d78e24829b051c0a6400b806e1d043a6848323c6002c834496782ea00ba4afc045008236aa4acc04d045e02024a9cde7034a36ba4a3c953128d04fe0a48147027e38ea1e7c3cf0c963b624a9c953033e06746cf49539bfa06a46d1490791fe241c0d381a51b4d24e6395872912b503264a98dcf0192361a0a6c14d028237fa496c939125a367a4a6c557129924de22d893692a7033c0658d76889b1b34226494d8c9e17b249bc0dd126d252e1f58ed28297051c0a549479b4238140d18dfa928b095c81582a2928312548ec493f8daa3d02186c04d061903460208db6819b03340688d728ea3010c3a8430d859e00bc0e7830c8297052c09f8e44927b05040a78e029273068c0d38e00926f44d490a493187d60fd4756492d834a3692495c7ff210d147628e813a925302f417a8694892f125c058451b8a361ffa493c6d50a4124862dc850c923b119470f49179ba639bc0d48e3c920f38b473881a31b8923fe47f81ad034206ac6d448ff8072067c0ce8db291f717bc2fb82a28263120c27a81311376047456e48f98c72453247ac4d720a6175a479c1631f4e3cb483f8f0e9093161c91791d88edb053c7ea428f81be197422f84ce84cf073c147804d08ba161c7aa826710924782077c0ef24f106c626b8163218a1db43d18b13036123be6df8e6b0346389a470c1dd202a3fd47ed48d98ac607749a04775885a1dd43f88f68822b04543d5819d034637323f1c7e30bea47c2465c2c3119523562c39152866f012c02683368467013411980808e171a9c385902c91a3135c26a8a3a919f1a9c3558ab8903f01c440f8f1684c72a845208263168516fe01b80350062364a228c57908a216fa465c2c11425215614b901d0c0d0df60bc885506f90c7e18f8a590e42295a461c47908f600ba18fc553148a230c85b8a170d9a1c3426b855b0aae0c7c4bc8a3514aa047423388c58c7210b428c905d0fe9230e2a68a4c863f29644bc86cf100a154c1d58a45216e285c366811d09ae3c4c52b8a210692058c162831f218a1e8a45fc2c307020d9245dc6950a0a102c00748b987660b0437784d7023a1dd43d190ce87870b0c1e148b18b623b5a453c15b0e0e1c2433f90ea9127192412a83bf0426437422a8fc901260aa2429cf5510a63d0243cc239047e0c2a42cd2f5127d1106161844090a717049ae47eda1e62adc3558bf28f3b117420084248dd307040d946ad806203447dc463386f644b434882d70c81183e2b2842d0c650da6122860f0f620da20c0c25521ba0efc0bd81808ce70b2418346638066051c06987328bdb17b416fc72105bd))))) (q (q (q (ReplayFast.packedGroup 6 0x123460640ab817a096a04ec6cd1171020e37c863280b300b422c405187721132023c7271719003e38c8b8c801b2964399400b80162b94027804b001e1a242b5867b088e1a3c0288047098e003446981ff00b2150c209934d1269016600e801b0ad6227c48085b311ed011e02886890d1e2b94027804d0096003c20586830bf2011c489833f02d201645aa808309ea43ec42c40598f6e016400780371ade33443a88d6a80a3111c572804f009a012c2b68d711a3a35a41aa8598801b013c0258ae50d121a3c22388d303fe01342b688db11ae003429190fa808f1a24347847480172f3c005400d8ad615b48d7400b8d121a3c34185f90be20f4c45a800d099a131c265809d0aa61c5c2ad800b194e011c2b8805104c206240c381010cbe4a54145910b193204c2028cc750989011e02c8cf50156333c1aa91f50346336c17b8c9c801702742ad88b5001a131c26683d3008e002c43481012149002e344868f0ab600342638571144e2f1434185f90e2e154c1e984490d2215ac2f8837f0286197c3a78c7504de0a2c7f9800b21ee0c2c8ce87ed17ba2fa45c58f7d180d002e007803700b209847dc800b03161d74632912118cd011e45a8449001e35b465884f9008e22dc0c9819926a6048c07083551fbd011e6b6800f1ad2011c67a8051178a193c01b85f90be2050c32f8d7104de1b842288d0a820308f413f80cc8157112400780370ad615b467a8d691ada0144023814f240e085c2e78f57015635c204ec09d116a00342638100828708f426241018d121a3c5af400d87a61a24347800f0d0617e42b5856d0b920e2c04e85530aae1c5c2ad800d194e04041e5841509ea352c6b786ff028510562b6856b0b922d5424087628797154c34185f90e2e329c2ab800f081617fc2f88189031a126c2b8826118ea03641e584cf2266461a006c56d0ad6172422486890d1e003c5e2889b00a224bc5138b550ec635ac659843f082a47540068cdf18fe062c240c6ff1aa510fe007856d090215045e08bd917ca2f9c21f8be8925f15b42b585c90d121a3c0078d6d1ae232c427c8b54871715b42b585c90d121a3c007892f071613d46558d6e925f15b42b585c9195635c223ac04b009e2b9422388d303fe15ac489808308ea24ca489c44715ca013c025856b0ada244c497893b05ba07fa488c23f21fd226e44d891116aa33e2655c71d02852d7e007856b0e3a1c845dd8c470826301a5aac56b0ada2d545af42fd89f20bf264cc3e707da339a5afc56b0ada2d7a63ac6830bf20a4438b4bdf847643fa098c6890d1e003c6a58cc518ea04c46a7475189ea1d42513ca27001d1d3e5ef828d0e9d289e27a84fb195d23c60e090f691a7003c2b588d311e2104c48744498892003a507d0ed144e283a5feccab13fd2f7e023804119312f168e091b09223003c2058e9a8ec72fac5e28bfd17be1d8c4ec45998b322442572c06b00d22b92653c1c124e9126624c8a6295e345dc5784ca5963a0eb45bc4ca3804e328630e86212325327e229844f1de9326e422850886670f44199938895d71bdc7a648bb9176260c1a48990835718748b641a595d606ac0d28e6c95d738ec0d08e2883532bac64d8dd1035238ea64dc19f033a36ba64bd37b2699325664986e51dd1324e37186e11dc9266e4cd8e9c991345bc6444c8fa60a1c0a646ce2b0346370a224c449089e359a644c6af1ee241aa601ca4505512dc6941807f1e4d2bce12a8f96956712548fd4a6d8a4205ac282449189220ffa534c4dd0a410d6e0ab835a8297114c2278efc828f051c0a5427b84da09ec3034a0b95e629a454f40038086000a4f6cc89156627b2504ca6d1559052e0a58b71028a37f2503ca09141628342798a068fb71f6c6014a69869229a2645c4df0a1129ae5358349154d32265598a9295e70d141a78af2990f0d141a78afc82ff077430a8264827b05fc09e433780d2019c1af833694db2a6c53e84f314d9321612286f125a1320e3908b8a99031cac604497185be25c461b480789ae201a63ec341067646cc41f4b05960a29b41a48aac952b1a643528aa6807f1b3401f44378dae191c8ee84371529214639491e682bb18e421687e10e2212940ae8850960b0d3c5824c7b8dde02ce31c80b298f31a6456386a518bd31de5ab872b16b12c165568345160931c63918c3698df1c845934c438e56298a355c6c707621aac7fd4c418e562b1a355c6ab10dd1ad661086b517bd30766348bbe8287050c6214adf970613cc56f40b3885a159426b8f311e36310440580b304861c4460e82a898db18e462a4c6b8e4e30da626c42d189902863538413214a16bc0504c698e422eea631c72117a5316e38e872717a926364c68c20989b21343708514903b134c220417ba71a3fe2009c013078a2dac0bd881c9883119c7b785d6987b1a942174c2f86ae07ec937413d802604f41e28fad04b230ba61dc5b91dad30be23d847902f600ba355c4d30d55262e216842685430b0c34f86f1131502fe1e482b3017e0a82613cf7710991a3e341868e983b07f4428459d8b5e16725d1c4d32249201e23388068d571aac5d14c0187e240425b8c147029638424d2c65b0525267605e8be126ed22ee1a7834513491d4e89087530eb103de07b899c8d1f19ec348868f117526165b88385071e26122e2c5c70b8a020255fcc011ba1) (q (ReplayFast.packedGroup 6 0x41e05e82cf089102b62a681ed020e283c1f1824b0bc21574321868f015a23ba2f0c1ed0e460f8a2aec38115810f8e33e8ac8820f15340f68107150907b62a6855c820f19f41c0838f020e152c477410786fe283c2a7824b119a1bdc24e872316e6188c2b582b32066190c1f1827d0a7217848869389061e07b40c98107112d19f645c838116f515fe45c8ac887c709348198643221a19b2056c54f093a283c386857f015a02a406289850dee15ac12582b31f2e4e2429c83d1064e0cc40d483e304f119b631182b32712073c13e457f86fe40cc507455d8e3a22e202fc66d158e017c562855d0fb22a7c38d89910afe2a0c384924f06fe2834122867d155a135441788288cfb1f74336c79d156e19f4546861310821c6c4c8857f15060eec2b1805f158a1574384924f06fe28348178245155a19b47ca467d90821c6c4c8857f15060eec02f8ac51e423e3c927837f0cfa28348179075209e2ab2420c841155a15fc541871b132220dc43b83bb0a962a4c7fd8549154d21063d987390e3626442bf8a8300be2b142ae87d9153e4c5c9738a8d097a2a4a3cec05f1ee22b1238dc05f158a15fc54186f10a9e2ab47b8924f156e28342b18615048a15542ac855b154e2a4c5638467076218ec78a8ffa8c1b13542328a6e80bf217c38d86fb00be15fc541855b1322058c39483850176183479d8541098e2a32306c57f15064b6485b8a708aff15747e18ac500be156c4c88729017621042a98a7106ae2a9c1d9811d21ce0f1c3ce405f80be2b1a1bbc3b7075e2caa197cff10afe1abc1cf837724664884343832e8aff1abc7c785530c1a24cc357870320de3fc49a680bb0aa6154426e86f304a210142bf86d901be0364224832f22ed24ce357934d126518362a985510fc61374395860c8dd30d3c31b93728c1b1c8c5ea8a0316f230dc5de84630c6a290c84381630c1a298c563824505860e1c1d78afb12390cbe83e899d065e1ba24ecc67b018927561d983ad1369267626e8a6c8f3b3e7c4ce46b18d6600bc20d81aa85eb161c17a86b10a4e1e724e7c04520a11dae3b584b08e5f038c39749c985e611224dfc45f046526f626e89ce895b12b4570488d8c4a18749224419a03a15ac06a4375873610641ba83c7098e493c2f64419873602bc12784192211181616b817120c510661cd86051ef202bc4df8195083222324d2ca751542164456343918c320e424cece3f07e6394a4cbc543213d19d63668674931730e45648a0518164b8c5bd491f97da2a841c7842e912b185c5db870091072254441891f26562c924c1c4f70a490c660748319023d25de4e584f3139125a64fb84f313a923ce53f8a7d14f2304453b40f181e204ea31bcf2d02c60ebc31b88f28f873d943e1406d87021bc412282b100d920762e08fe722e2485a33cc9ff0321191e3918678886f191c02784368cf320744a3870d0cf12076637935f103a1c84546481d92d22484390872312ee493c40e87af228e28ba40ec6c71ee22e2c40e8ba892ef0a9c05d496987620ed41db8c6f073e27049898996928f0e7c9b24921973224843908b9c924325a45cd8921128e2c8a490d0b712d22e6c490935f151524865cc855b137a0ebc4b48b9b15be290c7f882a7145a2e4c4908b9692d31c9c5cc4967a03a17224a3c39f078e2e643958b9724ca1c9c5cd49458aca1b2c5d1884c826304c44a283db07be3a4a4a2c1311d3e0fc474b493ba4ba30fa49ac723140524ce16f8b748cf30b7c5dc44938cf21a2c284448d89261234226483d828a038c41e84f722310f4e1e989d0925f10b447a49298c724572489c0bd21f923de39390f088a3188c22848db8e4e303a46cc72717d1235e2b186a90139234e2b1809c8ceb19d486b48b9870a0e3c543439187221ee245bd39b0ad522d61c38668913f1c9c5c5489b89e6260a446c17112cd21660b186a305860e2438081c710ba17ac85948558726298a419c2c111b11f6e306861b14bd1f3e4d4899709e6270a3ddc72b17151ede3908b588ebb1c8405d4755937228044ec84f3134d1d46365898a8e9f2d9c1288b108c830954240429d853a190238cc0d920691bfe0b18f3c8017002c57546538016194a13dc00b04f51b7e00589a4866b002c19a429580160a52358c00b12511a56005899c84d7002c135469180162c4a347c00b162911de00584768d13002c5f0437380160dca149c00b0525125e005849684d3002c1344683801625a21e7c00b079d19ee00589448c83002c42a42678016099a312c00b0c49029600580a48a17002c28544578016115a047c00b011d18ce00586de8c0f002c5b545ff80163b622fcc00b111917c600586408b93002c7d64599801648da2b6c00b217115ae005925e8537002c14d45278016490a262c00b245912ae00591da8923002c25540f5801603d2178c00b05e11206005916881e3002c078447580161ac222cc00b1e5111460058f50889b002c303444980161a52223c727194910fe30c86171461105620590ac87a720cc4f343cb98a610b4610438b8f9e149a1aac7db01750cfe0d38e52861b25dc390871d14010bde3908c34859b324c64a8efe84ff251c27c87aa84df0ecc3dd42618e5630d212dc30d059908f600580d70ea907fe198938882d3317c9538c0a8287321c535413187ea2882079c68501e5048e04884908203) (ReplayFast.packedGroup 6 0xd5c34f809d0ac632fc5b28bfd0ffe4e7a0f1c20903c511ce1db83b1136d0cbe197856088a3134c2b286cb0ee9110e193867287f34adc0ca43a79612164461b41eb86a207ac33943a58db21a22061c24b05660f240618f96873b056c86a40478f76003e023889f171a0e740238b8307f2019c26b86ef074a2a240078b870aca42dc56e8b8b05821a7c33a83a687f3320c2a68b8e879b05e486e439d8c8e2e3a023cc830aa62e3a007cb89074a003c6418b8e801f154c5c5800f171e1b3c1ce8b8526f2011a1cec00f171e0e745448b8b15ba158c5c1869f0a9a156c033809d13750e761ce800f07f22e3a1cec00f171e2a2431e8a2b088611445c2839d079a26ea1cecb8b0336224c1ce83c3164111462e0861d0aba4acc8b892aa888728ac0078b8f0d9e2e0c5448add074e2e2c1c690d70f461e5c3938343171a4de45c243a78ab626ea007cb8b0c8e003a1d2cb89113e4da45c6439d8b5e16cc8958b8680cf019c5f4837d88a20df422183a7147a0e9454d839d166e0ebc9318f7117c511463908bec888723645f58be90e56110a1cecbe9073a1c9c5f5936517ce1c7c41c8bec88874d945f3439d873e019e46c8bea809f190c93b82cb017a487412a86f90c461144159903324ce407c027806723d2112449f82a286fb156c4e84375872e4872092c1410eca0492083c41b005d006e00d810686e7006c358435f80360dd219bc01b19350bce00d85c4857b006c94a42bb80360dca15cc01b05750a7e00d82b8850f006c461414d8036053213fc01b06f9020e00d80828237006c08d41df8036077a13bc01b113907c600d81f083e7006c22141bb803617c20a3c01b115902ae00d80aa826f006c45541138036225a05ac01b110902c600d887e8103006c43e4073803621ea035c01b1f7901a600d84e880cf006c430404f803611ca026c01b1089012e00d8f56805f006c01740498036020200fcbf71d6d007623e84808037007405887210fba246400f862b0035007e027804b0a1e1c0a00ec01d003e0124347842d01621c740338840809302c400e804d003e0124025835f0e3a153c0e283ab1ff621bc7c6806700e6131c3ec40678162006c032c4c705bd007603284bd04fe006e026801f00ce007400d935f249e044c0f6819080cb02d4058404d84fe0a9c16f80b080430624645401f82b602c400f855902de05b42aa8021057a01341d8871d124a0194476404d8e3a2332010c01f0aaa05b40dd816f0ab2056c058935f249e3dc4010804d076a0ec419b88b2809b013447488c9114a2c1c448404d9e8a01344608065900e3fea026d0df20ea222a010c90d118e239c451888f121e119c31d82c30702158c30a89dc803f02c413b852b003e1c843ce401f81620d7c13b81790a96056c37b85390a9201949af924f1ee214dc010806b191202d4212801f00d207cc00e80670226385c37d852b009902d639088ea809b012c00e80670226051c05883b7026e056c386804f009a01247fd886f0f5a02d41438f050c9216ac1e882df0cba0a7a05ac0b11ff621cc38887e10c76209c426842d10ee128c24f8453016a118c4e788110a890a1e59290df1151019605882bd00ca131c143406581621b1c1db806500d6133c17988cd11da1adc43787ad20ea15ac44c42f38e3a02c215ec71d123509de033806500d201ac13b89ae850f1c8c38e894e84ef09fc0338065003a0e7c9af924f1f423e8c5c84137816209dc09b854f05e504de13b815b01620a1c440855902da155447488c9121a0ec457a8136850f09dc05882f302b602c42ac81bb02da1554143886f1f1a14bc29888e6850f02c4027804b050e23044638baf07c23fea143c0b1009e012c1d88f031cc23c043908513123109de058839d0096013c29c86f70a561c8413b8baf0f3909de024804b142e0fb41fa8e5b1bc6019403482870526120413b82bc873b066c0338065003a0124025806900d626bc50b837104fe3c847d1935f10bd0d7e05882f38e42221a13fc7dd016104de05890df20ea229444883a30e3a2492058c137016209fc039c0731272253a058c55b0a9a02c426384c30dea007400d802108fa0614320804d00920f1c14f40b1a1ce154c31f84c704fe0e7437a801b00421534812835f0b9a1bd4032801d00360084024804b017a0e84058819102220bcc27784490e2a00e44448727110d0d7e263801b004201a4035819503da09ac84785cf06be3c8c95a435f80ce01a41af80cc8b9b15ac1d4427f8aae0e7492786df00d60194267916f1f1e013433b806900ce4d7c1af804b0cfe0cf44148f710042109400e81131e420dfc7d082bd0b9a15342ad827e9053240439588fc84ff01a4033806b00ca26bc1af804d0092012c70d88bb160a27b4347827f04f2135444183ef1d211b7e2a68f71073a1bd400d802100d201ac26184c70c7e187c64b847d089a173c36f8644826f019c00e802100d201ac45c890b10524d7c7b888af022610944b1835f026d22e64b188290e560a9c4ab4877809e01240258ebb1cce068c6fc460d8c26183242fd24f172121064a1839d10811bfe2a086fe9083256c390896a8a2b135c28a482992c61c9c4b547dd8e3a1c844ad47d991ba249440d89028f3b248c2a489188e3718f4924468f809e01240258a568bc31c7467e455d8b824af2167c349068a017a0f6c0dd0161))) (q (q (ReplayFast.packedGroup 6 0x21740a48b8f249e2efc98583890e010526073885d0faa03e4061857909d215dc2b9846506ca3dfc13240e7829213a407c80150186039c23285790aee15cc132854106ca4cec432414989d203e400a80c301ce1aa429e860d09d203e416180c30aee15e400a80e70d52158c37784d50ef6052429e84650ae61b6c2428f8310ca0d9462f4149a49e0052073d24f0d52158c5c784d50af215dc2958bbf26160e2438088630fce13f416186ef09aa1dec072c6db1779030e27482c3002a03e435485630dde14ac06185dd039a03945c784d50ef6493c5df930b07121c0443187990b5503960e68fa70186091c12485eb0bba13a416186a90ae60c6c484890504ca15041c4836510ca218c7f287990b020bb4173840d0292004407380e50a65004600891be818713a42b980c309aa011c0b3885d083d059e06184d5008e184c23289051212136c26c84e9058603e435485730ac61bbc7968f9104ca15041c487cb0e020dac43181670f321dbc176822b0292040c3ac87850e5a1d142ca83130409030e27482c30d52158c37781cd01861dea0e6c01509d215cc40c885d039a3f6c20fc26506cb15041c48894839b2e3c0e68315a49e2efa0e6c2c307124032061c4e90586005407c86a90a563cb40e68b8f249e2efc1c4861126160d9438080c310c60c543cc876e839b1aec07c85730ac61bbc23286131f22164c0e682650637104c29e91571fb5099629b8c0a839b184c377856308ca3e4431884e91f4e0b0c07c85af0d5215cc2a08389112a14cc20f886510c605940b38fe50f323f6c2c082ed05ce24245ff840d0292040c2d4875903fa073439640c38a562e3c573924f177e18449858859138e16bc8958bb50b6241045dc80c31701028e2cb8744802b03e427486a90ae6158c377801504c6135429788e311be28c4595861503ba0b0c1c3824508d616ec80a8fe904ca08a407e8469014603fc3a682ed0bc61e243cd879502ca3f94796877b0b02451c20787310e8a0c6c2cb45bb870e0b0c0ee84d50d521e443cc84410b570b9c36e8bbc81fb09141c382c303ba185426a86a90e821ccc3a687850a8a03f42d582650f221e3c409879908823cb4173836b228e059c18a85970b021d1c207872c8b2f165c10245ab88d2028a2a2c245070e0b0c0ee86150d52178c45e8167014511ae2dd8bbc88d30e1c043846908d514be2b9801504c613a42328613082614f4297915707c914be00a8a2901f215cc1318a630b5e16cc2798a5b2256286a00ac01501f214bc5df839f26ca2ef42dc8bb88a5f28c4274838d03ba2e3c07c85af0d5214fc84988630f32441c573912b1291005607c85af09d21aa400a8a410846302c0ee83930a82424c4318799220e2bdc8958c58802b03e42748015032e29941cf88a70ac640b43a4870b10121f9c3b482db0fa61b6c53141978a7a104c30986a9071e1c048568864802b13a4354801503ba0f941c687490e962084411815b013e1fac3cf8769220e03ec0cb90dd163d065e1cf819681f303e4297872b177903e607c852f0ae614dc4fd8c0a8a5f13a4354852f008e184c2a28c0b0a82143c1c7870110ca3f9493681d7008e15041c7870110ca3e0c6028a410566092c9ad809f1361151629785730a6f108c92782628a5f03e4274852f19fa2efa297cbb90c3e49647e18a3107862caa287c779212503e6274853d0d52119407c44e9951e184c2328aa10a7a104c24287d71026135427487e922be017a274caa10c2614f420984652675128e5d28b7888fb0914161841307ca238440f881907ae4d0a235c4d5048a0b0c2f1836b0f621ecc7f287391e2e13ec29940f181e206cc82b44238846101c4a3875d1809108e3918c81080f0e7c41c43e789063bd21e7c46b0c650e5634e869f0d362a72191c3ff08fa101c2824321a5760452185d35301ea064a155c55b064215349af90b71ee2493c155830b06460a9c7d1837f072a1cac5b04395879e0e543958b56879f1cac5404395872a1cac56a439589ae1bbc2b186c10b6e203c3ca87a30686435c4b743239ee211fc395839526ca4d341bf869711e60c8c03389ad159a234c59c43238a460c8c1a382c1079e2d4c82289b2879f3d0c209881f143d0e565ab8b3d1e862d82191cad1159a3c7c56942ab8556155c59742ab861642dc56b86cd06462ddc2ad854d136e2d6408e8395164a20141d582ab08564acc2d783cf0f46433c9af805e879f15345ac8f8d102e206c59f8f7126be290c31442ab89ae14643fa87f10fc23e34155881b01760a9c59f439589ae118c46243238df60c862a6820986420f3c1858321216e156c10487270643155c1858511216e192c56b8b7716b22cbc366854109ae175c40487a50fe6156c4db811d0a3210ac1ca86cf100a16b41d581fd06460c8433283e71ef9082656c89b9208a08221e7c72716b508261048b4086170c2c2a98b4f169a0f3c59a82a70e562d2a1e7c553216e2b3c361869d0a9a2d1426a86ef26be3dc49278a7b168e20cc50e430b8aa61c9c5a6407da4ea04ec09c87ff0a12141c015807d210108262a9854d16ee11fc3958b73169e156c4dc90b715b204745ad8b770692082449581f3022202f485b864b0dea0c2c899929d210e415c28384e10846223430e83cf03210c2e72a8fab0a0e1b8418588491cad08265bb8ad906922d3c4dc811d150a) (ReplayFast.packedGroup 6 0x16e003844b0a3a351a002c45b015e32a42888c6110061fec3c188150f920ab46a880810cba0014030844b05ce351c68083fd095e47642e5848c800b32a42b38565000a10cc02d80cf1a8e0b9c63983fd12823402057c51101be08140a982bd010234b46a88d49014f1b9c229838b055900166a482051952353401984f713063f7c3fe8801000a1d6c7dc834b020901ae170877e800f08141248d11000e05541948d41014e350c0578217043e086c6a88d2300d6035c06d8ce9192231cc0d3864c815f029c6a18007015e08dc0758d230207116c06f827081d7001c1948d4107ba33a2057c3110ad215941248d1104061e1c3c080a71a86001c0aa8d490ac63404526825d015e114c6a88081047e348c49b825f18e500263c08fcf0ac62acc8fd8c7308fe0022057c3110ad215941248d110406158c00380af0f1a20c43c58ca90066029c6a18155008a3524102873f018e046c6a886e10b7902be0538d43000e0cb419282491a220c4463085690aca158c07585271ec244e416c8d0104324452053c007049234446a483110ad2159c2b28563089e02bc65480eb05ba0864680913909e2029c20b40af9a92113c1248d11062215a42b28281014f1f143c58206800f09246888d49062215a42b28d2d043a080c3c387bf048e32a40038d43089e0a02003cd2d0492344410e83110ad2159410187870f02091c65482e71a020c246a4878d10620ab46a8875b1f9e081422e88d50b0e48ec12e802d084a4764278847f015e040c6398007014d0b9e2b4856305c20782123cd491a5a0c442b485650492344410e82030f1a20c41568d5118c20b746a182e31ec214042818335048d0b8e22e867305ea08e42c3920085bb0c442b485650492344410187870f7e35242b3856305b7113c20b82af89ea3532156c5650ac61b9c11584530b790a062b3856309f2105a124c32b066234b4123c3db1a810816674814f1a9107364968e0c838f2afc0d081a71b81065e29e87c31eb505fe276802e82cf0eec45a416595723dc4564414998923dc462f412f96ce3dc45bd40ff802a131c01f40f98566092c9ad40e78cfa15fa01fc0e7007e3e8400a403f807e128a073c03f01ce0a045bd40e7802a0d7c097861101ce028c07c80ff02b605fc52f8a3902ce119c0a4816482ff056c29f86110726424c0e388650bd6119c3c9901505622f4207fc0a301f204bc0bf81dd0ae6233c308853f071e1c04431879910ca3f9486e84d50ac61bbc07f80bb0b362c6207fd0dd0ae6233c88380fe82ff437452f816514c5059e2338855038d052686e921d02b60dfc0e3412f81ce095405180f9002a31745eb812f06be29941e090dd02b6224c94f8c5710163f94458412f81f22c7c2c88c5e81cf1be400a856d014615cc07c88cf025e059c22a872b14c6317c073814882cf13542b186ef02ca298c62f8b1d03ba0e4c29f82c1201a143c88885af01ce10ec611416589aa158c37785b902ca16dc40c87251dae29920b2ca1b163e052629f850e825f13542b186ef14be317405d853f2126143c2d9886318a2166c22a8b1881ff286c61d8b1c81473104561403f807e03e400a80a301fe0ac462140ff802a03e401f80a31882005407c803f0146310c00a80f9007e028c93080fd87b61dda051c573119e11fc5618a5f0e7625544a8861501464b3405d40a3878609141c082c309aa158c37782ad055e04bc40f80710822103c3cd879501fa1e4c796877b01fe05fc7fc836b0a8a11a40b2874d0f12028c398412f855e0ab41e1861507ae0d348a380fd0f62104490f403f802a03e42b988cf007e184429f83850e0221747968fa710c61f9c057862f097a04bc07d819102b605248b582c3152d04be29f84d509fe102c24d84611e2100fe92780f9002a2b2401f8a0502c60ebc86f87b30e724b9c097403fa49e317456482c306c20f8c00a80af0c5e03e426a8573119e158c37784bd0aaa2f5c61281670e222fec62b8197163e0d1401f91110f5e1e5496c82e902b64c220cbd25d1e0a11b48ba849a82cf493c56482c301f213542b988cf0ac61bbc3be86c118bd052696581c6825f12f45eb40f98ae6099407c8b430ae6098c55080150dfa04bc4ed80af04960acc98d935b14aa3ebc1e48f1c825f02bc5a1816304960acc9ad81d7075e2aec604401382da004a07cc423025d030e303856f04aa437432183bf08e205c49ac802e802b039402380c3168613a400a80f905a21aa429584231816494448f40f981ca00540618b4309d203e40238af70582108c60585410c261194354838f068a174443288631f061e64173918903ae122c686809f049e188c7f640e589d21aa4072853d09aa104c07c814909fa1b8400a924f18be13a40cb80e4829314f4209861308ca268a073c2dd18a90396061801501f213a4595814901ca15e42ba81490d52493c5df81670e72219c0734167a49e2efc3028149049e1be42d786a9071e1c044318799220e2b9c168906302b605d47ad81c71702118421b8477176a16c45dc41498a7e0c52072c0c31656135400a80f909d21aa407287e50fce3e9c4318149249e039c5df41498bb61844299839d177d0396354924f177e184407285811026218c073c38f0e0103969278bbf0c22135435484ff09fa158c17182db0e02218c07287d28187005407c84e90d5214ac061857701ce)) (q (ReplayFast.packedGroup 6 0x9ea081c289221a0acc081410581160a2415984968207131406a4101817a272207ac0bd05de1122079d1531ee6197a075c31f01fe294a074c0ed05e103965b7837c81c70e8c02f405580aa3122070cbf30a1a28fa063c643018d01ce06e8af900e6154c58840dd81ba267c039855b1621037606e8b0b00e62c440708b0f0a9a2c041538aef09a64d941bf861f0aae2ba49278fc3063e4cac56940e18e4e2c3206fc38500ad03763958b0c80e71c84586400983de0024024404fa512139c02780d700e62db206bc4c30ac1034e254883a809f037c069804f03d6044a027c0d30df215ac06982cb04aa0dec06f85fb01ae1ae4076804e81af46441ae40d381be0b2c06e80d701a60c1c489928f047e09ca069c0dd01ae0b2c12a837b01be48f432186f901c2432c7a080d281c3190c16580bd0202214c069c2a301a6044a06ec2cb04aa0dec06f86f9074a038408981e501b9038637c83a505960dec7ac844303aa03760ba806881af1be412a848105960dec321844d247a23ec06b80dd1225037e12a82cb06f601ec37c921d122603740868643247a0a8c24082b3091e066206ed21d05960dec7ac80bd0df20a2c0e78f41210a1b540fa80f5009d035e118822d060d034e11d8234819f0d441a980488197137483e84590365031e12b867b05360a9205ccc3301fe3112021c04318d630e205bc53f0a82011a053c50709c2464a052c9691649024e2f08c1c802b00545d6408993d601544fa40878ac615945d34077810213d403b40819cba37c40d18eae80ef4e1c72f406b853e423a031c0b702310186393805e80bb3acc71f85131d61016e3908a3e80af185c23286fe80ab13c407240538c8619b2022c0cb0369010e38e82f6806f1a3415d40098d660022001c5f7000500d612681e280670e543f64031835e1d4a015c0930149003662580ff1871002620e82f326b9001e26e80f2800b116c8c992350841000e2fe826d0c4900066a480310002330c0018ca9000a001c6744005907a3532001cd49000a000c6394005806600c40028d430002330c55981871a8e33a466a844b0ed600da001c033013e0024680800d0066027c0048d01006a00146a18001198631842b485651a5a000c0158d512246161c016840107fa07449c185851a8e1124171844b006e168c3e88d110f160db2015c031040a029a001c033000600146a180011986010c2b4856700560384076912319aa35440438735055900d60028d4318c20034696822b044e08746a88d231a22448c0158266801b44e40768194801300146a1845b001208841118d231a5a037c15e4009806208140048d5108a6029c696800d10024822006c003000a350c22d80011986010c1028fb90d5a031c15e8d22801300246968ce90062000c0028d430002330c021820518c2001c067800d024a351c188831700b63442004c0330062000c0028d4308b600046618043040a055c13b808119d2031c6918007001a07246a380090ee500ce01880051a860004661820518c215a42b2856309e200d46398ce9000e033c019876d024a07246a3806108a60c443b8877302420ff46a8805b0f0a1e0423f91d91a22340449e81e11a5a0b641ad403589e200c40008cc3030e335401a8ce8806314440184035a3ea01740fb403388961f3401b4031800a350c00080331985000e0028d430002330c02a805700a633a40038d49006213c400185110067144c2568d46806300146a18033195200d4680803118e6352406e84950aca0b9422d800119862acc2148c13220a351c02589271aa2144c69686e7122900de2b385650a2610ca002cd490ac6159c00282da800f0004661819d0346335491e8c90800b00142278d48800b352467487c70ebe000466180051952038c27c9256800b00dc3de87c719d2001466a87c110221efc3fe8205055e061c6a68c730906151c3938fdc800b1d840008cc3008608142b485670962067407485110a26047c3968d47062202240438c9118e612ec88681c31a820c64688828d1e8e348c6a880d30452018a000c005000206dc66a40018002350c6a4800519d2001c0df8c9105fa2ff4654400599d2352400381b3195200046a18205089e13e414087bf0f8e1ff43af8525223a14447cf8cd48003352422d80051a4633a4000804500ee055403540af83660662006c5670aca112c0064077800e06cc0248f0901ba063a022cce9000a348c0e0804480b70ff4257858323fe16940e984a7089900060028d2319d2016c0008d51047e01aa000c21708a60004688823100d70fbc69640018336034c1028001192206f4022c3dd1a81000602285690aca08043c287890e661d5c00080b880b7085c03d807719d2116c0028d23000e15a42b38f09026604e40d98cd5004603842888ca900b600cc696811b107e35446888453008a01ac3318c9101121cb2035c569091210d46a3405b995215942b1805b1aa208e44df8d0100d6344202dcca919aa0ab4416875b21f23532002cce91a92001c00289ff195208146a684f700b611fc24a8c73019e0bfc1808cd503363e7a02dc05b1a5a001c00289ff1952353427b82050ace159437284ad1a8e112c29488030ff620543e482ad0862354424e828e800b016c69680051a91016e11d8102800b116c0578ca90a22001406b84531aa20204095812700b5035e10289831a99) (ReplayFast.packedGroup 6 0x191c265931900f6002c05180410e4211cc07989e309ea038459f40f38b5e3faa005c64f1ee608f432e86550b7e03cc020813502e61b84005417387ce366a09acec509063642005c00b16623a82020cef109063662005c225193e053c5988d971bd2010415c800b02e62792079cea51df23bdc6f58ef31d8e2fbc370814f167501ee265854926ca4d249a6861f09864d7c379864300f60744600407b899a3dc403282a72632132c2a4936526924d3433f86770c3e130c051924f26be1bcc07981d10cbe075403d85cf02620fcc1f883d1026a3d8496241d5846627640e3833d11760cf41e883b700ee282a0e8c23d057219fc33b800b02e6130445d400ba4ea064400582851f3d05ce0ac8189007212d41e8414985be0082051d35f00db1c8402f402181fa05cc0e8837f0a92152c051847f26be3dc492793490042098c46786fb00da323c2fd84792522075407981df16ce2ae45e68c1902921bc4161874f0a46114449d41df83be28445148a391496126453186f10586148c228925d14b5077e20981df03c607845bc847d00bd078e5a8847d155107862918ecc83bf077454b8aa900be2694269852302be497455e41d58a92152c3ed81df007e0752036c17303a20dfc2a4854b01464d7c7b8924f2692008413188cf0bea182430f853b09a2077c2b181d500da28444c08a291472292c16186f10cea286c0f084e514b507862d8894480db158c2a4854b056207845438b3316a20f94470806d103217a4592911109ca2b6a0f0c5630de211f41228a971552183c9708abd09ca29d20efcb6713ea2ae418f8c45179a30643788245075e118c31a860f06b230fc3d184e521ae01ca0eaca5f16ea11f456141d18e0e4e0438441738146493c9af93491ee2008413186fb02b605dc0b981d526ca077c4fa831f03a205220efc4a3172a077a0eac0a3249e4d7c9a48f710042098c1bf81d50826056c23f81df14522de4543872b03ba2dd430f864301e64c6474583f50016090c47041df9ee2098c0f08a110932260453183af21be1ec47f2886d2092077a0f0c47d048a26544d293210f623f9443685af22561c3a0efd2f714b507560b9817702b6028c927935f26923dc4010826313ea0c7c62481d19ee22d9c9af8ab905860ef43d787f30f620ebc3a78abb03ae186c12286f10a962f3423192d3187e49bc782842b087220d460c40a3a49e4d7c9a48f710df6028c5b389f515722eb41d7862b08de0524647815b1576131c01f873a8147493c9af93491ee2008413181d1151e131c05140219f461abc01087e283a307449a481d5177a271c1bb9263165507569a48f210c5611bc647818b098e126c2058f1710461e7c0ea8a0316f206d405d41d583ba1cac9648b7483a34d249278a31130228a4315854908de0ebc5318a4b191e1b04269815b08824cd207ec54f03a20de45ae8f71185a493c9af8a53156207546199261056203f20eac1d106f22d747b88c2d26be2ac49278a5307860e0c153934d04c60e9c61b81d3098e11f42d98b9e83a30de40e841d38cfe0f2489592df0992174c266812903bd07469af81d103a61c847b8854f0762493c02f80bb1856498452841d383a23dc415387210a9e019c927936514a2017c615837f08fa3d220e8c54f0f6d073e9278a1283931a6c34f8ab4838f43440c7d2750321005e0c780171d6e13dc70740e581ca0a9c01f8c2881cb30ac072872100e642dc61641c1a4f6301c3908c0a826700fc09941bd8d9624ba0d3c86b22cd038e12284670dda451c1ac883710de19c2036cbfb1a4a22c201fc72b0e46038c0d3924f26be017c7b8803f14c60c7c2a685630d5229440368407144901b61c090b70aa628640288a48807f069c7b8935f00be038c01f838d00da15340de84070382158c2f3866f105e2d8a0e0c467071a18d485b8553037e0ebc1b441bf95ae2d8c46b8b4c837b017c61581b5080e2d62036c1a726be017c39180e3007e1bec0a4806d18e24d245bc81b5875e4982036c6fb02924d7c02f863500d9038e01f8635034e1bec07187231406493c9af854f14c6017c0a48c7100db119c07f806d1f460e7c5bc40e38ab600fc0d3854d13ce119c31a935f1ee2017c4f8924f12fa01b420389b6807f00fc071855b0aae272a071c03f036a156449a403f807e038c638854b036b1c8c5ea40e3807e15342ab8bc8807f00fc39180e3165e2de425e82ab164d038e0d380e3036a155c9278a36836b0e0c31b878f037a155c1c186370f1e2f0c9298b7d265a3dc40da805e837b3fc49af805f0aae06d63288bca81c7058c1d7872317aa038c3d98739097a2ef423282fb0aa2308a071d07521be038c531403f834e1bec327872326be3dc402f81b502921ea401f41b58aae154c5e58bc711ae42dc57641a78e52069a0d8c1fd0b3d069e32785ed0ab61cac425864f0bda154c85b864b184206d458d86cd129a2f4c0d88f13078e09542a686cf034e0f2c62984d708ce14640ae87f483632c6c36683b30c9e17b45bb82c50a9a06c40d341b58e5628d20d3c64f10a209820d2c04d273e042c359802f009a106c282418f802e13d427d8e1082731c8462e413381761c9c1aa412b963a1c7458d4127858a0ee426b8f2f05f6135c9b7412588ce10b482f916682432afc0e38e7f033e379a08fc1a51cfe4a8474f411b92a6068c19f41198246)))) (q (q (ReplayFast.packedGroup 6 0x269a0fbc00b188d07d60058a6083df002c5dd41eb80162f4a0f3c00b184107960058a0083c7002c5bb41e1801630d20efc00b13d107560058c0a83a7002c58f41d1801626e20e7c00b13f107360058c528397002c62f41c9801627f20e3c00b184907060058b7a837f002c62b41b58016307a0d7c00b162d06b60058bd68347002c5df419d801631720b9c00b14c905960058b728293002c61c4135801630c2097c00b0751049e0058ac881ff002c4c940fd80162dfa077c00b138903ae0058b2881d3002c5d940e5801625fa071c00b13e503860058baa81bb002c60340c78016199a061c64304960a8c19383d081731a0414e83328163002c87a403585a600d2053c00b0a9a0c32007c7cf001d029605289a0814706540cc80f701d10226005830c810b002c7e98aae8103002c0e0407b80161c845bb40738026030a037c00b0bd901ae0058c6280cb002c502811d163d016e3548d3080ab0ebc1d982ab159501464ea8404808b18f402485c300d500865f88c46803f0edc1d78b788033046c71d8dd1035e3a7a005c00b0a9a493c00f82a70042019c022801914a213cc85b8a1480330114005854d003e0a9c0108067192e0eac9b2837f0c3e3f0c7b8935f249e039400c90b7141100669318018808b002c2a6801f054e0084033934d0cee155c30f8fc3192e154c7b8935f249e2d645a98a7d165a287c5a2834f0d8218540ee84d30a46182c0af85af164a01bc1458fe68043007c010861f1f860a9c7b88051008a26b44d98c11098e26a2022c051008a007c005861f1f860a9c7b8935f00aa00cc3778553216e0aac0df805b166a2b3c5a384d50d86158c698405b80b6435c46b811d0f4e2ce43fb851680b7131c565405580a2007c30f8fc3054e3dc49af8a7914fe30442638a7680a3011400f800b0aae325c1d5802126ca0dfc7b8935f054e00cc30f8fc30aa6091485b805b02c6019402a882f10ae2a4453385e500a101961228f0f0f5e1e943cc87b10f260b0c0328073202a0fc4038406585860b3c86b8071182e13cc5ed405b897e22ec02d914705861ebc3cc807113e2037427989d280b7017c44d898880ab135426b8a98808b002c00f861f1f860a9c9af924f008a42dc503404580163dc4927831f0ac6007c2ab8c97075600849b2837f26be0a9c019861f1f86154c85b88cb00aa01144b78a1d11ae073a022c04506ce058c4b984f312d90156524897d14320144512404591a21ebc3d984410e721b0451d897525ce28ca00fc01f0042002c2a9803f26be3dc405d81c9249e153485b84050d8627540228055150226d45a58c7711ae2d8202ac6c303921bc402a805b024e263c9bf89ee80b730a49318aaa80ab2a949bf8c14808b293c4bd8a23148e1bbc09340218ab6002a00fc407001500564d589771331002e005935f003e1abc7b8852b002a0e7c9b28020802b493c00f86af26be002c7b88045098e130c9b2837f002a1c8402f807b07620154032872100b62f0c23e8a3680b70ec40cb88b500b501565d4831f0cd22f2a00ad35f008a130c263801f0d5e1a5c00586ef0a563dc437d80ff002a0994075812f00aa05943a78bcd08ca4b8c30d84d5048a0b0c044808103a630fa040c5650d7e24a203dcb2716c62cbc0cb8b3e80cb28bc5be86150c76038a022c01f0d5e4d7c005852b1ee2008200fcf7126be007c9a6800b0a56008616f803f0171007e7c78f71003e029c284401f8e0618b42fb85ef0e0e4d347c7935f001614ac0878189003e0084259832f16e2070c09840218e0e0e7c381862d0bee17bc9a6935f1ee20084941822f008a0aa2010cf7126be4d34381862d0e0e0e7c0108045875600fc05d82df1586297c622926316e900868bb8702803f46cc8da8fc1099e20fc25982a28017002c00f839f26ca25c200fcf7101fa002c927935f003e4d941bf82a700ce008400cc4c70031008607e800b249e4d7c7b880e50e4227ac5588a5316ba30dc1d79262803f039416f801e803300645d0401f93d62ac45298b5d036a30ca00cc05f14a230ac23e8b58801705249b280fd0c3e0084927800b0316123c647400b899a3dc403282a726321524323936526924d3433f86770c3e130c051924f26be1bcc00580190e4211cc03d801f0082031c0228155038d01161ab81fb18fa020403b815702e6074407080450399007e1ab831103f60a744788327185e007a03dc07b136d007e0778085003e120c6c6408592be16fc09a80e11d163a3c3d58e411b16072c3a18189016202143c38e0f07ee1cba070c48309ea03846c2413583a2375a077c3f501de068c0d6819d03a2371c09a8de083a3120c27a80e11ae906b60b98db48347067c0d181731c9a04d47174173890613d46c080e1967e2cc407040ef803e120c6bc81a31b05031e02081ad031203bc0f38e5f1d6637cc7108077008900660058f7100ca0a9c98c85490c8e4d9430f84c30146493c390801880830a54063920480334d7c0fd93490de6006403d8041047a2f7c9868191142e04d629c829280f7272c4ef86ab13ad006659f8a2500322d8a020c04100b628dc3558a48808314d40b383d91795002e7b88065054e4c6426585490c8e4d949a4934d0cfe19dc30f84c3249e4d7c379807b00160104079cea507ea3b6a020c6f31ee24d7c927861f054e4d94261934d0cee19fc2a4934900ca) (q (ReplayFast.packedGroup 6 0x3fec070c55903d503660e38721002900be16a802e8193003c03740b981c203f4074830303dd01ee0158172807300e403d81c0816748f406440a982aa08c490740a78dae169a016c02d07c2029c01683df1d29029e1ea802d805a029c1f68edc814f0fd4016ce9707d63a9a008c011005a072a008c1cb0736298c30c839700be08dc00e80a71406029461b896112ba2f543dc80a92126218c42e87990f4a3e9c79885310cd6136426d815b02c2437458e83b304be441c86781d9022e0042054c0a5186e072c2a08bbd098e01ba053c555039600740528c37002a34e411b8f7d00de004c5de40a58a9e04dc0bc806f014a051c5de40a5a61e15240bc80b506fe0f34501801500be072c11b847f163a0d5c94382c121ae1e8c39b8797132e0ba460480fb00fa064406a81a8812b0ad408940798396007401f80bb0a9e30dc2638bbd00f23df403fc555002901e60e580951812153c61b803f0176131c5de8541003a0d8403c84c3014a32943308b1d17aa1a5c35082370016451403f802b242e05ec2e08c6c814b072c61b854117aa007401f80bb0c861bac2aa83c9002a3df435080b30016430462a40958aaa153c61b81cb0d46007401f80bb002a3df47b5407f8222187432181e9273e069434584ab0b32064203cc1cb0c2e3daa030c1810b91014604480610e4e01442a689e680a301fc04480610e4e154c00a801d098e130c32e865b138601442a080791efa175c4f88697101610542c4407f81120184393863f0aa6005400e84c71386130c02880a713ce15042eb8079101627c4388861d210a197c5b489f680f31a847be4077980203ca030c00f00c20f1c0e8406189860d8426380ef00a207440f2803f0392127423f8061216e08e42a98203216e07ec071869b0ac601dc07292e109ae15340ef40778c7e1bd426690a5056615ac125901b08be47841518ea30465018601f81c903ca154c10186c1001e0eac37a81d1216e08e40fd86b3069203c403b80e50306186c1228ff900c21ec431c87930b16073a03bc1f3099a42941ab82f3021e0562030c2c500c222fc7fc80ff03e20392030c4630f621ebc3f087a5063a07f42ae81cf00ab10b424f405191fe0802020c91717f23232015c02b0ab60102015c02b00831c9c38e8a628057014400783ab0056010400e805d0e4e28bc02b8a2480a31ca4263839880831c9c4be402b8a9a1c9c528401d8056010400e811b00dd010602e802a806304440cc9087015200c2015c02b070a00e6393871d16f100c608884e109c6096c026402b870a00ac15580ea805723dc394837f26360e6200ec38f00c1005600a801d169a079c007855b0756277c018854d0056303a018c2eb03cd00b626182ea8057037c2638920803b017400acc230e3a079a007d0b5005642dc01881330996156c37a90b70a9a192c402855700820ad40288079001e0aa410a802d098e0072007c041056a42dc2ad86f5116e014403c85530486131c0f6800f1f3e063a007c5570aa6201432590b70ab6153485a802b007e00c40078039142e241c21083f900aa01dc1bf804700ce08242a0891d043a08aa007c3d3014a12fc00a82390446003c30b8c7a80f3192c402802504ae300a028c6f50529010685b855b100a155c57880d9018a009412b91f9026100c685a86850cee42dc2ad88050aae1bd4282813f00a200c457880d9018a328c02040518ab642dc32588050aae01e403f8095101900c685b855b007e101405d90b50cee1bd42a980f1005620140288031049202e408e90611cbe1b94729413fa16a42dc34286770a0a156c37a855301e200ac402813f08b6216c05cc03f080a02ec02880310492047405c413fa16a415c265810f057100be34982d7081200ba02ecf13078e00aa018c03f01761c9c0e4402b8aae1a1434390db005606e4341815080571b4c2a686d10ab61a1c86d8f9f209a155c01586cf040a062c0168445263e06241ab803100320f6c1f9805c80630d5c45d80311bce0f846e84031827e08bc74f8d891d4a38ec705873d044200c2117c64d07c236520a8c1510261081612a864b0d9e3dec154822f1489046e1cb804e8173398c3708e5e80571b4c3688687078e413486d837f02b60e5c0b6817906ae050c10280b9124200ac39389de8057081436886d31f3e04c437a802b07661c9c57e402b9d3e046c12486210055081636886d31f3e04c410282030766155c74f8151023502e654a842f11b5006e37b86430c4615ac12582b3116e11e423d901d054602e41e8820f003505de0bb828681d72c9c39380ea84cb1074087804884c731ac0a4426184aa0f04449425f85824be2032c065038d092601f80bb0e4e0922126c54b097206e48f841a1909e2e842a1806682ff337467b81a11ab500860b282c5035d006e37b817f0035002e00580208267002c09940438016010a124c00b131904e600581388257002c09540938016024a123c00b1fa10036005800c8413002c10440e78016039a056c00b015908fe005898a847b002c539423980161d5211bc00b18f105a60058168846b002c557422d80161d8a115c00b0d6908a60058c68844f002c5d842258016283a111c00b0ae1060e00581828443002c3b3421f8016306a10ec00b2201086e00590168433002c625420780162592102c00b15fd080e00589e08403002c4e641fb8016) (ReplayFast.packedGroup 6 0x153408a804700a203fc07982bd0352015c1f989790dc6068202bc10f0222073c112812f0081011e0ec8279008e0fac0204047825e0be452e40298a9a00a402381870dea045c48380d3001e06241fc809902c202cc099859903d204940f2923d0aa647f465380d101f6021c07980ff02b61c54028805703f208942df806b02960334051804b09e2085c04b86e1044e3f34015814f028a01a204bc9311dbd015e37a811101460332023c54d120e154c8fe80872566045c069815b001e1c542ab821b00a20eac09986f5012e02f42ff830b024a07a41bf850701ee11d407a8449057e011c15583670f661ce400b806708ca015c8b3822a802f005c1f98e1a812f07bc0ce81d9025e0662043c6f50a9a045c48380d303ce0264043816f03d9021e00787150dea1534099813d0bfe045c48380d303ce02640c280ed017a06640b7812e808f03ac0238921010e0d9c26980970f621ebc38888470d4602e2067c0d5019d07fe1ab80610351031e063844883df07bc09788a083df09a41358198834b04bc434418f832209d49544165807e0412041d0570a0e29a41fe85a080a7138c841404f80a60e6c01f804e80a700fc0b2818f00a6020a0c7c39b243a0e6c09b805d06be010c049808100c20d5c29e8ee707da3a920b2c03f002505361ff8ea280a705d41af86050736093c37c811d034a05940c381ff040a014c0a6830e810704dc127839b02561be4041816f034a048c751818e834306840f081ef0a7a0372022c0f3008906760ce81d9011904a609e829c820f1c840fa4051807e0142077c129079e01ca026c337009a042c083850480c308f403080ef0a9a2c12106c6170b1d03be01f823d059e1c74393807901de045c57140618e3a4a1a010c0610041004e0098020812b0254010405180a2008200dc01b0041046e08d80208187030c010407380e60082104c71b0041011602280208207040c0104205a71e0082004c0090041013e027802081af035c010420392ce0082002c005004103e607c802080a7014c0104201911a00820ffc419004107ee1b980208143028401041f39f5e00820f4cca10041079e329802083cb4d5c01041df85e600820eecf9700410766847802083a30ae401041cf853e0082041c08300410726106802083774ce401041b7860a00820dac645004106be2ef80208357429401041a5a06600820cecaa30041063e2fc8020831706ec01041839c9e00820c0c5c9004105f62ec802082f74304010416f8ad60082089c11300410596934802082c31204010415d9fde00820accf9b0041055e2e0802082ab171c0104151856e00820a3c65d0041050e32d8020827f1964010413d8cae008209cc655004104d63218020826718fc01041318c7a0082095c623004104a63108020824b1874010411d8566008208bc4c700410416261802081ff133401040fd856a0082079c4cb004102b61bf80b5015903c634c80f081df017407740f18d4a017a077c0ef003a08f2077c00f0ab60eac11e88bb00ae0aaa074c357002a050c390872700ca0394725402f897600ba010c3990041037e1d780de81c70e1c23e40bb84a602ea030c13d00c100c61d0803081b3153c12640d38a72034a064d30b048d014e129805280274c8c00940038c06000a060c1ff07a102fe0cd8320817700949ac405b8ac6016a047c01d06c501be275925c804301bc2a98021035e0b7c85b819c810b158c99b4021810a00842ad81c880430c440cd82df033a06d420281c90042153409a4021801e0eac02e84d7023a05940108163218a1e8c13780ba81131af43638014810b04e405d406b96923aa2034c94b1c710046035800f01120ebc1db83b300de00e403c82d1002201c4449815b037e09fc0ba808504aa224c32186f90db2130c9ac8fc900d2082c0898719025a2bcc22b8520810b003c0e5806f09860212008c00f0e4e004490e407982561c9c0e94071838243740e9406b80e2003c037806b21ba004a035c00f00720ec4035872700f101ae0078039076201ac03781cb0a9e130c0478555008600dc35d86d7038e119c0df842d084e1b840be408f801e010c037864300720ec40e586f100d601c41ef83db07c2130c2aa8037038e1b0426b84cd0996023c09382c30d3e02fc09481c5018219fc346869301920acc08280cf825e0652064ce931d32055c2848168817f02fc15c812f1d2903068698341037e07f48ef408f8592033c098833b02520ae2038c0c9001e05b401c83b100f2003c0b6806b00720ec40b780430e4e130c0388036810b00dc31c80430e4e04940e3407188ce056c0db8555038e1b0426b91671016202415087110fe6049c16490d3189a06fa035c0390762111c042403798b601ac0d6401382da0f1400988e504aa1be42aa80371f2e071415a808f0cf100de37c816d04aa0f144728d39002649f434382590aaa190c38b80e301b215642a789c1006e03040748071001903a633f832309020d5c09840e5843205cc0ee812681c71c744e0855b0e4e004204bc6c10d9a2b8a01bc6870cfe0f1432182550356207430e8f93027a172401b8097055101c628880710e1a0386390812a80e31c340b6927d0d0e0afc33f89c106fe004c69c88e5078a190c12a80e30e4221cc43887990a9e038402f81e1045207d411e807108ca07dc0ae881d0399038e06c8721076a))) (q (q (ReplayFast.packedGroup 6 0x11e429c840304220a1c079810b00a500d601f8117007e017404b8035020200840608303104a205c84e80a30b66003406986f70006184c2bd840b0a9e3a8c07f813502de04740d5901d137e4e2201ac03f001a034c26f80210182001c05c86b31ffe000c03180a3009a142428280ff006a0992031c463085a18e42b286f1048a186c2f9405d801a034c0b28021227a2b8402e8f05016d01760b280b3001a034c05e8111191602642338021018e030431c842d20ba10b423386c10fea145437087508043059401f80070172003406980c70a9215549c9809900a2025c0b183af00ce2aec07d81d7092641f428386b301ca05bc09180f8800f00fc00680d306220d8437c82d1000e4c8c28585d5018e013c04b805701ca0d3c0b28071243a03bc09a83bf04aa05d40c480bb1e7e020c0fc80a900223b0a003c03f002600fc00380b3079a0264060836106220144038813504c20efc12a81751f9206c405b4007800e0dd404b4007807e001c08080c7079a013c05180c101320d84188807101de11540ad8003016e119484e915b22cd001e010803f001a034c09286f926460efc86e8255243a05c40c4818b041e001c9cf4021807e04941e6804f001a034c08b8135264606041df90dd06ea408c05d817503f500360b2809b0182134c05984f100c6040400680b7018e04ec0af400d807e1b5c098806302021a9c010800d026e02e42a780510136030426980b30082000c27880c702761b043f7808b012e4ca43f8805c80c700fc010800d026e02e404d84f1018202cc063813b0d3a01ec37884d311f211442d782c3212a025a010c03f01360304020800301660034051806f016e1594216863900c6049406388350fea4a9401080b880c701bc05b800d0a9e014404d80a3018202cc020800301ee040403180b9261e029a031c4130d4e18e421686cb0aca186c26984630de2091464292a5087a021440c87f50abe0fec163858110da146425284a103b616d4031406f801a026c37b86d7014201bc34440a18142040405180a7812e0104001800d01c60f3405c40a1807e05ea04dc549001b031c05380c1001a03b203dc17b016d003604c800d013602e402080c900061a7426a84f103364c5c929813f101201ec16487e7074244da04dc03f013603bc001409b807e028423f82d10df2003409280a70182026409a818104aa098486e83bf24de026c05b815b02e21afc816818b101602cc1ff8f3f0e2218e42ce858c814300fc05380c10db2003409284f108fe02ac02793230df245c412a90dd02ba06dc2489036801b00fc278800d023602e401f8099014e0304020800308ca032408080a10146494c076c55500a1029e01f81170a2213c409d80c70d82026400180c91e3e040401f80a7020a02ca053c03f037a23d405b842b0262055c053405d80ba20d2045c03f0116036608b80028117022c01880c3808614f4040408b8a9e4d4401f801a808f1cdc3d689970e4e022c2a0801f807e020401c804309be153c028801f210e03fc02f80d91d82056c0ac811d008e030c52e408b8e6e185c393899710561c0438e808101da07c407840238046022a033c02300cd0176011805c80af008c02b403b804600ea013c023004d003e011800e8053008c014407b804601ea023c023008d0196011806481d3008c07440a580460292038c02300e1039601180e480f3008c03c4039804600e20a2c02304c5006e011801a8187008c061401f8046007a005c0230015010e01180428103008c0404037804600da06bc02301ad032601180c8801b008c006413f804608fa09ec023087d04ee01181688267008c11a4129804641c2093c023043d046601185908213008c1284107804649ea080c023043103de011820681eb008c1e840ed80463122075c02316f1039e0118c3681c3008c62a40db80461582069c02303a9034601181d2818f008c0e540c18046071a05cc023038102de01181be8167008c0d640a3804605ca04cc0230291025e01181268127008c5314091864e0812026c6b3191601340858176811707dc3908218810f1be40c9850706de031a035c05f0702078a034c1a725b1019e093869f03820b0c07386e880bb10ac2168f05037d000e001805d0046068a001c0930e52000a02ec70d01250026004801d00ae009c1c6806c80af0074093838d02e500be4e09039189e065488680d5052e022c017400980ba0892002c0050012464a01dc04300760202023c135023a03040ac4041807e045a014c3b70766074a013c10702e5008e01f8002802f0ebc8a3400f81c201e2001c55b00ba155c0148041032244340c9800f0e2a154c2a681330dea005c08b802301b6063c001809102c1008e08b805103b203fc07981ed025e080401380230a0e13bc07a869514b9005e01480410326155c0c8910d001e1c5402885530a9a04cc37a85af008e045c02b827b0232408c07984b700d223c409d83310b5a01dc283801700ce02dc116406983260e8403440578dea04cc0148041032203fc08b813d0c49011e0c88275027e036c08b86248083011c0a380510052003c2a98ca700ae01040234069a16e07fa020c27914ba0fac488804080af011c00786f50251011e014800f0e2a155c2a9854d02661bd4023910d052206540ec812f0202481408881092501011e0998117001e154c653802900a2) (ReplayFast.packedGroup 6 0xc0b280110df20f3412a90dd0026030c0ba8021005e06ba010c03f012a05340b04011807e0b64097800b022e002400888a101fa054401c8165006e000c07981130096043c16680c30102153c2a1805100420002008c03f05b204bc0058117003206d407f80f3034a0044105804b0199004601f813500320b640f982a3079200bc0674009807e00240288025023a004c16c812f044a00641e480111df5009601f800b0012014400c83c900260b640d5812f0059002601f8009001606d401f8025003200a41958329001207ca014c0770013006416c80330012437401f811d025e08946f78e81033e3aaa004c19b004a002401f80f303a200fc09c81170052006416c8153259e035c37b853903dd002601f817900320b440cd8025009e00a416c816501b61b6409680ff01e6256419c83ab06e2002477383f3260500ce0cd802f007e066c148811d00320b6486e817f025e040c0ca402985b24c32012c03f0052011c11d819b05b203fc0798143004a00bc101811d025e00ca012c03f008e00a407980ff057a045c16c8115142e009443483710349011e01f80290032002c02381b5007e02440ee4047833600bc01f801921ba041400582d9035604bc05f40338096064a014c03f0052066c00c800b05b2045c01781ab21ba033a017c03f020a1c62014c07705b20094014812f044a396a014ca17077e0062012c03f0239006601f81170016009400c81ab0119006601f80ff020a00940dc815b022e000c01b800f08c600642a7816d0aaa010c01c8381021201a400a4019801e056c00182d900c20d5c005805100322ff47cf80af0a2215241bf8129008630f400083b70c761b248238b031dde3bac70c84db08a63f7a00cc05100c20d5c00c812901ea266c0278008804b00942aa803f004a004c01f802901fe045c16c806106ae002c0d5812f044a069473e8e9d1bca27fc14181411ca100a601281c30051009601f80290756045c07f810505b201841ab800b00a203d409a86f9009e011c14891e905320314101802f03220094092837f01f606cc0fc82410226043c019800f0582013417485490f2a03a43d090cc809b000c0618076808f00fc02786f900a203cc07f811703522ff428d81910d22123c10081250a76021c28f80d6805300fc08b80ff05b201841ab802917fa0644906812100a2011c00981a4808f00fc022c00b035500a601f800b035600fc16c835700c2047c02881c5022e03540ca8013025d00860b381f4803f135c296400b807e059401b800b00021c842d7801f02ae073401481e108ce1b140aa81250c760b640898021007201ac3da80510ea201fa014c54f0a92014400a83b7184e3fea010c03f00ea16bc00982550302003480d862710e61c44421811703fa00a200fc00b00021c842d78023003e009c1e18ed71ffa00e440c800f04c23c340e6800d0c4d007e0b280370b5e002c020800308c6008c35480010e420b64027803900d60ec4010801f10e63fec00a854903c240bc076401f807e092c08e812b0c2616bc00f4021807e092c08e812b0c26118c3d8801f9fca3e0c436857d01ba075c07c802104f9002e0b280370016005e0208002801700fc00b872702ca002c00f85110e3a007435285af1efa2fd40a281070dee153c052805100720f0c01580470f46209486b884d00f20384026816e803f00fc00b87270e3a05942d7800b002a1524073855500a2007c04983c30a1e3ff401c854100f201cc001401f8e4e1c7400a854901ce013c020803901be000a00bc03f0e4e1c7400e86a502ca16bc0aa8157006e038400b802b009e00e4161801f002a152402280e710ba3cb48a780ec803f1c9c00e86eb109a251441287ad00ae007a00bc71d0e4e03843528055002a213441287ad00ae05142a780a500a2005c01c4057807e00747be80d880ab0b64393871d0a92039c12e80550722020202ac03f00b240f44de810f0225014e2a48014808b00fc0008549028a083406c4029851e0812010c09f031a1fe4243400d807e0edc010400788b644f2000c03f000e04cc02980d3006a0d5c00686b3018e03441a48125000200a4022907d00a2032c0c48054805300fc00080c7000e04cc02980d3006a0d5c00680d10692049408b804500a2019403e80291ca60dc402ac181203a06a2022c03f000e004c0994001807e031c003813300a6034c01a80970d3e03441ab804500ae003400080b501320154060809d0041015601f86b320fa03fc166810f03bd014e0038133018e034401a8118801b0034022c04f000e04ca006c03f000e003408d8132806b00fc08d400d801a03040808057007e001c06880c70d86025c1a382c101460d0c30087950b5e16cc3d080b7030607f418e800701a20ecc076400d807e001c06880970146040400680c706861e543d0813321ae00860098050801b003404c837f016a049a006c00701a21b3404b80a30dde135c02d4007818e008406080350132135c00380b900ba025c16186f10d3e003405b8e1d0fbe059405984670c720152006c03f00ba025c34f802101821b0401a809909ae001c05c82c30de200340698213037608242d781570202158c3bd88191dae028c07f80451d46045c0b54035806a05940594035807e017404b8021001a034c24e80c70d3e00d405b81c9042608245708ea30225013601f86d708de)) (q (ReplayFast.packedGroup 4 0xebc0b280370102002400085490016022c06c85430025002e01f800f1d6a0fd41f98ee11dda08ec0894001803a000439080b1007e003400580ac801b00442aa800c8023004402880090102010c38e8727006a023c0754011802e00fc0288001076e003423f80090102010c39080bd10361ce443a8627039a1b54082817d006e065c011400d801a041c006871d028a0074020803d0005003602080030102010c01f810500021c8440d873910ea00640f58001001a004200cc0010e4200e40f5800107620046044938a801f002401f800f021a1c1496b835306fe0e5c1d092dd00a2045c0828003007200dc37883af08c6004489f808100261c74393802b027a00564cb824507d22194969815b09ca0382009c463075e1bc40008027011218ec35b861b048a0d644374011807e035a007c03f0012045c00180110e3a003c2a18541020e44fc0a2400f807e045c00180110c2e1c740078009023600e40848105006e118c0098107272644fc0188015008600ac4c3801e8027007408483ad0f724bec0298144802300fc0078009023600e41d68105006e0004364863b0e2621bc3d68ff9004e022c018803b0017153c00d40098012017c03687270001002601f800900160b6400881ab04490046004837f243a0062004c03f008a00fc0048019022e) (ReplayFast.packedGroup 2 0x2401f8001210e13840888fab227a03fc0078007009221e4020800480030034000930f0011000601f800d0a9e01442a4816500020024040803700721bc41d7800b01ea006c020800308c6004c015871d0e4e185c00a400b807e00342a780510072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26277 : (runProg 6 (evenMask 217) (s26277,get4 s26277 0) p26277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h87 h96 h104 h110 h111 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u108 := (R u112 (R u111 (R u104 Z2485 104) 111) 112)
  have u128 := (R u112 (R u111 (R u104 Z2488 104) 111) 112)
  have u80 := (R u112 (R u111 (R u104 Z2489 104) 111) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26277 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u23 23),(R Z5054 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u65 Z1694 65),(R Z5783 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2748 117),Z7044,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4092,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,Z5336,Z1126,Z1126⟩,⟨Z1929,Z6030,Z1929,Z1929⟩,⟨(R u121 Z2935 121),(R Z7358 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4580 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,Z5482,Z1331,Z1331⟩,⟨Z2171,Z6361,Z2171,Z2171⟩,⟨Z3183,(R Z7778 u110 110),Z3183,Z3183⟩⟩,⟨⟨Z644,Z4920,Z644,Z644⟩,⟨(R u32 Z1501 32),Z5662,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2585,Z6750,Z2585,Z2585⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5109,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1760,(R Z5814 u124 124),Z1760,Z1760⟩,⟨(R u117 Z2782 117),(R Z7140 u108 108),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4274,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1177 87),Z5381,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6110 u80 80),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2951 57),(R Z7436 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z515,(R Z4638 u124 124),Z515,Z515⟩,⟨Z1366,Z5522,Z1366,Z1366⟩,⟨(R Z2239 u108 108),Z6450,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z708,Z4961,Z708,Z708⟩,⟨(R u78 Z1543 78),(R Z5684 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z5156,Z1018,Z1018⟩,⟨Z1815,(R Z5857 u124 124),Z1815,Z1815⟩,⟨(R u117 Z2835 117),(R Z7194 u80 80),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u87 Z321 87),Z4380,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u57 Z1239 57),Z5413,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6190,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 Z3002 57),(R (R Z7481 u80 80) u108 108),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4701,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1393,Z5549,Z1393,Z1393⟩,⟨Z2356,Z6533,Z2356,Z2356⟩,Z3353⟩,⟨⟨(R u111 Z750 111),Z4996,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1591,Z5709,Z1591,Z1591⟩,⟨Z2693,Z6921,Z2693,Z2693⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5190 u124 124),Z1093,Z1093⟩,⟨Z1871,Z5914,Z1871,Z1871⟩,⟨(R u57 Z2916 57),(R Z7261 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,Z4510,Z387,Z387⟩,⟨Z1302,Z5450,Z1302,Z1302⟩,⟨(R u121 Z2117 121),(R Z6294 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3069 64),(R Z7656 u110 110),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z614,(R Z4727 u124 124),Z614,Z614⟩,⟨Z1447,Z5573,Z1447,Z1447⟩,⟨(R u111 Z2453 111),(R Z6610 u108 108),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3422⟩,⟨⟨Z888,Z5027,Z888,Z888⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5760,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u53 Z2728 53),Z6974,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z945,Z5074,Z945,Z945⟩,⟨Z1706,(R Z5787 u124 124),Z1706,Z1706⟩,⟨Z2753,(R Z7070 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z4116,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1158 87),Z5353,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z1948 u40 40),Z6046,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2939 121),(R Z7399 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4587,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1337,Z5487,Z1337,Z1337⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6382 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u78 Z684 78),Z4942,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1507,Z5668,Z1507,Z1507⟩,⟨Z2607,(R Z6782 u80 80),Z2607,Z2607⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z5114,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1764,Z5824,Z1764,Z1764⟩,⟨(R u117 Z2786 117),Z7177,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4296,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1181 87),Z5389,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u111 (R u104 Z2005 104) 111),Z6129,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u57 Z2955 57),(R (R Z7448 u80 80) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z525,Z4673,Z525,Z525⟩,⟨Z1373,Z5530,Z1373,Z1373⟩,⟨(R Z2268 u48 48),Z6462,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨Z716,Z4967,Z716,Z716⟩,⟨(R Z1548 u96 96),(R Z5695 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2661,(R Z6902 u80 80),Z2661,Z2661⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5162 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),(R Z5861 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7200 u80 80),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4392,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),Z5417,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6202,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z3012 57),Z7523,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4708,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1401 32),Z5554,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z6549 u108 108),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3372⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5002,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u87 Z1596 87),(R Z5729 u124 124),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R Z2713 u124 124),Z6925,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1104,Z5317,Z1104,Z1104⟩,⟨(R u53 Z1891 53),Z5966,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2920 57),(R (R Z7283 u108 108) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,Z5458,Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R Z6309 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3076,Z7695,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z626 78),Z4731,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1471,Z5577,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6638 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3428⟩,⟨⟨Z899,Z5034,Z899,Z899⟩,⟨(R u32 Z1620 32),(R Z5765 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2734 53),Z6984,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5087,Z958,Z958⟩,⟨Z1726,Z5794,Z1726,Z1726⟩,⟨(R u53 Z2758 53),(R (R Z7077 u80 80) u108 108),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4160,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1163 87),Z5364,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1957,Z6061,Z1957,Z1957⟩,⟨(R u121 Z2943 121),(R (R Z7418 u80 80) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z485 78),Z4604,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨Z2189,Z6409,Z2189,Z2189⟩,(R u64 Z3220 64)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4949 u124 124),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u32 Z1515 32),Z5672,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2611,Z6795,Z2611,Z2611⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z5137,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,Z5833,Z1788,Z1788⟩,⟨Z2806,Z7181,Z2806,Z2806⟩⟩,⟨⟨Z277,Z4314,Z277,Z277⟩,⟨(R u32 Z1197 32),Z5396,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u104 Z2010 104),(R Z6154 u110 110),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2979 121),(R Z7454 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z538,(R Z4682 u124 124),Z538,Z538⟩,⟨Z1384,Z5540,Z1384,Z1384⟩,⟨(R Z2319 u47 47),Z6497,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3321⟩,⟨⟨(R Z728 u47 47),Z4971,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1557 32),(R Z5699 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2667,Z6907,Z2667,Z2667⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3858,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z5169 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z5865,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 Z2877 64),Z7238,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R u121 Z3037 121),Z7589,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4717,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1422,Z5558,Z1422,Z1422⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6561,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3380⟩,⟨⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1602 u96 96),Z5749,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2717 u124 124),(R Z6935 u80 80),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z5324 u124 124),Z1114,Z1114⟩,⟨(R u117 Z1907 117),Z5982,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2927 57),(R Z7298 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4556,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z5469,Z1317,Z1317⟩,⟨Z2136,(R Z6322 u80 80),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7707 u108 108),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4909,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1476,(R Z5581 u124 124),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6694 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3469⟩,⟨⟨Z908,(R Z5044 u124 124),Z908,Z908⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5775,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u117 Z2738 117),Z7001,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5099 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1744,Z5806,Z1744,Z1744⟩,⟨(R u53 Z2762 53),Z7119,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4184,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1172 87),Z5373,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R (R Z7429 u80 80) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,(R Z4612 u124 124),Z500,Z500⟩,⟨Z1358,Z5505,Z1358,Z1358⟩,⟨(R Z2215 u47 47),Z6422,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4955,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1533,(R Z5677 u124 124),Z1533,Z1533⟩,⟨Z2623,(R Z6834 u108 108),Z2623,Z2623⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z5147,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z5837,Z1805,Z1805⟩,⟨(R u53 Z2818 53),(R Z7190 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z302 u23 23),Z4338,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1221,Z5407,Z1221,Z1221⟩,⟨(R u111 Z2018 111),Z6178,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2998 u124 124),(R (R Z7464 u80 80) u110 110),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z544,Z4693,Z544,Z544⟩,⟨Z1389,Z5545,Z1389,Z1389⟩,⟨(R u111 Z2336 111),(R Z6517 u110 110),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3337⟩,⟨⟨(R u111 Z746 111),Z4977,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1565,Z5704,Z1565,Z1565⟩,⟨Z2677,(R Z6912 u108 108),Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z5182,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R Z5869 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2898,(R Z7252 u108 108),Z2898,Z2898⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4502 u124 124),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1288,Z5429,Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z6266,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3041 121),Z7636,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4722 u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5563 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z6582 u108 108),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3412⟩,⟨⟨Z869,Z5019,Z869,Z869⟩,⟨(R u32 Z1612 32),Z5753,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2723 53),(R Z6939 u80 80),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3954,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,Z5330,Z1118,Z1118⟩,⟨(R u117 Z1914 117),Z5998,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2931 121),(R (R Z7303 u80 80) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z436,Z4569,Z436,Z436⟩,⟨Z1326,Z5475,Z1326,Z1326⟩,⟨Z2151,(R Z6342 u80 80),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7728 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4915,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1497,(R Z5585 u124 124),Z1497,Z1497⟩,⟨Z2576,(R Z6726 u108 108),Z2576,Z2576⟩,Z3477⟩,⟨⟨Z915,Z5049,Z915,Z915⟩,⟨(R u1 Z1663 1),Z5779,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2742 117),(R Z7017 u108 108),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z5055 u124 124),Z941,Z941⟩,⟨(R u65 Z1698 65),Z5784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2750 117),(R Z7048 u108 108),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,Z4104,Z175,Z175⟩,⟨Z1127,(R Z5337 u124 124),Z1127,Z1127⟩,⟨Z1942,Z6034,Z1942,Z1942⟩,⟨(R u121 Z2936 121),(R Z7365 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4584,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1332,Z5484,Z1332,Z1332⟩,⟨Z2182,Z6362,Z2182,Z2182⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7787 u108 108) u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z645,Z4937,Z645,Z645⟩,⟨(R u32 Z1502 32),Z5663,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2598,(R Z6759 u108 108),Z2598,Z2598⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5111,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1761,(R Z5815 u124 124),Z1761,Z1761⟩,⟨(R u117 Z2783 117),(R Z7148 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4280,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1178 87),Z5382,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6114,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u57 Z2952 57),(R Z7437 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z517,(R Z4640 u124 124),Z517,Z517⟩,⟨Z1367,Z5523,Z1367,Z1367⟩,⟨Z2245,Z6453,Z2245,Z2245⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z710,Z4962,Z710,Z710⟩,⟨Z1544,Z5685,Z1544,Z1544⟩,⟨Z2648,(R Z6886 u80 80),Z2648,Z2648⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z5157,Z1023,Z1023⟩,⟨Z1816,Z5858,Z1816,Z1816⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7195 u80 80),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u87 Z327 87),Z4382,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u57 Z1242 57),Z5414,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6193,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u57 Z3003 57),Z7513,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4704,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5550,Z1394,Z1394⟩,⟨Z2365,Z6537,Z2365,Z2365⟩,Z3355⟩,⟨⟨(R u111 Z751 111),(R Z4999 u124 124),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1592,(R Z5714 u124 124),Z1592,Z1592⟩,⟨Z2699,Z6922,Z2699,Z2699⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,(R Z5191 u124 124),Z1098,Z1098⟩,⟨(R u53 Z1874 53),Z5954,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),Z7263,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4511,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R Z5451 u124 124),Z1305,Z1305⟩,⟨(R u121 Z2119 121),(R Z6298 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3070 64),Z7688,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z615,(R Z4728 u124 124),Z615,Z615⟩,⟨Z1450,(R Z5574 u124 124),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6614 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨Z891,Z5030,Z891,Z891⟩,⟨(R u32 Z1617 32),Z5762,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2729 53),(R Z6978 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z948 87),Z5078,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨(R u53 Z2754 53),(R Z7071 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4128,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1160 87),Z5354,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1949,Z6050,Z1949,Z1949⟩,⟨(R u121 Z2940 121),(R Z7403 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4588,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1338,Z5495,Z1338,Z1338⟩,⟨(R Z2186 u108 108),(R Z6386 u110 110),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z686 78),Z4943,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1509,(R Z5669 u124 124),Z1509,Z1509⟩,⟨Z2608,(R Z6785 u80 80),Z2608,Z2608⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z5128,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,(R Z5825 u124 124),Z1765,Z1765⟩,⟨(R u117 Z2787 117),Z7178,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4302 u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1182,Z5393,Z1182,Z1182⟩,⟨(R u104 Z2007 104),Z6130,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2956 57),(R (R Z7449 u80 80) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z526,Z4674,Z526,Z526⟩,⟨Z1375,Z5531,Z1375,Z1375⟩,⟨Z2295,Z6486,Z2295,Z2295⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨Z717,Z4968,Z717,Z717⟩,⟨Z1553,Z5696,Z1553,Z1553⟩,⟨Z2662,Z6904,Z2662,Z2662⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5164,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1827 4),Z5862,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7204,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4410 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),Z5419,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6206,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z3013 57),(R Z7527 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4710 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1405 32),Z5555,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z6550 u108 108),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3373⟩,⟨⟨(R u1 Z814 1),(R Z5009 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1597 87),(R Z5740 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2714 u124 124),(R Z6927 u108 108),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1105,Z5318,Z1105,Z1105⟩,⟨(R u117 Z1900 117),(R Z5970 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2921 57),(R Z7295 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4544 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1312,Z5460,Z1312,Z1312⟩,⟨(R u121 Z2126 121),(R Z6310 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7700 u108 108),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4732,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1472,(R Z5578 u124 124),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3430⟩,⟨⟨Z901,Z5035,Z901,Z901⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5766,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u53 Z2735 53),(R Z6988 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z961 87),Z5088,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1729,Z5802,Z1729,Z1729⟩,⟨(R u53 Z2759 53),(R (R Z7078 u80 80) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4169,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1164 87),(R Z5370 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u104 Z1962 104),Z6062,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2944 121),(R Z7423 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z490,Z4608,Z490,Z490⟩,⟨Z1346,Z5499,Z1346,Z1346⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4950,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1518,Z5674,Z1518,Z1518⟩,⟨Z2618,Z6798,Z2618,Z2618⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3800,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5139,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,Z5834,Z1789,Z1789⟩,⟨(R u53 Z2808 53),(R Z7183 u108 108),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,Z4316,Z281,Z281⟩,⟨(R u87 Z1212 87),Z5403,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6162,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u121 Z2980 121),(R (R Z7456 u80 80) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z540,(R Z4684 u124 124),Z540,Z540⟩,⟨Z1385,Z5541,Z1385,Z1385⟩,⟨Z2320,Z6498,Z2320,Z2320⟩,Z3323⟩,⟨⟨(R Z731 u47 47),Z4973,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u32 Z1559 32),Z5700,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2668,Z6908,Z2668,Z2668⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3859,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5171,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1838 4),(R Z5866 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u104 Z2891 104),Z7239,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u4 Z351 4),Z4480,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),Z5425,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R Z6234 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3038 121),Z7633,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4718,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1423,Z5560,Z1423,Z1423⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6562,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3382⟩,⟨⟨(R u65 Z849 65),Z5015,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1609 32),(R Z5750 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2718 u124 124),(R Z6936 u80 80),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z5325,Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z5989,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2928 57),(R Z7299 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4558,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R Z5470 u124 124),Z1320,Z1320⟩,⟨Z2141,(R (R Z6330 u80 80) u108 108),Z2141,Z2141⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7708 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4911,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1478,Z5582,Z1478,Z1478⟩,⟨Z2560,(R Z6716 u80 80),Z2560,Z2560⟩,Z3470⟩,⟨⟨Z911,Z5045,Z911,Z911⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5776 u124 124),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u117 Z2739 117),(R Z7004 u108 108),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5101,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1746,(R Z5808 u124 124),Z1746,Z1746⟩,⟨(R u53 Z2763 53),Z7120,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4186,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1174 87),Z5374,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z1975 u110 110),(R Z6082 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2948 57),(R (R Z7430 u80 80) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4616,Z506,Z506⟩,⟨Z1359,(R Z5506 u124 124),Z1359,Z1359⟩,⟨(R u111 Z2228 111),(R Z6430 u108 108),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u64 Z3266 64)⟩,⟨⟨Z705,Z4957,Z705,Z705⟩,⟨(R u78 Z1534 78),Z5678,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2634,Z6837,Z2634,Z2634⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3808,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z5148,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,(R Z5854 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2820 53),(R Z7191 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z304 u23 23),Z4349,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1224,(R Z5409 u124 124),Z1224,Z1224⟩,⟨(R u111 Z2021 111),Z6182,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2999,(R (R Z7469 u80 80) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z545,Z4696,Z545,Z545⟩,⟨Z1390,Z5546,Z1390,Z1390⟩,⟨(R Z2346 u110 110),(R Z6518 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3341⟩,⟨⟨(R u111 Z747 111),Z4992,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1569,(R Z5705 u124 124),Z1569,Z1569⟩,⟨Z2680,(R Z6913 u110 110),Z2680,Z2680⟩,Z3629⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z5186,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5870 u124 124),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u104 Z2901 104),(R Z7253 u110 110),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4504 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1296,Z5430,Z1296,Z1296⟩,⟨(R u57 Z2102 57),(R Z6278 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3060,(R Z7639 u110 110),Z3060,Z3060⟩⟩,⟨⟨Z599,(R Z4724 u124 124),Z599,Z599⟩,⟨(R Z1444 u124 124),Z5564,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z6588 u110 110),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3413⟩,⟨⟨Z877,Z5020,Z877,Z877⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5755,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u53 Z2724 53),(R (R Z6941 u80 80) u108 108),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4062,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,Z5331,Z1122,Z1122⟩,⟨(R u117 Z1917 117),Z6002,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2932 121),(R Z7305 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z440,Z4572,Z440,Z440⟩,⟨Z1327,Z5477,Z1327,Z1327⟩,⟨Z2154,Z6350,Z2154,Z2154⟩,⟨Z3158,(R Z7737 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z637,Z4917,Z637,Z637⟩,⟨Z1498,Z5586,Z1498,Z1498⟩,⟨Z2581,(R Z6727 u110 110),Z2581,Z2581⟩,Z3481⟩,⟨⟨Z916,(R Z5051 u124 124),Z916,Z916⟩,⟨Z1680,(R Z5780 u124 124),Z1680,Z1680⟩,⟨(R u117 Z2744 117),Z7037,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z942 u23 23),Z5056,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u65 Z1700 65),Z5785,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2751 117),(R Z7053 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4110 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1156 87),Z5338,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z1945 u40 40),Z6038,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2937 121),(R Z7372 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4585,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1335,(R Z5485 u124 124),Z1335,Z1335⟩,⟨(R (R Z2183 u108 108) u110 110),Z6366,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,(R Z3206 u128 128)⟩,⟨⟨Z651,Z4938,Z651,Z651⟩,⟨(R u32 Z1504 32),Z5666,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2601,(R Z6779 u80 80),Z2601,Z2601⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5112 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1762,Z5816,Z1762,Z1762⟩,⟨(R u117 Z2784 117),(R Z7173 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z251,Z4284,Z251,Z251⟩,⟨(R u87 Z1179 87),Z5386,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2003 u47 47),Z6122,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2953 57),(R (R Z7440 u80 80) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z518,Z4644,Z518,Z518⟩,⟨Z1370,Z5527,Z1370,Z1370⟩,⟨(R Z2264 u48 48),Z6454,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u64 Z3275 64)⟩,⟨⟨Z711,(R Z4963 u124 124),Z711,Z711⟩,⟨(R u78 Z1545 78),Z5686,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2649,Z6892,Z2649,Z2649⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z5159,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,Z5859,Z1817,Z1817⟩,⟨(R u117 Z2843 117),(R (R Z7197 u80 80) u108 108),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z329,Z4386,Z329,Z329⟩,⟨(R u57 Z1248 57),(R Z5415 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6194,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z3010 57),Z7514,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4705,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),Z5551,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6538,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3357⟩,⟨⟨(R Z752 u80 80),Z5000,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u87 Z1593 87),Z5715,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2704,Z6923,Z2704,Z2704⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,Z5192,Z1101,Z1101⟩,⟨(R u53 Z1879 53),Z5958,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2918 57),(R Z7267 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4512,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1309,Z5452,Z1309,Z1309⟩,⟨(R u121 Z2121 121),(R Z6302 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3071 64),(R Z7692 u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z618,Z4729,Z618,Z618⟩,⟨Z1469,Z5575,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6622,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨Z892,Z5032,Z892,Z892⟩,⟨(R u32 Z1618 32),Z5763,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2731 53),Z6982,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,(R Z5085 u124 124),Z952,Z952⟩,⟨Z1718,Z5790,Z1718,Z1718⟩,⟨(R u53 Z2756 53),(R Z7073 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4150,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1161 87),(R Z5360 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u104 Z1951 104),Z6054,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2941 121),(R (R Z7407 u80 80) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4592,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,(R Z5496 u124 124),Z1339,Z1339⟩,⟨(R Z2187 u110 110),Z6394,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3211⟩,⟨⟨(R u78 Z695 78),Z4944,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1511 32),Z5670,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2609,(R (R Z6788 u80 80) u108 108),Z2609,Z2609⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z5129,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,Z5827,Z1782,Z1782⟩,⟨(R u117 Z2788 117),Z7179,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4310,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u32 Z1193 32),(R Z5394 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6138,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u121 Z2977 121),(R Z7451 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z529,Z4676,Z529,Z529⟩,⟨Z1377,Z5534,Z1377,Z1377⟩,⟨(R Z2316 u47 47),Z6493,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3317⟩,⟨⟨Z719,Z4969,Z719,Z719⟩,⟨(R u32 Z1554 32),Z5697,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2665,Z6905,Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z5166,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),(R Z5863 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7230,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4416,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),Z5421,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6214 u108 108),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z3015 57),(R Z7541 u108 108),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4712 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1406 32),(R Z5556 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z6553 u110 110),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3375⟩,⟨⟨Z833,Z5010,Z833,Z833⟩,⟨Z1598,Z5742,Z1598,Z1598⟩,⟨Z2715,(R Z6928 u110 110),Z2715,Z2715⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,Z5319,Z1110,Z1110⟩,⟨(R u117 Z1903 117),Z5974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2922 57),(R Z7296 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,(R Z5461 u124 124),Z1313,Z1313⟩,⟨(R u121 Z2128 121),(R Z6314 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7701 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4906,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1473,Z5579,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6674 u108 108) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3462⟩,⟨⟨Z903,Z5042,Z903,Z903⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5767,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u53 Z2736 53),(R Z6996 u108 108),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5094,Z967,Z967⟩,⟨Z1734,Z5803,Z1734,Z1734⟩,⟨(R u53 Z2760 53),Z7085,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4172,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1165 87),Z5371,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u104 Z1963 104),Z6066,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2945 121),(R Z7424 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z493,(R Z4609 u124 124),Z493,Z493⟩,⟨Z1348,(R Z5503 u124 124),Z1348,Z1348⟩,⟨(R Z2210 u47 47),Z6414,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u111 Z3256 111)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4951,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1531,Z5675,Z1531,Z1531⟩,⟨Z2620,Z6830,Z2620,Z2620⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5142,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1790,(R Z5835 u124 124),Z1790,Z1790⟩,⟨(R u53 Z2809 53),(R Z7184 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z290,Z4330,Z290,Z290⟩,⟨(R u87 Z1215 87),Z5404,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u104 Z2013 104),Z6170,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2981 121),(R (R Z7457 u80 80) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z541,Z4688,Z541,Z541⟩,⟨Z1386,Z5542,Z1386,Z1386⟩,⟨(R Z2321 u47 47),Z6502,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3325⟩,⟨⟨Z742,Z4975,Z742,Z742⟩,⟨(R u32 Z1560 32),Z5701,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2669,Z6909,Z2669,Z2669⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3860,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5178,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1848 68),(R Z5867 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u104 Z2895 104),(R Z7243 u108 108),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u68 Z361 68),Z4493,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5427,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6253,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3039 121),Z7634,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4719,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),Z5561,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6570,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3384⟩,⟨⟨Z859,Z5016,Z859,Z859⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5751 u124 124),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u53 Z2721 53),(R Z6937 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z5326,Z1116,Z1116⟩,⟨(R u117 Z1911 117),Z5990,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2929 57),(R Z7300 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4566,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5471,Z1322,Z1322⟩,⟨Z2147,(R (R Z6334 u80 80) u110 110),Z2147,Z2147⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7710,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4912,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,Z5583,Z1495,Z1495⟩,⟨Z2572,Z6717,Z2572,Z2572⟩,Z3471⟩,⟨⟨Z913,Z5046,Z913,Z913⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5777,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u117 Z2740 117),(R Z7005 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5106,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1752,(R Z5811 u124 124),Z1752,Z1752⟩,⟨(R u117 Z2780 117),(R Z7123 u108 108),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z225,Z4188,Z225,Z225⟩,⟨(R u87 Z1175 87),Z5376,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1977,(R Z6086 u110 110),Z1977,Z1977⟩,⟨(R u57 Z2949 57),(R Z7434 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z512,Z4629,Z512,Z512⟩,⟨Z1363,(R Z5507 u124 124),Z1363,Z1363⟩,⟨(R u111 Z2233 111),(R Z6434 u110 110),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z706,Z4958,Z706,Z706⟩,⟨Z1535,Z5679,Z1535,Z1535⟩,⟨Z2635,(R Z6859 u110 110),Z2635,Z2635⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z5149,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,Z5855,Z1813,Z1813⟩,⟨(R u117 Z2833 117),(R Z7192 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u87 Z310 87),(R Z4358 u124 124),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R Z1234 u96 96),Z5411,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6186,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u57 Z3000 57),(R (R Z7470 u80 80) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,(R Z4697 u124 124),Z546,Z546⟩,⟨Z1391,Z5547,Z1391,Z1391⟩,⟨Z2353,(R Z6519 u110 110),Z2353,Z2353⟩,Z3351⟩,⟨⟨Z748,Z4993,Z748,Z748⟩,⟨Z1572,(R Z5706 u124 124),Z1572,Z1572⟩,⟨Z2690,(R Z6917 u80 80),Z2690,Z2690⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,(R Z5187 u124 124),Z1076,Z1076⟩,⟨(R u68 Z1860 68),Z5871,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u104 Z2904 104),Z7257,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4508,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1299,Z5444,Z1299,Z1299⟩,⟨(R u121 Z2112 121),(R Z6280 u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3061,Z7643,Z3061,Z3061⟩⟩,⟨⟨Z611,(R Z4725 u124 124),Z611,Z611⟩,⟨(R (R Z1445 u96 96) u124 124),Z5565,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u111 Z2443 111),Z6594,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3417⟩,⟨⟨Z882,Z5023,Z882,Z882⟩,⟨(R u32 Z1614 32),(R Z5758 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2725 53),(R (R Z6942 u80 80) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4066,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,Z5332,Z1124,Z1124⟩,⟨Z1919,(R Z6010 u108 108),Z1919,Z1919⟩,⟨(R u121 Z2933 121),Z7343,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z450,Z4576,Z450,Z450⟩,⟨Z1328,(R Z5478 u124 124),Z1328,Z1328⟩,⟨Z2157,Z6354,Z2157,Z2157⟩,⟨(R u64 Z3172 64),Z7746,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z639,(R Z4918 u124 124),Z639,Z639⟩,⟨Z1499,(R Z5660 u124 124),Z1499,Z1499⟩,⟨Z2582,(R Z6744 u110 110),Z2582,Z2582⟩,Z3483⟩,⟨⟨Z917,Z5052,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2745 117),(R Z7038 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u23 23),Z5073,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u65 Z1703 65),(R Z5786 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2752 117),(R Z7063 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4112 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1157 87),Z5339,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z1947 u40 40),(R Z6042 u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2938 121),(R (R Z7388 u108 108) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4586,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1336,Z5486,Z1336,Z1336⟩,⟨(R (R Z2184 u108 108) u110 110),Z6370,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u78 Z683 78),Z4940,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1505,Z5667,Z1505,Z1505⟩,⟨Z2602,(R Z6781 u80 80),Z2602,Z2602⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5113,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1763,Z5823,Z1763,Z1763⟩,⟨(R u117 Z2785 117),Z7176,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4293,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1180 87),(R Z5387 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u104 Z2004 104),Z6126,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2954 57),(R Z7444 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z523,Z4646,Z523,Z523⟩,⟨Z1372,(R Z5529 u124 124),Z1372,Z1372⟩,⟨(R Z2267 u48 48),Z6458,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z713,Z4964,Z713,Z713⟩,⟨(R u78 Z1546 78),Z5693,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2660,Z6901,Z2660,Z2660⟩,Z3578⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z5161,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R Z5860 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2844 117),(R (R Z7198 u80 80) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,Z4388,Z334,Z334⟩,⟨(R u57 Z1253 57),(R Z5416 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6198,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z3011 57),(R Z7518 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4706,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1398,Z5553,Z1398,Z1398⟩,⟨(R (R Z2374 u14 14) u48 48),Z6541,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3359⟩,⟨⟨(R u32 Z766 32),Z5001,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u87 Z1594 87),(R Z5722 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2705,Z6924,Z2705,Z2705⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,Z5316,Z1103,Z1103⟩,⟨(R u53 Z1885 53),Z5962,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2919 57),(R Z7273 u108 108),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4520,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1310,Z5453,Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z6306 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,(R Z7693 u110 110),Z3072,Z3072⟩⟩,⟨⟨Z619,Z4730,Z619,Z619⟩,⟨Z1470,Z5576,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6634 u108 108),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩,⟨⟨Z895,(R Z5033 u124 124),Z895,Z895⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5764,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u53 Z2732 53),Z6983,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z954 87),Z5086,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1720,(R Z5793 u124 124),Z1720,Z1720⟩,⟨(R u53 Z2757 53),(R Z7074 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4156,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1162 87),Z5362,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u104 Z1954 104),Z6058,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2942 121),(R Z7415 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4600,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1340,Z5497,Z1340,Z1340⟩,⟨(R (R Z2188 u108 108) u110 110),Z6402,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,(R u64 Z3216 64)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4948,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u32 Z1513 32),Z5671,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2610,(R (R Z6789 u80 80) u110 110),Z2610,Z2610⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5135 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,(R Z5832 u124 124),Z1787,Z1787⟩,⟨(R u117 Z2789 117),Z7180,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4312,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1196 32),Z5395,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u104 Z2009 104),(R Z6150 u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u121 Z2978 121),(R Z7453 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z535,Z4680,Z535,Z535⟩,⟨Z1379,(R Z5539 u124 124),Z1379,Z1379⟩,⟨(R Z2318 u47 47),Z6494,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3319⟩,⟨⟨Z722,Z4970,Z722,Z722⟩,⟨(R u32 Z1556 32),Z5698,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2666,Z6906,Z2666,Z2666⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z5168,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z5864,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2859,(R Z7234 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),Z4418,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2079 104),(R Z6218 u110 110),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z3036 121),(R Z7542 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4716,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1407 32),Z5557,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z6554 u110 110),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3376⟩,⟨⟨(R u65 Z840 65),Z5012,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u87 Z1599 87),(R Z5747 u124 124),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R Z2716 u124 124),(R Z6934 u80 80),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,Z5323,Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z5978,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2926 57),(R Z7297 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4554,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,Z5467,Z1315,Z1315⟩,⟨Z2131,(R Z6318 u80 80),Z2131,Z2131⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7703,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4907,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1474,Z5580,Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6682 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3467⟩,⟨⟨Z905,Z5043,Z905,Z905⟩,⟨(R u32 Z1623 32),Z5774,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2737 117),(R Z6997 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5096,Z970,Z970⟩,⟨Z1736,(R Z5804 u124 124),Z1736,Z1736⟩,⟨(R u53 Z2761 53),Z7087,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4178 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1169 87),Z5372,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u104 Z1966 104),Z6070,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2946,(R Z7425 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z499,(R Z4610 u124 124),Z499,Z499⟩,⟨Z1349,Z5504,Z1349,Z1349⟩,⟨(R Z2212 u47 47),Z6418,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4954,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1532 78),Z5676,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2622,Z6831,Z2622,Z2622⟩,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5145 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,(R Z5836 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2817 53),(R Z7188 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z296,Z4334,Z296,Z296⟩,⟨(R u87 Z1218 87),(R Z5405 u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u111 Z2014 111),(R Z6174 u80 80),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2982 121),(R (R Z7463 u80 80) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z543,Z4690,Z543,Z543⟩,⟨Z1388,Z5543,Z1388,Z1388⟩,⟨(R u111 Z2334 111),(R Z6514 u108 108),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3331⟩,⟨⟨(R u111 Z744 111),(R Z4976 u124 124),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1563 32),(R Z5702 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2671,Z6910,Z2671,Z2671⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3861,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5180 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5868,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u104 Z2897 104),Z7246,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u68 Z366 68),Z4496,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R Z5428 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3040 121),Z7635,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4720,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5562,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6574,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3385⟩,⟨⟨Z864,(R Z5018 u124 124),Z864,Z864⟩,⟨(R u32 Z1611 32),Z5752,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2722 53),(R Z6938 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,Z5328,Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z5994,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2930 121),(R (R Z7302 u80 80) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4568,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,Z5472,Z1325,Z1325⟩,⟨Z2149,(R (R Z6336 u80 80) u110 110),Z2149,Z2149⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7723 u108 108) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4913,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1496,(R Z5584 u124 124),Z1496,Z1496⟩,⟨Z2573,Z6719,Z2573,Z2573⟩,Z3472⟩,⟨⟨Z914,(R Z5048 u124 124),Z914,Z914⟩,⟨Z1659,Z5778,Z1659,Z1659⟩,⟨(R u117 Z2741 117),(R Z7011 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5107,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1755,Z5812,Z1755,Z1755⟩,⟨(R u117 Z2781 117),(R Z7124 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z228,Z4254,Z228,Z228⟩,⟨(R u87 Z1176 87),(R Z5379 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6094,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2950 57),(R Z7435 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z514,Z4632,Z514,Z514⟩,⟨Z1364,Z5508,Z1364,Z1364⟩,⟨(R u111 Z2234 111),Z6442,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u64 Z3269 64)⟩,⟨⟨Z707,Z4960,Z707,Z707⟩,⟨(R u78 Z1536 78),Z5682,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2639,Z6884,Z2639,Z2639⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5154 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1814,Z5856,Z1814,Z1814⟩,⟨(R u117 Z2834 117),(R Z7193 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u87 Z315 87),Z4366,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1235,(R Z5412 u124 124),Z1235,Z1235⟩,⟨(R u104 Z2059 104),Z6189,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3001 57),(R (R (R Z7479 u80 80) u108 108) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4700 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1392,(R Z5548 u124 124),Z1392,Z1392⟩,⟨Z2354,Z6526,Z2354,Z2354⟩,Z3352⟩,⟨⟨(R u111 Z749 111),Z4994,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u87 Z1590 87),Z5707,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2692,Z6920,Z2692,Z2692⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1088,Z5189,Z1088,Z1088⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5872 u124 124),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R Z2907 u128 128),(R Z7260 u108 108),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4509,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1300,Z5445,Z1300,Z1300⟩,⟨(R u121 Z2115 121),Z6286,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3063 64),Z7650,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z613,(R Z4726 u124 124),Z613,Z613⟩,⟨(R (R Z1446 u96 96) u124 124),Z5572,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2446 111),Z6602,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3420⟩,⟨⟨Z887,(R Z5026 u124 124),Z887,Z887⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5759,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u53 Z2726 53),(R Z6944 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4082,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,Z5334,Z1125,Z1125⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨(R u121 Z2934 121),Z7344,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z456,(R Z4578 u124 124),Z456,Z456⟩,⟨Z1330,Z5479,Z1330,Z1330⟩,⟨Z2161,Z6358,Z2161,Z2161⟩,⟨(R u64 Z3174 64),(R Z7761 u108 108),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z641,Z4919,Z641,Z641⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨Z2584,(R Z6749 u80 80),Z2584,Z2584⟩,Z3488⟩,⟨⟨(R Z938 u23 23),Z5053,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u65 Z1692 65),Z5782,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2747 117),Z7042,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26277 ok26277)
