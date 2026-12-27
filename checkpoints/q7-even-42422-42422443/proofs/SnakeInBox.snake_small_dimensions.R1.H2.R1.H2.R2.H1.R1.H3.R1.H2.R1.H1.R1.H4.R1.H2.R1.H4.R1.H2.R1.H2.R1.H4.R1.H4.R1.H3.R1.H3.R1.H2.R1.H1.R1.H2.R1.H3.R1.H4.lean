import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s15897 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 125358956118106) (lf 90119) (lf 90119)) (lf 1532075) (lf 69825498701911) (lf 3490139)) (node (node (lf 1207006482650996740) (lf 6789122473134578204686) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 34638307581975) (lf 892971) (lf 12080685108)) (node (node (lf 2214797333) (lf 1153025969352065062) (lf 2214797333) (lf 2214797333)) (lf 8412670170696942895236) (lf 958547) (lf 9060728918)) (node (lf 122606218076311) (lf 12396716473473078722576) (lf 3260687) (lf 131953475846196))) (node (node (node (lf 106501) (lf 1032294) (lf 106501) (lf 106501)) (lf 15906349197) (lf 53332287299617) (lf 3457387)) (node (node (lf 1140973581) (lf 108861181181966) (lf 1140973581) (lf 1140973581)) (lf 94905178124557991190806554) (lf 7584194637) (lf 13690830853)) (node (node (lf 10671579283) (lf 17181409340) (lf 10671579283) (lf 10671579283)) (lf 14027399365) (lf 17248887001) (lf 1135039056553410672)) (node (lf 15100813471) (lf 48933972254741) (lf 3277089) (lf 14630469686))) (node (node (node (lf 1630343) (lf 1135032458745249878) (lf 1630343) (lf 1630343)) (lf 131403519221903) (lf 843875) (lf 3391869)) (node (node (lf 1543675923) (lf 1153009475603660822) (lf 1543675923) (lf 1543675923)) (lf 34638576148527) (lf 8523751535) (lf 15301927012)) (node (node (lf 12684845197) (lf 17181573200) (lf 12684845197) (lf 12684845197)) (lf 100344827885064449117683724) (lf 17181941996) (lf 138549069316126)) (node (lf 125906229436579) (lf 53332287348821) (lf 3440955) (lf 138550948364346))) (node (node (node (lf 1646761) (lf 6493929530858903093260) (lf 1646761) (lf 1646761)) (lf 16174686353) (lf 13208364209366475784230) (lf 86870478995486)) (node (node (lf 7822230218758660702340) (lf 17181130778) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 13624713411) (lf 13577312604388730732592) (lf 112159246434380)) (node (lf 34636831121431) (lf 16040845521) (lf 3260675) (lf 123156980039726)) (node (lf 3825606697) (lf 52232909840411) (lf 3342673) (lf 14227783764)))) (node (node (node (node (lf 1138821) (lf 14630764634) (lf 1138821) (lf 1138821)) (lf 12550758563) (lf 52232909938719) (lf 3408225)) (node (node (lf 1187981) (lf 8560009904213916385294) (lf 1187981) (lf 1187981)) (lf 1405154423310975000) (lf 811051) (lf 98964502642695)) (node (node (lf 5972959257) (lf 103365904662576) (lf 5972959257) (lf 5972959257)) (lf 56630687883331) (lf 8389566565) (lf 1135026961925505114)) (node (lf 7010483411371519295630) (lf 16174948553) (lf 3293461) (lf 918833288486420532))) (node (node (node (lf 1155205) (lf 1026932872072429644) (lf 1155205) (lf 1155205)) (lf 1062952877965000844) (lf 12986944728738332016672) (lf 3457393)) (node (node (lf 3288473613) (lf 17181032462) (lf 3288473613) (lf 3288473613)) (lf 855787295844155546) (lf 16175177957) (lf 14228168788)) (node (node (lf 12550627475) (lf 118760007204926) (lf 12550627475) (lf 12550627475)) (lf 1663051) (lf 1024123) (lf 98966650126366)) (node (lf 2617548835) (lf 119311307415701) (lf 3260709) (lf 16107044918))) (node (node (node (lf 79791760605869320014184452) (lf 8412724223781565628506) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 8781505959233624260750) (lf 57731139018789) (lf 3506557)) (node (node (lf 10134659219) (lf 104463671476246) (lf 10134659219) (lf 10134659219)) (lf 69823216705583) (lf 8523735087) (lf 16107044869)) (node (node (lf 12684796045) (lf 17181687902) (lf 12684796045) (lf 12684796045)) (lf 130306155323589) (lf 16980476092) (lf 1008893184392740894)) (node (lf 8412526037914533249156) (lf 53332287332425) (lf 3547567) (lf 9298140900131284402234))) (node (node (node (lf 2885787659) (lf 104463000387596) (lf 2885787659) (lf 2885787659)) (lf 3557187619) (lf 62129454243881) (lf 837765197128482862)) (node (node (lf 47830836371475) (lf 7969849211738563002400) (lf 47830836371475) (lf 47830836371475)) (lf 46734412161093) (lf 132507191877809) (lf 1080976069815566412)) (node (lf 17044242358287) (lf 999913480043151502) (lf 3178761) (lf 11677974574)) (node (lf 11879653543) (lf 12765696388194831515674) (lf 3490133) (lf 14227914836)))) (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 12684976293) (lf 123710025195679) (lf 3424613)) (node (node (lf 25840603766799) (lf 91268994875406) (lf 25840603766799) (lf 25840603766799)) (lf 1531963) (lf 1941707) (lf 12483338298)) (node (node (lf 14563877015) (lf 1153025970560024632) (lf 14563877015) (lf 14563877015)) (lf 7047028807) (lf 7852564533) (lf 1135030260460388448)) (node (lf 1297054836638023696) (lf 123709085556937) (lf 3227927) (lf 1008905281033994292))) (node (node (node (lf 1105927) (lf 1008926169741606998) (lf 1105927) (lf 1105927)) (lf 34637904994343) (lf 123710025113761) (lf 3424627)) (node (node (lf 9731956877) (lf 104463537258516) (lf 9731956877) (lf 9731956877)) (lf 12685107381) (lf 16980484325) (lf 1106006)) (node (node (lf 14698373275) (lf 1153043563148984382) (lf 14698373275) (lf 14698373275)) (lf 14698520779) (lf 2072701) (lf 112160789856286)) (node (lf 11208532131) (lf 14295793812) (lf 3244337) (lf 112162668904506))) (node (node (node (lf 1646727) (lf 1080983765792981082) (lf 1646727) (lf 1646727)) (lf 1369121227842846736) (lf 107598678076771388835266596) (lf 3408255)) (node (node (lf 10182836929063844724740) (lf 17181098006) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 69823216607263) (lf 1974385) (lf 16912523388)) (node (lf 103364428988556) (lf 1062963875027697804) (lf 14093884496544365527102) (lf 1008893186406088734)) (node (lf 56628540203047) (lf 15101272277) (lf 3260743) (lf 13690912844))) (node (node (node (lf 10403045515) (lf 17181016076) (lf 10403045515) (lf 10403045515)) (lf 29140480991253) (lf 15638241481) (lf 918829990555516974)) (node (node (lf 711652314142883974) (lf 114359947362336) (lf 711652314142883974) (lf 711652314142883974)) (lf 117111747289283) (lf 141303419117745) (lf 116557293076564)) (node (lf 52228882882575) (lf 1071978770662473870) (lf 3293449) (lf 8412553066105004310580)) (node (lf 12416524453) (lf 14899962010) (lf 3178841) (lf 14630469718)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 11879620749) (lf 1843297) (lf 3424615)) (node (node (lf 9961448981879765196806) (lf 103363622961166) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 94905178124558541550665770) (lf 1663147) (lf 102263641784378)) (node (node (lf 14564139161) (lf 114361826410556) (lf 14564139161) (lf 14564139161)) (lf 7047094345) (lf 2105529) (lf 1135032459483644004)) (node (lf 10625756950164884619280) (lf 5839167571) (lf 3522847) (lf 12482723894))) (node (node (node (lf 581639) (lf 119855223881814) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 1153045214564909216) (lf 3449251)) (node (node (lf 14026940557) (lf 17181081620) (lf 14026940557) (lf 14026940557)) (lf 1548469) (lf 2072813) (lf 15033171973)) (node (node (lf 10805797013) (lf 122059079008326) (lf 10805797013) (lf 10805797013)) (lf 14698504387) (lf 1711436586065756220) (lf 123155906297886)) (node (lf 55528894308389) (lf 52232641372183) (lf 3277113) (lf 123157785346106))) (node (node (node (lf 1646725) (lf 999887084851019808) (lf 1646725) (lf 1646725)) (lf 16174686383) (lf 127558718357668) (lf 3539327)) (node (node (lf 14295408787) (lf 1153009475872096282) (lf 14295408787) (lf 14295408787)) (lf 105015844126878) (lf 13577312605488510992464) (lf 1089662)) (node (lf 18144022454287) (lf 14966989003) (lf 141304224686305) (lf 11677384750)) (node (lf 2751782949) (lf 15101272265) (lf 3490125) (lf 13691043916))) (node (node (node (lf 7453250302387237781643) (lf 1153003977508569102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 103366442524820) (lf 1080992018976014504) (lf 1080959577141149742)) (node (node (lf 1677910037) (lf 1153043561135718432) (lf 1677910037) (lf 1677910037)) (lf 125908377215173) (lf 9445818464107209818288) (lf 119855827861590)) (node (lf 122606352326811) (lf 62128917192781) (lf 3260685) (lf 119858847760436)) (node (lf 1400875) (lf 1826911) (lf 3359067) (lf 16107044950))))) (node (node (node (node (node (lf 155655) (lf 14630568026) (lf 155655) (lf 155655)) (lf 1400971) (lf 53332690001951) (lf 3539291)) (node (node (lf 1155211) (lf 7969714093854136991758) (lf 1155211) (lf 1155211)) (lf 11437260579666835947558) (lf 909411) (lf 12080701492)) (node (node (lf 3825410069) (lf 114360350015526) (lf 3825410069) (lf 3825410069)) (lf 8412670172896167501956) (lf 958515) (lf 1026940570734198874)) (node (lf 122606218076303) (lf 15101206733) (lf 3293455) (lf 138550545711156))) (node (node (node (lf 172037) (lf 138554572243056) (lf 172037) (lf 172037)) (lf 846773498378748044) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 2214731791) (lf 114358739402766) (lf 2214731791) (lf 2214731791)) (lf 105015911211163) (lf 8389501029) (lf 13691297868)) (node (node (lf 10671579275) (lf 108864402407486) (lf 10671579275) (lf 10671579275)) (lf 14564270277) (lf 17248886969) (lf 138546921832455)) (node (lf 15100813465) (lf 12544308436063486623812) (lf 3326241) (lf 15033172022))) (node (node (node (lf 204817) (lf 125352782102614) (lf 204817) (lf 204817)) (lf 8781505959783715651750) (lf 811075) (lf 3416479)) (node (node (lf 1812111379) (lf 7010510428015306260502) (lf 1812111379) (lf 1812111379)) (lf 34638576148511) (lf 7584210991) (lf 835589)) (node (node (lf 10805747853) (lf 122060286967896) (lf 10805747853) (lf 10805747853)) (lf 12249124497688531386380) (lf 140754468831420) (lf 10604232734)) (node (lf 12148088997) (lf 48934106603545) (lf 3506491) (lf 12483280954))) (node (node (node (lf 7379454317793767374980) (lf 6494001588452941152268) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1080961229026295952) (lf 1908841) (lf 86870345105438)) (node (node (lf 1237015) (lf 1153043560733065242) (lf 1237015) (lf 1237015)) (lf 111063963566275) (lf 132507192074449) (lf 981896878013235276)) (node (lf 52229017165847) (lf 14966988943) (lf 3416479) (lf 11677777966)) (node (lf 7046832169) (lf 12765696389844703002698) (lf 3375445) (lf 119860995244116)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 11879669925) (lf 69825364451359) (lf 3490145)) (node (node (lf 13758505101) (lf 1153009475066789902) (lf 13758505101) (lf 13758505101)) (lf 12416622761) (lf 614443) (lf 1089590)) (node (node (lf 5973155865) (lf 104465416306736) (lf 5973155865) (lf 5973155865)) (lf 12027664485213765386246) (lf 8389566549) (lf 119855828156506)) (node (lf 8191210140627843104910) (lf 16175079633) (lf 3326229) (lf 8412670159695316156468))) (node (node (node (lf 1220741) (lf 1135019264740130892) (lf 1220741) (lf 1220741)) (lf 1062952877562298508) (lf 1585320401054597152) (lf 3482023)) (node (node (lf 5435957261) (lf 1153043559927758862) (lf 5435957261) (lf 5435957261)) (lf 103366643761306) (lf 16980517101) (lf 14227767303)) (node (node (lf 14698111123) (lf 1153040264614051902) (lf 14698111123) (lf 14698111123)) (lf 6107537483) (lf 1040507) (lf 10603642910)) (node (lf 2885984291) (lf 14497259716) (lf 3309861) (lf 16912449590))) (node (node (node (lf 1187975) (lf 8855446081551400173658) (lf 1187975) (lf 1187975)) (lf 1450033) (lf 107598678076773038304280644) (lf 3539325)) (node (node (lf 10403094675) (lf 1153025968278323222) (lf 10403094675) (lf 10403094675)) (lf 69823216705567) (lf 1974511) (lf 16107217008)) (node (node (lf 846764701211852940) (lf 17181769832) (lf 846764701211852940) (lf 846764701211852940)) (lf 1062963875027697860) (lf 1720444884832075870) (lf 86869875015710)) (node (lf 30239724216359) (lf 12691760790363645214744) (lf 3490115) (lf 1080966173606936634))) (node (node (node (lf 1812062219) (lf 1153025967607234572) (lf 1812062219) (lf 1812062219)) (lf 3959873587) (lf 62129454227529) (lf 837765197262700590)) (node (node (lf 47832447049751) (lf 104464342564896) (lf 47832447049751) (lf 47832447049751)) (lf 55531042086981) (lf 132507057856721) (lf 1135019265344110668)) (node (lf 52228882915351) (lf 1071971074081079438) (lf 3211529) (lf 1135002771931316270)) (node (lf 12416524455) (lf 104576584825607806998102042) (lf 3408215) (lf 131955623329876)))) (node (node (node (node (lf 1597575) (lf 15033417824) (lf 1597575) (lf 1597575)) (lf 11476967565) (lf 15101321375) (lf 3457381)) (node (node (lf 25840603750411) (lf 6789194530728616263694) (lf 25840603750411) (lf 25840603750411)) (lf 34638710399003) (lf 1941675) (lf 12482723847)) (node (node (lf 14563877013) (lf 17181376568) (lf 14563877013) (lf 14563877013)) (lf 5973286981) (lf 7852433461) (lf 123153758814215)) (node (lf 10625756950164884619280) (lf 123709085556881) (lf 3162395) (lf 1026919679543509044))) (node (node (node (lf 122887) (lf 1026940568519524438) (lf 122887) (lf 122887)) (lf 26941189316623) (lf 123709622460577) (lf 3473779)) (node (node (lf 11879456911) (lf 1153025968144105492) (lf 11879456911) (lf 11879456911)) (lf 12685107381) (lf 15906676941) (lf 14630469637)) (node (node (lf 120409073901723) (lf 1153049060707205182) (lf 120409073901723) (lf 120409073901723)) (lf 13758980235) (lf 68727329366077) (lf 116558836432926)) (node (lf 11476983971) (lf 52232775721043) (lf 3309873) (lf 116560715481146))) (node (node (node (lf 1187973) (lf 1135026961321525338) (lf 1187973) (lf 1187973)) (lf 1369155862660448272) (lf 128108474179749) (lf 3441023)) (node (node (lf 10182981059645284720644) (lf 1153043560464629782) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 105015911243935) (lf 62129856913489) (lf 16912449543)) (node (lf 103364831641740) (lf 1062962225558880396) (lf 14093884496544365527102) (lf 1080950780444147742)) (node (lf 783718705347707014) (lf 123709622493337) (lf 3375437) (lf 119860458373196))) (node (node (node (lf 11476787339) (lf 6493920524759159963662) (lf 11476787339) (lf 11476787339)) (lf 31339638464533) (lf 15638241449) (lf 981880385338818606)) (node (node (lf 86871620378758) (lf 118757993938976) (lf 86871620378758) (lf 86871620378758)) (lf 125907840311491) (lf 9445818464107210014928) (lf 1080980467727859796)) (node (lf 86441664369572614550798358) (lf 1712209) (lf 3178765) (lf 112162266251316)) (node (lf 15637749925) (lf 122060489179290) (lf 3211609) (lf 15033172054)))) (node (node (node (node (lf 1597587) (lf 15301853284) (lf 1597587) (lf 1597587)) (lf 15906349233) (lf 53332690018385) (lf 3457383)) (node (node (lf 10671480971) (lf 7969849201842958352398) (lf 10671480971) (lf 10671480971)) (lf 94905178124558541550665754) (lf 130857723052202) (lf 981886982408585274)) (node (node (lf 1269787) (lf 118759872987196) (lf 1269787) (lf 1269787)) (lf 7047159881) (lf 1908953) (lf 125353386295396)) (node (lf 1297089471455625232) (lf 6107603027) (lf 3178785) (lf 13690830902))) (node (node (node (lf 1171591) (lf 1026943867054456918) (lf 1171591) (lf 1171591)) (lf 97318524510351) (lf 1153045214564843680) (lf 3187075)) (node (node (lf 11879587985) (lf 84672461881366) (lf 11879587985) (lf 11879587985)) (lf 16980091061) (lf 1941709) (lf 15033491552)) (node (node (lf 10805797005) (lf 17181491270) (lf 10805797005) (lf 10805797005)) (lf 1679437) (lf 1711436586065690684) (lf 125354929586206)) (node (lf 10773132748219717271556) (lf 12617996333166656897094) (lf 3309881) (lf 125356808634426))) (node (node (node (lf 1253521) (lf 140750239850558) (lf 1253521) (lf 1253521)) (lf 132503030849705) (lf 129757741613220) (lf 1105925)) (node (node (lf 12147957909) (lf 7969849208440028119066) (lf 12147957909) (lf 12147957909)) (lf 12819218590) (lf 13577312605488510992432) (lf 1032199)) (node (lf 34636831121435) (lf 14027415695) (lf 17248952545) (lf 102266258800686)) (node (lf 3825541159) (lf 15101272217) (lf 3211601) (lf 131955086458956))) (node (node (node (lf 1155085) (lf 7969687072256372719630) (lf 1155085) (lf 1155085)) (lf 101167217803412) (lf 909421) (lf 1135002772669693998)) (node (node (lf 2214797335) (lf 1153025969217847332) (lf 2214797335) (lf 2214797335)) (lf 125908377247941) (lf 9445818464106941382832) (lf 123154362794070)) (node (lf 122606352326807) (lf 62127843418129) (lf 3162383) (lf 123157382692916)) (node (lf 3959808043) (lf 53332690034775) (lf 3391835) (lf 16912449622))))) (node (node (node (node (node (lf 548875) (lf 131956025983066) (lf 548875) (lf 548875)) (lf 11745452195) (lf 69825498701855) (lf 3318163)) (node (node (lf 13758472331) (lf 87970459942926) (lf 13758472331) (lf 13758472331)) (lf 11437260579666835947542) (lf 909387) (lf 918833289090400308)) (node (node (lf 5972893717) (lf 122056931524646) (lf 5972893717) (lf 5972893717)) (lf 1630279) (lf 679987) (lf 1026940570868416602)) (node (lf 122608365592731) (lf 16174948557) (lf 3195157) (lf 12080627764))) (node (node (node (lf 303109) (lf 16107159664) (lf 303109) (lf 303109)) (lf 1062952877965000868) (lf 1585320401457315872) (lf 3375473)) (node (node (lf 3288473615) (lf 8191327224318187470862) (lf 3288473615) (lf 3288473615)) (lf 104466222637226) (lf 7315693645) (lf 13691314252)) (node (node (lf 12550660251) (lf 114361960628286) (lf 12550660251) (lf 12550660251)) (lf 15638012101) (lf 17248755897) (lf 138547525828732)) (node (lf 15100813457) (lf 12544308436063486623764) (lf 3195173) (lf 15301640246))) (node (node (node (lf 335897) (lf 131949851967574) (lf 335897) (lf 335897)) (lf 8781442908838841073806) (lf 1876069) (lf 3441021)) (node (node (lf 1812127763) (lf 7010555464011580047382) (lf 1812127763) (lf 1812127763)) (lf 69823216705591) (lf 8523735143) (lf 1089638)) (node (node (lf 12684894357) (lf 17181638744) (lf 12684894357) (lf 12684894357)) (lf 12249124496039062568972) (lf 17181941948) (lf 8043699237328807100446)) (node (lf 15369314469) (lf 53332287348809) (lf 3522875) (lf 954865381355978810))) (node (node (node (lf 1006739467) (lf 6789194529629104635916) (lf 1006739467) (lf 1006739467)) (lf 3691421747) (lf 62129454243941) (lf 86870479323166)) (node (node (lf 47830836387863) (lf 101165807632416) (lf 47830836387863) (lf 47830836387863)) (lf 1613893) (lf 141303419363537) (lf 1026932874287022156)) (node (lf 34636831121423) (lf 16040730767) (lf 3514795) (lf 131953073193006)) (node (lf 7046897705) (lf 12765696389844703002650) (lf 3424597) (lf 123159530176596)))) (node (node (node (node (lf 1335429) (lf 15033221216) (lf 1335429) (lf 1335429)) (lf 12685025451) (lf 69825364418591) (lf 3514795)) (node (node (lf 13758505101) (lf 6494001589552452780046) (lf 13758505101) (lf 13758505101)) (lf 12416622745) (lf 109412288176133264657432618) (lf 1105974)) (node (node (lf 10268893333) (lf 122057602613296) (lf 10268893333) (lf 10268893333)) (lf 12027736542807803314182) (lf 8389566517) (lf 123154362843232)) (node (lf 8191210140627843072142) (lf 15101206673) (lf 3162391) (lf 954862085505450036))) (node (node (node (lf 1351813) (lf 116556688965716) (lf 1351813) (lf 1351813)) (lf 1062952877964951692) (lf 123710025179345) (lf 3359091)) (node (node (lf 3288604689) (lf 7010438369321756573716) (lf 3288604689) (lf 3288604689)) (lf 1548349) (lf 16175177933) (lf 14228185172)) (node (node (lf 12550627467) (lf 122058542137406) (lf 12550627467) (lf 12550627467)) (lf 1679563) (lf 1007707) (lf 102265185058846)) (node (lf 3422855203) (lf 118761551593620) (lf 3457327) (lf 1032246))) (node (node (node (lf 1253511) (lf 1008926171754922074) (lf 1253511) (lf 1253511)) (lf 62125695688745) (lf 107598678076773038304280612) (lf 3359103)) (node (node (lf 10403111059) (lf 114359276273686) (lf 10403111059) (lf 10403111059)) (lf 69823216672815) (lf 16175194287) (lf 16107233392)) (node (lf 103364831690900) (lf 936861435992506508) (lf 1720444884832075838) (lf 8265123216608507674654)) (node (lf 56628003282983) (lf 12691792317210438467608) (lf 3195205) (lf 1135009369135480890))) (node (node (node (lf 2885902347) (lf 107761535320076) (lf 2885902347) (lf 2885902347)) (lf 1482805) (lf 62129454227497) (lf 11678031918)) (node (node (lf 84022336846697872777953286) (lf 1153025968949411872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97926681115941660810297348) (lf 141303419347153) (lf 112159246762060)) (node (lf 34636696870927) (lf 1071978771065159822) (lf 3227913) (lf 1135006070465806388)) (node (lf 15637749927) (lf 122610245001371) (lf 3424599) (lf 138552693194836)))) (node (node (node (node (lf 1204363) (lf 15301656676) (lf 1204363) (lf 1204363)) (lf 12684976269) (lf 14967070879) (lf 3506533)) (node (node (lf 81604190059559036492267526) (lf 96766553096206) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 33539064487979) (lf 1958091) (lf 12483354682)) (node (node (lf 12416458905) (lf 104466221613116) (lf 12416458905) (lf 12416458905)) (lf 7047028805) (lf 2105577) (lf 125353386098788)) (node (lf 1297089471455674392) (lf 132505178579089) (lf 3277083) (lf 1080962875072053300))) (node (node (node (lf 188423) (lf 1080983764853276758) (lf 188423) (lf 188423)) (lf 34637904994319) (lf 141302345375905) (lf 3506547)) (node (node (lf 14026940559) (lf 107762072190996) (lf 14026940559) (lf 14026940559)) (lf 1548475) (lf 1941733) (lf 14630469639)) (node (node (lf 120409073868947) (lf 17181474884) (lf 120409073868947) (lf 120409073868947)) (lf 1794251) (lf 1711436586065756268) (lf 10603905054)) (node (lf 93469629776035) (lf 52232775721031) (lf 3408183) (lf 12482953274))) (node (node (node (lf 1253509) (lf 1026943868799320160) (lf 1253509) (lf 1253509)) (lf 11879702697) (lf 129757943210180) (lf 3473791)) (node (node (lf 10268876947) (lf 7969714100451206758426) (lf 10268876947) (lf 10268876947)) (lf 12819316910) (lf 62129856913457) (lf 16912539772)) (node (lf 1302559) (lf 1062963875027648652) (lf 17249050865) (lf 98967723868206)) (node (lf 92370185240710) (lf 14564368585) (lf 3440973) (lf 123158993305676))) (node (node (node (lf 13624270987) (lf 6493929531958414721038) (lf 13624270987) (lf 13624270987)) (lf 33538661720085) (lf 16175145161) (lf 1008901983103090734)) (node (node (lf 86871553228934) (lf 122056528871456) (lf 86871553228934) (lf 86871553228934)) (lf 125908377182403) (lf 9445818464107210014896) (lf 1080980467862077524)) (node (lf 88521357615247) (lf 53331750395977) (lf 3195149) (lf 116560312827956)) (node (lf 12416589993) (lf 14698496154) (lf 3277145) (lf 15301640278)))) (node (node (node (node (lf 1597603) (lf 16107044966) (lf 1597603) (lf 1597603)) (lf 15906349221) (lf 53332690018337) (lf 3359083)) (node (node (lf 11745353871) (lf 104463134605326) (lf 11745353871) (lf 11745353871)) (lf 94905178124558541550600218) (lf 7584194661) (lf 102263037575175)) (node (node (lf 50031738740763) (lf 122058407919676) (lf 50031738740763) (lf 50031738740763)) (lf 13490512069) (lf 1908921) (lf 138547525812326)) (node (lf 10805829785) (lf 6107619411) (lf 3211553) (lf 14227767350))) (node (node (node (lf 1237127) (lf 1080987063388209238) (lf 1237127) (lf 1237127)) (lf 105015240155303) (lf 1153045214162190496) (lf 3219847)) (node (node (lf 14027071633) (lf 1153006177068728342) (lf 14027071633) (lf 14027071633)) (lf 2072765) (lf 1957999) (lf 15301640197)) (node (node (lf 12684894363) (lf 118761215164496) (lf 12684894363) (lf 12684894363)) (lf 44535388872717) (lf 14020088513050675347516) (lf 10604036126)) (node (lf 12148056227) (lf 12617996333166656897046) (lf 3359035) (lf 12483084346))) (node (node (node (lf 1384601) (lf 2097251) (lf 1384601) (lf 1384601)) (lf 132503030849681) (lf 13208364209916567371846) (lf 138547525812229)) (node (node (lf 14295441557) (lf 104463939911706) (lf 14295441557) (lf 14295441557)) (lf 97322144410151951708749891) (lf 13577312605488510795824) (lf 1106046)) (node (lf 52229017165851) (lf 14966988999) (lf 141304157569248) (lf 112161863598126)) (node (lf 3825541157) (lf 1008925627771322520) (lf 3244369) (lf 138552156323916))) (node (node (node (lf 1206973497100812292) (lf 84671925010446) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 103366241058964) (lf 893027) (lf 95666572345390)) (node (node (lf 3825410071) (lf 96768163708966) (lf 3825410071) (lf 3825410071)) (lf 7822338331541218279556) (lf 9445818463007429755056) (lf 131950455947350)) (node (lf 122606352326799) (lf 62128917192777) (lf 3211535) (lf 125356405981236)) (node (lf 1433771) (lf 69825498701915) (lf 3440987) (lf 1032278))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138553095848026) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12550791339) (lf 69825364451415) (lf 3375457)) (node (node (lf 13758472331) (lf 8191075022739054264334) (lf 13758472331) (lf 13758472331)) (lf 11437260579116744491030) (lf 909355) (lf 98964502642693)) (node (node (lf 3825475609) (lf 17181229094) (lf 3825475609) (lf 3825475609)) (lf 56630687899719) (lf 13651140117477859147826) (lf 119855827959898)) (node (lf 122608365592719) (lf 15101206729) (lf 3277077) (lf 8265060178308352278580))) (node (node (node (lf 565253) (lf 16912466044) (lf 565253) (lf 565253)) (lf 1062946280492531852) (lf 1585320401457250336) (lf 3408241)) (node (node (lf 2214731789) (lf 122055320911886) (lf 2214731789) (lf 2214731789)) (lf 104466222637210) (lf 8389501005) (lf 14227767301)) (node (node (lf 14698143899) (lf 1153035866567475262) (lf 14698143899) (lf 14698143899)) (lf 14564335817) (lf 140753059381432) (lf 95668115193886)) (node (lf 1008894837821472912) (lf 12544308434414017740820) (lf 3227941) (lf 835638))) (node (node (node (lf 598041) (lf 138546921832534) (lf 598041) (lf 598041)) (lf 8781505959783715651726) (lf 59930430971941) (lf 3473789)) (node (node (lf 3422773267) (lf 103364159832086) (lf 3422773267) (lf 3422773267)) (lf 34638576082975) (lf 7449927727) (lf 1106022)) (node (node (lf 12684894349) (lf 127558247841886) (lf 12684894349) (lf 12684894349)) (lf 12249124497688531337228) (lf 140754468831420) (lf 981871586225864734)) (node (lf 15369412773) (lf 53332287348761) (lf 3350935) (lf 1135009369000951866))) (node (node (node (lf 1812045835) (lf 1153018271025725452) (lf 1812045835) (lf 1812045835)) (lf 3959857203) (lf 62129454243913) (lf 810743599498428462)) (node (node (lf 47832447000599) (lf 103364830920736) (lf 47832447000599) (lf 47832447000599)) (lf 46734412128323) (lf 141303419363505) (lf 112159246565452)) (node (lf 52229017165839) (lf 1071978771065159878) (lf 3383707) (lf 138550143057966)) (node (lf 11342766245) (lf 12765696389844702937114) (lf 3473749) (lf 125358553464916)))) (node (node (node (node (lf 1138823) (lf 131956428636256) (lf 1138823) (lf 1138823)) (lf 11879669901) (lf 15101321435) (lf 3375461)) (node (node (lf 1679501) (lf 7010510423617259749390) (lf 1679501) (lf 1679501)) (lf 101716906541208) (lf 1958125) (lf 123154362794038)) (node (node (lf 10805780631) (lf 17181311024) (lf 10805780631) (lf 10805780631)) (lf 5973286983) (lf 7852564565) (lf 1080987064931844192)) (node (lf 1318945) (lf 16174948497) (lf 3211543) (lf 98964502921268))) (node (node (node (lf 1613957) (lf 1026937271729553492) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 141302345490641) (lf 3391859)) (node (node (lf 5436088337) (lf 87970862596116) (lf 5436088337) (lf 5436088337)) (lf 68723570860085) (lf 1974509) (lf 704517)) (node (node (lf 14698111115) (lf 17181425726) (lf 14698111115) (lf 14698111115)) (lf 13758980291) (lf 1007675) (lf 8855274911780210950174)) (node (lf 3422904355) (lf 14497259668) (lf 3211569) (lf 138546921832502))) (node (node (node (lf 1384583) (lf 1026940570264436826) (lf 1384583) (lf 1384583)) (lf 62125695688721) (lf 107598382910851810972958756) (lf 3383707)) (node (node (lf 46732801122323) (lf 122055857782806) (lf 46732801122323) (lf 46732801122323)) (lf 69823216672799) (lf 1958063) (lf 16912449541)) (node (lf 103364831690892) (lf 8707800064226900869260) (lf 1720444884831944766) (lf 981871588641816606)) (node (lf 56628003266595) (lf 123709622493385) (lf 3162439) (lf 116561923440716))) (node (node (node (lf 9597722763) (lf 122055186694156) (lf 9597722763) (lf 9597722763)) (lf 33538661834773) (lf 16175145189) (lf 11678048302)) (node (node (lf 84023517438318590189256710) (lf 107762877497376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 117111478853827) (lf 141303419314385) (lf 981901276059746388)) (node (lf 34636696838159) (lf 1071978771065127054) (lf 3260681) (lf 102266661453876)) (node (lf 11879653541) (lf 14899962058) (lf 3490135) (lf 14228111444)))) (node (node (node (node (lf 1335435) (lf 131956697071716) (lf 1335435) (lf 1335435)) (lf 12685025445) (lf 123160269373598) (lf 3408231)) (node (node (lf 9961376916589078724614) (lf 1153018271159943182) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 32439015923739) (lf 1958059) (lf 918836587625283642)) (node (node (lf 14563942553) (lf 108864268189756) (lf 14563942553) (lf 14563942553)) (lf 5973352521) (lf 2105561) (lf 1080989263955099748)) (node (lf 1297089471455674384) (lf 8855446076609772716176) (lf 3408159) (lf 1135006070600597556))) (node (node (node (lf 319495) (lf 1135026961187029078) (lf 319495) (lf 319495)) (lf 34637770711055) (lf 1013431976446263456) (lf 3252619)) (node (node (lf 11879456909) (lf 122055723565076) (lf 11879456909) (lf 11879456909)) (lf 16980091067) (lf 16980484301) (lf 14630838362)) (node (node (lf 8043618172539877081226) (lf 114362497499206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1663115) (lf 14020088513050675347516) (lf 119857371365406)) (node (lf 1351717) (lf 48934106488855) (lf 3424567) (lf 119859250413626))) (node (node (node (lf 1384581) (lf 1135039055949430896) (lf 1384581) (lf 1384581)) (lf 11879702673) (lf 129757943210148) (lf 3506559)) (node (node (lf 12147925139) (lf 87971265249306) (lf 12147925139) (lf 12147925139)) (lf 12819316894) (lf 62129454063665) (lf 1032197)) (node (lf 18144022454295) (lf 14027415751) (lf 17249050849) (lf 8412526041208705155118)) (node (lf 95668787273862) (lf 14564368537) (lf 3457357) (lf 125358016593996))) (node (node (node (lf 11476885643) (lf 82472901722126) (lf 11476885643) (lf 11476885643)) (lf 103366442524836) (lf 16175145129) (lf 95666572148782)) (node (node (lf 1253401) (lf 17181179936) (lf 1253401) (lf 1253401)) (lf 117111747322053) (lf 8892402629997261095088) (lf 1135023663390621780)) (node (lf 105014166282395) (lf 62127843418185) (lf 3244301) (lf 12080300084)) (node (lf 15637815465) (lf 122060489179290) (lf 3342681) (lf 835670)))) (node (node (node (node (lf 7158066364012550996100) (lf 16912449638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 15906152589) (lf 53332689952801) (lf 3391851)) (node (node (lf 6420178585566483398790) (lf 1153025967741452302) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 94905178115550791936065562) (lf 8389533805) (lf 102263642112058)) (node (node (lf 10404224882845061103626) (lf 127555966140476) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 14564270279) (lf 1777849) (lf 9060728934)) (node (lf 10805829777) (lf 1744981) (lf 3244321) (lf 704566))) (node (node (node (lf 1368199) (lf 123153758814294) (lf 1368199) (lf 1368199)) (lf 131404458762415) (lf 827491) (lf 3375485)) (node (node (lf 14027202705) (lf 87970996813846) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 7584211047) (lf 15301910628)) (node (node (lf 10403094669) (lf 122059750096976) (lf 10403094669) (lf 10403094669)) (lf 12249124497688531386436) (lf 1711436585663037500) (lf 131951999451166)) (node (lf 15369281699) (lf 1777753) (lf 3391803) (lf 131953878499386))) (node (node (node (lf 1646745) (lf 6493920523659648335884) (lf 1646745) (lf 1646745)) (lf 16174686377) (lf 13208364209916567371814) (lf 10604306462)) (node (node (lf 14295670933) (lf 1153025968546758682) (lf 14295670933) (lf 14295670933)) (lf 13356277955) (lf 13577312605488242360368) (lf 954875280248963148)) (node (lf 18144022421519) (lf 14027382927) (lf 3162371) (lf 119858445107246)) (node (lf 7046766629) (lf 1794139) (lf 3260753) (lf 13691240524))) (node (node (node (lf 9887797105876965343236) (lf 1153006176531857422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 31339772698647) (lf 893003) (lf 12080021509)) (node (node (lf 5972893719) (lf 104464745218086) (lf 5972893719) (lf 5972893719)) (lf 8412634141899923931268) (lf 958563) (lf 138547525812310)) (node (lf 122608365609119) (lf 12396644407632368042000) (lf 3244303) (lf 12080431156)) (node (lf 1400995) (lf 53332690034719) (lf 3473755) (lf 123159932829786))))))
set_option maxRecDepth 524288 in
private def p15897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25a04cc0330131034e01180d2861b00e4186430b80720c2a2b5c64f0ad5001e31180068b53188c2d445798c4615e22c0c6230b01174631185de8b93188c2e845918c6e16422ccc5c90b310b7630682dc8bdf18342f745e98c1a17a22ecc60d0bb11236315848c8bef18ac31445e58c7217922e6c6390c21171e2e385f68b6718142d945ab8c0a16aa2e5c63d0b9901d631d80748a0f18d428345718c66141a2b5c62d0a0d0b762e582dc809315c402445698ad601222b0c5690091001e2b0800694430bac252850f068a01ec11581b708a10a662978298854314bc150429b8a5e0a6a14fc52f053d14d629485348a7714a429d43e78a5a0f9a1f5c52d07d50f8e29683e287cb14b41f243e98a5a0fa2226c43f0899113e21f844e88a310fc228476b895e1daa4c1c03d13050db61c2836c943f12b450f49bd897626f2123c1fd048d26260158988933b133c4ce49b9807a26e20e9c03f03a503d601e80f481e700f4079409f8076027a070c02b01c103c601e80f0839300b40e442ff805e0bfa17ec02f05f90c060178300860700bc18149f38a5227ca504c4a9141128362578a0c8abf0b44206855280eb157c0034073813e01cc03a849a88bf131422f49f38a5a14ac4294553898e154a3b5c26113e50cde26484c50ed5026e10082b5027608a203cc337013601e2321c3d90c850db6265832d06d9235e46b88bf02d2221250fc4cb070a13e24f9c4cb13e528762658475071213ca2dec5290b79286622084c71431286e2518a178a120b2450b4a1983a2117a50bc4c90c9b14a4326453d8a12128c294853c942b142425185378a5214da509c2b3142300ac016827c8a7314a429c495783f6255a106c20d0935262e1ce840707c9193629b898b0c9925de203854a8b7b25dc2de4a07805200b45034a0f856609f2506c029005a09640fe822693f727ec0244a0b89960e2c2794a078402281a504c46f08a9281e15a822a8c2718ac30945e18e5a0b3c3cc445d898a11722b6c6370ada01222d1c5e10326171c2d145dd870217740244a0582ca280e39382c90e59279602489e50375280628484a3087e09ec13c81b7055a113429b89ff8c2218e432245f18be2163631d858c8c870f6c031462f8c8618bc28345858c7a16124fec04900fa27ee4f6856a8b0716cc302858293f3204c3ff84070fe5260e08880f08aeb260c2ba49f7904e0b243b349f593de209a3b6c26704d61db22dbc6390b6d27ce1c784f893e31444318c6390c62141a2bdc63b0af527be3e082c50f5527b631e857493d7045c05d806293d302f403149e7811208a2419c3fd10651c0e382870300c527962d2856a8bbb15b431b85dc8b4f18dc2d349e3816a018a123c259099a091a4f0c94f0a1611fc29a49df83fe007a4a9c1250c070ad44a945c58b8a1724301454f8a5e0b142a749dd8176069a2f6c6390bd9276e2e485c48c3718ac30d49938a5e0b144c9464d8c9a267a4ecc96f0c7d275e1ce83fb07c52756297811d07fe0f9a4e9c4c50a9527460758286939f0e141b549cd865a0d2a4e4c9c90555164e31d8592939716842b7c56f0091272624c83f48b7718142dd49c7873a0ef24dfc4c1137d1886260854a891b188424649c5895e0cd44da464182620fc22b1c5630c81268e296832b094e268a4e1c2070935270617d834a937f159c2a549b3936617b24ddc4bb137526f610082b51377023c11445f98c9e17e2305c4850a95154629585508bf7132c4bf45678a52193432885670ac618fc2fd89ba8acb159430545b9809216e414449bb87ce0f9423f85010a6926e606680f4936f0f041de454d899214ac166854c936b132c24d49b38c72194a4d8c52b0a6a26644d7c52b098a1532230c44108c1269e19689a68a7f129c285853e935b07b40f384568c3b159c30e848c8c03159430043d387a6018a4d5c6430bf50cce199832f003d25ae4b585fa8c33186432945d78c56175a4d4c4db0c4f190432186268c4b253431249a7897625fa4d2c2b70a91268e32885630bf619342b3863f0a6a14041f149a18982267e295854c933b027410382d3048d266e25a897e9333262c32646198c7218624cbc1fb04712656047822a932709ac14c454b8a56152a4c8c3e30686263e2fc864f0ba526362fc898b8c9e18fa2d6c62b0b59262606480e08b7316e42b7c6230add261e01681e7036207224c2c585130718f42ce4003814e0642000c0010006047a4c0c1e903ce08924bfc201093507ae01f81eb00c525f60fe84bb12f70cc424d45a58c7a16920eac1e703a925e608a81a683ab00fc0d881d483af00fc0f481d68b9f18ec2e743918722018a4bbc5670a7b18fc29e49758a5216f42e185670aca18fc30083e507ce140423f853c8b8314ac16785528913142c29583990b8214f431f85670b7a18b414c84890a0d170623e84810a0e0a6431886390b8125ce207895c92e30e641e083ba92df193c2de496d92be108a4b5c5630ca125a604e8246853b14ac16484c903f615444ac829c92cf0f0421149658b2218dc2bf496386620fd24b0c0df0299257e4a6860682e703ac0b9495d866a0fba4adc52b0a9d256632885bf8c8616fa4abc2670531255629585f90bf6159c2b1863f0ca214d423d854a92a708041544951823a07ec1f285050541187e24686510c86187a4a7c52d07360f8a4a6c64f0c99) (ReplayFast.packedGroup 6 0x35c13e45c58b8a0a7a597c96b0aa12cb623d848115992cae265826288a7133c1b541c988a60722594c4af09ed2c9e0598070964b125c24c83708aeb15d40014b238aea066a590c4cb065a12b424d4135826a007a4f4c4a706560cfa087c10f13d108ee256832d06da08ec58fc0b300e5150625585408c3b110425f861c8b3305cc2cc86590b812c760df81b495bf191c309845092bf127456f44298c42257c214456f8ade17d41e644318952115a18fc431034d084e109849a845b0c7c03142238446124c1164b1b960e07222c6c58d03210f7619183dc80ff028403f466580ca028404b466388de12a427a400f8cca198c031400b8016004403140098012003c0314b1985c20bfa30bc62f0c2e118204ac23701292ade1ad83650935260e2548a0a848310541f7423b8476090424d418183022ada077c3b701dd09ce061827301a103360668982962f072411245e18bc21f0c3d682c30e8517862f082c505961caa58ac2cb0e5102c607c80c101d901be058806f013d2c4e016802904552c460538b0f80ce01f24f2c1a913c9064e053806700fa15d40c9458d8b3616340764995894a0bac4ca4b0d87f60e741f24b0b93da01f20ccc56d03312c26097812b003d2c1e25a84548b3f0b7c18041998b3e06624c4c10d13111d5e28685090ead2c1610482a49607116c0f98454896712cc179845a960312ec1154aff816e02fc1a743f7855612641fb4afd873a0faa579c2eb15e52a461ce895494832a4431e44fd9482152a27dc4fd091e13ea57dc4b504512be64a689d28b5f02a4128807d13da16ba57bc99f090e0a6257ac6130bfd2bce225833f0bb3176430a4325864a0c0a578c6010c9214ea577c4c109420de426c4aed87fa274a575c2fb14112ba6198833905fd05ce167817295cf071c25a822495cb045c571c0bd034d2b86259834b06a6115405c847308e2018a56fc46508952b764a6854a95b7143456cc2af0a6d1896312854a951f12d45474ad78a1614d2568c2730375168e19684cf15a10d562478495069d0d361aa849106990dfe05785a306fd2b560df84eb896a115a271c49309320d421b7c4eb09c6126a1b4c36906dd2afe02e8abe95a7123c24a835095a312ec55149a9893e26a22ddc491093208922d3c32d06a1162630d8570851316242dd82888aef169c2bb807c8b5716ac2c4407f80ca01fa2bec9ed0af901fe04b857d13da01fa567c94d133d2b364cf8acb92b20a62564c335082a0fda563c1ef039126a64d485348b230ff4545457f8afe16440774849865a292a421c401080e212241dc47b133d18664ff844a88bb26bc30c845c9067210c419883a958b257c2134ac387320e92560c10f01e5163e06885850b1d2a7e2528a9e957f016c1314abd86560d122f8c5f107952aee08d82aa9573129c29d4ab7819a03c255ac201056a0a92142c0eb05092ace300865715592ac6167895a955f122c1504aad8596256a555c2d1155118461578610955313242a84aa78a1614e21f3c3e7053d2a960fe8228954707f424d4081814e0202550c11d053d2a7e1758450953b071c13e4a9b85660a92153c2b3054d2a6606f8278952f07444e84a958a6a26644ad4a93898a2a3432985c09523129c22f4a8f838e115a546c4410c611f2e16187ca9517159c4ad43e789160f9a544c50d0a712a1e2b5863e950b02bc4e5c9cb03212a0e13589d0950307444804a7f81d626de1cc89b694fb12641144a7b822203ca53cc0df075d29de4c683e694eb0bc41d54a7381be054a538c05b072d29be15a8a2a843b087424d4a6d838e29ae25a845a94d3142c4c8898d0c65272609889c894cf0cc45254a658972298e15e854894c3133c24d4a5f87320e8a52ec4bb1399296e3008a598cae256a52bc6510ac614d252ac4a30a1214d2529c2010549182e1cd860a94a30cc41f74a4f8a160f045238424949b0bac19f4a4b8976023c1a8495592aa0f8c23f84850a6a26642a54a498a2618c2305c50b13c225541f186510c1526ce4d983bc948f18243038563129a291629a847b0a95290e4a6860b07c529064cc8536947f17a4324494f929e192251ec2eb07460cfc51dc5d70bcd28e60ab88ca946f0bfc1d54a3593560f8a519c50b132128c6039836a945f14ac16582670aa228b631786508a0f1804283463785d618da038c071013d28ae10082aa94530acc1554a2783ea0a3a512c2670535158625285608c6f18dc3194a238ca226ac319445f931a14da0edc1e503b6117a500c2fb075527864d585630c45275e17583c10732143c1d149c1896627024d8c32b0c09265622583a30bd218524c8c4a70a69262e25982fb08a9255e258854092a3129c31e898d0a69253e2b284228c9f12dc2a0463d873a18ee19583e28c73222c0b0887883ef07dc23c4637874617942fe45b386560f9a024c0490b66094a31ac4a713611586175844a877707ec15040918bda0eea03ac09100e90da624a836880eb01d42b046338656253a316c529140118ae29689908c530b1c4a84073807601ca311c52913c1157e295855e88bf110422f45538a56154a308c52f12ad1176220845c8c1b14ac4c546058a5a275a2efc4bb1329112e21f844a81a3008c06841bb804a06ea176c02705d901f6010807c80ff008403f408180420202077c03501dd03b601a80ec812b00cc04a40978066)) (q (ReplayFast.packedGroup 6 0xe745ce8aaf05421944243855097f72fec32a4c07881a1542524c39b1491301631f853a8b7b16f414f4acb830205324cfc64d133e140c5654c03858a2682600c49f0a6d2ffe25285090a6d0f861f0848c97730e74203895489672cb455184b30a6d2a860928a2883b30cb45dc4037806e0762282c4ad06950f9608e8aa10a0a0f92552c4af15492f362568bcc93ff27fc2b0479985920b343cc4bfd85d628cc51f863693ff27fc5194a438bf2290a56ec63f09922b725fdc6130ac12fe62028aaa97ef26642a84ac387822b0a5bcca550c8a179432385d707360bac53489e908360e8a042c385065a132c1b68367010a167c5bc4bf387322fca5fac39b05d60e9a5f9c3c10745093e127837b09b92fc6260855097df15844ff853697db119425f46298bf225bc31441bd897606f25f5c49f15ad2fa65a78be7931a28ca0dec39103792cbe2038b2f0c192f961bc896c97c718cc57a8a9e97c31304206854a97bf0bc45a34bdd86c2126a5edc9a312b52f66303894d12b5279e25789e6915722ac0af88d297af12ac2aa854697ab10043104bd3824e258a5e8c3fd0c152cae2a889e10ca127961b3836b013a105a0ecc1d913c902ce0598b2b163d0aa615a82a8979f0b941d644118ac20bac2084bcd865a0e141a54007800e165408f42a9840e04941544bcb8976080415a85df011e0bec0df8b3306a52f2609885d886ef2ad41bb8a6e94c3081c5304b49969227fc52a4bc783fa096415c8ae6978b0cac2464bc3855e1e12548c3fd15212a7e2878a9e96f312b45bc45618a1e15825e0c2b702620aaa5dfc2b901be2a725dec4b90a912eee25c854697730e141b34bb781d6232a2c7c0ad0b1d28ee51d8344896326ac302445b8962116a5dac609084512fe25f84d8976709645944bb1866a0fd25d7c2df05fd2abe2df89ab155d2eb6265836a97570de425084dc9753130426c4ba787fa2a521e9c3b1075e0be41e94aaf955e0faa5d2c52f099207ec2464ba3815a272a5d0c38b082610ea5cfc3230761288e51185509737133c5cd424383fa133412c8242973b276c32c85c30c020e742038551090a0faa5cdc09d0489264e13582c5165a14dc4c98aa2973307f412245898882162450c4afb84022bea551cb2d0c99295e1cd8320932718fc243896f132511f60fd847c89eb133c5514483895e13d223ec5bd05310c86190847d0906295a549c4c115252e5e4dc8962972b103454a4a87895a00bc0148b788a6b127c29a4197887e2a1c52a4189807a00ec0c441958ca61542021c1950086065a5c9c4c115a12e4619a8b3e971f07f457343218a5218bc31886510c8a0c82311c6450c452e364b58976959b13044bb483b8b3e0d2a3a4c2c9099207ec56640918122194a192c4af044d0c8641d85348607101c3a4410d864a0c0c19084f681930434064461f898a187a5c5c11d08162acc1f24831881a20c2230c1d108c12e26265838509ed2e1e203860a970b101c52d860c935313044d44b83899a25f24e1c4cd13852e06205860a967f133459f42a782620a9a5bfc2b916e92df625683850b4d2dee44e88c902be23aa5bcc38516ef0cb41a74b7584b22dce0fe89ba90930e1442441bd857208044bf85df037a2cca076c0c101f203b2551c4b91545116e017802d08b5110e1cd844296e306c41134b6f86620d425b6c131040e28a25b5c4cd05b50dde09282da85d30ba41bb833e96cf142c2948b6696d310bc5254b6787322a321bfc373086d0b4e18b837e85530b4c1544b6585a6062a1a1c4a706560d0a5b1c2b513912d8615989c88b1f0dec05384dd090a0d0a1a3c02700420d1a076c58f01d9034606180d096bf008c01383a68bb30cd420783f289a70bac287843f0656128430985d7091a1584269833e87430e8447944118bb22af21a6c12708220fc2180c30106992d6e1728373069517162e28b4e8723023c5ad839096bb020c0a74b5b8572068c06d8b52872312ec24b8ad316022c4c0e18390836b07fc0da4b59805a00a411140cb826e032c0a940858116021404f497b895a25ea5abc13f04552d5644288bf02e223d25a9c08f02a52d461588a52969f0e6c5a74a218c26175c5104b4f86560fa25a6c56b0c1d0b8617082fc96970dcc1a64a31892e12645184a3587360fa20c6c03d007606324d6c9ad03a5062e209809d0315267612c899c87ef25dc1ce8407146a1942099c4af09f103c609983f6819303240784b4989461424226433986722c241f8433986720fba5a3c331011e2d1625d835294ef0cac53b8a54836b06f40da4393824a29ba1c8c39307212d0e2df82a09683080411244b38c7e121c2594b3f83fa12bc24d4b3d870621222fdc4af066a17ea563c4bb16022b1c11449d995b6276430846178882185a30fc52b0c3d2b4624f8a569527127c3264a5f8a562a4a315c32b0c5518a6297862881af0ae406b46378a16297a2ccc40d0b3105ce20681728887143c31b410f807a043a139c10304e503be07f80ee83bb077456842dd88860b720e4c1f303910aee15d854896770cd41204b398aae193a59bc5590a81167e18e859e966b133c04e82488c3f110430f89ae94af295c4cf4b33866604a415549df811e0cc41fa8353093604ac09782f313bd2a9612c8aa48a8f0af42a34b31833e067403144b392de0a6206bc1c70bbe12cc10181ff003e) (ReplayFast.packedGroup 6 0x19fa015c02b0d5219ec59e86a08cf719ec33c86a70bae0f443238a790cfe14344c84681898a25da29ac50b0d0228fc29a46bf88de2a3a354c9730d650a3e0f8828e8d47037c17d83b0805700ac36746918042009c19584a114761a02347c4af0ab61dac33b8a0a889f127422745c1881a03ac4d985c08d1711bc4c145c1881a1702342c025004e2b7a227c025004e1194227468187362d7a33dc50b07362d7c2f385d70cf3008401384a7157909fe3d882af0ee503b613f80ec801b00344f14677801a2e7233ac00d166108b6006822c837b00340de4671801a2f2a1e9c00d07a50ce60068338821f0034087466d801a2cca06bc00d01ad19a600689de8ccf0034584465d801a2b82321c00d0c85192e00689ea8667003419941eb801a07aa00fc00d003d018e00680628c730acc13b45c997ee30022e1c63902de0594460458f8a1e2de22c6c4a10b1d16062968a488a8b029c2a2455f818a163201bc025006d154e1fe8bd8832f0ff45ed41358a12065a03bc0770269134e1688c1488a7143c5fa4411894a10421c8c401149d065e29481968697142c52b4309892628c211dc4cb04750c1e29684d2853b0ae41c841cf87fa25520e6c5630b7e099c56d8481053101d601d804106d20fe432586dd082e0cd41b584530996197c03a870f0cf21bf440e82d10aa6194c32885e50b6e158c0e68a630e41073616881cd0a062a5c3d441cd8a6217244c886e9069627041728bf30de901d601d80410c961b741b48417066a114c32f80750d8e0fe44e986510ac607342df83f5023604c434a82cb0daa152415d82ad05360a741338666839b264453386a480eb1b74020803b06d2105c32f833506d6125c229864b07f2140c03a870d0cee188432886570ac615940e6871d0a920ab43a48bc10f7907365f58509039e1bc438a85810dcd01d628186dd008200ec1b484170cbe0cd422980750df619d42af82d10ca616dc54b868e80eb1b74020803b06d2197c1fc86210cae159403a81cd039e1b8203ac04100760da41fc86dd082e197c19a836b092e114c32581cd0c42195c2b2850300ea14340e786710d0a0fd45b0811b15561a5a0e7c3790b8501d603a8a650cf501d628180750a922f0415687490d2901d6375865d06f201d20e6c04100760da4533841681d32344454815f11ed03960ac887681272acc4ea4075808200fc018803b007a233448189371146039407481cf039a0c1c184809300e9192e247849106d517263908a550e2d170e01d803d119a228c0af84268b030cc44e0430b887a050c1d642098c662bd42b041dd97d626645ea4135801a082409a41a98352077211ac5810b92025c002830a846708d411988fe8463225444882311139021e25d8203010e089a2a2cb2316210fa62e189db0c02192c1f4847f0a75115e254846f08ad0166286853480af158c56b4053873a0fa2006c00d0db100ae2ab8bba801b00ac334800d00a6015c13180588a87155c2a2402b8cda00ac36884ab0a8519b601582bd0da119a601586d08a8715542a14059857a2d6202ac2af0cd100ae535868b11de0154029805700b21aa4015850b172519a616486ca805f0de44a0402d865a2d12015c02b142623bc379402b805600b43348a0f0cd21a04348802f14da1a8c253800d0d7e285c3364681855a2842334c6a3094e19a4535899f13b21a024cfcaad0d2119a60068669059219b2334c4af001a1a2c50386688d170b3434546cb83f6267a351c6a30d952b46200854a9427284c3454aad895e281a308c2c90c212a1e194835294271b2c0068a130cd929ae006866c94271534328856314661a8e54386a288bf142c253845f0c65283631084b9933214d222dc4c1059e2b42014c94d080a2ab2006c4b9001a284c50681fd16261b6434586cb0d221b44601899908b600a40168c0114660ab458086a288b7143c28586bf08b61b42362c37316ed136e26084da801b1b64014800d005a07f450686cb14d61afc36286a309762b1c11382ad0496308424e84c1005200bc50a86470bee2d2c26e46c5941a1b2c3628c2189721b42362cb1313fe11943624c1f8a122902535c02f005a29aa60ec50913212c4e4778b129837101c5204c1986560fda4f8c43f13e123be015802f076122be24f853a87cb275424583e4874323bc1d088ae975f12ec1134b1380b2015402b80530d512656287899489730af425c4aa38596099c1578aa2897307f425c8b128b5700fc01d8499092a0922139c31d175d07760ee85ab04e5305e3b48c1585961d6a2c6c15701f61632579c4a515e5259613582a0833702b40cd40b192ca02c22bcc5790be919962bc807c88f3134423c457d80ca19942be807c9827019c054807c8af715ec2cd8190982305141d74adf8946142456f8a5483db143c0f642c18f860b043d64c0f904e2fbe5e187c283db128c5f741d383da074a606c2670ad5302e1fd8808909f0fec42749e3864e278a604c8f7128a10844a04bb58ace274a5cec47508ee018a557caaf17692c7e4e987bc955f26ac2b1863b0a0226424e7c4cb008200ec19689ce9097132c248835909e50d9e265833506ce13dc1b58415163d20d641a8401080e212a41ac83d07fa20d2555c2cb155625641dd46a98d521ab4031422d808208b205bc0b7017e138a4cfc4c9133d2a0e57c863e85870b0c54142a1880e))) (q (q (ReplayFast.packedGroup 6 0x128c54a830d858a1e8212ec7f1080225244a2841707821e843f182c512c2061449742358b2206442ae823514f209745e887e084bb2ee45c385090d7e1f9a11ac3fd055e1ddc5dc8b870a121dd43be8aeb04fe268c12e419187fa252447b8945021210844a0835d06c624ec454830f014615ec0c8800500d6166c2d085670b9e08d4340830c8c4b1894334408b88ea022a334c7f30ffe27e41ce8813102224845dc8b871486157428487e50c7e202c55c8aeb0fa918962e487f30ffe204c4088bb9170e14243f28bbf1015172640887b9055e1dea2e1c4e50b8507ae25789b4810f021c0f545c389da126a1b2c36515a509763bc8aed0efd066e01d819a84b7096c12e80628b73097c13080628b070b143d4452585961f0223fc53b08fe14e2275ca83154d0e562958a2d13a5058e50f852106a1022e256846f0cee0e54045816286a312b45c4432f9486181a180c4a300a9058e0b18350835322cc480891111f606a446f4163865e0c020afcb5502c6233c0af88a685831a14160828884630ae44c3417182e208c445544d7925e23440b788a8892313042e441bd857206f2247c2c50ea111ce25184d683b3132c0ec43e58ab61a2a199c47303890c9e25a866885370ffc1f2427d8a1a2a8a0b3c4990cd900e6165803882c7058c0b3887684a3305c26982c70f8500e6247829a806700e401988a08133029404c858304a109ee357885280ff01fc45442579762105a12ac041003e0b7c1d842379066210c42788548467095c12a8062845304940988416838b0714275416b8c4a13720abc15711b223040b588f882bb02d403841578452055c0ae88d28463059c0b1887882e3230447c8171111508a645e816311c5087625d822880ff01fc438421b8436237c0b088bc8437056c51c416982d2086c43f815f1179086e0ac815710f1039610d870d01ca235a109c21304620874485422d917e05bc442421f83aa09ea0f5c3330eb207aa10ec23711f9086e38688ba841b086c1064213846608c2108c73d08ca1cea09bc49114f9002e108821c8013002c004813683e3087c10941018202272a0f5c2e3003d07963ee83791021066e020836882eb1dfc232877c821f04b400f40bd8b86227c476815f119502e60f285b8801b0ae406f80b909a21e640ba819b1532054435083af022a02f42688433064e08b400681a7021e07ac292817902ee2c9459a826282eb29e41e880b90f26243c0f88799022e0ae406f80bb13ba08b413e815102ea05e41b4427d8572037c10c827c83e30ae40f8479394ca1e4a3ccca790572037c0a9884d04fa08643cc4525817a09b4268811708660c9c1cb81a700c60cec0aa803f10be01fc439889710ea2234292887c90bf217c433886110c61494076886490fb03b4449416991b2222c0b488c08f3302e448746198c3221dc0b0889c8c3305940af88c889c3104c21b41f583de07d413d41f181be07c454c44df882e1bd44a44249899e092223dc1a3034a018a081c4e108f6137a05cc0b90a3a040a26bca150a121862081c39f04da037c26b89131172078408144d78172148c3cc431d80820c7403140b9817221b44a584d7128121b653c884d8a4a1e620f8c1f104f920c601f8830907f0a2c031483982120c6c4fd40b9857202e2418c01f036209f22bdc57b012d02e63cc80df09a202e40cd883114f2134405e832702a2092c1cb897902f204540ba828b045a2c944dd483181be20c405c419b817a29e41938433033502e606f84d102a602e453c83270562066e047839681a704040698985033520c621983ae8f330ae454c479389a215722dcc31b0b710a2634287688207040c14480d2867b2504438833d12691d66178801e81270ffc19580928ea304744b2474f83fa12d424d474d92de253413582c515ed1d2e200895a801b00ec006456f863607942b747498e6a1d0c20387368e8f0f045ea840112d91c861e08bd508022f9238bc4cf13c91c3e20386328e1b038c46b815702be21f237ac6e90dea1d4441f840910991bf63038424891f25645f843718922123c01d804106e11bee28785130f251bd618188310e990c0e20583028dd31ba4379c40508060ffc41c46e98dd21d3c1fd874a8dd310041fe874688ff11fc28083e28dc30de456246d98a1a0abc4c94591859604742c846d19582232a367c11b07e91b2e267896888c3131c23046c980be29c225fc4a106f212fa361c4a715e226c225cc4b917a91af62628c188d73295440046b384ce27c2357c40107fa20da354cb9f075d1a8e0ff8b1c8d4307d40f88222839b0abc0e646858f321d64162875a87bb0ff44ad43a982260ea41ee467f85922aa233dc3fd14b11146262855084df10fc13a826f169a1142311c36d00de2df2091c0db04f501e61018083024601e2158c3d114f1071e1588a6f04022a7425a81c716ad113e2968bc4805711bc279402180561b0c35786b900421af434286cf17ae1b2422786d70c1e100457c40218042009e53286ce80431ae401180210d661b5c20089d30ca619442f28563066a009c32d867b0c461a8233dc9910a1a2efc33f462385f628041eb865c804f1a9c2858ac280431ae401086a10cf2263c4d8402187f6196c011867b00421a9c56185e30bca17e431140218042009c011898b05f611cc238886d116a022c06e80628cf7142c28686a70d46) (ReplayFast.packedGroup 6 0xd343bc82450f020a8c32a85d714ca1e0c0d08413086e0dcc1c189e90ee50a8e5668776848b156c05841eb85b62dac12240e5894e07ac29b400981ca08b4151800888a31c1438386ef17f61142140c7190dee1c2410486ea816306845d0409582de0a040588094815f0f0405745bd9782124c4d245b5880a0b2c2d8c1cd0ca2256a20ec3fd08391096596874d180902be30085650bde2c342128423015e271a048c977080e0e74048420392c604ac5ef81c9840607222d0c7490b3715f4404840d0fe115f620584090ff915ee15787788aeb04945b2434b84d60d2a186c30d0f6d091e0998b3f06b6091a2b6c2c90ebd05c62608b2a82bb05740b8455f893e2ea22acc4cd176513de25484f68a93102c0c245338fbe29dc40d41b5906206d2278ca330fb513be16587b28323101c0c84235855e08d2171c2e306d113b6050857c89cf100c53f44e588662b92137c51104dd133e34a8683055e1b52210c927084224aa238c4e7041911763278957146d08862cf8b76836706cc5b84215842a088424d435585e60d521d9c3b30c61107e4e9881c883b290c37e43f788021b845ea43f387e6209a015c4a900550b3623882f9160d06461ce8190850f0e741cd87e0832b074416684c5088209940ca862f0c2e16d41dc828687e71d9c16687aa832b13241668265151a06521cac44107290fc62ac882487db101c51143eb8a1614343ba435780de2824179801e8543099c1504187830e2e621a9c26b0c6104ce266825902650d2617d865c868b19fc4ac8212863b1ee440982c90ec10bbe2848bb885c7212c5d642df8d922b8a139c273038a0c720f0c7fb0f6a0abc3bb416d83c216ba0b2c16511d2059446a816d11050b4e2a4855c8557124c24b84f6851313c42ae416582ca236c0ac889a82cb056c0b2887a84fb1ca43a082af0e5908b630c822d16f509ee286845a84af142454a425386922f7211ac50d04ce16f2114c94511a20edc49d40af815e157a040c5750101084e16483ba826f12ec09b89bb06a6080c0ff8758841f083c1094223899e1d3a109c7a90f961d4a107c7a9058a0b3c39740b9821602e20f5c50b0a1214343c541d39252249421088ea832313045c683ea821b100460540a38a5e1aca010cbbd004100ce3bc89b10ee5008601089c900422cec0518033004215743f987b9102620444078739081a1884260865104fa158c3bd88130e721ee416587f314f21f9451987d50f460b5c5cb8bb6814700844e480330aba06440108415006615740c88021128a30241ae836306c224ec051897d0d92043407488d1076e1cd2086c0c9159500ce01089c9006501be0df8456806700cc010810d1676204c3dc8739059601bc48a410d9022172453c87e50a161afc40584a31676204c3f988110f721ce41658b94811b0a3441f407180e2043420e841f127901c647988f5083623c2019c021139200ca037cb9105b100ce0198335004100ce019802100de049c1f9406f806610540104033804200cc19a876b167e01c41fa40338066008403783311706132c0f5838516fa2f3404681f10612115c2cf406f804201bc4ae41c983fe007a086c93f0842250a037c03300420cd459f8223066a12bc26583f5167e0b640f581ff0cce07240a9806f03e2083c22b810d05c60c141ae8b2908c6074c109875b0ed21c9c3b182cb08b9088e16c88f311d6094439983c10e6907260648b3f03d60724593820b0c32115c39987310e821cd439d83c117f907260f581ff167e132c25781c90a2a2ca20e4c4cb06ba0d8c1718619021a1c9c4d6821280672124019419191ee251420e894880670084019806a80e301c4051c2d9115223dc4978251140a1d0a035c25707e100ce0108a7912ba0ebc09f8aa505b203741d584af07da07ac0ff866705be0bbc17a85b9044607244c3836706c6084c3b4875d0ece0a243b187570c6900860c880210aba23dc019855d00d6028c1fc87ff1026204440787d5030b268c31040a393f22522035c94502120cec4fc8949082e05544d3836105a62502019c8f7128a042420e84211292250420b836302aa22a405182290af601ac47040218322008452982bf04020aac08d81250dea1ffc4098a8b102100860c8802107261ba2010c1910042061420b4021928623d44a48109084224fc27884ef09ca13b44868947015a078c18d84d1040225fc1298ab706ae16c401980210ad9061610082ab030a294a0c8c191046a1f0212ec9b10c0219ea11ac625032208d4357825d108d08d640389f30ff60e74413827b0aba208c4a284c107820fdc3f6832b046a1f7213dc27b10921f7213dc9b10c0227bc33d425d87f609ea11ac621001a194c3288783135612ec0478267029e27c408d881907d60bec54341918c4a08d43da87b70f862a445c385090f661eec0c886c312421ec4575855c83231f0c3db87b5152214343b785090f760e742008a430ba62e1c3d98533032215745048aeb05ca1ec4195834500f629ca0c8c7c30f6e1ed42008949082e05540c84235846a246c4738421083a042448c891d12420d741b1855d122e00cc44c84d109de13c418780210146247c48481e3009108d611a88090ffa2f0c1fd839d04ba157435f881b0a12254442487de84bb25141e087ad0fde04d61358bbf026a206a11ac2af046a1fc43bc840104ba157435f88010a12)) (q (ReplayFast.packedGroup 6 0x265c44788c30506157405281e301fa1344024404f801229ba020c3710575002602083f902361b7400481270d6e01943008657009d019630686b0809f274c36340098cbe0104007804d0096055418f8155007600f4004813105ae08b2004c0410012003c01d803d085e03a2004c04f0096055401e804d00760144004800f06c20d64074849b0b86043c25b855c808300ec01e806502be01940aa86dd001e013402584e5034e10d40208949081625cc37c4041808200f420688cf12720edc4a14065801e0134025818d031e04e404a806502ee13940d3843500ea1982032c041007600f412988b1125a2324491889d00ca028406080f9077215fc04b4095831a04e409d86dd007e00ec01e865f0342049c35d86b707fa241446788a710de22dc0328094831b197c093811b031a1b7435b82bf170a1ac214ac38b001d066e1b885468027004c028845c830b12941a64075808200f4114400f80ea003c14a86cd17761b5436e818503350a5636e8075001e1b3414a82a512ae1b52152c00f0d9a0a94285850d0d5a003434142a58d761b7400786cd09721ac214ac6bb0d822eec36a850903f61adc533802f0d4907ee1fe8a0c83130adc2a1400f80ea062416382df050201340258041007600f40278051175a16ac0fd8953052a135c0074295852a197a0fdc03b00822eb42d58335077607ec34f866b0992306434c41fb807601045d685ab03f60b243374281939e1a920fdc03b00822eb42d5867d066a1c2c4e786ed094e1264194819b07f2132c294802b0e3e0a0438d84c70a121c04520863d055a17fc24681fb054a1a7a16fc18900ea24ba163c0750a821b5214ac2d10cdd0a0621f84410e290626020803b03120fe41b4418980ea0624140803b00822eb419a82e3139e11bc376870b0e3614244a8870085032f5c36a4189939e010415f8075009a012c009803b009e01441718bad08c611bc1948499066a0bfc2a08281052a256c32889ab0ac60b1c0c489a314aa1c0a163c3d106160cf214ac6eb0dce1b8c37287d1098a274c28484a3073a194432683950c3e26ac156829515fa2aec34b428185020b1c37386e30dbe131459542c788a2268c53489d30de106261aa86ea80eb066c1fc82c705be14c42ae8189057e01d44e786dd008200ec5d683290d6e0f1c52d83e2878f0e744ad89a30fa101d620a807483130134163804b03360b7c0c481a70a62157420a89cf0d8e1adc36e86a50d7a1ac20c4c0750312049c363811b07f21adc5da86dc87771c2c34d82c90ce50b7e53282df058e15721aac6ff0e2226c43848b3b00e90b7e163819b07f2010401d85550e221c9438e89d30ca226ac37f89cf0dd626c4384833517590b1e0cd86dd0aae156c36686d5030b0fe420786b7030a2cf4352427f929e14ea109ca55102d07fe3ed802d102d079625d81ff093502f605e89730b9102f613f83550832084c41187830daa02f42d18bd3039e07843b3827d0fda0b1c26184030a260e6413e8c0f0aba0b6442d8a2e817b084c20c855d03ca1b2419a83ef07ea2cec1b1818104fa0b7c16b80bc8427084c5d843378992301a109c27f06aa2cec13e878304ce046c19a8b3f0ece0b1c1dd89db181e078419b8659180d079613f835514ce10646078335078e07944118213167e099c3b38b3b04fa10145d8811b06890f1e13f8c0f06aa0cd459d827d080a0f1c1098b3f04ce1d9c3678344878f09fc59d84190aba303c13e852505ae249a1aac7c104ff2fbc10982af0a1a0d5413f8b3d109207842e484b90f7d0d5619a8213055e143426784a7078e1efc59f835507f2105413e84d315290f1e109850d12e6172425c81e0836312bc12c8b9903620892129c8eb027621a2109c6830f061dbc001877904a60cd459f875517860b24264835507f2154432885bf0ac6212413f89910a061b3c1094355938a07fc19c42538ede1e0c5e180030ef22cec4b98b150aba080e16b892e839f0cd44ae8b4714ce080c12940058806259a001c0030f0600142e4876f07d61dd41cd81cf17850bb61ff8628800b1dbc3c18245167a09f413f811d00062fa43ba40038eee1dbc1ce80030b92091413e8b8b0f09000e3b7878307f6000c3be850914aa254431f87730bf212ec0478b0d0b4e04741b9800480071e0c1ef84210c120fec1cf876f005a09fc019832b12a217fc27f82ed06aa109c1e283c7000616443c242ed894e0dcc1bc8781099611bc5e18b29174a09643aa400587f60f7c1aa83c707821dd42108609084e00141e2850900061df2002ca910f09000e3ba83fb073a0f7c222802d04fe00cc253862b0bfe000c05385d70b3a27a44f685cb00fa0014176402d811e00b2210c9ab0ac600cc52a82fb811e0bea1aacaaf08461dcc304808f0ac6278452a877505f71df4016c2fb00590d361cd832b14790a8e32a895a84c70cc45b48a5083231084476416786560642087c04b00a20e5c03a40958142025205fc0bf134d042e085856e817f125415a810f160a292c4de823f056a08042ef81ef017e13a4131410f8546043a094c12914dd043e537808f056a080456381671336177c4de81ef0976168c094812d021e007c2748354821f059c55f826301c202ec57f814b05e6043a151c201056a023c3388ac6848b09141a68778848b1e145328783048a1dd45c38776848b1e141e883ab05ca) (ReplayFast.packedGroup 6 0x1d0c12487310a16306c39a42498e66092439c873507821d0c20082530e7e12b4134833104b61d042858a4704662fcc5ad842284d31cd43a187390e6e105c048830503b1096e1298bd70e7d094e12487390e661d0c39a81dd14ca1d02124c7430e662ce43a0850b04921cdc128cbb90e6909262078a50847b19143298a448467178c2f2894d0c8a291208ac55b022a149a0a7c125029d086e256834e83db1f4420684070e8905be48a88c702de226208ac1ed022a025a0f6c55b03d9082621f8441105107ee1ec83db018107b61c5843c83d3030424141df92ea18fc2fc829a839f0b14135842481230f041fe8971012217ac24284b081f30cc407c83d7140107263df8583104906ee2658072837314bc1a941b1899a06c20c4c29113e9038604780e080c301840c441ad834215d20cac52b032906ae10a827883330f541eb803c83130be458d8458830b257437a416b89a21b2201fc1e9007d04163f9840d102503ee40982cf0f4503960cc810901f6271a068c59f1799033e2cf89cc815709640fe8324804b02ac01280bf0f8502ae53288270f0a1fbc2518267055e111437d8537087e1604322407d967a204a012c7ef10420e6c3ef80d10a220bac067802500fa0e9c15a820114ca1294195843f0a5a119413780ab0c26288454f84af04e2215c2c0864517fd02ae2888445087e191c2b880e504ca1eba03ec5e30bf22d3c034c11b14dd00963e180cf01a214440b58447030a18fc0128a6515b220aa012c1850c7e178c2e980cf02d6112406881b9088e00941338511088a0cac0c487ef07362af4229810507460cfc0558275063606ac2b489ed161e01f403485c483572994391418581a2099c28887ef087e14b41cd856a82d705ac06882670a2210fc296856b01a2183c0c28a9f0fdd062615780e4830b0614532882a830b0abc29e40cf8fbe06140688511087e14b419587ef07361a4417584110412158457989950c1e18541bc85f90bd22d3c2298067019e06ac0d68409076a0b742b5826704d2001c389872303121a720d6c0d1030a1fbc1cd8411132a14441958af301560de418b85610c1e17e45a786150bd2041403383cd161617ca0d5c2eb093a09bc0f641858fde1f7c1cd80d10a2210fc296832b082208242b0899515e6183c30a8317083617e42f48b4f08a6041403380cf030a17d42ca83cd0812303408f4185815617441c040d1888a1e243c6832b0df60614208856115e602ac30786150bf217a45a78453020a019c06886650b0d06163c48185039e10643c6839b088a1bec25282eb065610fc29681ab0bce17fc22983a3020a2d3c18d80d10b0e162c2d485c703920cfc2ea85cd153e077c1e683b3035a06ea0e4c78d0f1206140d585ff169e179c22984450df6041406885870ba21614175839b07460c6c20c86870d1207242b4846d070107261b98789030a06ac323846306f61e5426581c883571e3425282eb0656184c2eb8a9f067e2af40ef80ab063207ec0348577035507ee3c682eb094a175c55e832b067e02ac20c84450df61a1c3448307070217742ed89ed020a178c2fc8b0f146904161cd82eb08a604141d141cf894a1e34175832b0d0e1a2421f86330412110c5f185ff0bfa180423181df0636175c2f28649067e2af42298373015604142b485a50356113c18384bd0f2a07260e48a550f2d07261f884ab09e506ae0d581ba830b1e340e787890f220e6c22286fb030a26541b981c908c6163c3ca87970956132c2aa84f2839f1e343c883c10f1d07263c883790f1106f61968a60834f0ff4181419188de13da0adc38f011905660aa811b031e056410d815b113e29ec1b181908193032453d83ae83370f3c01e418d8fc626c441641778fc60f043f8416b87361fba065c0cb029d05a611e822482bf09445018742829b106441a885107f6211209cc3890079019603280be826f125c24980b500e5049e17a801e801300240e740bf801202fa087c009039103f6004835681f300241a4408d80120232010c0090041021e004808681c3002409b40d78012096a045c0090115030600485b8814b002411940a1801211ea04bc0090d1d01de0048076812b002433b4075801219d2032c0090379018e00483d280a3002414e404f80120ce2026c00901ad012e00483268093002433340418012190a01fc0090c95007e004801e807b00240314031898205aa009c40117aa107a008c49d17d9003e1fe832f084500263588049002600240268011007a0104070803f0062003c21a819a807b00f436e80130daa1ab45c386b6809300c4007842f085a01d201ec03100121762009c031052a004c36e80490daa1b34006803c809300245378694802700c41e88557002500fe15e814c807725b42a5403194ca1b5401886dd007600f634186d90d1900ee00780310dba002435d86830d8e1a54286803d0aba1b3401d81fb0cbe2b2435b403d8a1a0a0400486dd0c6a0afc301403b809a00ec01e815515c605a2018c04f0062012436e803f00760afc1248684809300c402786dd0daa1b1c4d782b90ca2158c0248ae713761b0460e86a480931b1c007828900921a3401f82d5150219ba024c00f0096014412c85a3072d00c6346804f0dba07f416a8685007e00c401d803d0cb619bc34a84c90a9a09ac32a86530b5a186c2db86c71432074423083111202)))) (q (q (q (ReplayFast.packedGroup 6 0x214009434b96fa004a1a4cb7500250d164248012867f2dfc009433d92f6004a19ccb3f00250cde2fd8012847708ec00943319652004a197c66300250bd6575801283ef13440fb42e78ed6004a171ca0900250a3650e801284bf0db4009425b88de004a12cc55b002509462668012847f132c009423d895e004a109c4ad0025083e2548012840b096400941ff871e004a0fac385002506c612f8012832b13e400940f389f6004a00ac0f301ea016c00a4161847e02fa001c0bd0005053625081f4824b08140d840af85a20cda03bc3fb015d004e009882480a3102c2b38bf8802705843d4801300ee102c1468051156200b4328856304250146009807708160a3455889a30fb5004e3d48825002601a40a68051034204940ca82b312c21faa0cac81d00d2053400981ad00ee0a343fc876504b60e742868194829b1efc02887eb051a004c03481a100ee0f442098437070620943fc87db080e268c2a787a880271fe4407807707be053414681ff1346004c41241ff851a0144107850903fe1faa107c077051a2ee44124077900a25cc107815500ee07ec402420f84a201a20fdc13100d501de03b8973100901de3d48251041e201416b82e300ee07ec41e80eb119626e403541fb85c61ea43fc815981d6100c19788cb126223b44dc815911bd07261fc82f482c31fac028c39f00a207240fd40518ff2209402883c108060e64146850b07222a44523823d12ce20142f68373077a058454a84a714ce0b9a028c825066201441468b81100901465b187bf104a1fe4198840d06721d9419888250596203c14685b112b61e043288563146601443ed4339901e2cf441287f906620b4419b86510ac613c4146405180a225f2198c33103932cec1c987a9104a201414687bf03920d2a198c39f03f505ce16781730b32165c2438b428627290422f882c813f1a4c35a811d00d1005600a809e804b0094404430787360f0420e42f592ba1ba2173c7db05ba07743ef4089850609e4390828081070c1c14e40638112020c03141c7827a24520e2cba50caa19fa096c2e7074504a618d831308e50126024896280c312d40e3812908aa071403082f50142007c0968b5c82d312d41008b05037e1a8c0b48376847f2d4411f837684c309844f3413f8ab604fa001c0030ef10ba625082e884e310fc13841b9887e14240dc432f81d61b42193c3fd08020a82164c2c909922b3a0aec9ab0ac611fa0abc15d02ad0c9629b8a150a1a1dc218fc465097e189c60e431985ea012211fc9a7047e26f209fc43d027e10e218bc9530581094e4e480bc836b094c54d415b8712056a00cc017003206d2188ca65181d02f653280bc80072994001430b94ca1492183ca6513ed0c0e53283f2831329940c441e194ca078217fca650b910be6532876c85e329944f742e394ca157216fca6510310b7653287dc858f299436942bd94ca1eaa15dca650ecd0ade53287c6854b29943e442a194ca20da14fca65103d0a7653287c0853729943e6429594ca209a146ca6510450a2e532878285132994420428394ca1fb2054c0a913f90a06532881084fb2994403427994ca1fea13bc7fd0f3e0b143da427582920eb2138c3990a1e06e2137c30d101104160828403080a1ff2134c56d0f6d096e1228068804b009440d425395420b6a128cb3b1009093e165811d054109264b58c0683370dcc2af406380c6037406c801f05ea0eac581819a846b14e429d85010a0612041f4829e833306641d74223801a1dba0fac4c3049d070e0068778834f1da44d78762816b0d6c05a89c3037504fe1c58416827304e414680db04f104e609c828b038609da086c10d0fe20ff43fe4139871e04e205bc04d0fcd01a605b873f17ae1d0c03b8737027e1ce405b873f00d21d040d38aeb0e7614245488734834f1d0c09f874100ee1cdc0d387311346274c39e413f816e1cfc09f83e50e7504fe05b873f166e1d043a180770e6e142412840b794ca01dc39b80b70c7e25343a184c112ee1cd205bc13f0e8101de0fa80770b7a1cb203bc1f500d201dc39f8743066a0fd408d83ef07f202dc133834509ea1c9a0fac73500ee1cfc4b987390e861d045ea86510ac604fe0348059016f0034394407797ae1d0403482230e62258c5908bcd16fa2bac08d81f905e20bdc39d807709461cb409f8235075e1ca40b183d7016e07d401e42238e6a1d0c4b9873908021cf43a189d30ca2158c4c88c1d0a1a1cec35f872880d31ccc124873114ca1d04034873d0e6a1d0c5198401150508465418a3283f71ccc532874100d21cfc5f5863f129a1d0c5ea873480d30924398873300d21cec39c82110ab61cd41cc838b03f6118c23a8477132a0efc050843c83f71ce4108838b0ab604540fd84fa84231cfc12487310e6601a439d8a650e8208444ff406980d21cdc12983350445094e129825b0e5a1c9c3998a650e82142c2948a8f0e7a118c395873504d60e642c4425b80d22d8c39b42538e72094c53280690e6e02f4394872d0e86096c162872a84b7099c3998a650e82122439a425380d22f2439b406984921ccc03482530e4e1cc40af874309920fb439a42538e861ccc53287410a16096c034825304fa2f1c5c78a8f0e7e092c23189a880d30924398832b0e6609a40348a3484d31ccc124873114ca2f9c3a0425b855a094e3998a650e82) (ReplayFast.packedGroup 6 0x10643c9894880b3021c156800d002e016432385f70976023c01683770102169c03f819a810f003400b80590c7e25340168377083202d40408acd03c101fe25d808f067622bc323849f083214b408b809f065a169c0aa879300fe21741b2835f156e0d8c10681e50016021c0fc8949121e048426a83e111c1027e457863f129a00341bb806907fe02943ad8bf9013e00cc08ec02d0101027e261806907fe19242b2863f0bf2191c2fb85d7093e0f7c1bc86790b660d0c0a68bab155e109c26c809f1622093441c4117883202d2040c3110f0a206c2868a150c8e184c2fb808110420c7c008895f00660dcc1728a5c8103206c18887c309461e14133850d01021da4160847c810308f41888a150c7e17e41ef8251040a07f4040819506ae0db419481078c0a1ff2040c06100c603c43e1878504ce143418881150c92159431f896f0bf2191c2eb8613047a08140fe811710360094251808108c61484226844b036e0b94112827501550206102825106620dcc086839f09460f9c13f84270252042404080330d860d0c1e58579162102060fe820500d2094419d808f06922ebc0408231020e21ba08bc20504a20b8c12d819105ca0dcc4f483510065045652a881b04b62a3c1888a890f0903c61fe811507fa0f744e987bd058a1e9a031c6f301e2018c08ac6511346057401982ad069103c63e18205023a0294156831116e60d5429940a5823a077c11a40638b222c7a030c259101209f40318069014a1edc0308802814b202412c87ff00c601a407886510ac604543bc8207014a28a208ac27d0a1a16d43db8991070a00ca078c40515621e82031c27d0702018c050c2530ef1018e13e833f0ffe00cc031809786aa2002031cc1d0c7e25343db88090f4204342a740618ffe0b2c2da89af0ef219441aa85630d710146140829f15da09f2027c1ab02a5010613c89b104f900de13c83c1050500ce3ef80370066013c5b1805104b2010409f83db012d0146019804f056a00dc0288057014a28aa02bc205056a0ce42dd820104c2091c03081d503d50146027803716c601a416e8a6f02361f543e980510eb900de027803307020dda019c04f07261e6c16e80330fae142422d8068806700cc01b8069059e1e6a01bc04f00660afc4a94033809e015c3e7803300d200dc0d082b5096a0ccc0b48063029d00de3e7800d05ba127c0278b630faa1f4c3b9850d174d00ce0278b6302aa00cc20b82dd00660fe45f886550bee015c3e7849f009e0ad425a80370666118c26d824b16822bec0df8062806703c45f886550bee00cc02b87cf05ba013c1e8803706660b3423180a106fe157a019c7d105ba03c45f886510ac626ac02b87cf001a0164019878681e305540f6405780ae03c4034840d0fa103c61fc82dd0a16013c08a87d301e20ab45494115880e1f4202bc2dd0a16013c0b88491055a27243e9404f8f361ec416e804f0db21dca027c79b009e0ac402b804f0f620b1413582dd0a561f3c28587d107320d5410487d90c5e13143288551080e25cc3e940578f620b1416e89a1093e003432880570f9d013e3d88115058a09ac16e804f0f9e142c19083990fa1013e06f800d058a0b743ea835500321f5c28484a3174e2a543e983f9009d04563d8879b05ba0ab40e7410f83820d3a083c1870485007610582aa8033007400c40ff84f213ac3fb40f38fca0de43e740ef8932124c41d83088027096400940b58f262482020c1a3034a02d40208095086606c40794003855e000a074c205173103663e882eb0fe9032e07f80ef061e0edc2f840b58346025408a40a787f20612052c79301370ad428b809b04b2008204dc23d013608141bb4061847a06ec05a8132807f03a40344037856a2b540304017967a005c125802d011e12ec3c9803714ea0ebc1d580dd01b20bdc0878227051e07cc2934037817e1e4c016851b0b460b0416a81751265005e00b80bf006e04f40a28c11022e147c3548517121e085c052803f05820b540d44037802e02fc17d802d011e2cf43c9890f042e032c1eb83d50a3e146c05282c105aa075c480886b122223b449988fb020e029c235803681970ebc1d580dd05ee289c0fb8526802f02fc016808f097603840a88a75075e0eac06e80d905ee289c08781f704562b1c29381ef002e0b4c13180a1048a032a0a8c3d10f260e1a070c08f043a038427180d9075e05440a9812109c90e1e001892086fb0cac1a0408d870e0e3404641f383e611e20eec7b90f6607743da400f87360f241be800e8713142c5f58a3f15850e1610981bc824f0ebc06c812707550e0e1b984e084a720243db86d90f4102c61568252802702c40094381933a004a068c0d1002504fe09f801282b7056c009437b8a0a004a130c26100250dc62ac8012827304e4009421b8436004a0f5c1eb0025045608a8012816b02d400941e983d2004a0ddc1bb002502ae0558012824b0494009436f8c46004a123c247002504ce099801286db0dbc00941918322004a1b4c471002503f607e8012805700ac00942d389a20b4a1b3cbad00250aae155801280df01bc009435b938a004a1abc4830025035e06b80128117022c00943558d7e004a060c0c10025058e0b1801286a30d4400941d983b2004a04bc09700250d4e22b8012869f10c40094095812a004a1a6c3670025090e1218012810b)) (q (ReplayFast.packedGroup 6 0x34c462401f8f461d84018802f05b61d8440980690fe602bc32985b705a2007c4e882c304ca1ee4153877a80630744406402f9676007a016c23d047e0b9c146809503d1007e00f80050f71007e4098291063a0a043f987ff0ec20e7420384c90aa2194c32889ab0b7e18f430880330ef6013440581b90f45005e002881300d21ffc3dc87f3091e1e8a008cab9131a18ea007c0010689001e000823f03ea001c28b802a801301e410b801f0242052a003c00103ea084c00380cf03b1001e000832d03ea001c2cf837a800f0004196816303ea08fc1b3817d0306023c10d83a9041a052a002c393000229bc1bb809b00ad000600b800f00020b54160892e800300044b987928003001413780051012001c00287f1000a002400089a10ca619440e68779038601343f1880104e21e82007c5a30001001e00380050f6e00243e1897303b9001e3da8009093e00143db800101f2003405883250c7e25345e9806917c21f0a002c00f000e004400287b88023000405f80090022003c00680050fe62e1c3f24011800201f4007c01100d20e4c0038009001e1f0c54887b4802f0584000401187fe055420c83df082e01fa007c0090a16143411187b2800f000459e80010012127c0038813001e1f94006801700aa168c3b0400f90260044004400785220f7c0078007005a04340048beb0c92159432285e50a16000425d808f0ffa2fcc4b382e50d8900b60048beb0c7e25345c383fd07ba26fc14980fe800f000400480070fc22ee428480b707d5003e00080090b460162003c00100121fbc006811c800b2cf4000c001000a002424f8529000e003c40487ef0f86003400187850a1a099c29b86450ffa0e745468820801f001c0028009001e028400780090982001c0198c190f6a1ddc36c879e801f13040008005006600343f18c190fc1001e000800500660024003800d07261f8c3f7854900d1001e00280330012001c1bb82a900d215243bc827b0f41001e0028033101200243c2850d065614a43d6826514de20843fe811b08820e742838052800300cc004849f15ae191c2eb8007005e27a4172832b05d2293431f85f9169e0d0c1cd8a69005a003c002859b0012127c56b86470bee106403481a1000208bc04e8009093e13b4018810309ba118c2608b07103500c603385af02da01140f181931112222c29188808003002424f8ad70c8e17dc31f894d073e046c0348031006e068403385d7068e19142f284190a16069c16a84c3029a0a4426c84dd03c6304c2b989ed0b26167408f80010086030c06280a9074a0efc1e1810b086e0e84472808d131222fa01bc0690342046c20c8009093e062c0d384c309ba304c4f6859d008623aa018c1a1057e062c18b402f8012127c56b863f129a003c00288090fe22f8403489a1005e06b4186402f857e15b44a987b6805b002424f803315ae18fc4a6800507f229a43108808800f002424f8ad70c7e25340028007101200b41fc8620805b0014003880906e6002424f8ad70c7e2534007880313a616840d084370a2e10ea003c03306e6002424f8ad70c7e17e4322852914d22d3c1958535005a208430e806d0db60fe41cd85e5001e0024019850b000a15f42d087fd03422d9c21b80c7052e06bc1df812d000d00b60198009093e2b5c53483f907360dcc32285e5001e142c5dc840b00d2068421b83bf07460b9406c843b0a422c1a007c009000a003c3ff881300232e1c3f9400f8012127c0198ad70c9215940028379021a29a44b387f0800b004400789730066002440986d70db61fbc5f586470bee208425f846908ce1ff45f586490aca191c2fb85d706f200141c483c10856163408040118012130400789730066127c00887e50d561a9c07987e115a212e420083f70caa194c281850d006200ec08480ad0bee16dc1e28aef0f3a078c05c8ba3059e0a12008c973006600440828027967601a2008c009146618fc4a68620801f25cc00787f30f2600cc017833502d60fd41f7824103022b8c1b1803e801f003405880330012127c0078bb1167625743c98813014e00bc1bc827f06ba05ac1df81810451003e5d881310012130400680b1093e2ec459d811b00d2029c27e85030a1a00e43b74009852a09e4023828117aa19444d585bf001200cc0448041001a2cec5d8806903f6046c18580a4801309e414a804705022f54329800904fa0e74007800d005a0a2c16f80a3013d003e13e8279052a011c1408bd50ca226ac32985ed0caa16b432b84010982009c1638283012201dc30289b7060e1d1c007830509ce039c245832906e61c5c1818a85057609340e58238801309e414a804705022f5432985ed0caa17dc200879300120a0c01b89b7053e038c5e9806914ce168c1b984290022063c16f815706c2012a023c08100ca011c0348279052a1304043829d091e0af2043ca6f16a2046c15f8b2e80cb011c0348279052a021c260828b049e0a740328033065629bc55a811b057e092457e40478342055414a8279010e10642608027058e25dc32a86530ca2175c2fb85ed1356104c59e803309421c3c195816705060f441c1803109b2078c04c82bb029a011c42c81c506ee0a72023c0e5008e0c542a2837c8133078c0aa822f013a02644528887063602b407240a5853a0a2c05e8a24813f02fc14e4087880e02064b9827c80ff) (ReplayFast.packedGroup 6 0x340048017064e001c28a823f06620dcc21186070aa6253400d82a0803300740074015801a000c13e4011854a097415b4003800a000400b8003006600540068009000e04343f88061004600e40084003802a003c00680250032000c3db40258002003c00382f5002a0034004800100c21d7c3db8a1b1001008e0008061005d0056000804b002e00240cb8005001a0054160400f801a002400b800f0066008c0868027134600944e987e8804f000400b800d021a008c00780330012001c3f180610ebe2b745194025802e0ff45344023801a003c0198279008e09f200ac0010012001c00b80f100c10036000804b1676005c006801501622ae431f894d16c6002403481c900522c7a00ac015003b21b4003401580022d8c00684a7002e00540048b3b00d21014277801d017a0d5412b87e6803b005c55c863f129a00a400d87c4801b09e400e8015001a0a0a00ecb6316760024034830b003619442df806b0236029200ac0070a2a2cec00a401b8e96005a00ac01b16c602f42f082d7066a00540e383f4802b001c28b833505ae178400d801500020cd411f8069017a0d6c19c891506d20cc409b822c802b000419c8b97006626e400b800900d2101416b8015004e059200dc001000e146400d82b316da06d431c85150272007200dc017003600940198009167601a42f0840512b6194c32885e50bda158c519802b13ae008a015c7a509ce0a22013c3c1004500960008b63000e005c5e989630bc20b5c28b81f5069604ec0e9401b80020b8c12d810f003600cc17980488037000417182e50012006c13c87f70046142c31a83f90c8209da00dc009002e100400d402384f208443fb401b8012005c1e083990036009c004401b8a1608cc31b40098002012c0008005052a005c0048809022a0cac31f85f9020d002659d80050002005c004880900d20a5403187c3022a1da4176863e80130a5400d850d00121e1200dc00100960a544c886450bda1eb403480170ffa03ac27387ef03f603242f082d71191002600082950a12142c40d87ef05c60d4c0e0831900d5001e003800900462cec00d402380020cdc003401b82be0b6449740098002001c19a8338800f0004003801b002e0434004834500660014160803f0076004655c86c30c7e20243db82c90ebd0026000823f000e08f40168045068a0ce4102828d01ba0eb41978b18800f006c003800907d6003c00b810d003600cc4c889450c7e17e40bb82870c75002626f8001000e00240ce802c8013000400d801700460094231825b012a147400480db0c5a004440040258002005c293815b1811008e000801703fe3022005c5e10405001e26f8005000205541df823f0036005c02683eb005a03dc0ce81110232044c086800711ee234445c8033122600d401189910c8e192430d856508460dcc1ba802b02662a1401281db0015013600081550a3e00b4489826d01b6044445c821f11a203b4483401b84f2000400d804b868a00ca00dc01b04fa006c023c295002e26c4300865700a1009e14f82bd098a1704013401b96c60af401b8279002e2cec03482d702b1004600083fd04b6004430587e680230ff42318a55169218fc0db894d0022274c0198a690fd1004600081230115002e40a877f0f7a0c043b1400980ba017c00b80090066002c008807500990046004800b0066005c14a8021055a202400d837300e20fe400885010625006e000801700360a544f482e505c6011c416882f07f6307a023c32b094e117c526823680370a542e985d70bf2191c29f818c80172cec02580090066011c0008069066a016c02f823f041e0d4c171807305fa006c16d80f5066e0d54005831102dd0026000804b00b608fc10981f5065a00245e98b6f067a07c41a980ee80130004025804f00ba014c004832d03ea084c11f808f044207641b5818300aa052c15c802480ab036c0124009800207d411f835305c60644179821900f201bc07e80d50011014e00081f5042608fc20b808504be02cc0c8404f800207d402e805f047e01d420b808504760642025c00100ba017c00b82950096084c0de81f5009e01d4034805300c62022029c00104262dbc09d8962809f000402581f50426013c5b7896302820082027c00100960cb40fa871701a2000412d83708097012c000805f05c60b8419c404d852a20243748a690fdd012e0198047802e1fbc14a84a715ae19142f287fd13ae206a022c00107ae00b2021c23d03fa260400f401980020ae406f8b5301c202ec0d88198801b006406f86a9177e0ec457482b9048229e400684e5047e056c027401981be1aa45df83b115d20fd409782b9003204ac12a800d067229e411e83d7069a1484016403f8fe2065c3fe403b858200e440483110f5a1f0c1ce81348073129c0008197152a1edc28480970af500de1788189053500c643484ed113900be1348808803f09440744017803e0004017801707021ee43ff881305021e8c36c877b06aa202c17787f2805f00c403480fb16c600bc3bd87b904ce0bfc140850d0966204a018c02f0ef6204c1408001003e0e043dc86d90f4500be59d802f0fca1fcc1cc881300d20414140850b003e2db43dc87a304d6297c406402f803e2db43dc881300d20b2c1368001073e01ac53c80df0762046c19180cd07ae035c3f987a305ae03ac1358173115a))) (q (q (ReplayFast.packedGroup 3 0x7f40218127162d007600d8005001a002400b8003064e003c00385150106008c0108001068a00740cf819d02aa0e7c0bc817f02fa05ec46e8929006223240a180c5075a032c13989228047001400180830036055400b8023004a0b54000823f03a60d641b18215006100960aa814702fe05f40184023801a002400b8003064e0014041801d85aa24b200dc001001e001c1ea83d7077e0064002800d0012005c00183270a2a08f4060801b06e207f41b983510d9602745cd81ff00660afc01e801112b6010c0f382f90caa19441568227165a175c2df807b02920a641d8848b05ca0d0200dc0010182000400280030106) (ReplayFast.packedGroup 2 0x1a4185800d002e00440498014800f000400e801b003200140068009002e000c1938007001e145404e8021055a08f403c8205068a0dc400f8033006e0dcc008895b05460be432885d7165a16fc14c848b004602ac0d98127130d008e03d8149179e0d02010c001003a027400d8019001e08f403c8205024a)) (q (ReplayFast.packedGroup 1 0x5c00180050012001c034830b002a19ec300800f001a09e414e8041049e00cc19f828a801f00040068007082e003c1b78032801f000c0028009000e) (ReplayFast.packedGroup 0 0xa000c00082590016000400980038002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15897 : (runProg 6 (evenMask 217) (s15897,get4 s15897 0) p15897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h86 h96 h103 h110 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15897 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5626 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u117 (R u86 Z1058 86) 117),Z2407,Z3739⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z6935,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,Z1358,(R u53 Z2725 53),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u4 Z557 4),(R Z7604 u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1762,(R u57 Z2917 57),(R (R Z4620 u107 107) u127 127)⟩,⟨Z744,(R Z2055 u39 39),Z3386,(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u86 Z1122 86),Z2472,Z3806⟩,⟨⟨(R u4 Z335 4),(R (R Z7018 u46 46) u110 110),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1473,(R u53 Z2756 53),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨(R u78 Z626 78),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u78 Z626 78),(R u78 Z626 78)⟩,(R u68 Z1857 68),(R u124 Z3095 124),Z4716⟩,⟨(R u78 Z788 78),Z2151,Z3472,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5805 u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1165,(R u57 (R u53 Z2518 53) 57),Z3874⟩,⟨⟨(R u1 Z389 1),(R Z7201 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1564,(R u53 Z2808 53),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u78 Z686 78),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1947,(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z4989 u32 32) u96 96)⟩,⟨Z899,Z2243,Z3593,(R (R Z5519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6752,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u86 Z1224 86),(R Z2639 u59 59),(R Z4088 u107 107)⟩,⟨⟨Z490,(R (R (R Z7394 u46 46) u64 64) u110 110),Z490,Z490⟩,(R u65 Z1692 65),(R Z2885 u64 64),(R Z4480 u107 107)⟩,⟨Z711,(R u103 Z2011 103),Z3323,(R (R Z5240 u32 32) u96 96)⟩,⟨(R u4 Z987 4),Z2310,Z3696,(R (R (R Z5608 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u117 Z1067 117),Z2414,Z3759⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z6944,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,(R (R Z1420 u32 32) u60 60),(R u53 Z2732 53),(R Z4311 u127 127)⟩,⟨⟨(R u4 Z564 4),(R (R Z7648 u46 46) u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1779,(R u57 Z2951 57),Z4644⟩,⟨Z752,(R u103 Z2062 103),Z3418,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5693 u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u86 Z1126 86),(R Z2479 u64 64),Z3829⟩,⟨⟨(R u4 Z346 4),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1497 u125 125),(R u117 Z2780 117),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R u78 Z631 78),(R (R Z7787 u46 46) u110 110),(R u78 Z631 78),(R u78 Z631 78)⟩,Z1871,(R u57 (R u53 Z3110 53) 57),(R (R Z4939 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2177,Z3493,(R (R (R Z5439 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5817,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1181,Z2576,Z3878⟩,⟨⟨(R u65 Z415 65),(R (R Z7261 u46 46) u110 110),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1568,(R u53 Z2821 53),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R u78 Z695 78),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u78 Z695 78),(R u78 Z695 78)⟩,Z1962,(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z5022 u107 107)⟩,⟨Z914,Z2253,Z3620,Z5564⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z6852 u46 46) u110 110),(R u1 Z181 1),(R u1 Z181 1)⟩,(R u57 Z1244 57),Z2673,Z4198⟩,⟨⟨Z506,Z7456,Z506,Z506⟩,Z1723,Z2895,Z4500⟩,⟨Z716,(R u103 Z2025 103),Z3351,(R (R (R Z5246 u32 32) u96 96) u127 127)⟩,⟨(R u68 Z1002 68),(R Z2320 u46 46),Z3713,(R (R (R Z5612 u32 32) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5636 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 Z1107 86),Z2431,Z3778⟩,⟨⟨Z289,(R (R Z6967 u46 46) u110 110),Z289,Z289⟩,Z1447,(R u117 Z2740 117),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u68 Z581 68),(R Z7704 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1828 4),(R u57 Z2955 57),Z4668⟩,⟨(R (R Z779 u14 14) u32 32),Z2067,Z3425,(R Z5402 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5789 u107 107),Z88,Z88⟩,Z1134,Z2489,Z3837⟩,⟨⟨(R u68 Z361 68),(R (R Z7141 u46 46) u110 110),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u86 Z1531 86),(R u117 Z2784 117),(R (R (R Z4436 u32 32) u96 96) u107 107)⟩,⟨⟨(R u78 Z635 78),(R Z7795 u64 64),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u117 Z1905 117),Z3158,(R (R Z4979 u32 32) u96 96)⟩,⟨(R u65 Z840 65),(R (R (R Z2187 u105 105) u110 110) u122 122),Z3547,(R (R Z5509 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5834 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1203 u22 22) u32 32),Z2585,Z3882⟩,⟨⟨(R Z461 u14 14),(R (R (R Z7289 u46 46) u64 64) u110 110),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1573,Z2859,(R (R Z4462 u32 32) u96 96)⟩,⟨(R (R u78 Z703 78) u110 110),(R Z1974 u110 110),(R Z3235 u64 64),(R Z5041 u127 127)⟩,⟨Z935,(R u124 Z2280 124),Z3647,(R (R (R Z5589 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1296,(R u124 Z2706 124),Z4208⟩,⟨⟨(R Z540 u91 91),(R (R Z7475 u46 46) u110 110),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1743,Z2905,(R Z4572 u115 115)⟩,⟨Z723,(R u103 Z2029 103),Z3357,Z5334⟩,⟨(R u68 Z1010 68),(R (R (R Z2344 u105 105) u110 110) u125 125),Z3725,(R (R (R Z5617 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5641 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u86 Z1114 86),Z2454,Z3787⟩,⟨⟨(R Z306 u39 39),(R (R Z6997 u46 46) u110 110),(R Z306 u39 39),(R Z306 u39 39)⟩,Z1469,(R u117 Z2751 117),(R Z4388 u107 107)⟩,⟨⟨(R u68 Z592 68),(R (R Z7755 u46 46) u110 110),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1837 4),(R u124 (R u123 Z3085 123) 124),Z4688⟩,⟨(R Z783 u32 32),(R u57 Z2086 57),Z3467,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5795 u107 107) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1151,(R Z2503 u110 110),Z3861⟩,⟨⟨(R u68 Z373 68),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u86 (R u78 Z1543 78) 86),(R u117 (R u86 Z2788 86) 117),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨(R u78 Z679 78),(R (R Z7827 u46 46) u110 110),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u117 Z1914 117),(R (R Z3181 u46 46) u64 64),(R (R Z4984 u32 32) u96 96)⟩,⟨Z879,Z2207,Z3585,(R (R Z5514 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6337,(R u68 Z167 68),(R u68 Z167 68)⟩,(R u86 Z1212 86),(R (R Z2610 u113 113) u122 122),Z3886⟩,⟨⟨(R u78 Z473 78),(R Z7306 u64 64),(R u78 Z473 78),(R u78 Z473 78)⟩,(R (R Z1603 u96 96) u127 127),(R Z2880 u64 64),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨Z707,(R u103 Z2005 103),Z3304,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨(R u4 Z973 4),(R u124 Z2285 124),Z3677,(R (R (R Z5593 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨Z225,(R Z6916 u64 64),Z225,Z225⟩,(R (R Z1337 u89 89) u122 122),(R Z2715 u115 115),Z4240⟩,⟨⟨(R u4 Z548 4),(R Z7487 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1752,Z2909,(R Z4592 u107 107)⟩,⟨Z735,Z2044,Z3376,(R (R Z5344 u32 32) u96 96)⟩,⟨Z1023,Z2401,Z3733,(R (R (R Z5621 u32 32) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u117 (R u86 Z1059 86) 117),Z2408,Z3741⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z6941,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,(R Z1363 u59 59),(R u53 Z2726 53),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u4 Z560 4),(R (R Z7619 u46 46) u110 110),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1764,(R u57 Z2918 57),Z4626⟩,⟨Z746,(R u103 Z2058 103),Z3388,(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5648 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u86 Z1123 86),(R (R Z2475 u46 46) u64 64),Z3823⟩,⟨⟨(R u4 Z339 4),(R (R Z7023 u46 46) u110 110),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1487,(R u53 Z2758 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u78 Z627 78),(R (R Z7778 u46 46) u110 110),(R u78 Z627 78),(R u78 Z627 78)⟩,(R u68 Z1859 68),(R u124 Z3096 124),(R Z4731 u127 127)⟩,⟨(R u78 Z797 78),(R Z2157 u46 46),Z3475,(R (R (R Z5436 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5806 u107 107) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,Z1177,(R u57 (R u53 Z2524 53) 57),Z3875⟩,⟨⟨(R u1 Z392 1),Z7218,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1565,(R u53 Z2810 53),(R (R (R Z4449 u32 32) u96 96) u115 115)⟩,⟨⟨(R u78 Z689 78),(R (R Z7843 u46 46) u110 110),(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1948 u46 46),(R (R Z3206 u122 122) u125 125),(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨(R u86 Z901 86),Z2246,Z3595,(R (R (R Z5520 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6806,(R u68 Z174 68),(R u68 Z174 68)⟩,(R Z1233 u96 96),Z2666,(R Z4118 u127 127)⟩,⟨⟨Z493,(R Z7396 u64 64),Z493,Z493⟩,(R (R Z1706 u105 105) u113 113),Z2891,Z4484⟩,⟨Z712,(R u103 Z2012 103),Z3331,(R (R (R Z5242 u32 32) u96 96) u115 115)⟩,⟨(R u4 Z989 4),(R Z2316 u46 46),Z3707,(R (R Z5609 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5632 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u86 Z1103 86),Z2417,Z3762⟩,⟨⟨(R u78 Z269 78),(R Z6945 u64 64),(R u78 Z269 78),(R u78 Z269 78)⟩,(R u124 Z1435 124),(R u53 Z2735 53),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u4 Z566 4),(R (R Z7656 u46 46) u110 110),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1787 u39 39),(R u57 Z2952 57),(R Z4648 u127 127)⟩,⟨Z755,(R u103 Z2064 103),Z3420,Z5376⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5707 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u86 Z1127 86),(R (R Z2480 u46 46) u64 64),Z3830⟩,⟨⟨(R u4 Z347 4),(R Z7035 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R Z1498 u89 89) u125 125),(R u117 Z2781 117),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u78 Z632 78),(R Z7790 u64 64),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u53 Z1879 53),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨(R u1 Z817 1),(R (R (R Z2183 u105 105) u110 110) u122 122),Z3495,(R (R (R Z5441 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5819,(R u68 Z160 68),(R u68 Z160 68)⟩,Z1182,Z2581,Z3879⟩,⟨⟨(R u65 Z418 65),(R Z7264 u64 64),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1569,(R u117 (R u103 Z2835 103) 117),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u78 Z699 78),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u78 Z699 78),(R u78 Z699 78)⟩,(R Z1971 u110 110),(R (R Z3232 u59 59) u64 64),(R (R Z5028 u107 107) u127 127)⟩,⟨Z922,(R Z2266 u60 60),Z3629,(R Z5583 u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z6855 u64 64),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u57 Z1248 57),Z2678,Z4200⟩,⟨⟨Z512,(R (R Z7457 u46 46) u110 110),Z512,Z512⟩,Z1729,Z2897,Z4508⟩,⟨Z718,(R u103 Z2026 103),Z3352,(R Z5305 u115 115)⟩,⟨(R u68 Z1004 68),Z2321,Z3718,(R (R Z5613 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u86 Z1108 86),(R u103 Z2436 103),Z3780⟩,⟨⟨Z295,Z6971,Z295,Z295⟩,Z1450,(R u117 Z2741 117),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1833 4),(R u57 Z2956 57),(R Z4671 u127 127)⟩,⟨(R Z780 u14 14),Z2071,Z3441,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5790 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1135,Z2498,Z3839⟩,⟨⟨(R u68 Z366 68),(R Z7144 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u78 Z1532 78),(R u117 Z2785 117),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z641,(R Z7796 u64 64),Z641,Z641⟩,(R u117 Z1907 117),Z3176,(R (R Z4981 u32 32) u96 96)⟩,⟨(R u65 Z849 65),Z2190,Z3550,(R (R Z5511 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5837 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1208 u22 22) u32 32),Z2602,Z3883⟩,⟨⟨(R Z466 u14 14),(R Z7291 u64 64),(R Z466 u14 14),(R Z466 u14 14)⟩,Z1593,Z2865,(R (R Z4463 u32 32) u96 96)⟩,⟨(R (R u78 Z704 78) u110 110),(R Z1975 u110 110),(R Z3237 u59 59),(R Z5053 u127 127)⟩,⟨(R Z966 u115 115),Z2281,Z3671,(R (R Z5590 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6889,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1302,(R u124 Z2707 124),Z4224⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z7479 u46 46) u110 110),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,Z1744,Z2906,Z4574⟩,⟨Z728,Z2030,Z3372,(R (R Z5340 u32 32) u96 96)⟩,⟨(R u68 Z1012 68),(R (R Z2345 u110 110) u125 125),Z3726,(R (R (R Z5618 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u86 Z1117 86),Z2459,Z3789⟩,⟨⟨(R u103 Z322 103),Z7004,(R u103 Z322 103),(R u103 Z322 103)⟩,Z1470,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4392⟩,⟨⟨Z599,(R (R Z7759 u46 46) u110 110),Z599,Z599⟩,(R u4 Z1838 4),(R u124 (R u123 Z3086 123) 124),(R Z4692 u127 127)⟩,⟨(R (R Z784 u14 14) u32 32),(R u57 Z2089 57),Z3469,(R (R (R Z5431 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5796 u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1158,(R Z2504 u110 110),Z3866⟩,⟨⟨(R u68 Z377 68),(R (R Z7184 u46 46) u110 110),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u78 Z1545 78),(R u117 (R u86 Z2789 86) 117),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨(R u78 Z680 78),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1924,(R (R Z3182 u46 46) u64 64),(R (R Z4985 u32 32) u96 96)⟩,⟨(R Z885 u22 22),(R Z2210 u59 59),Z3586,(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6597 u64 64),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1215,(R (R Z2611 u113 113) u122 122),(R (R Z3922 u32 32) u96 96)⟩,⟨⟨(R u78 Z478 78),Z7365,(R u78 Z478 78),(R u78 Z478 78)⟩,(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z2881 u64 64),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩,⟨Z708,(R u103 Z2007 103),(R u124 Z3307 124),(R (R Z5222 u32 32) u96 96)⟩,⟨(R u4 Z978 4),(R u124 Z2287 124),Z3690,(R (R Z5594 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,Z6927,Z228,Z228⟩,(R (R Z1338 u89 89) u122 122),(R u53 Z2721 53),Z4248⟩,⟨⟨(R u4 Z551 4),(R Z7538 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1755,Z2910,(R Z4596 u107 107)⟩,⟨Z738,Z2046,Z3382,(R (R Z5345 u32 32) u96 96)⟩,⟨(R u53 Z1038 53),Z2402,Z3735,(R (R (R Z5623 u32 32) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5628 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u117 Z1062 117),Z2411,Z3756⟩,⟨⟨(R u78 Z263 78),(R (R Z6942 u46 46) u110 110),(R u78 Z263 78),(R u78 Z263 78)⟩,(R Z1364 u59 59),(R u53 Z2728 53),Z4268⟩,⟨⟨(R u4 Z561 4),(R (R Z7627 u46 46) u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1765,(R u57 Z2928 57),Z4628⟩,⟨Z747,(R u103 Z2059 103),Z3413,(R (R (R Z5351 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u86 Z1124 86),(R (R Z2477 u46 46) u64 64),Z3826⟩,⟨⟨(R u4 Z340 4),Z7028,(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R Z1495 u89 89) u125 125),(R u53 Z2759 53),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R u78 Z628 78),(R (R Z7783 u46 46) u110 110),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u68 Z1860 68),(R u124 Z3097 124),(R Z4732 u127 127)⟩,⟨(R u78 Z799 78),(R Z2159 u46 46),Z3489,(R (R (R Z5437 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5813 u107 107) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1178,Z2560,Z3876⟩,⟨⟨(R u1 Z398 1),Z7229,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1566,(R u53 Z2817 53),(R (R (R Z4450 u32 32) u96 96) u115 115)⟩,⟨⟨(R u78 Z690 78),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u78 Z690 78),(R u78 Z690 78)⟩,(R Z1949 u46 46),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4994⟩,⟨(R u86 Z903 86),Z2247,Z3596,(R Z5542 u107 107)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6818,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u57 Z1239 57),Z2667,(R Z4120 u127 127)⟩,⟨⟨Z500,(R (R Z7440 u46 46) u110 110),Z500,Z500⟩,Z1712,Z2893,Z4492⟩,⟨Z713,(R u103 Z2013 103),Z3337,(R (R Z5243 u32 32) u96 96)⟩,⟨(R u4 Z990 4),(R Z2318 u46 46),Z3710,(R (R Z5610 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u86 Z1104 86),Z2420,Z3763⟩,⟨⟨(R u86 Z270 86),Z6959,(R u86 Z270 86),(R u86 Z270 86)⟩,(R u124 Z1436 124),(R u53 Z2736 53),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨(R u68 Z574 68),(R (R Z7682 u46 46) u110 110),(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1788 u39 39),(R u57 Z2953 57),(R Z4656 u115 115)⟩,⟨Z756,(R u103 Z2065 103),Z3422,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5760 u107 107) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u86 Z1128 86),Z2485,Z3833⟩,⟨⟨(R u4 Z351 4),Z7044,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1500,(R u117 Z2782 117),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R u78 Z633 78),(R (R Z7791 u46 46) u110 110),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u117 (R u103 Z1900 103) 117),(R u57 (R u53 Z3122 53) 57),(R (R Z4966 u32 32) u96 96)⟩,⟨(R u1 Z819 1),(R (R Z2184 u105 105) u110 110),Z3540,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5822 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1189,Z2582,Z3880⟩,⟨⟨(R u65 Z424 65),(R (R Z7279 u46 46) u110 110),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1571,(R u117 Z2836 117),(R (R Z4456 u32 32) u96 96)⟩,⟨(R (R u78 Z701 78) u110 110),(R Z1972 u110 110),(R (R Z3233 u59 59) u64 64),Z5029⟩,⟨Z924,(R Z2267 u60 60),Z3633,(R Z5586 u127 127)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z6859 u46 46) u110 110),(R u1 Z192 1),(R u1 Z192 1)⟩,Z1288,Z2679,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z514,(R Z7460 u64 64),Z514,Z514⟩,Z1736,Z2899,(R Z4512 u127 127)⟩,⟨Z719,(R u103 Z2027 103),Z3353,(R Z5325 u91 91)⟩,⟨(R u68 Z1006 68),Z2336,Z3719,(R (R Z5615 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 Z1110 86),(R u103 Z2442 103),Z3782⟩,⟨⟨Z302,(R (R Z6978 u46 46) u110 110),Z302,Z302⟩,Z1452,(R u117 Z2744 117),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u68 Z589 68),(R (R Z7737 u46 46) u110 110),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1834 4),(R u124 (R u123 Z3083 123) 124),(R Z4676 u115 115)⟩,⟨(R (R Z781 u14 14) u32 32),Z2072,Z3446,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5792 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1137,Z2500,Z3840⟩,⟨⟨(R u68 Z367 68),(R (R Z7148 u46 46) u110 110),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u86 (R u78 Z1534 78) 86),(R u117 (R u86 Z2786 86) 117),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z644,(R (R (R Z7814 u46 46) u64 64) u110 110),Z644,Z644⟩,(R u117 (R u103 Z1911 103) 117),(R (R Z3179 u46 46) u64 64),(R (R (R Z4982 u32 32) u96 96) u107 107)⟩,⟨(R (R Z859 u89 89) u113 113),Z2194,Z3574,(R (R (R Z5512 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5842 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u86 Z1209 86),(R (R Z2607 u113 113) u122 122),Z3884⟩,⟨⟨(R u78 Z467 78),Z7302,(R u78 Z467 78),(R u78 Z467 78)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2866,(R (R Z4464 u32 32) u96 96)⟩,⟨Z705,(R Z1976 u110 110),(R u124 Z3301 124),(R (R Z5195 u32 32) u96 96)⟩,⟨(R (R Z967 u91 91) u115 115),(R u124 Z2282 124),Z3674,(R (R Z5591 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6905,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1305,(R u124 Z2709 124),Z4228⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z7483 u46 46) u110 110),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1746,Z2907,Z4576⟩,⟨Z733,Z2041,Z3373,(R (R Z5342 u32 32) u96 96)⟩,⟨(R u68 Z1013 68),(R (R (R Z2346 u105 105) u110 110) u125 125),Z3729,(R (R (R Z5619 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u86 Z1120 86),Z2461,Z3801⟩,⟨⟨(R u103 Z327 103),(R (R Z7005 u46 46) u110 110),(R u103 Z327 103),(R u103 Z327 103)⟩,Z1471,(R u53 Z2754 53),(R Z4419 u127 127)⟩,⟨⟨Z615,(R (R Z7763 u46 46) u110 110),Z615,Z615⟩,(R u68 Z1848 68),(R u124 (R u123 Z3087 123) 124),(R Z4704 u115 115)⟩,⟨(R u78 Z785 78),(R u57 Z2095 57),Z3470,(R (R (R Z5433 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5798 u107 107),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1160,(R Z2506 u110 110),Z3868⟩,⟨⟨(R u68 Z378 68),(R Z7187 u64 64),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u86 (R u78 Z1546 78) 86),Z2806,(R (R Z4445 u32 32) u96 96)⟩,⟨⟨(R u78 Z681 78),(R (R Z7833 u46 46) u110 110),(R u78 Z681 78),(R u78 Z681 78)⟩,Z1937,(R Z3183 u46 46),(R (R (R Z4986 u32 32) u96 96) u115 115)⟩,⟨(R u86 Z895 86),(R Z2212 u59 59),Z3589,(R (R (R Z5516 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1218,(R Z2634 u59 59),Z3966⟩,⟨⟨(R u78 Z479 78),(R (R Z7366 u46 46) u110 110),(R u78 Z479 78),(R u78 Z479 78)⟩,Z1680,(R Z2883 u64 64),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩,⟨Z709,(R u103 Z2008 103),(R (R Z3314 u96 96) u127 127),(R (R Z5235 u32 32) u96 96)⟩,⟨(R u4 Z984 4),(R Z2290 u107 107),Z3691,(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z6928 u46 46) u110 110),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,(R (R Z1339 u89 89) u122 122),(R u53 Z2722 53),(R Z4252 u127 127)⟩,⟨⟨(R u4 Z554 4),(R (R Z7574 u46 46) u110 110),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1760,Z2911,(R Z4608 u107 107)⟩,⟨Z740,Z2047,Z3384,(R (R Z5346 u32 32) u96 96)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2404,Z3737,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5630 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u117 Z1064 117),Z2413,Z3758⟩,⟨⟨(R u86 Z264 86),Z6943,(R u86 Z264 86),(R u86 Z264 86)⟩,(R Z1367 u59 59),(R u53 Z2729 53),(R Z4309 u127 127)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1773,(R (R u57 Z2929 57) u59 59),(R Z4632 u115 115)⟩,⟨Z751,(R u103 Z2061 103),Z3417,Z5356⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u86 Z1125 86),(R (R Z2478 u46 46) u64 64),Z3827⟩,⟨⟨(R u4 Z345 4),(R (R Z7031 u46 46) u110 110),(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R Z1496 u89 89) u125 125),(R u53 Z2761 53),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u78 Z629 78),(R Z7786 u64 64),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u68 Z1862 68),(R u124 (R Z3104 u122 122) 124),(R (R Z4924 u32 32) u96 96)⟩,⟨(R Z809 u96 96),(R Z2161 u46 46),Z3491,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5816 u107 107) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,Z1179,Z2573,Z3877⟩,⟨⟨(R u1 Z404 1),(R (R Z7253 u46 46) u110 110),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1567,(R u53 Z2819 53),(R (R (R Z4452 u32 32) u96 96) u115 115)⟩,⟨⟨(R u78 Z692 78),(R (R Z7849 u46 46) u110 110),(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1950 u46 46),(R (R Z3208 u110 110) u125 125),(R Z5021 u107 107)⟩,⟨(R u86 Z908 86),Z2249,Z3613,(R Z5557 u107 107)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6828 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u57 Z1242 57),Z2672,Z4192⟩,⟨⟨Z503,(R (R Z7449 u46 46) u110 110),Z503,Z503⟩,Z1717,Z2894,(R Z4496 u115 115)⟩,⟨Z714,(R u103 Z2024 103),Z3341,(R (R Z5245 u32 32) u96 96)⟩,⟨(R u68 Z999 68),(R Z2319 u46 46),Z3712,(R (R Z5611 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5634 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 Z1105 86),(R u103 Z2429 103),Z3775⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z6962,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R (R Z1441 u91 91) u96 96),(R u117 Z2737 117),(R Z4344 u91 91)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1827 4),(R u57 Z2954 57),Z4660⟩,⟨Z758,(R u103 Z2066 103),Z3424,(R (R Z5389 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5778 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1129,Z2488,Z3835⟩,⟨⟨(R u4 Z352 4),(R (R Z7078 u46 46) u110 110),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1507,(R u117 (R u86 Z2783 86) 117),(R (R (R Z4433 u32 32) u96 96) u107 107)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u117 Z1903 117),(R u57 (R u53 Z3123 53) 57),Z4975⟩,⟨(R u1 Z828 1),(R (R (R Z2185 u105 105) u110 110) u122 122),Z3546,(R (R Z5508 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5827 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1192,Z2583,Z3881⟩,⟨⟨Z450,(R (R Z7287 u46 46) u110 110),Z450,Z450⟩,Z1572,(R u117 (R u103 Z2848 103) 117),(R (R Z4461 u32 32) u96 96)⟩,⟨(R (R u78 Z702 78) u110 110),Z1973,(R (R Z3234 u59 59) u64 64),(R Z5035 u127 127)⟩,⟨Z930,Z2279,Z3642,(R (R Z5588 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6878 u46 46) u110 110),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1294,(R u124 Z2703 124),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z515,(R (R Z7464 u46 46) u110 110),Z515,Z515⟩,Z1740,Z2902,Z4560⟩,⟨Z722,(R u103 Z2028 103),Z3355,(R (R Z5327 u32 32) u96 96)⟩,⟨(R u68 Z1008 68),(R (R (R Z2342 u105 105) u110 110) u125 125),Z3722,(R (R (R Z5616 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5639 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u86 Z1113 86),(R (R Z2450 u107 107) u127 127),Z3786⟩,⟨⟨(R Z303 u39 39),(R Z6981 u64 64),(R Z303 u39 39),(R Z303 u39 39)⟩,Z1464,(R u117 Z2745 117),Z4376⟩,⟨⟨(R u68 Z590 68),(R (R Z7750 u46 46) u110 110),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1836 4),(R u124 (R u123 Z3084 123) 124),Z4680⟩,⟨(R (R Z782 u14 14) u32 32),Z2082,Z3462,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5794 u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1146,(R Z2502 u110 110),Z3854⟩,⟨⟨(R u68 Z372 68),(R (R Z7167 u46 46) u110 110),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u78 Z1536 78),(R u117 Z2787 117),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z651,(R (R Z7819 u46 46) u110 110),Z651,Z651⟩,(R u117 (R u103 Z1913 103) 117),(R Z3180 u64 64),(R (R Z4983 u32 32) u96 96)⟩,⟨Z864,Z2198,Z3575,(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5871 u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u86 Z1211 86),(R (R Z2608 u113 113) u122 122),Z3885⟩,⟨⟨(R u78 Z472 78),(R (R Z7303 u46 46) u110 110),(R u78 Z472 78),(R u78 Z472 78)⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),Z2878,(R (R (R Z4465 u32 32) u96 96) u127 127)⟩,⟨Z706,(R u103 Z2004 103),(R u124 Z3302 124),Z5202⟩,⟨(R (R Z968 u91 91) u115 115),(R u124 Z2284 124),Z3675,(R (R Z5592 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z6913 u46 46) u110 110),(R u65 Z218 65),(R u65 Z218 65)⟩,(R (R Z1336 u89 89) u122 122),(R u124 Z2710 124),(R Z4236 u115 115)⟩,⟨⟨Z546,(R (R (R Z7485 u46 46) u64 64) u110 110),Z546,Z546⟩,Z1749,Z2908,Z4584⟩,⟨Z734,Z2042,Z3375,(R (R (R Z5343 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z1015 68),(R (R Z2347 u105 105) u125 125),Z3732,(R (R (R (R Z5620 u32 32) u96 96) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u86 Z1121 86),Z2463,Z3803⟩,⟨⟨Z328,(R Z7008 u64 64),Z328,Z328⟩,Z1472,(R u53 Z2755 53),(R Z4420 u127 127)⟩,⟨⟨(R Z620 u14 14),(R (R Z7764 u46 46) u110 110),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u68 Z1853 68),(R u124 (R u123 Z3088 123) 124),(R (R Z4708 u115 115) u127 127)⟩,⟨(R u78 Z786 78),Z2136,Z3471,(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5801 u107 107) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1164,(R u57 (R u53 Z2512 53) 57),Z3873⟩,⟨⟨(R u68 Z379 68),(R (R Z7198 u46 46) u110 110),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1553,(R u53 Z2807 53),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u78 Z683 78),(R (R Z7837 u46 46) u110 110),(R u78 Z683 78),(R u78 Z683 78)⟩,(R Z1945 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z4987 u32 32) u96 96)⟩,⟨(R u86 Z897 86),Z2242,Z3591,(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6736,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u86 Z1221 86),(R Z2635 u59 59),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u78 Z485 78),(R Z7369 u64 64),(R u78 Z485 78),(R u78 Z485 78)⟩,(R u65 Z1689 65),(R Z2884 u64 64),Z4476⟩,⟨Z710,(R u103 Z2010 103),Z3317,(R (R Z5239 u32 32) u96 96)⟩,⟨(R u4 Z986 4),Z2295,Z3692,(R (R (R Z5597 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z6931 u64 64),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1349,(R u53 Z2724 53),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u4 Z555 4),(R (R Z7601 u46 46) u110 110),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1761,(R u57 Z2916 57),(R Z4616 u107 107)⟩,⟨Z741,(R Z2052 u39 39),Z3385,(R (R (R Z5347 u32 32) u96 96) u115 115)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z2405,Z3738,(R (R Z5625 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15897 ok15897)
