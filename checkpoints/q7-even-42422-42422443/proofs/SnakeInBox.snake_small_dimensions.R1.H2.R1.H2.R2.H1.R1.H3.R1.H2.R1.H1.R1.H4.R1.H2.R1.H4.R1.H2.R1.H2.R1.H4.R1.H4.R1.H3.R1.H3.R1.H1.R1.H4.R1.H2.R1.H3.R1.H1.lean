import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s40531 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 958547) (lf 1130525564072607792) (lf 90117)) (node (lf 105014032031887) (lf 3375481) (lf 8560289133987883630618) (lf 105014032031887)) (node (lf 103916399648923) (lf 102266124582956) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631495) (lf 963872580610719802) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 1646761) (lf 16712130777) (lf 7674638245168773726220) (lf 1646761)) (node (lf 1384489) (lf 774706006252159006) (lf 7969822193439333613606) (lf 1384489)) (node (lf 12685025441) (lf 117661569302606) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701903) (lf 119853210615892) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 10805715085) (lf 3162383) (lf 7305739393590442262542) (lf 10805715085)) (node (lf 34637770711055) (lf 1026922978548154426) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399367) (lf 6862999530218191224862) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 1022399588180606988) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12416458905) (lf 3195205) (lf 7010456384819777716246) (lf 12416458905)) (node (lf 31339638464533) (lf 1135024762902249558) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781587041621250719886) (lf 927836086876094508) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224444023323630321834) (lf 1022439171270885398) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 1204359) (lf 2023603) (lf 1022424880303865918) (lf 1204359)) (node (lf 1297054836638023696) (lf 3441023) (lf 8560081971703559094304) (lf 1297054836638023696)) (node (lf 12685107381) (lf 113261375242286) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882121) (lf 9371972912422530613306) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 13624369291) (lf 2056379) (lf 8191327223218675843084) (lf 13624369291)) (node (lf 12416524453) (lf 1116979577932939294) (lf 7305793455477668479024) (lf 12416524453)) (node (lf 8338874188302428700867) (lf 16912449620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 1135043453861691476) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 12013723795) (lf 3326231) (lf 8191246159524894654478) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1144026464464650316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698520779) (lf 9150512888952648220702) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 1022398488803180558) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 120409073901723) (lf 3211601) (lf 7010555464011580047382) (lf 120409073901723)) (node (lf 12416606375) (lf 125353386082400) (lf 12416606375) (lf 12416606375)) (node (lf 132505178595473) (lf 9297996778346138517550) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676941) (lf 1044959918455324698) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1220741) (lf 7852564565) (lf 1022439174492110918) (lf 1220741)) (node (lf 8338730055520019054755) (lf 12483354682) (lf 8560172043696106668064) (lf 8338730055520019054755)) (node (lf 1564859) (lf 119858847760436) (lf 1564859) (lf 1564859)) (node (lf 1794139) (lf 1135019264605683788) (lf 1794139) (lf 1794139))) (node (node (lf 25840603750411) (lf 17114587327) (lf 7969669057857863204878) (lf 25840603750411)) (node (lf 12550758563) (lf 1116987274514333740) (lf 8191327247407931654200) (lf 12550758563)) (node (lf 1630279) (lf 139652607492186) (lf 1630279) (lf 1630279)) (node (lf 53332690018337) (lf 1035947767908532314) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 47830836387863) (lf 3227943) (lf 7674566191972782178324) (lf 47830836387863)) (node (lf 11216124826914660876304) (lf 1117005966346223694) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912724082829) (lf 9371909846634584522782) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 1022435872199081998) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 52229017165847) (lf 3195229) (lf 7674737329858134196246) (lf 52229017165847)) (node (lf 1107989973884518550) (lf 1135033558861054054) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14430134419) (lf 8043744282121173909550) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 1044959918857977888) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 598041) (lf 7986798679) (lf 7674485122781442850828) (lf 598041)) (node (lf 8412526040113556504708) (lf 15301927012) (lf 7969822192339821985828) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 131953878499386) (lf 12819226783) (lf 12819226783)) (node (lf 6107603021) (lf 9298140911126400680014) (lf 6107603021) (lf 6107603021))) (node (node (lf 7600842271574514024582) (lf 3260675) (lf 8191075022739054264334) (lf 7600842271574514024582)) (node (lf 130304007577765) (lf 918833288956182580) (lf 8560226103384309628990) (lf 130304007577765)) (node (lf 8486430125394151096454) (lf 136355548954736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1135033558256894048) (lf 1876069) (lf 1876069))) (node (node (lf 2214797335) (lf 3211577) (lf 7674692292762348781588) (lf 2214797335)) (node (lf 1482931) (lf 138546787287047) (lf 1482931) (lf 1482931)) (node (lf 100949364644900102929465358) (lf 9298239963929923944478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 1022431474555158548) (lf 614443) (lf 614443))) (node (node (lf 86441664369572614550798350) (lf 3391851) (lf 8560036932408750424090) (lf 86441664369572614550798350)) (node (lf 12416622745) (lf 98966650126366) (lf 12416622745) (lf 12416622745)) (node (lf 52232775720983) (lf 9371783757939645825076) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 1022424878693253158) (lf 13577312604388730732592) (lf 13577312604388730732592))))) (node (node (node (node (lf 286727) (lf 974899) (lf 1022424879901212728) (lf 286727)) (node (lf 122606218043535) (lf 3473785) (lf 7010501426313609642016) (lf 122606218043535)) (node (lf 9224227824150620029098) (lf 117659287601196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976533143) (lf 1135009369000935482) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1812045835) (lf 16712016089) (lf 7231952416195958210572) (lf 1812045835)) (node (lf 7046766631) (lf 927828393583034398) (lf 7969885243834116915238) (lf 7046766631)) (node (lf 1515697) (lf 126457662455886) (lf 1515697) (lf 1515697)) (node (lf 69825364451415) (lf 1135026961187029076) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14027071633) (lf 3326223) (lf 7969840194643703595022) (lf 14027071633)) (node (lf 97318524510375) (lf 927853682350473292) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270277) (lf 9297996769550045495326) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 1022408384273760268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269787) (lf 3162439) (lf 8559982887014198624278) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 119855827910746) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 9150548925446248644652) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 1022407285701640218) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 1335435) (lf 1859795) (lf 972881979761164350) (lf 1335435)) (node (lf 1297089471455625232) (lf 95666437472263) (lf 7969822190140798730272) (lf 1297089471455625232)) (node (lf 139100906021037) (lf 11677728814) (lf 139100906021037) (lf 139100906021037)) (node (lf 66526963769417) (lf 927853679867445324) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 9887652990688889487364) (lf 16980549869) (lf 7010429358823966933006) (lf 9887652990688889487364)) (node (lf 15637881001) (lf 1144001175831429150) (lf 7969930285327948841008) (lf 15637881001)) (node (lf 97926090784102505085681668) (lf 125358687682646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699579599) (lf 9371927891819419615318) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7748434236364146507923) (lf 3490079) (lf 8191327224318187470862) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 963883578881130574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197963) (lf 981871586225848350) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 1022405085873045518) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 981871590588432522) (lf 3424597) (lf 7969822184643240591382) (lf 981871590588432522)) (node (lf 12416508055) (lf 136348368306272) (lf 12416508055) (lf 12416508055)) (node (lf 941365585509941392) (lf 9371864819434403758126) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15906480301) (lf 1022418281220735008) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 188423) (lf 16712114405) (lf 999913473130086480) (lf 188423)) (node (lf 88253503491431971867082756) (lf 13825531982) (lf 8560226086891635212320) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 131953475846196) (lf 1564847) (lf 1564847)) (node (lf 104576584825607806998102042) (lf 981897974504915022) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81605370723237347941498886) (lf 17114833137) (lf 6789095451536813932558) (lf 81605370723237347941498886)) (node (lf 26941055131661) (lf 837765197128482862) (lf 8560145037491505184828) (lf 26941055131661)) (node (lf 98530627489893313900199942) (lf 16643981408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510223393) (lf 9150612001129799385178) (lf 6510223393) (lf 6510223393))) (node (node (lf 10256777027746147745798) (lf 3375405) (lf 7231862348601457147924) (lf 10256777027746147745798)) (node (lf 11879702673) (lf 1144027564110495822) (lf 11879702673) (lf 11879702673)) (node (lf 936861435992506508) (lf 9298140884738121613342) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150634525732254580904) (lf 1022399588717477908) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 17044242358287) (lf 3490145) (lf 8191291199919214952470) (lf 17044242358287)) (node (lf 1405154423310975000) (lf 1135039056419192944) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48933972369477) (lf 9371927869829187059758) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911055) (lf 1022421580024102948) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1253511) (lf 17114783975) (lf 7010438364923710062604) (lf 1253511)) (node (lf 10846892702916925472774) (lf 16107217008) (lf 8191201135623248773156) (lf 10846892702916925472774)) (node (lf 12819341489) (lf 113263388508236) (lf 12819341489) (lf 12819341489)) (node (lf 8389402709) (lf 1144027563506270286) (lf 8389402709) (lf 8389402709))) (node (node (lf 3288473615) (lf 3383707) (lf 7010501416418004992014) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 981883683739484212) (lf 7674737355146901635140) (lf 6936768500368374268044)) (node (lf 1646665) (lf 139654620758136) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 9298194966416557129828) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3825410069) (lf 3359035) (lf 7674701299961603538964) (lf 3825410069)) (node (lf 1532083) (lf 981902375437156438) (lf 1532083) (lf 1532083)) (node (lf 122609573945543) (lf 7895990184446622285868) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056429) (lf 1044959918052671508) (lf 2056429) (lf 2056429))) (node (node (lf 88521357615247) (lf 3375473) (lf 8191183115727181119514) (lf 88521357615247)) (node (lf 1531963) (lf 10603888670) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 1144013269855010868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194289) (lf 1022435873809694758) (lf 16175194289) (lf 16175194289))))) (node (node (node (node (lf 548883) (lf 2023669) (lf 1130525564609478712) (lf 548883)) (node (lf 8191075032088930599054) (lf 3391869) (lf 8560036935707285307424) (lf 8191075032088930599054)) (node (lf 9224227823600260169882) (lf 126455380754476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061571222) (lf 8412679170193105797178) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9597722763) (lf 9187586568371679461560) (lf 8191210129628363997196) (lf 9597722763)) (node (lf 3825606697) (lf 963857190602063902) (lf 6936804530807277813808) (lf 3825606697)) (node (lf 4765294659) (lf 139651802185806) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451359) (lf 139646433230932) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1543675923) (lf 3277077) (lf 8191210130727875624974) (lf 1543675923)) (node (lf 131403519221927) (lf 981896877879017548) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638143177) (lf 9150503881753393463326) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 1022421578413490188) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10404368998033136959498) (lf 3342663) (lf 7674566193072293806102) (lf 10404368998033136959498)) (node (lf 134702591025301) (lf 1117012563281772634) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 1144008871808598060) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693613) (lf 1022421579353014298) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1597603) (lf 2007157) (lf 1022425980218163268) (lf 1597603)) (node (lf 1335331) (lf 11543830572) (lf 7674692299359418548256) (lf 1335331)) (node (lf 139100905971885) (lf 136351119769646) (lf 139100905971885) (lf 139100905971885)) (node (lf 136903762043081) (lf 112156629172300) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 112711552868493) (lf 2089087) (lf 8191020979543525720078) (lf 112711552868493)) (node (lf 3959808043) (lf 837764097616855084) (lf 7010609525898806263864) (lf 3959808043)) (node (lf 112713432342723) (lf 138552827412566) (lf 112713432342723) (lf 112713432342723)) (node (lf 1144036915530088654) (lf 1144031961552781398) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10182981044251920580612) (lf 3277089) (lf 7674521155976508391444) (lf 10182981044251920580612)) (node (lf 62125695688745) (lf 113258623926350) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388921925) (lf 1134993975838146590) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 1022418280012775438) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 8043618172539877081226) (lf 3178841) (lf 8191201127926667378710) (lf 8043618172539877081226)) (node (lf 12819161239) (lf 1080989263820882020) (lf 12819161239) (lf 12819161239)) (node (lf 1080978823225868432) (lf 9371873826633658515502) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584211023) (lf 1022424878290599968) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1237127) (lf 16443547829) (lf 1130531063778312272) (lf 1237127)) (node (lf 125905692565667) (lf 14362402902) (lf 6789194542823244169252) (lf 125905692565667)) (node (lf 17114325167) (lf 112162668904506) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967331868874) (lf 1135020364117213262) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 96217938911371) (lf 2089201) (lf 8191048001141289992206) (lf 96217938911371)) (node (lf 33538124849165) (lf 95666437783598) (lf 8191291220809935880252) (lf 33538124849165)) (node (lf 118211393167559) (lf 131956697071716) (lf 118211393167559) (lf 118211393167559)) (node (lf 827491) (lf 9371981937213971415130) (lf 827491) (lf 827491))) (node (node (lf 14429659287) (lf 3457327) (lf 6936768486617095995412) (lf 14429659287)) (node (lf 11879686289) (lf 8926265428) (lf 11879686289) (lf 11879686289)) (node (lf 1062963875027648652) (lf 1080950779504492574) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 893027) (lf 1022413882368851988) (lf 893027) (lf 893027))) (node (node (lf 52228882915343) (lf 3424613) (lf 6789122479731647971354) (lf 52228882915343)) (node (lf 1515701) (lf 1144050653250650117) (lf 1515701) (lf 1515701)) (node (lf 5973385285) (lf 9371981913024715604014) (lf 5973385285) (lf 5973385285)) (node (lf 16040714415) (lf 1022431475628900388) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1253509) (lf 2023655) (lf 6789122472035066576908) (lf 1253509)) (node (lf 10847144907794593103878) (lf 16643981319) (lf 7674728330355460833316) (lf 10847144907794593103878)) (node (lf 12819308705) (lf 13690994764) (lf 12819308705) (lf 12819308705)) (node (lf 1826911) (lf 9298239990318203011150) (lf 1826911) (lf 1826911))) (node (node (lf 5435957261) (lf 3260681) (lf 7969741115451901263886) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 1116991672560844852) (lf 8560226106682844512324) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 7895981169550786134046) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 9298240003512342544486) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5973155865) (lf 3506491) (lf 7969885233938512265236) (lf 5973155865)) (node (lf 12550824083) (lf 1026938371710943318) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 810742497369554988) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056431) (lf 1022408384944848918) (lf 2056431) (lf 2056431))) (node (node (lf 105014166282391) (lf 3482023) (lf 8191210137324945391642) (lf 105014166282391)) (node (lf 34638576115739) (lf 125354929586206) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038389123694614) (lf 1135006070466150452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175177905) (lf 1022421580829409328) (lf 16175177905) (lf 16175177905))))) (node (node (node (node (lf 1204357) (lf 2007219) (lf 1022431477239513148) (lf 1204357)) (node (lf 8191210140077751713934) (lf 3539325) (lf 7231916398394055458848) (lf 8191210140077751713934)) (node (lf 68723570860077) (lf 139649520484396) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 1080966172667281466) (lf 1777753) (lf 1777753))) (node (node (lf 10403045515) (lf 1007675) (lf 8560172032700990390284) (lf 10403045515)) (node (lf 11879653543) (lf 86870344859678) (lf 7969840213335401267248) (lf 11879653543)) (node (lf 14161584323) (lf 15301640276) (lf 14161584323) (lf 14161584323)) (node (lf 69825364353055) (lf 1135033558256894036) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10403094675) (lf 3211543) (lf 7969876223440722624526) (lf 10403094675)) (node (lf 105015105904783) (lf 1035940073407561804) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107553867) (lf 8043708244528061857822) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755045) (lf 1022435872064864268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 102815008776339) (lf 3440975) (lf 7010501420816051503126) (lf 102815008776339)) (node (lf 9002857885867424759956) (lf 1135026961925505114) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858317001) (lf 7896017207143898185774) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175177957) (lf 1022431474957811738) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 172037) (lf 8121131061) (lf 1022439174357893188) (lf 172037)) (node (lf 11476967587) (lf 12080685108) (lf 7969849211738563002400) (lf 11476967587)) (node (lf 69823216705583) (lf 112162266251316) (lf 69823216705583) (lf 69823216705583)) (node (lf 136354006220952) (lf 1117004865827668044) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 918828891648401540) (lf 14093884496544902529086) (lf 6789077437138304417806) (lf 918828891648401540)) (node (lf 11611234443) (lf 981879285692973100) (lf 7969849224932702535736) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 126458467762266) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 9298194958719975735382) (lf 6510338137) (lf 6510338137))) (node (node (lf 810731505810817156) (lf 3260709) (lf 6493974571253223391252) (lf 810731505810817156)) (node (lf 11215841098488869093392) (lf 1035941172919189582) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436448781) (lf 8486466131094915432478) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803301) (lf 1022425976594284558) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 34636831121435) (lf 3391835) (lf 8191210135125922136086) (lf 34636831121435)) (node (lf 1107989974287270054) (lf 1144039658738401380) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6107619411) (lf 1080959575597416494) (lf 6107619411) (lf 6107619411)) (node (lf 8523735119) (lf 972865487086747680) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 204817) (lf 8121147495) (lf 1044959923018727518) (lf 204817)) (node (lf 125906229502117) (lf 1089632) (lf 8191147092427720228900) (lf 125906229502117)) (node (lf 17114325179) (lf 119859250413626) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 9298122896727891165262) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 6420178585566483398790) (lf 2040049) (lf 6936696425724523053070) (lf 6420178585566483398790)) (node (lf 97318390292645) (lf 1080959577006932014) (lf 7969885257028256448574) (lf 97318390292645)) (node (lf 127007486173379) (lf 131956831289446) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876195) (lf 1035953265466703968) (lf 1876195) (lf 1876195))) (node (node (lf 14429708439) (lf 3309873) (lf 7674674278363839266836) (lf 14429708439)) (node (lf 16174686353) (lf 131950321729620) (lf 16174686353) (lf 16174686353)) (node (lf 52232238784527) (lf 9298185920734395400222) (lf 52232238784527) (lf 52232238784527)) (node (lf 909387) (lf 1022421578950361108) (lf 909387) (lf 909387))) (node (node (lf 52231030431767) (lf 3408231) (lf 7969714100451206758426) (lf 52231030431767)) (node (lf 1515673) (lf 1144052852273938439) (lf 1515673) (lf 1515673)) (node (lf 7852433429) (lf 837768492375031860) (lf 7852433429) (lf 7852433429)) (node (lf 13577312605488510992464) (lf 1044959919126413348) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1384593) (lf 13872496543863466164312) (lf 7674584201973245181964) (lf 1384593)) (node (lf 127005338427555) (lf 16912449543) (lf 8191327236412815376420) (lf 127005338427555)) (node (lf 1564833) (lf 136353133035596) (lf 1564833) (lf 1564833)) (node (lf 53332690034719) (lf 1080981565829988436) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 9731956877) (lf 3244301) (lf 7674638246268285353998) (lf 9731956877)) (node (lf 26941189349391) (lf 927843786880041018) (lf 8191327260602071187536) (lf 26941189349391)) (node (lf 5973352521) (lf 7895990176750040891422) (lf 5973352521) (lf 5973352521)) (node (lf 8707908163813707907236) (lf 124806381920304) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14563877015) (lf 3309887) (lf 8560262109091584475156) (lf 14563877015)) (node (lf 31339638579221) (lf 1117010364258517078) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609439662223) (lf 837764095133827116) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859755) (lf 1022431474689376278) (lf 1859755) (lf 1859755))) (node (node (lf 122608365609119) (lf 3424627) (lf 8191291202118238208026) (lf 122608365609119)) (node (lf 94905178124558541550600218) (lf 138549069316126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653084887) (lf 9298077849736501100602) (lf 135804653084887) (lf 135804653084887)) (node (lf 16174948529) (lf 1130517867491098672) (lf 16174948529) (lf 16174948529)))))) (node (node (node (node (node (lf 155653) (lf 958515) (lf 1044959919931719728) (lf 155653)) (node (lf 122606218076303) (lf 3408249) (lf 6493992592248802672672) (lf 122606218076303)) (node (lf 103916399583387) (lf 112161729380396) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976631447) (lf 981886979388637242) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 7379454317793767374980) (lf 16712114409) (lf 7969786150348663422988) (lf 7379454317793767374980)) (node (lf 2751782949) (lf 783713205506916382) (lf 8560118003799113007142) (lf 2751782949)) (node (lf 1548465) (lf 119860592590926) (lf 1548465) (lf 1548465)) (node (lf 53332689936415) (lf 1026940568519524436) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 11879456909) (lf 3211535) (lf 7969822180245194080270) (lf 11879456909)) (node (lf 91277957943850287122169894) (lf 1080966174076698682) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564270279) (lf 8412526032412612132894) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 1022401787203895308) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14563942553) (lf 3260741) (lf 7674539171474529533974) (lf 14563942553)) (node (lf 33538661720085) (lf 1144031962022789206) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297806) (lf 963864884029325356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 1044959918186889238) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1335431) (lf 2056419) (lf 936853182742134846) (lf 1335431)) (node (lf 10625756950164884619280) (lf 3473791) (lf 6936804522011184791584) (lf 10625756950164884619280)) (node (lf 12685107373) (lf 11677630510) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882073) (lf 9298239979323086733370) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 7453250302387237781643) (lf 2072701) (lf 5534689832924518449166) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 1116979578067157022) (lf 8560172052492199690288) (lf 15637749925)) (node (lf 1613893) (lf 17046683732) (lf 1613893) (lf 1613893)) (node (lf 140202699612367) (lf 1144050653250650196) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14161207443) (lf 3162395) (lf 8560181040999756775438) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 1144026464598868044) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 9298086841542593069086) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 1022399588314824718) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 120409073868947) (lf 3244369) (lf 8191147084731138834454) (lf 120409073868947)) (node (lf 12416606359) (lf 126452763508832) (lf 12416606359) (lf 12416606359)) (node (lf 132505178579145) (lf 918829987132964910) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676909) (lf 1022407286104293408) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1351813) (lf 7852564533) (lf 1044959921408114758) (lf 1351813)) (node (lf 1351717) (lf 13691297868) (lf 8191246169420499304480) (lf 1351717)) (node (lf 12819325103) (lf 12080382004) (lf 12819325103) (lf 12819325103)) (node (lf 6376087627) (lf 9298194953222417596492) (lf 6376087627) (lf 6376087627))) (node (node (lf 43433863667727) (lf 140204310257855) (lf 8191029986742780477454) (lf 43433863667727)) (node (lf 12550758539) (lf 1135001673023848492) (lf 7231979464182001549372) (lf 12550758539)) (node (lf 47834058006599) (lf 15301640288) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332689952801) (lf 1135026961187078234) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 47830836371475) (lf 3260711) (lf 8560009907512451268628) (lf 47830836371475)) (node (lf 11879702701) (lf 1135020364721520718) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 981871586628550686) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 1022439170734014478) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 34636831121423) (lf 3318163) (lf 7969885235038023893014) (lf 34636831121423)) (node (lf 1515577) (lf 1135033558256893959) (lf 1515577) (lf 1515577)) (node (lf 14698569923) (lf 9150548926545760272430) (lf 14698569923) (lf 14698569923)) (node (lf 16175194319) (lf 1022408385884373028) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 598057) (lf 16712130791) (lf 6051198665889813790732) (lf 598057)) (node (lf 8412526040113757855876) (lf 15435874309) (lf 8560118002699601379364) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 136351925076026) (lf 17114325167) (lf 17114325167)) (node (lf 8389353557) (lf 9371927887421373104206) (lf 8389353557) (lf 8389353557))) (node (node (lf 1187857) (lf 3326211) (lf 8560009904213916385294) (lf 1187857)) (node (lf 103915728511117) (lf 927840488345157684) (lf 8191327250706466537534) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 138554572243056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 1144050653250650208) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3825410071) (lf 3227961) (lf 7969840197942238478356) (lf 3825410071)) (node (lf 12550840499) (lf 138547525812308) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644900102929432590) (lf 9372026940224896368670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 109412288176133264657432618) (lf 1022435872601735188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 86441664369572614550765582) (lf 3441003) (lf 7010555466210603302938) (lf 86441664369572614550765582)) (node (lf 16711622837) (lf 102265185058846) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 9371864822732938641460) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 1022425978204897318) (lf 16175194345) (lf 16175194345))))) (node (node (node (node (lf 155659) (lf 811059) (lf 936849884207251512) (lf 155659)) (node (lf 122608365592727) (lf 3187075) (lf 7674584212968361459744) (lf 122608365592727)) (node (lf 9224227824150620029082) (lf 119858310889516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116066455) (lf 1144016568389894202) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1812062219) (lf 16712016057) (lf 7969822179145682452492) (lf 1812062219)) (node (lf 3288670245) (lf 927828393717252126) (lf 8191291208715307974694) (lf 3288670245)) (node (lf 1515681) (lf 131955220676686) (lf 1515681) (lf 1515681)) (node (lf 52232909938719) (lf 126450683084884) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 14027202705) (lf 3178773) (lf 8191201123528620867598) (lf 14027202705)) (node (lf 97318524510351) (lf 112159112200268) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012101) (lf 7600977379558972555294) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 1022413881831981068) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 32437673615371) (lf 3211591) (lf 6493974572352735019030) (lf 32437673615371)) (node (lf 103916265447589) (lf 1026940570734198874) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412365) (lf 8486484153190006341676) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194605) (lf 1022408385213284378) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 1597579) (lf 1859763) (lf 1022439173955239998) (lf 1597579)) (node (lf 10805829785) (lf 10604290078) (lf 8191183119025716002848) (lf 10805829785)) (node (lf 12685058221) (lf 125356003328046) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769369) (lf 9298086866831360507980) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 9887797105876965343236) (lf 16980549821) (lf 7305577264003856629774) (lf 9887797105876965343236)) (node (lf 1400875) (lf 783720902088310828) (lf 8191291214212866113584) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 126458199326806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122609976598687) (lf 1035945568885276758) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1220629) (lf 3178785) (lf 5903633724897170210836) (lf 1220629)) (node (lf 1450033) (lf 963883579015348302) (lf 1450033) (lf 1450033)) (node (lf 14698504387) (lf 86867861733406) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 1022407284896333838) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 981886983952621714) (lf 3359063) (lf 8191183113528157863958) (lf 981886983952621714)) (node (lf 16577405095) (lf 139646903238752) (lf 16577405095) (lf 16577405095)) (node (lf 8855378520966094717072) (lf 927837186387722286) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1957999) (lf 1022420480244023328) (lf 1957999) (lf 1957999)))) (node (node (node (lf 319495) (lf 16712114357) (lf 1022439175163199568) (lf 319495)) (node (lf 88255274378863047984037892) (lf 1089620) (lf 8191327234213792120864) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 136351522422836) (lf 1564831) (lf 1564831)) (node (lf 122610245066955) (lf 113256140800078) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81605370723245044590043142) (lf 2089213) (lf 6936669404126758780942) (lf 81605370723245044590043142)) (node (lf 33538393350181) (lf 918829990421299246) (lf 7969876248729490063420) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 16912449632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 9298185953719744233562) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10256777031044749778950) (lf 3440941) (lf 7674584206371291693076) (lf 10256777031044749778950)) (node (lf 16174686383) (lf 117656670355540) (lf 16174686383) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 9371927861033094037534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579047833768) (lf 1022405086275698708) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 34636696870935) (lf 3514795) (lf 8191327228716233981974) (lf 34636696870935)) (node (lf 11511308765289616048152) (lf 1144046255673950320) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 5704933445) (lf 8486529190285791756334) (lf 5704933445) (lf 5704933445)) (node (lf 16040911023) (lf 1022424878559035428) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1384583) (lf 17114783959) (lf 7674521151578461880332) (lf 1384583)) (node (lf 88859811084653856798556166) (lf 16107233392) (lf 7969849213937586257956) (lf 88859811084653856798556166)) (node (lf 12819341473) (lf 13690896460) (lf 12819341473) (lf 12819341473)) (node (lf 8389402701) (lf 8855464089352839921742) (lf 8389402701) (lf 8389402701))) (node (node (lf 5435957263) (lf 3178761) (lf 7305649321597894688782) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 98964972765236) (lf 7969885260326791331908) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 139654889193596) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 9371981942711529554020) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5972893717) (lf 3391803) (lf 7969849205141493235732) (lf 5972893717)) (node (lf 1466531) (lf 981902375571374166) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 9297942734051098345516) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941707) (lf 1022401787874983958) (lf 1941707) (lf 1941707))) (node (node (lf 105014166282395) (lf 3408241) (lf 7010609509406131847194) (lf 105014166282395)) (node (lf 34638710399019) (lf 117658348077086) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038939215151126) (lf 963869282746941492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177961) (lf 1022439172344627238) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 548899) (lf 2056437) (lf 1044959920468590648) (lf 548899)) (node (lf 8191210140627843104918) (lf 3416479) (lf 6789194540624220913696) (lf 8191210140627843104918)) (node (lf 1548349) (lf 131952938975276) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 8855401027962940342330) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 10403029131) (lf 1024123) (lf 7305793435686459179020) (lf 10403029131)) (node (lf 7046832169) (lf 963857190736281630) (lf 7010591507102250238000) (lf 7046832169)) (node (lf 5033730115) (lf 14362001492) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 1035953265466703956) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1812111379) (lf 3293461) (lf 8560145012202737745934) (lf 1812111379)) (node (lf 105015240155279) (lf 112159112298572) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 9298077834343338311710) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1022424876948422668) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10404369013426501148690) (lf 3162443) (lf 7969714098252183502870) (lf 10404369013426501148690)) (node (lf 103915996881045) (lf 1135026961187028997) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553310987325458780586000) (lf 9371972904725949218860) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389501005) (lf 1130507970409906202) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 7158066364012550996100) (lf 8389599349) (lf 1022431477776384068) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 11678031918) (lf 7969840204539308245024) (lf 2617548835)) (node (lf 1135011022429913260) (lf 138550143057966) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136903762043033) (lf 1026932871938080844) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 774698310208405636) (lf 69826975096895) (lf 5682272792713718054926) (lf 774698310208405636)) (node (lf 11745468587) (lf 918828890909671468) (lf 7674692312553558081592) (lf 11745468587)) (node (lf 125907840311491) (lf 139652339056726) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144036915530088606) (lf 8486529212276024311894) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10182981059645284720644) (lf 3178789) (lf 7969669061156398088212) (lf 10182981059645284720644)) (node (lf 62125695688721) (lf 113258758144078) (lf 62125695688721) (lf 62125695688721)) (node (lf 42336231399437) (lf 8043744273325080887326) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 1022420479036063758) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1302559) (lf 3211609) (lf 7231979443291280621590) (lf 1302559)) (node (lf 16577454247) (lf 1117018060839911524) (lf 16577454247) (lf 16577454247)) (node (lf 1728595) (lf 963865983540953134) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1022425977802244128) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1368199) (lf 1135043461982748852) (lf 1022439175700070488) (lf 1368199)) (node (lf 125906229436579) (lf 14630821978) (lf 6936768495413189017636) (lf 125906229436579)) (node (lf 17114325151) (lf 113262180548666) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967331868826) (lf 8043744299713359953998) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 113810124955787) (lf 16980582641) (lf 8559982882616152113166) (lf 113810124955787)) (node (lf 90673421238059478307651620) (lf 963865986695086126) (lf 8191327249606954909756) (lf 90673421238059478307651620)) (node (lf 127007486189767) (lf 136354743648356) (lf 127007486189767) (lf 127007486189767)) (node (lf 843875) (lf 9298239996915272777818) (lf 843875) (lf 843875))) (node (node (lf 10671546515) (lf 3178801) (lf 7010555462912068419604) (lf 10671546515)) (node (lf 16174686381) (lf 9060483156) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 1144001175227203614) (lf 1695823) (lf 1695823)) (node (lf 893003) (lf 1022418280415428628) (lf 893003) (lf 893003))) (node (node (lf 52231030431771) (lf 3457381) (lf 6936696432321592819738) (lf 52231030431771)) (node (lf 12416622761) (lf 1144050653720461432) (lf 12416622761) (lf 12416622761)) (node (lf 5973385237) (lf 9298239972726016966702) (lf 5973385237) (lf 5973385237)) (node (lf 9372026984762097385646) (lf 1130517866685792292) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1384581) (lf 2023639) (lf 7010483400919983849484) (lf 1384581)) (node (lf 11745435815) (lf 16644104312) (lf 8560172045895129923620) (lf 11745435815)) (node (lf 1564857) (lf 125358016593996) (lf 1564857) (lf 1564857)) (node (lf 53332690034775) (lf 981902372551442516) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 3288604689) (lf 3293449) (lf 8191102044336818536462) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 1116991672695062580) (lf 8191327254005001420868) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 9297933719155262193694) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 9372063008604333998182) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10268893333) (lf 3522875) (lf 8560181044298291658772) (lf 10268893333)) (node (lf 1482805) (lf 1026938371845161046) (lf 1482805) (lf 1482805)) (node (lf 122609439695047) (lf 9371756731943835041836) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958091) (lf 1022413882503069718) (lf 1958091) (lf 1958091))) (node (node (lf 122606352326807) (lf 3506545) (lf 8560145018799807512602) (lf 122606352326807)) (node (lf 34638576050203) (lf 126454441230366) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110882003) (lf 1144013269855109172) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175145169) (lf 1022424879364341808) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 1335429) (lf 2056439) (lf 1022435875286089788) (lf 1335429)) (node (lf 1318945) (lf 3359103) (lf 7674638256163890004000) (lf 1318945)) (node (lf 68723570810925) (lf 98967723868206) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287348821) (lf 1135009369001033786) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 11476787339) (lf 2072827) (lf 7969885229540465754124) (lf 11476787339)) (node (lf 12416524455) (lf 86870479077406) (lf 8191201142220318539824) (lf 12416524455)) (node (lf 13624729795) (lf 15435874388) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 1144040757645852756) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 12013707411) (lf 3227927) (lf 8560172033800502018062) (lf 12013707411)) (node (lf 105015105872015) (lf 1080976069681348684) (lf 105015105872015) (lf 105015105872015)) (node (lf 99739700883462732043010058) (lf 927828391100006430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 1022439170599796748) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 120407194820755) (lf 3457359) (lf 7674584207470803320854) (lf 120407194820755)) (node (lf 9002839869819446395028) (lf 1144034161046044762) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178595533) (lf 9371756733043346669614) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177933) (lf 1022435873004388378) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 303109) (lf 8389566565) (lf 1044959921273897028) (lf 303109)) (node (lf 12013838499) (lf 12080021511) (lf 8191210140623480274976) (lf 12013838499)) (node (lf 69823216705567) (lf 113261777895476) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117012018962432152) (lf 1135019264605585484) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1171471) (lf 14093884496544902398014) (lf 7010438366023221690382) (lf 1171471)) (node (lf 11745452195) (lf 94566926254124) (lf 7674728341350577111096) (lf 11745452195)) (node (lf 1026930679425286276) (lf 131956025983066) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338129) (lf 9298239994716249522262) (lf 6510338129) (lf 6510338129))) (node (node (lf 98966046916740) (lf 3309861) (lf 6789122476433113088020) (lf 98966046916740)) (node (lf 91882494582086001678942224) (lf 1080977169192976462) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7315497029) (lf 8855401012569777553438) (lf 7315497029) (lf 7315497029)) (node (lf 136904835899593) (lf 936826794463068174) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 52229017165851) (lf 3440987) (lf 8560145016600784257046) (lf 52229017165851)) (node (lf 1107989974287270038) (lf 1080990363332509798) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5839151171) (lf 1116988373153251374) (lf 5839151171) (lf 5839151171)) (node (lf 8523735087) (lf 1022435873407041568) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 335889) (lf 8121147479) (lf 5903597691702104670220) (lf 335889)) (node (lf 6641602578041397330052) (lf 786439) (lf 8560081973902582349860) (lf 6641602578041397330052)) (node (lf 105015911243935) (lf 12483035194) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510305365) (lf 9371909873022863589454) (lf 6510305365) (lf 6510305365))) (node (node (lf 7600770206283894702214) (lf 139654890193136) (lf 7010483402019495477262) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 1116988374025961518) (lf 8191246185913173721150) (lf 95119232770189)) (node (lf 127008023044291) (lf 136354877866086) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 1080989262411497568) (lf 1892579) (lf 1892579))) (node (node (lf 7895918115861830975622) (lf 3424565) (lf 7969822183543728963604) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 136348368306260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104501263) (lf 8855473070163815612446) (lf 52232104501263) (lf 52232104501263)) (node (lf 909355) (lf 1022424877485293588) (lf 909355) (lf 909355))) (node (node (lf 52231030431759) (lf 3424615) (lf 8191075029336124031002) (lf 52231030431759)) (node (lf 2039993) (lf 1144052852877934716) (lf 2039993) (lf 2039993)) (node (lf 102762974708232082422267924) (lf 7896044232040197341236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992432) (lf 1022413883576811558) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1646737) (lf 13872496543863466164280) (lf 7969732107153134878732) (lf 1646737)) (node (lf 15503515811) (lf 16912539772) (lf 6789194543922755797030) (lf 15503515811)) (node (lf 12685090993) (lf 138552156323916) (lf 12685090993) (lf 12685090993)) (node (lf 53332690001999) (lf 1117010363385823316) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 10805715087) (lf 3260685) (lf 7969786151448175050766) (lf 10805715087)) (node (lf 34637904994343) (lf 102263507550266) (lf 8560262142076933308496) (lf 34637904994343)) (node (lf 7047094345) (lf 8412499010814847860766) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 127558583541864) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805780629) (lf 3350935) (lf 5903651740395191353366) (lf 10805780629)) (node (lf 33538661834773) (lf 1135024762163740677) (lf 33538661834773) (lf 33538661834773)) (node (lf 131406606491791) (lf 9297996777246626889772) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056395) (lf 1130517865746268182) (lf 2056395) (lf 2056395))) (node (node (lf 87421577519247) (lf 3473779) (lf 8560226083593100328986) (lf 87421577519247)) (node (lf 94905178115550791936065562) (lf 139648580960286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881943) (lf 927843783457488954) (lf 122610110881943) (lf 122610110881943)) (node (lf 8892402629997261095088) (lf 972874283179769904) (lf 8892402629997261095088) (lf 8892402629997261095088)))))) (node (node (node (node (node (lf 548869) (lf 974947) (lf 1022420481854636088) (lf 548869)) (node (lf 122608365592731) (lf 3424633) (lf 6789140497428692369440) (lf 122608365592731)) (node (lf 105015911276699) (lf 113261241024556) (lf 105015911276699) (lf 105015911276699)) (node (lf 118211661586583) (lf 102261024522298) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1138699) (lf 16712114393) (lf 8191147079233580695564) (lf 1138699)) (node (lf 3288670247) (lf 810734803405406238) (lf 7674701309857208188966) (lf 3288670247)) (node (lf 1548449) (lf 13825212494) (lf 1548449) (lf 1548449)) (node (lf 69825498701855) (lf 1035947767908483156) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 14026940557) (lf 3244303) (lf 8191183109130111352846) (lf 14026940557)) (node (lf 91277957943850287122169870) (lf 1116994971229945914) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638012103) (lf 9297969747952281223198) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 1022405085738827788) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14564139161) (lf 3293509) (lf 7969687076654419230742) (lf 14564139161)) (node (lf 93091568025198314593337380) (lf 1144031962157006934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092566125265038) (lf 94564443127852) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194661) (lf 1022405086678351898) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 1597575) (lf 2056403) (lf 1022431477373730878) (lf 1597575)) (node (lf 1297089471455674392) (lf 3506559) (lf 7231952427191074488352) (lf 1297089471455674392)) (node (lf 16980091067) (lf 117659421818926) (lf 16980091067) (lf 16980091067)) (node (lf 66526963769429) (lf 9372080998813587701818) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1155085) (lf 8389500989) (lf 6493920524759159963662) (lf 1155085)) (node (lf 12416589993) (lf 1134993976576671774) (lf 7674737344151785357360) (lf 12416589993)) (node (lf 55531042054213) (lf 119861129461846) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245034143) (lf 981902372954128470) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 12013756563) (lf 3244315) (lf 7969930266636251168782) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 113258623828046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198019) (lf 9371873817837565493278) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 1022401787338113038) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 120409073868939) (lf 3342673) (lf 7010591492808599076886) (lf 120409073868939)) (node (lf 12819308711) (lf 126452897726560) (lf 12819308711) (lf 12819308711)) (node (lf 132505178579089) (lf 8043699246124900122670) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484301) (lf 1022408385615937568) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1613957) (lf 7852433461) (lf 1022435876628267088) (lf 1613957)) (node (lf 55528894308389) (lf 13691314252) (lf 7969930276531855818784) (lf 55528894308389)) (node (lf 12819325087) (lf 125356405981236) (lf 12819325087) (lf 12819325087)) (node (lf 6376087579) (lf 9298239989218691383372) (lf 6376087579) (lf 6376087579))) (node (node (lf 81604190059559036492267526) (lf 9408965512754617893054) (lf 5903651735997144842254) (lf 81604190059559036492267526)) (node (lf 6862972516324592599178) (lf 1144008872278605868) (lf 7969849227131725791292) (lf 6862972516324592599178)) (node (lf 56630687899719) (lf 15435874400) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510288977) (lf 1144034160576036954) (lf 6510288977) (lf 6510288977))) (node (node (lf 10256524826167014998022) (lf 3309863) (lf 6493992585651732906004) (lf 10256524826167014998022)) (node (lf 132503030849709) (lf 1135020364855738446) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 8412697169198452523038) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 1130525561790906382) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 52229017165839) (lf 3342687) (lf 8191246163922941165590) (lf 52229017165839)) (node (lf 66524279119913) (lf 1135033558995271782) (lf 66524279119913) (lf 66524279119913)) (node (lf 14698569875) (lf 8412697177994545545262) (lf 14698569875) (lf 14698569875)) (node (lf 16175194287) (lf 1022418281489170468) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 79791760605869320014184452) (lf 16712130775) (lf 7231790286609372577804) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 15435874311) (lf 7010609514903689986084) (lf 1368103)) (node (lf 17114325151) (lf 138550948364346) (lf 17114325151) (lf 17114325151)) (node (lf 8389353549) (lf 1035941170838765646) (lf 8389353549) (lf 8389353549))) (node (node (lf 1140973581) (lf 3416479) (lf 6493992582353198022670) (lf 1140973581)) (node (lf 103915460010125) (lf 98964972666932) (lf 8560262132181328658494) (lf 103915460010125)) (node (lf 8486466157489772093574) (lf 139654083887216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 64328208785445) (lf 1144052852273938528) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5972893719) (lf 3277113) (lf 8191201126827155750932) (lf 5972893719)) (node (lf 12148170915) (lf 139646903238740) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644899552838074382) (lf 9372062969021915398174) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 1022439171136667668) (lf 1958125) (lf 1958125))) (node (node (lf 86441664369572064459407374) (lf 3457387) (lf 8191147086930162090010) (lf 86441664369572064459407374)) (node (lf 16711622825) (lf 112160789856286) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 98962489638964) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074449) (lf 936839988602601510) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 286731) (lf 679987) (lf 1022431476971077688) (lf 286731)) (node (lf 122608365592719) (lf 3219847) (lf 7969741125347505913888) (lf 122608365592719)) (node (lf 9224227824150619963546) (lf 11543511084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061571270) (lf 8043744288718243676218) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 2885902347) (lf 16711884985) (lf 8191201122429109239820) (lf 2885902347)) (node (lf 3825541157) (lf 86870344761374) (lf 8191327237512327004198) (lf 3825541157)) (node (lf 1450145) (lf 136353267253326) (lf 1450145) (lf 1450145)) (node (lf 69825364451407) (lf 131948912312404) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 7674638256168252850316) (lf 3195157) (lf 7674701296663068655630) (lf 7674638256168252850316)) (node (lf 105015240155303) (lf 112159246417996) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564335817) (lf 918821191039942686) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 1022418279878557708) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 50031738740763) (lf 3260743) (lf 6789122477532624715798) (lf 50031738740763)) (node (lf 103916265447573) (lf 1035947769988956250) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434573) (lf 9150566939844758159404) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501029) (lf 1022413882771505178) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 1335443) (lf 1728691) (lf 1130525565012131902) (lf 1335443)) (node (lf 10805829777) (lf 10604306462) (lf 8560118000500578123808) (lf 10805829777)) (node (lf 16980091061) (lf 126455514972206) (lf 16980091061) (lf 16980091061)) (node (lf 103971162662587912732344344) (lf 963882476215369804) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 9887797121270329483268) (lf 16980484285) (lf 7674512145478718750734) (lf 9887797121270329483268)) (node (lf 3154485291) (lf 810742499852582956) (lf 8560226095687728234544) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 131955757547606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699579551) (lf 1080981565830070358) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 46732801155093) (lf 3211553) (lf 6789077440436839301140) (lf 46732801155093)) (node (lf 26941189365777) (lf 981897977390645326) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698504331) (lf 1080950779504394270) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404901) (lf 1022408384407977998) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 981886983952621706) (lf 3424599) (lf 8560117995003019984918) (lf 981886983952621706)) (node (lf 16577405079) (lf 1035953267547095140) (lf 16577405079) (lf 16577405079)) (node (lf 1080978823360118928) (lf 7896134300734210031662) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7584211047) (lf 1022421579755667488) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 581639) (lf 16980549861) (lf 1130525566220091472) (lf 581639)) (node (lf 88255274414891845003001860) (lf 1106004) (lf 8560262115688654241824) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 138550545711156) (lf 2089151) (lf 2089151)) (node (lf 122610245066907) (lf 1035941170838667342) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 96217938927759) (lf 17114800369) (lf 7010456380421731205134) (lf 96217938927759)) (node (lf 26941055082509) (lf 927837189676056622) (lf 8191246184813662093372) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 17046683744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738332016672) (lf 9150621008329054142554) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10671562903) (lf 3457325) (lf 8560027921910960783380) (lf 10671562903)) (node (lf 11879686313) (lf 119855693643860) (lf 11879686313) (lf 11879686313)) (node (lf 1062963875027697804) (lf 1026907583170740254) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9150666052578913616040) (lf 1022407285298987028) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 52228882915351) (lf 3375461) (lf 8560289131788860375062) (lf 52228882915351)) (node (lf 1405189058262794264) (lf 1135043454465704056) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 5704933397) (lf 9371972905825460846638) (lf 5704933397) (lf 5704933397)) (node (lf 17114718415) (lf 1022425978070679588) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1646727) (lf 2089207) (lf 6051252709085342334988) (lf 1646727)) (node (lf 10847144904496058220550) (lf 16643981317) (lf 8191210142822503530532) (lf 10847144904496058220550)) (node (lf 1564861) (lf 117661435084876) (lf 1564861) (lf 1564861)) (node (lf 8389304397) (lf 9150611994532729618510) (lf 8389304397) (lf 8389304397))) (node (node (lf 2214731789) (lf 3211529) (lf 8191093037137563779086) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1026919680013271092) (lf 8560181070686570725444) (lf 8707655931444491223180)) (node (lf 5436416071) (lf 6641602572536254922782) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132933) (lf 9372063007504822370404) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3825475609) (lf 3440955) (lf 8191210134026410508308) (lf 3825475609)) (node (lf 1466515) (lf 117656670437462) (lf 1466515) (lf 1466515)) (node (lf 131406606508239) (lf 9371729710346070769708) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941675) (lf 1022405086409916438) (lf 1941675) (lf 1941675))) (node (node (lf 122606352326811) (lf 3441009) (lf 8191201130125690634266) (lf 122606352326811)) (node (lf 34638710399003) (lf 119857371365406) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511405016791359471638) (lf 9371909858729212428340) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856721) (lf 1044959919260631078) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2007267) (lf 1022421581634715708) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 3441021) (lf 6936768493214165762080) (lf 8191210140627843104910)) (node (lf 33539064504365) (lf 136350985551916) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061472918) (lf 9298122885732774887482) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 11476770955) (lf 1040507) (lf 7674728317161321299980) (lf 11476770955)) (node (lf 7046897705) (lf 981871589111578654) (lf 7969822198936891752496) (lf 7046897705)) (node (lf 13356277955) (lf 14630469716) (lf 13356277955) (lf 13356277955)) (node (lf 52232641437727) (lf 1135032458745249876) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1812127763) (lf 3326229) (lf 7305793436785970806798) (lf 1812127763)) (node (lf 131403519221903) (lf 112159246516300) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302231115) (lf 927828390294700062) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1022425976460066828) (lf 1908841) (lf 1908841))) (node (node (lf 10404369013426501148682) (lf 3457357) (lf 8191075027137100775446) (lf 10404369013426501148682)) (node (lf 6936804533563976614036) (lf 1135026961791287386) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901350691461298454544) (lf 9372080991117006307372) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389500973) (lf 1022424877887946778) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1089541) (lf 8121131109) (lf 1130517868833275972) (lf 1089541)) (node (lf 2886000675) (lf 11678048302) (lf 8191201133424225517600) (lf 2886000675)) (node (lf 1564735) (lf 139649654702126) (lf 1564735) (lf 1564735)) (node (lf 136354006221000) (lf 1035940071327039564) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 918813498284261508) (lf 69826438225983) (lf 5903633721598635327502) (lf 918813498284261508)) (node (lf 11611234467) (lf 94566926155820) (lf 7969840217733447778360) (lf 11611234467)) (node (lf 125907840344261) (lf 14630518874) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144036915530023070) (lf 9150611998930776129622) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 810731505810817156) (lf 3195173) (lf 8191048004439824875540) (lf 810731505810817156)) (node (lf 62125695672361) (lf 1026933973664432206) (lf 62125695672361) (lf 62125695672361)) (node (lf 5436448837) (lf 963857188119035934) (lf 5436448837) (lf 5436448837)) (node (lf 132506789404841) (lf 1022421578547707918) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 18144022454295) (lf 3277145) (lf 7674701301061115166742) (lf 18144022454295)) (node (lf 16577257623) (lf 1135032459349426276) (lf 16577257623) (lf 16577257623)) (node (lf 5839167571) (lf 981880382318870574) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 1022431475360464928) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1630343) (lf 2023543) (lf 1130525566756962392) (lf 1630343)) (node (lf 99517413531813) (lf 14630838362) (lf 7010555471708161441828) (lf 99517413531813)) (node (lf 12819325103) (lf 12482936890) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331803290) (lf 963883576398102606) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 113811198697611) (lf 2072825) (lf 6493974567954688507918) (lf 113811198697611)) (node (lf 90673421238059478307651596) (lf 95666572099630) (lf 8560289152679581302844) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 138553766936676) (lf 127008023060679) (lf 127008023060679)) (node (lf 811075) (lf 9298276025712291807322) (lf 811075) (lf 811075))) (node (node (lf 118208171532435) (lf 3244337) (lf 7969786154746709934100) (lf 118208171532435)) (node (lf 132503030833297) (lf 125353251864660) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232238784583) (lf 8486529181489698734110) (lf 52232238784583) (lf 52232238784583)) (node (lf 892971) (lf 1022420479438716948) (lf 892971) (lf 892971))) (node (node (lf 34636696838159) (lf 3539301) (lf 7010483408616565243930) (lf 34636696838159)) (node (lf 16711622837) (lf 1144052852273938437) (lf 16711622837) (lf 16711622837)) (node (lf 48933972254741) (lf 9372062977818008420398) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 1022435873675477028) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1646725) (lf 2039929) (lf 7674566187574735667212) (lf 1646725)) (node (lf 15503532199) (lf 16912449541) (lf 7969885242734605287460) (lf 15503532199)) (node (lf 12819243169) (lf 126457528238156) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034767) (lf 117654187327572) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 5436088337) (lf 3326217) (lf 6789194530728616263694) (lf 5436088337)) (node (lf 1433647) (lf 1144013270325116980) (lf 8560262135479863541828) (lf 1433647)) (node (lf 5973286981) (lf 7527055295275178770462) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 9372081023002843512934) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805780631) (lf 3195197) (lf 7969930269934786052116) (lf 10805780631)) (node (lf 33538930286643) (lf 1035945570965700694) (lf 33538930286643) (lf 33538930286643)) (node (lf 113813078204559) (lf 837764094328520748) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958059) (lf 1022424877619511318) (lf 1958059) (lf 1958059))) (node (node (lf 105014166282383) (lf 3359091) (lf 8191246166121964421146) (lf 105014166282383)) (node (lf 94905178124558541550665770) (lf 131951999451166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748119) (lf 9372080995515052818484) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175145137) (lf 1022425978875985968) (lf 16175145137) (lf 16175145137))))) (node (node (node (node (lf 1597573) (lf 2023651) (lf 1130525564877914172) (lf 1597573)) (node (lf 53328528793625) (lf 3383707) (lf 7969786161343779700768) (lf 53328528793625)) (node (lf 1423171021246464044) (lf 102266258800686) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66526426882133) (lf 8486529196882861523002) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 13624270987) (lf 2089211) (lf 7969930265536739541004) (lf 13624270987)) (node (lf 15637749927) (lf 1035914784640122910) (lf 8560136023695180660784) (lf 15637749927)) (node (lf 14161600707) (lf 16107044948) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 1117024657037197396) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 14161191059) (lf 3277079) (lf 7674737325460087685134) (lf 14161191059)) (node (lf 131403384938639) (lf 1117004866700378188) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893214411) (lf 8412643126002923978782) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 1130525561656688652) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 102815008776331) (lf 3490127) (lf 7969741119849947774998) (lf 102815008776331)) (node (lf 9002857884217955877012) (lf 1144034161180262490) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858316945) (lf 837765193840148526) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175177901) (lf 1022439171539320858) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 565253) (lf 8389566549) (lf 1022431477910601798) (lf 565253)) (node (lf 11476983971) (lf 12080701492) (lf 8560145022098342395936) (lf 11476983971)) (node (lf 69823216607263) (lf 12080283700) (lf 69823216607263) (lf 69823216607263)) (node (lf 1117012018962432152) (lf 8855419052257054507084) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 25840603766799) (lf 14093884496544365527102) (lf 7305586271203111387150) (lf 25840603766799)) (node (lf 12550791339) (lf 1026915281966759980) (lf 7969930289725995352120) (lf 12550791339)) (node (lf 1026932878448541828) (lf 136354072559706) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338081) (lf 9372062999808240975958) (lf 6510338081) (lf 6510338081))) (node (node (lf 98966248267908) (lf 3162407) (lf 6936696429023057936404) (lf 98966248267908)) (node (lf 11216124826914795126800) (lf 1080977169327194190) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5167947789) (lf 9150548917749667250206) (lf 5167947789) (lf 5167947789)) (node (lf 136904835899561) (lf 1022431474152505358) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 18144022421519) (lf 3490139) (lf 7674728322658879438870) (lf 18144022421519)) (node (lf 1107986675349635222) (lf 1117019160351539302) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14698602707) (lf 1135002771931168814) (lf 14698602707) (lf 14698602707)) (node (lf 7449731119) (lf 1022439171941974048) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 598033) (lf 8523800679) (lf 6493893502061884063756) (lf 598033)) (node (lf 8412490009117514285188) (lf 1106016) (lf 7010591500505180471332) (lf 8412490009117514285188)) (node (lf 140200551866543) (lf 125356808634426) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510305357) (lf 981897974907617358) (lf 6510305357) (lf 6510305357))) (node (node (lf 7600842263877932630150) (lf 3162371) (lf 7674566188674247294990) (lf 7600842263877932630150)) (node (lf 103915728511141) (lf 1135002772535476270) (lf 7969930293024530235454) (lf 103915728511141)) (node (lf 127008023109831) (lf 138553901154406) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 1144039658134208608) (lf 1859779) (lf 1859779))) (node (node (lf 1253401) (lf 3473717) (lf 7010609506107596963860) (lf 1253401)) (node (lf 1466419) (lf 138546787287045) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 9150620975343705309214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811083) (lf 1022425976996937748) (lf 811083) (lf 811083))) (node (node (lf 86441664234464075638292494) (lf 3457383) (lf 8560009910810986151962) (lf 86441664234464075638292494)) (node (lf 16711622825) (lf 94568603549726) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 837768493180338228) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510795824) (lf 1022420480646676518) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1384601) (lf 13872496543863466033208) (lf 8191093036038052151308) (lf 1384601)) (node (lf 15503581351) (lf 17046741118) (lf 8191147093527231856678) (lf 15503581351)) (node (lf 12685090977) (lf 139651667968076) (lf 12685090977) (lf 12685090977)) (node (lf 69825498701911) (lf 1135024762163740756) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11879456911) (lf 3293453) (lf 8191147080333092323342) (lf 11879456911)) (node (lf 26941189316623) (lf 963872583764852794) (lf 8560289168072744091736) (lf 26941189316623)) (node (lf 7047159881) (lf 8486285987109820284958) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1022395190134030348) (lf 1892455) (lf 1892455))) (node (node (lf 12416393365) (lf 3547567) (lf 6493947550754970746902) (lf 12416393365)) (node (lf 33538930286629) (lf 1135024762768031830) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297862) (lf 9371783753541599313964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056363) (lf 972859989528608790) (lf 2056363) (lf 2056363))) (node (node (lf 105014032031895) (lf 3539315) (lf 8191327230915257237530) (lf 105014032031895)) (node (lf 94905178124557991190806554) (lf 95669054717996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441649815) (lf 8855364999165921312826) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 1022435874480783408) (lf 974965) (lf 974965)))))) (node (node (node (node (node (lf 155655) (lf 974931) (lf 1022421581366280248) (lf 155655)) (node (lf 105014031999119) (lf 3449251) (lf 6936714450018637217824) (lf 105014031999119)) (node (lf 105015911211163) (lf 11543412780) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068487) (lf 1080966172667183162) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1006739467) (lf 136905641107641) (lf 8560081960708442816524) (lf 1006739467)) (node (lf 3825541159) (lf 918821194462494750) (lf 8191210143922015158310) (lf 3825541159)) (node (lf 12416589985) (lf 125358150811726) (lf 12416589985) (lf 12416589985)) (node (lf 52232909938767) (lf 1080983764853276756) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11879587985) (lf 3260687) (lf 7010609502809062080526) (lf 11879587985)) (node (lf 91277957943849737030778894) (lf 1135009369605242938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399365) (lf 837756397747126302) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 1022407284762116108) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7969822190145161576596) (lf 3342661) (lf 8191048005539336503318) (lf 7969822190145161576596)) (node (lf 93091568025198314593337364) (lf 119855693693018) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092016033906830) (lf 1116987273641623596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 1130491477735243802) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 1204363) (lf 2056371) (lf 1130517868430622782) (lf 1204363)) (node (lf 1297089471455674384) (lf 3539327) (lf 7305739403486046912544) (lf 1297089471455674384)) (node (lf 139100906021045) (lf 119858445107246) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426865689) (lf 927853679062138956) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 42334217707533) (lf 14020088513050675347516) (lf 6936642382528994508814) (lf 42334217707533)) (node (lf 15637815465) (lf 1144001175697211422) (lf 8560181059691454447664) (lf 15637815465)) (node (lf 55531042086981) (lf 14362083414) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612319) (lf 9298140915524447191126) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14161240211) (lf 3277083) (lf 8191291195521168441358) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 113258758045774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698537163) (lf 963857187447930910) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738601) (lf 1130488178395004942) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 837756402512576650) (lf 3375445) (lf 7674674279463350894614) (lf 837756402512576650)) (node (lf 12819308695) (lf 131950321729632) (lf 12819308695) (lf 12819308695)) (node (lf 1080978823360118984) (lf 9298077843139431333934) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980484269) (lf 1022413883174158368) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 122887) (lf 16980582645) (lf 1130522267685158992) (lf 122887)) (node (lf 55528894341157) (lf 13825515598) (lf 8191291205416773091360) (lf 55528894341157)) (node (lf 17114325179) (lf 126455917625396) (lf 17114325179) (lf 17114325179)) (node (lf 6107521051) (lf 963883575726997582) (lf 6107521051) (lf 6107521051))) (node (node (lf 81605370651179753903570950) (lf 17114833145) (lf 6493947546356924235790) (lf 81605370651179753903570950)) (node (lf 1417261) (lf 810743599364210734) (lf 8191210156016643063868) (lf 1417261)) (node (lf 56630687948871) (lf 16107044960) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288929) (lf 8486529214475047567450) (lf 6510288929) (lf 6510288929))) (node (node (lf 84023517438318590189256710) (lf 3326247) (lf 7010501419716539875348) (lf 84023517438318590189256710)) (node (lf 11879702697) (lf 1144027563976278094) (lf 11879702697) (lf 11879702697)) (node (lf 1062963875027697860) (lf 9150566932148176764958) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8855486620552901755048) (lf 1044959917650018318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 52231030448159) (lf 3375457) (lf 7969930271034297679894) (lf 52231030448159)) (node (lf 66524279119897) (lf 1144040758115811430) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973385299) (lf 9150566940944269787182) (lf 5973385299) (lf 5973385299)) (node (lf 17114718439) (lf 1022420480512458788) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1187975) (lf 2040055) (lf 7674512144379207122956) (lf 1187975)) (node (lf 56628003282983) (lf 15436144742) (lf 7674692301558441803812) (lf 56628003282983)) (node (lf 140200551768223) (lf 139650460008506) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510256205) (lf 1080977167783559246) (lf 6510256205) (lf 6510256205))) (node (node (lf 2214731791) (lf 3514795) (lf 6936714440123032567822) (lf 2214731791)) (node (lf 130303739076749) (lf 963869285229969460) (lf 8560289153779092930622) (lf 130303739076749)) (node (lf 8486466157489704943750) (lf 138555109113976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280644) (lf 9150621013826612281444) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214797333) (lf 3309881) (lf 8560136008302017871892) (lf 2214797333)) (node (lf 12148170899) (lf 139647037456468) (lf 12148170899) (lf 12148170899)) (node (lf 114912858300559) (lf 6862972516317008347180) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941731) (lf 1130525562193559572) (lf 1941731) (lf 1941731))) (node (node (lf 88521357615255) (lf 3285391) (lf 8560081968405024210970) (lf 88521357615255)) (node (lf 16711622809) (lf 113260301500446) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 1116991671688134708) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194321) (lf 1022431475763118118) (lf 16175194321) (lf 16175194321))))) (node (node (node (node (lf 286739) (lf 111830139851395718072385586) (lf 1022435875017654328) (lf 286739)) (node (lf 7010483411371519295630) (lf 3375485) (lf 8191102054232423186464) (lf 7010483411371519295630)) (node (lf 9224218816401005428890) (lf 125355869110316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8191327264458147414166) (lf 963872581281824826) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 5033385995) (lf 136904835801273) (lf 7674701295563557027852) (lf 5033385995)) (node (lf 7046766629) (lf 86870478979102) (lf 8560262118987189125158) (lf 7046766629)) (node (lf 855787295642878112) (lf 138552290541646) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 52232909873183) (lf 138546787385428) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1204243) (lf 3227925) (lf 7969849201842958352398) (lf 1204243)) (node (lf 97318524477583) (lf 963882479369502796) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 7896125284738862252062) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1022420478901846028) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 50031738707979) (lf 3293511) (lf 7010483406417541988374) (lf 50031738707979)) (node (lf 101716973625493) (lf 1080983766262743130) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192783) (lf 1135001672419639340) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 1022420479841370138) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1597587) (lf 9224480056518695862450) (lf 1044959920871243838) (lf 1597587)) (node (lf 88521290481808) (lf 11543814188) (lf 7010609512704666730528) (lf 88521290481808)) (node (lf 16980091053) (lf 131953073193006) (lf 16980091053) (lf 16980091053)) (node (lf 103972048137830297449857048) (lf 981896874993287244) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 112711552835723) (lf 1139548161054703804) (lf 7969660050658608447502) (lf 112711552835723)) (node (lf 3959791659) (lf 810742494416699399) (lf 8191327243009885143088) (lf 3959791659)) (node (lf 97926681115943860034904068) (lf 136353804124246) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202699514015) (lf 1135024762163822678) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10182836929063844724740) (lf 3244321) (lf 7010438369321756573716) (lf 10182836929063844724740)) (node (lf 62125695688749) (lf 981897977524863054) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679437) (lf 1116979577060229150) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 1022413881966198798) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 981886983751221386) (lf 3473751) (lf 7969840199041750106134) (lf 981886983751221386)) (node (lf 12013854871) (lf 1035953267681312868) (lf 12013854871) (lf 12013854871)) (node (lf 1080978823360086160) (lf 927837187193028654) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523751535) (lf 1130507970812559392) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1171591) (lf 16980549813) (lf 1044959922079203408) (lf 1171591)) (node (lf 99517413499043) (lf 14362386518) (lf 8560289137286418513952) (lf 99517413499043)) (node (lf 12819226783) (lf 139650057355316) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 1080977167783460942) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 113810124972175) (lf 2089209) (lf 7969687072256372719630) (lf 113810124972175)) (node (lf 33538393350157) (lf 927837189810274350) (lf 7969930291925018607676) (lf 33538393350157)) (node (lf 118210990497987) (lf 126459138850916) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859683) (lf 9298194960918998990938) (lf 1859683) (lf 1859683))) (node (node (lf 118208171548823) (lf 3522861) (lf 6789194534027151147028) (lf 118208171548823)) (node (lf 132503030833321) (lf 119855827861588) (lf 132503030833321) (lf 132503030833321)) (node (lf 1062962225558880396) (lf 1035914782559698974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909421) (lf 1022408384810631188) (lf 909421) (lf 909421))) (node (node (lf 34636696870927) (lf 3391845) (lf 6493974574551758274586) (lf 34636696870927)) (node (lf 11511308765289616048152) (lf 1135043454599921784) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 46734814781461) (lf 8855473078959908634670) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718383) (lf 936838889090973732) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1187973) (lf 16577781975) (lf 6493974566855176880140) (lf 1187973)) (node (lf 10847144907794660253702) (lf 16644087928) (lf 8560145024297365651492) (lf 10847144907794660253702)) (node (lf 12819308721) (lf 119860458373196) (lf 12819308721) (lf 12819308721)) (node (lf 1567320846489043020) (lf 9298194954321929224270) (lf 1567320846489043020) (lf 1567320846489043020))) (node (node (lf 3288473613) (lf 3227913) (lf 7674593210272011567118) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 1080962875541815348) (lf 7969930296323065118788) (lf 8707709976289488486540)) (node (lf 5973286983) (lf 6862963501421172195358) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132901) (lf 9372081021903331885156) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5972959257) (lf 3473723) (lf 7674728321559367811092) (lf 5972959257)) (node (lf 12550824099) (lf 117656804655190) (lf 12550824099) (lf 12550824099)) (node (lf 122609573945487) (lf 810742496564248620) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958115) (lf 1022407285433204758) (lf 1958115) (lf 1958115))) (node (node (lf 88521357582479) (lf 3457393) (lf 7969849208440028119066) (lf 88521357582479)) (node (lf 33539064487963) (lf 10603986974) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215052822) (lf 8486484157588052852788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175177937) (lf 1022418282294476848) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 1138821) (lf 2007251) (lf 1022424880169648188) (lf 1138821)) (node (lf 8191210140627843072142) (lf 3473789) (lf 7010555469509138186272) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 138550008840236) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798001593970114710) (lf 981886979791339578) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624254603) (lf 1007707) (lf 7969876222341210996748) (lf 13624254603)) (node (lf 11342766245) (lf 981871589245796382) (lf 8560118009296671146032) (lf 11342766245)) (node (lf 13624713411) (lf 786516) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418591) (lf 1080990361923141716) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 10134659219) (lf 3162391) (lf 7674728318260832927758) (lf 10134659219)) (node (lf 96218744414351) (lf 1026932874152804428) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107537483) (lf 7896134291938117009438) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 1022431474018287628) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 85232590957989897410068490) (lf 3408207) (lf 8560009908611962896406) (lf 85232590957989897410068490)) (node (lf 9002857885867424759972) (lf 1135026961187028999) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461164236816) (lf 6862999539014284247086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315497005) (lf 1022425977399590938) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 106501) (lf 8121131093) (lf 1022435875822960708) (lf 106501)) (node (lf 11208532131) (lf 12080021509) (lf 7674701306558673305632) (lf 11208532131)) (node (lf 34638576082975) (lf 102266661453876) (lf 34638576082975) (lf 34638576082975)) (node (lf 119311374549144) (lf 1080976068271833164) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 918828891447050372) (lf 14093884496544902529118) (lf 6493929531958414721038) (lf 918828891447050372)) (node (lf 12550774955) (lf 963864887183458348) (lf 8191201146618365050936) (lf 12550774955)) (node (lf 918844288368394372) (lf 125358956118106) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144036915261587614) (lf 9371972927815693402198) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 83572884127876) (lf 3227941) (lf 6051252713483388846100) (lf 83572884127876)) (node (lf 62125695672337) (lf 1026933973798649934) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388872717) (lf 8412679154799943008286) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 1022424877082640398) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 18144022454287) (lf 3359067) (lf 7969849206241004863510) (lf 18144022454287)) (node (lf 855785096216887446) (lf 1144039658604183652) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6107603027) (lf 95663954755630) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 1130517866417356832) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 139271) (lf 8523817079) (lf 1044959922616074328) (lf 139271)) (node (lf 125905692598437) (lf 786437) (lf 7969786163542802956324) (lf 125905692598437)) (node (lf 12819325087) (lf 117660227125306) (lf 12819325087) (lf 12819325087)) (node (lf 1126020317460381850) (lf 8855401038958056620110) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 113811198828687) (lf 2072817) (lf 6789122473134578204686) (lf 113811198828687)) (node (lf 90673421238057828838834188) (lf 1026916381478387758) (lf 7674728344649111994430) (lf 90673421238057828838834188)) (node (lf 118211393151171) (lf 139653278580836) (lf 118211393151171) (lf 118211393151171)) (node (lf 811043) (lf 9372063002007264231514) (lf 811043) (lf 811043))) (node (node (lf 14429642899) (lf 3260721) (lf 7010591491709087449108) (lf 14429642899)) (node (lf 16174686377) (lf 126452763508820) (lf 16174686377) (lf 16174686377)) (node (lf 44535523106831) (lf 9150611968144450551838) (lf 44535523106831) (lf 44535523106831)) (node (lf 909411) (lf 855765299705135124) (lf 909411) (lf 909411))) (node (node (lf 52228882882575) (lf 3359079) (lf 7674566195271317061658) (lf 52228882882575)) (node (lf 1515689) (lf 1144052852743716988) (lf 1515689) (lf 1515689)) (node (lf 5704818709) (lf 9372080992216517935150) (lf 5704818709) (lf 5704818709)) (node (lf 62129454063665) (lf 1022439172210409508) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1253521) (lf 66527500640313) (lf 7969714092754625363980) (lf 1253521)) (node (lf 11745419427) (lf 16912523388) (lf 7969930278730879074340) (lf 11745419427)) (node (lf 1564849) (lf 131955086458956) (lf 1564849) (lf 1564849)) (node (lf 69825498701915) (lf 1026938369496236116) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 5436219409) (lf 3195149) (lf 7010555459613533536270) (lf 5436219409)) (node (lf 26941189349415) (lf 918836587491065914) (lf 8191327255104513048646) (lf 26941189349415)) (node (lf 7047028805) (lf 783713202218582046) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 9372081032898448162936) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12416393367) (lf 3309885) (lf 8191327227616722354196) (lf 12416393367)) (node (lf 31339638579237) (lf 1080981567239487574) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439694991) (lf 7896044227642150830124) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859787) (lf 1022425977131155478) (lf 1859787) (lf 1859787))) (node (node (lf 122606352326799) (lf 3391859) (lf 7969930273233320935450) (lf 122606352326799)) (node (lf 94905178124558541550665754) (lf 136350046027806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881991) (lf 918836584202731578) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506789224625) (lf 1022431476434206768) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1138823) (lf 2023635) (lf 1044959920737026108) (lf 1138823)) (node (lf 53328528793617) (lf 3408255) (lf 8191147090228696973344) (lf 53328528793617)) (node (lf 1423205656064065580) (lf 112161863598126) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 66526963769431) (lf 9298185936127558189114) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 11476885643) (lf 2056411) (lf 8560226075896518934540) (lf 11476885643)) (node (lf 11879653541) (lf 1080950780913909790) (lf 8191210149419573297200) (lf 11879653541)) (node (lf 14161633475) (lf 16643981396) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 1135039055815114836) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403111059) (lf 3293463) (lf 7969885230639977381902) (lf 10403111059)) (node (lf 7010555477762724118670) (lf 1135019265209892940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980291) (lf 8855364983772758523934) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 1044959917515800588) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 120407194820747) (lf 3178833) (lf 6789194535126662774806) (lf 120407194820747)) (node (lf 9002857885867424645268) (lf 125353251864672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178595529) (lf 7896044228741662457902) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484325) (lf 1130525562596212762) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1155205) (lf 8389566517) (lf 1022435875957178438) (lf 1155205)) (node (lf 12013854883) (lf 12483338298) (lf 7674728328156437577760) (lf 12013854883)) (node (lf 1432179320012783646) (lf 117659824472116) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136354006106264) (lf 9298140910026889052236) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 43433863553039) (lf 115457101795695841518534718) (lf 7674521152677973508110) (lf 43433863553039)) (node (lf 11745452171) (lf 1080958477495304236) (lf 8560226100085774745656) (lf 11745452171)) (node (lf 1026932878649892996) (lf 138553095848026) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690018385) (lf 9372081014206750490710) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1237015) (lf 3211559) (lf 7010483405318030360596) (lf 1237015)) (node (lf 11216124826914795094032) (lf 1117005966212005966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 100344827885064449117683724) (lf 9298122870339612098590) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 1130517865209397262) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 34636831121431) (lf 3539291) (lf 7969876227838769135638) (lf 34636831121431)) (node (lf 1107989974287171734) (lf 1135033558256893957) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14430134467) (lf 1144009971320127534) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 1130525562998865952) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 335897) (lf 8523800663) (lf 7010402336126691033100) (lf 335897)) (node (lf 8412526037914533249156) (lf 15301910628) (lf 7674674287159932289060) (lf 8412526037914533249156)) (node (lf 140200551866527) (lf 126456320278586) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402715) (lf 9150566958536455831630) (lf 8389402715) (lf 8389402715))) (node (node (lf 7600842271574581174406) (lf 3195139) (lf 7969714093854136991758) (lf 7600842271574581174406)) (node (lf 97318390243469) (lf 837768495663366196) (lf 8191291221909447508030) (lf 97318390243469)) (node (lf 7896134315035445444742) (lf 139653412798566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859747) (lf 1080990361923141728) (lf 1859747) (lf 1859747))) (node (node (lf 1677910037) (lf 3178809) (lf 7231970434992514236436) (lf 1677910037)) (node (lf 3959857203) (lf 138547391594580) (lf 3959857203) (lf 3959857203)) (node (lf 100949364581849158054887438) (lf 9298194927933650157598) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811051) (lf 936830092997951508) (lf 811051) (lf 811051))) (node (node (lf 86441664369572614550798358) (lf 3359083) (lf 8191093043734633545754) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 95668115193886) (lf 12416622761) (lf 12416622761)) (node (lf 52232775721031) (lf 9297996781644673400884) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488242360368) (lf 1022421580158320678) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1646745) (lf 13872496542763149099064) (lf 7231916387398939181068) (lf 1646745)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8560081975002093977638) (lf 8486285992611741450374)) (node (lf 1548473) (lf 13825114190) (lf 1548473) (lf 1548473)) (node (lf 53332690001951) (lf 1144031961552699476) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 14026940559) (lf 3326221) (lf 6936804512115580141582) (lf 14026940559)) (node (lf 34637904994319) (lf 981886982274367546) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512069) (lf 9297942726354516951070) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 1022398488668962828) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14563877013) (lf 3178821) (lf 6789095455934860443670) (lf 14563877013)) (node (lf 33538930286613) (lf 1135024762163740679) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191291231262545068174) (lf 8043699245025388494892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1663147) (lf 1022435872735952918) (lf 1663147) (lf 1663147))) (node (node (lf 122606218076311) (lf 3252619) (lf 8560262112390119358490) (lf 122606218076311)) (node (lf 105016045559963) (lf 98967589650476) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415255) (lf 9298086856935755857978) (lf 135804250415255) (lf 135804250415255)) (node (lf 958563) (lf 1022439173015715888) (lf 958563) (lf 958563)))))))
set_option maxRecDepth 524288 in
private def p40531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd641ab8082a8e30abc20c83f8a8df0d14a36c7c5064951ae0b181710bd551861fc94610c9151a61e083b9023e05dc0ad5467913e1f3429388c5103e1942a2ac89f0caa194c3b99454a8cb513432b87810b8a170c15c82b50065518e1b8836f27f551864b9897d137d26b650389ac933b272c4ce530f8f5e1a2442f930ea8bf25f44b9545d86860c82a2dc343064927764f889dc9437286c4b488b9912a22e440483f4a8b34d2450754578fb60cac1905455903e2312a29d3f30f014f1e36993c6a8a321743da88b6a89f03f406d544d8eee20a432b544b857a4fc2a24c4c70e014c8615e88a10886109499054478c120f029e1c369278551162858082a6132284983840f26120dbc1b894029247282c4915443926223c64788064a60f22843bf82c105864c1aa20c92f12c727fc4b149679386259aa1fc7af116d27964f28762a87b1e74a09c527282550ee3e28320a7ff2284416836f06e24ffc32c54398b8600ca508c5d325c523964728a10a86f0da49eb48e991d2283c4535435857a1e02a19d3fb0f0150c606b8582a82350444d649b7943a26da45ec895117950be03d942d80fe08baa15c4dd256950a63dc88bc93931f0c9bd48e791ce272298dc8a126354e9e03293a7079d509e08f81a8a84b0b0c0ce93ef88ae4fba9dfc8a106d24efa989c61b0bd518e622288a1262518d631a807f0c71508e450845f118950860ac8212a83f21cc30b541d9142116497f541b914211644625419914206849f6541790e605641e0541586561f7230ac1590c1f185440f860ea8271f0c3c05411940e2882292c5290a4a00caa07c89510ba1ed445c47058da61c12a06c6db0f92137443787129bcf20f46f3540b853a0a5c37b54098db61b7c13f530fa61e22da4efc8e913be1d8aa03c763141e28744ef49bd91ce26f2a02ca131371500e29693fea80302840d193ff8a5600ca9fec2b7265b22841b4932ca7f7148c28f8032a7f300bc0d453f78e2e1c0a9fad3cf14414fce36e86df00654fc622093ef91420da420853ed8b7a1a8432c53eb90be1a4c45b499593e226529f4d30b13d14f9e3d4937aa7cb1ebc9f1c89511714f863d08780a7bf1b64426879f0ded4f7606b82bd08b60c929edc2bd06494f6636c87a326f54f5e439815907754f569d98a1aa7a720b430b53d186d210949e153cf940e276a9e6c2b106054f2e156832f06054f2651088b693c327843b153c7898e1c129e2c9dd13e226ba9d7c8bf275e0c0a9e1c7750ee24cb29e0c35305d54efe22b8408a77b1d543b087dd05f215829ddc5b50bd14ed63b7876527694ee62de88730d42056430b48b7912a22da9dbc5890fb14ed642686f6a7672874507495193e225429d8c895056210e418388bf275f25444f88a22a75b038406f802700ee056a9d5c86707b622429d4c3cd00ca4e9e4b288f193ce23c29d2c36d105e048c1dd53a3892a13829d0c0530e0e0c4413f439f80860a5c11b825e872b0e5440c839e816700fc17180b2a73f059c089812f044a4e764868a0d125906562de86528327065400581928237047408d882ea7370d8c204539986c20eea09ac04106c20db409a53038082212c09e52b590e24c0a8adc16d02e2437a1bdd15b06f20dec95a515ba2c60dd48ad53978be617e44175395a72a484c14a9220a72b0a44149922ca72701040be8082a72308dc12e825b271f21441cc538d846e09729c5c0550936147426f538980a60acc15a827ea70f1b6436e84b8a70b0a6414b82eaa7034e0492084f324914e0e3d0879b0e8d15ce2b9849b09bd08f611e82c4a70313ec27b923ea6fb4df49bf84e509c615a424a8546a6ff13fc2808546a6fb15cc980537b91420adc3c05379830a14449ba53778f9214743c0537580a60a6c0415373823204d29b8c29107914dbe0d381a9080e193c3c0536d823205f409a536b913e262405a936985661ea49b3c5210f014d9628085690b5d4d8e02a850501054d860d381ad024e227c417535f85ca26229aec989016a1ea4175535b87fe069a9acc50f11161fcc3a54989807e02ca49aca0d12690006006800104921e4412643e7941626221f2c3e507ce020a9abc50f01054d560d09343888a4d0a9a9c11702754d4603b8636a69f16d430d85e8a69b1f442c3534b8336067c01953118b7a227c98886590a5613829a4ca1d12d14d1e115814d042d16b60fd83c08b4f169c03d85aca68b056410c5305a60a19629a1c8a1056e108c20653418f4e10bc17753198da2210c3c89318a67f0d8c1ce533d8db21bd299dc873105d4ce644f85210cad4cde44d87a50a4222bc40b8656a66b0f8c1cc5333831a0ff2998c369105d4cbe98589c6a65b1104204531f913e4c7a995c89f0b7a1a742938658a65320fc3ca841b114d4c9e450932186d2102298bc895264d25ae44a932111d2283c98b896b11ca287c993c8bb117a1ff43a788a6a62f0fdc4019316a64b287c991ca1312d54c8644a896914360fdc40488baa63f16f4293869d0ca14c761af83f4a6370da415e8408a633091c375531787f21d5445353158a161d2a989c36908154c4629385bd0cb14c3e3b18a1f13c3284c4f0530d892a13fc42484baa617287450d53098cae20b420753078cae4c162e185c500654c0e36d87cb04fa1c4a980c49b09cd4bfe43688c48e8b19ec28a84c70ab91d0e3a180810e89) (ReplayFast.packedGroup 6 0x1240a441478092051a0a5c049029505160248144818b011c06240c9808e0322063c047018d032e02380ca84d7012c135426d809609b2134c04b04d109c60258270826700e409944af807a12ba137c04b04dd04c601c81308997013426544cd809a1332264c04d099122ee44a88ba8e071b4c38149cb9426273a479ca1d11e526ae50e89d6931b28744d548e193ce23824c1c9e71305250e4f389429273279c49c48fb93ce23ea4abc9e712ad241e4f3890692fb279c4c6494193fe250248dc9ff1235243e4ff890e929f25f44a74929939624a24e8c9f113c927164f889ee9387281c502495b940e256a4d4ca071351270650389d092f725ec4e2498792f6261a4d2c97b134926464bd899092f3270c4bc4977938625da4acc9c312b125164e189449277270c49d48df941a237a4c9ca0d13812606506898092eb28344ba451b9416146a46eca0b11b924f6505893c901f27f440748f593f6203a479c9f5101d1d8e4f187628a37264c28d406591ea0192476c8f300c923ae476806491c723ac032401591c60052470c8e10029237e46f801492e725cc4be94fd944e22fa9fbc7ad0da64fda4dcc691087606341fb880d112a0fe43b088090eb622fc50f8a1313721922a14c89528510fd644c83f487fb22641fe43f791320fda1fdc89907f522fe44a88be8c93225c32446e98da21ba2375c6d10dd553ae02a94eaa9d3013ca7454db8dba536aa27c04f289d52ee36d94baa8df0acca3754678d46519a9d0c299274102ce08180b2a8171b64a0553a380aa4e8a9eec7d127b94fae3dc93eaa7db227c9f64195913e06529cdc8a1273515ce02a8572a71b0a5c9c6536d80824db29b9c04126e54d661549358a6bf024c9af427f80a609fa271c05509c5139e02a84e689c3015427044df80aa137a272c05509c94c0602a9300918b227446252ff913a4bfa12ec04304b9195644f86548ca7227c32944119142104232cc89f0cb1194644f86508caf227c32b40b7807e02da05ac03f0169090636f824089431b74250413b808204ea09bc041026d037602780dc81c3013c07047138db61c4a9a9c04126a5056e028815a81bf013c06f40d9809e036206dc04f01b502e601f80b88273010409c413d808204f237bc6d90ded1c4636d87108e1f1b6c387470d8db61c3212dc04304b5098e021826284bf010c12f42618086098225cc045097112de02284b6897b011425e44bb808a12ea25fc045097d1026450840888172284205440d91421032207c8a1081d4ca644993288df31b6437c46fb8db21bea457c89b115d53b602794eca9ab010ca6a46f58f321bd2a62c79d2989513644f944ca813014ca045387808a4e1a986c0452619237646e8014a9f7036404d94f9813a1e02a7bc4e30dba127441754f1905e04a4a7854f58ef20b0c160882f29e716fc2e08032a9e31de4a7854a182d600f4a5054f18eee028c9f9420b84160ee2a77c7b50e0553b607f856729d153ae24d84e0a9d3027406d54e7857a115419254e5809e014c19154e38f22091c16954e186d2115ca0b54df8dbe1de412f82eca9bb14542c58560a9b30544a6c548b805614a4a4554db8a06142425054d98c66183aa6bd489005a047c13f83c0a9ab01ac011825ea5b7444496f855725b5534e00f80210351274e4b9897d13a523a644988e8a9a34c2c4e654cf8562532aa5ec8672979532e21c94caa99b00fc0218413299a51ec56f841b156153361a982f2a9971eec50dc893143553260b493a8a98f20ec3c688a79126229a9d9c353056e0bb24a6c9f112994c762639040a5930ac498e4a1b914e4ecc50d52c3a5864b224cdc9f113354b0e37192c292d31a2445b48e991d225a2a50c5d52941274e513940e92bb0e144e989f112b9531601f8043068a0acc176494b93a2281c4a554b59096010402183612969530e1418feca93f527c032430b86160c4c20840ad80ca527c05654c18f8a0af422a8328a97f0f6c22083b8825b04b49d454bd87b6112c1dc54bb8f7e1c3a37ac6d90de9276e22483249333276c5038998a9730da41dc46f590921ce437a54b793e2274aa5ac3db073552ce21c9026a9631ed438048ef93fe23bc03254778b2a51dc03254af873e0ef2a56c83b0f1a1b441cd83990486104c37488a7295727445038a14861b0c3413f54a98bee17f410b49b19362245e5058916a8ff0604a3f49f7942627dc40754a78446520ea41891aa943528409889b393662436506890c9af3105c6bc54a59ae6528e20b8d7ca94313d4317549f91ee23b2a4ec92f0451526e32f86650cc638c2a4cc111028d524e44e9493292f525c33986750cee396aa4bd4971cd21a1c75854978d121a3472a5493913e2274a498ec5292b39743498ea4a927227c44e948f29233aa433d8e62a91f19f43408e529d873b0c720d48f1c821984747548f8cb6197471d4ec39d8638fc3338e88a91b258c4aa548b89c6161aa44c05100a60f02a43c84313f3281c4fc880ea90b24ac480ca0b1201520e4ff892ea78b21842f493c50e0123de50688f68417082c1de5481830651fe0838082a8fb014402983bca8f7106420b8aac974304240414b9f973e2e8404154798cc632daa3bc8ef13fe268a1aac35501052ee60278328926f27fc49b4bb7976e2ee4041547581fe020aa39c265077906b60c28082835706b401381aa86b3)) (q (ReplayFast.packedGroup 6 0x595617a80d8aca71db43bf854c8fcb143c2d887ed0fca1e02b20c88f0a221d2437d888f2c821e643a4565190a21bea2c2c991124115fe2bf8584ac9f1f1c462433b91da256419d564d821616c2b25c1050b5d36260a2800f04d1361e3b287730a99360e6c386250c3e360a6c3cd870c363622b24c7a92b11591e4c38914ac8b060c31e5643810201e42d75641911e1d2ab1fc4f111dd58f61b09476a7a721cc0ac93d3282d58ee43887cb04fa1c3ab1cc76b0efe0baab1bc3df091d58d63d38541909e22ba1dfc5410a8a1e021dbc3bf10420edab19c16b0222178c0a45631964a1a345a6562f824a024c20081aeac5b0494417562b8f9221c43875629822204c2b13c361105d24ee41786f18476097a031c6f104bd0186030805d00c6092449d891311fa5896097800b0151588e08c8136ac430eb41d1882eac3f1bcc25d561d822604c2b0dc0930169586604f81a8ac2f245c0a4561591ee240aae1c12f2b86051ab09c36d006558463f985ae8193021c064560f928a09bab06c09101f2036ab05c82b103a0ef245cc899101627444b78a231171202e402880b2c134f8cb03d32507e9581629386a50cb1580e14f825eab831494ae0560185420972a3bc867077151160de81612bea0454482891b028d01960229444802323c4032891d1322052400884c89d8313e436580f528ed3a167608e8b0cbe3a12760c6690cc63b02affc9c310f557f696992cf0d8648caafdc8f3140157e640483f4abef03a4073921aabeb022c06355f381ea03ac86a5149807200f401d9148abe30a1413755ef90e21c4aaf6c7bb0562286aaf5c4f9209d57a6119826c9fd340fc7f486ff20ad3dee82685e11ef5579e3ca883d114d25ee4bd8920abcb53cc30855e390ba503c9fa89faabc320b4308544989fe5122aefc9c3144157761198248abb70b7c12e55d99ed20e0c7ec55d7909a12ec2a355d5808a00fc2a555d391420da499d55d182fe04f2ae7c1830c6e573603d822eab970dc420755c981f6037aae3c7c904f61c4aae2c12f2b87243448c55c18f921e02adfc7bb117d56f60e490daab770da41dd55b9884a56de1b48441081556d61b48459081556ce42b88ba9d3b187c30d8e9cab6309f41e055af823e056aad6c2ad2ae554161ea9504a75b1eec9d655ab884a1db499655a98f9221bc26e870cab4f091c42186e8ab4b1d841fe55a3887a22eaacec43d2b394e3e1e88361271d568640488beab3f105c4ff559d8f7622f2a82c3612a09544e1ed886713de11041b488a127861024a89848f0ef20b0414c882f04fe566e441870cab33108caaa559790fa0f0c1dd559590b227e2ac9c107045d56461b5827e940f10dc1588a06ab1f0d841ea8396ab1b0acc177558b85660c92ac4c2b30f01561e24583baab0b1004417550b90a2542aac1c86f105d551e3e49546ab030244019555f8f9e557a6e7c7bb1b9d55de2219576aaff18742f5557d84b21bdaabdc36308151036161840caaf31c543875577857a5512abac9c310f955ce06187bd060955c60da81b9236d55be4798a0ea887510c110556d810255ae03e863eaad3030c3de94dca62716d4989533590964cd2ab3c77f05dd559603c807d045d514e38a86f6880f06940d1840728a552361e4948d0681558e03b85b0aac30d8c1cc5517aa2e2312aafc4511189557612c955b8f461beaaacc7a10975555e3e88780aaab0adc204555386c620baaa8c09b01c1553e15b9544aa9b02544c4554b849e0baaaa4c5210ca1551e26e857caa8b10849cd5543893212daaa0c4432a2554fea5b86e6aa7b1c54260870caa774f5445355398476096aa9bc0ff064954d624a84deaa67229ca2c83f6aa6313042be552f943a54b643c952b93562802a94c7a1096a4cf2a93c89508760d7c45f952593ee287aa91c3c3072d540e3cf9502aa43026406c551f8b7a1962a8ec2a90e8d546e41a871910f55466154874aaa2f1dd420652d9a386075496c551592b223b2a89c2bd0811544621d89731371543e1af83f6aa1b0264070433f91da256419f54718e321e3ca38550b84b20e5aa84c9810951541e14a8287140954164258398aa07213499e55018132036aa7fc11f034d53ee38c92e686930d241a38082a9df0d7c1fe47458b161d12a6fc0ff01bd535e084822ea97f0a7c13154b1854e1d1aa56c351069a020aa4cc8370c4a21e2a45c8ed12b20d02a3fc5bd0ca151c625386e6a8d3187c43c546585620ff2a30c0fd01bd15fe3b9857ea893125427153cb8e3221e20a0c1410286237447153c58c3a21e29b7c20526dd02b601b80aca77b224ca5653b3913e51929d8c89928c14c3e44a930ea75f1ef49de53ad912a4eba9c8c04f29f54df636c94dea6d7007ca45535d86da535a9adc6d327894d1ea449468a60b227c982533380864e42988c03f26d54b2601f935c943b2184a244a138f764ec2506c05526f9282e02a9310940f226499947458f6e1d12502c6d329dd0c2e450830a93ff226496449fd809252624fdc6d3296127d63ce93b2861b014c18649f1854a51fa4f7c369297d279e44c947093cb1ecc9e549e380a24eb24ebc09326b5273e225934687f322641fc46e78da21b9a097c039025d1c063698700849700ec125424d80760932124c03b049112ae01e84aa895300f425444ad807a12b2054c037015102ae01b80aa8293) (q (ReplayFast.packedGroup 6 0x207441597c587765f0e0b98117026d5f06be08f5506fa3d32be0c37f07023f1abdfc96507955ef603e825502795eee80c86cb20355ee614782891f855ede01e803b1f955ed627d84f720655ece07680f51e2d5ec647788eb11f258964869624af5f00e401e8f5aaf5b007c03380b4af575d9c7d057a9871e5d22bd3c3d12e915e9604880dc86771f5c19d4fdb9fb6400c1428fec9fb70a4c1448fda947b140c51e5053a0a64114360904aa0a71b2c3619052af470614281863eaf431fdca8e54a182265282bcfc2fd1e8d5a7e3c2969eaecf1b6436d9766af3b05840b38f7f26a63d8a71cc1eb03ce0eea719ce391c6a1c6471949b1828e26c43165783823204eabb3d7672f065e6e38e871f199d5e6607288f0af2f4dcc0349742ae931b6436f97489dbf1b6436d8edb998a1c646614ed99db63b6438f8ede9db71c6438e8edaaf2b15ac27057938dc63ec2bc8c39f2c155e3e0b08146af1b260c48e578b81e6522abc4c5d718795e1e40e88290db61b7430986110ad21382bc2c5110e915e0e36c86db2f03336438c8cd0819f033c2c1576faefe5dbc7dd577f8d921b1c822577d8db21b7c151825eaef73ec42ea8fbaaef315bcb0657778db21b7425d537d80de01e4082810b26f928f636d86dd0bee138a19dc2fd067528e651c8a3d01055dd65198a3501055dce28384b8aee30a741dc547d903a20aca3e576f8d8a3ed2ba1c0412e855db640e882b0db61b7c1dd83bd08c209fabb5c81d105611941dd57699fb23da41c09012aecf1b6436d976599a6338438b8cdaaec7141c25d576182fa04f2bafc6d90db6327464d871719313fa6a26877710521b6c328974b0d4201b4029805500d2299c31b8fe8aebb1b6436d8c49188e1c5c622575bae8e30f2bacc507020a150c2d857578db21b6c036806b0e8d5d56ba08890aea7331438b8cc6aa2b545419c5751873e0c82ba7c1050b515d363498d1aae97067c0cd93f29cab1a6472a531d903a1dbc3bb88290db601440278055174a185c2c38b6f263a2ccaba4c2a104bd5256458949729295d1e7d48fa307023d2aba2d04120a6178c7c057438232024c9f957418db21b6cb9fc07f00fa1d1a98ec69326395cf628787f72e77042c2d757398f9a1abc97f57378f5e215c9f1557d90a255f270bc6890cee383a706ce0d0cfa385ab9ac8ed12ce4dc2b99c7650eda0c92b98c39f2e5a5cbe3d1933c8c73108431c460b892a12ea302c6050c1620bab96c23704b55cae0818988ae530da443883baae4f097c1cf82a30e1d5c961b782c108115c8e37d82a326795c863d482f0881b0694206568f906a5a3aacdc8632b3620bab8fd08d24d20b3494d571d8f361694b8dc1010a995c663cd85a30962152ab8bc7f9091d5c563cd859b0b0259ac2a6571380a2013c10c571183424ffcb86570f8efe0b04a1c8650ae1b0684b858410a7ff20b49ff570b8efe0b041619304aaeb55d4510567dacfa2802b84c8d9185d5c1e1508262ae0b1e3438c9522ae07219c1dd57018f2a5bfea9d88b6adfb196c6114a1d8da62872ad5d5ab185e5bee61488d72d415be60ba815aadef20b4326930708215bd638088790982186430656f38d3e2312b78d3f326615bbeb5c87d8aa5f1ec4369871d2a5d5bb63e692feadd726ac50756e9942e27143ec541b8f9a506a9ffc6590a5a4ffab73c5bd0c195b961279694ab5756ac614496990be25a2b71c64d26115276477949cadc3219c9985419a83206843bf8410ad971c7c43c56a1acea30caad5d675186656ac46a8c30ab5759d46198c29084a232c61a88570f5e56acb6588b71442270cb50871f18565b1e42688aead43215c61496a12d8d5b2e33e96cb18495b1eb638878adbf068420556dd8b1e14642ae56cb8cee1a043428c2718422f7c2de96caadb7109499653778db64ddab6cc41326595b5e25186e6a663228499856d59442270c43c56d38a424fb2b68c2b708464cb2b67c85104b25b362158396ad970684b0256c9ad1a1ba230ac6ab0c295b1e3128c22ad8b21cc1dd56c3834218e2b60d68d10f15afe43c952b0e015af69f1875b07e95aee43d96b9938627b2b5bc9d111e95ad61bc88f2ad671cbc44856b1898e4fac3498a2313361572b57c4c726b55aa644e886d2c4d5a86b5496a0ad5b1ebc3c485910fb15aa6b5488d518655aae15783f4ad5320f461156a1ad4230c2b53c2af17f95a9638a96a386561f6ab50c83718455a7e3d788570e3e59cc9f1569d85d60bc41a880b4ad37128c2a7569985461d1aa91ca23144252dc4e186e910f6090ca91569790420e5ab41d68314455a561b1933f072e05f409b5693939627aaaffd5ff14415a4638f86e92d1a21eab47c71f0dcd5a364e58a02aa7f54fc504568b93865a263ec86c510f15a1e3d085470a9e4cf4082873d0e76020ab42c7170dcd5a0e4e287daad03207c448567f90ce0f549cc567da61622dab3dc83f082e229ab3cd3e9116d59de0bf8636aceb19a4611557d8f4655f2b39d3e90fb159c608d965cacdf0c04134566d87020922090c123024220bab35c09101f2262405a960d01b259a628e87d12c91599e3e58320accb595c47156638eca1dcc2a545518aa21dac2a45661825e0f24b2fc9671225591e27584910262591c254565d82f604dab2dc31d2c91596637f826a928f26444a35657922e24f40a282690366) (ReplayFast.packedGroup 6 0x5abc6624a11942245b297bd12925f2155c97b58b38c6e62d4286850931531ea44c48550ab2f1efc3865303a7d628844e195969fd3207c40b89c789162242032d8b30cd2199c65f8c7b0a42019440f840d8cae07b432840658cd2199c63d852128fe32c430d85b503d608ac116848d090a122c03286370102143428498b7081a338a032c48b090a1234334866718f61484a3f8cb10c3616d40f5822b045a086c0328fe911a223643cd8ceb19ce19f442f8837138e151cc548c8f27d628844d689c30bd221e4263871519ba1efc3fd49c78cfa16242cd86cd191e271c98593ea9fd319a453b8a7b0106199c63d852128fe32c430d81eb19c63fa498185af0d4a2634c1288db102e170c448873d09754c0ea3f8cb103d662a4647867b0b1e4c0ac54d47f0d4a19540f498a8a60729ec53b92f925ba4b3c0f6930923ee0fb46324fe98cd2338c3338c7b0a4251fc658861b03d63fa464785af0cf6163c2a392f925521d943b687a903ee0c9460b832f18653fa6334866718f61484a3f8cb10c3607ac352898d0caa33acb11867d22ee175c97940658a4251fc658861b0b6a0204c5b8ce300ca10342c485990a02323c33d86cd138e4c2c9f58ceb0d4e593c97b84c719b9103629085470aa21e843d48cd51312305c01480270122103412e81372e6631941ca8c33189a0cbc20a824724a5019667180810a4251fc658861b0b6a227c53d8a77096a019466a8fe90da221049818ceb0d4e2634467964f118a323c6738cdd0f5619ec38f96aea607338c44a88b10cfa217c46d943f11224c0c510884b13f20dec62658b7810229ec46888d90f36168c6758ce70a8e19f425a806519aa1fec3d587c30f7e323c66e84c70e324d6ac5ac6370a1a14242a3547f8d4251fac59cc95194219ac635852103d662d40f681f33166195ac5ac1eb0caa19440f398b3905a207cac358b1931a233cb2788d118fe327c64d8c9d315f216c30f88332a5d07ae0f581f90ca962b666598ab8cc6325ab14c15f2c5162a62bf944930e24e2c3e48582b14f12dcc3884970af9583eb07898eb14b1914652562d824e58b2c50c087314162261809888b14721d431f58a181ca02aac4fc7a10ded627616d8780b13724740a45899846609a2c4bc3bf01696256010801902fe143404158938a06020ac48c08b3075623e0e7983ab11b07cc117577984125de2b0bd6171215622e2b780ff01b5622637f826eb10f140c0c185f70c6d1fb63f6874cb01f0e04c0742f39226259c1e542e985d21db417958858bba0522c41c14931031614266578d8baa1244b19978d095961fe383827f0f8a1d2ac3ec5471d8561ee28584bab0f31414271572f84b65cbc12f5877830a223cc3ac5110c7561ce0808988b0e3125427f84b6b0df142431b453781e214dc055586d811202aac00c16703826002c35c86b0d522632a53c161036a529c0a358698552020ac33c163052a05141e68967123d56be0f395aeb0cb039406358638242056ac30c50309bd617e101966ab0030444c00585d812203e405a4aa9822e081c0ad4aa795522a9c041585b8a1a18f2964c0932591602e08c980aac7f0134b1f585990960d8c9cb5857803200840415855802e007c0415303a60604dac29c11b026d61460ff9830ac4b23dcb12584f82d20dfc9b8965facbe04cac26c53d0155612e03b807b0c7d612628681090b51611e09c9303a606046ac22c86510c6138ac21c2a90e91610624a944909be58763e4870e812f059cb0e4095812a025c3c058318bf660c2c1fc50d02f217ec31b583d8ab20714063561f8a16587ab96c2972e5960ee2ab80c6b0730724afa57e580725f92c1bcc5d188a105c66a583589221bfc265583384025482c18c1792b5d60be5f3982d97da1a345fd582b81f22622c14c03f0202020a2b3c5670ae21e02b1ac50d0b6126363e688c48bdb216c2da883710fa28044c685ec886310c4b1a5827893212f2761cec32936609c3368c6eb04f526c64a58258d4a1942c11c1130bae591ac10c1ff2b5d607e2f18146b03b044c1c0812eb03700c426c827eb0330a1c1e4581782f217ec0ad581591da259c1e45813928a09b24d9c11302d6174c316c131136618b2301c6030246056ac08c57729d1603e14683c8b01b00ac06e580b82fe04da9a8c07b26a1602614182330499601e2bc9500800b25f44788005099160162d785a930071e6c2a7580184464e74098535782164d5a27ac03d09ea23c2bffc08b01890e461c89760affb2fec5f1843917bd5fee427884d04bd5fe63bc86d90dbe401405a80790206097c17557f78bc63e0a4e5c9cb13b15fce04c93f2af835d4c661544581ce51127cdcf9b0d963e62802c7792fe53f16be08fc5200a0e0c7a957f581ce3cf2bf9c2f12c060bbabf8c7d71f695fbe1ea97489d271c7474957ed86fe05a409757eb82be04440a257b9903a20ac0fa81ef07815ed6bda903b09e6413aa61d7b929863f62bf4c3832bb95f9e3fa8742afcb23c44888130afc703e404880d8afc30dcc1bf93531ed15f7ebde825eafbb010c01f82f0afb71b2c80657c98ef220ac36c86df102a0bbc17597432f915f660138136af7f23c443b97beafaf03b4beac08901515f4e46b9766ac071b6436f9602afa305fc31f57cf826e0e62be6c1471ef15f2e3d38815085e22babe2d7c507315f261cc825eaf8f)))) (q (q (ReplayFast.packedGroup 6 0x174c3128ce711b21ce4242847922d210f421d8c33263631921bcc8a50cd2519c0f58cbf0cce31ec29085bd0ca21a74647865723ee047444f806517f217341bc837b08ea3df42eb90fb2e3a1e6c2a7966b0126176485750fb991e338c39c858f22e93df66478f7d19c61ce42c792ee9efb148444f8bf92e3a1e6c2a7966b012644642ecc0c318661f1498844759ec6175c81b437b99d614842de86510d3a323c2e68bf90d0a04742ec822f00fe06047be97770a422fe434285bd0ca21a7464786570b9a1764117818102ba047444f837b226630cca869687215e440c23584750222442487d837f05225982899c79b03122fe4342821b0f8a1e0404f82bd18ca44cc21d968503c35bdc0f0437b8f3614845fc86850b7a194434e8c8f0cae17342ec822f030201fc0c4811d113e07540618c330f8a1e04155809f057a3194c5e84bb22665a1450f932307f20ff4209837aa267069c092885510ae184c9b0930d19cd3df66478ce30e72163c8ba92bd090a236c96795053185176610d807b02120404b8e854d19c61e842c7860b265e215430945cd8a4205d4117807b021204042a685492ca61e8425d98bd090a11e49934379914a19a4a3381eb197e199c63d85210b7a194434e8c8f0cae06248fb8ceb023a019489985d70bb217348df8379045e0424b8e91c70b1e338a1bccf7d00fe06048d4837910aa215c42e861319ce3374305930d2d650de65fc868504365a1444a8a21144a27e4494837903ba077c62680c3087630ccabb8c64ad0b1ee45fc8685116d519e03288a50cd22fe48fb8ceb0d0a07ac65f866718f6148444f95cf1962186c42f9467262626b4510943f19c65c74117817523963dfcc645467914a19a4658861b00ca573c8fb8ceb03d632fc3338c7b0a420474a339684b1870dfc62656858cd22fe4342866718f61484328882d103e284623c813f077628440c081d5045e03ec8945467914a19a40328bf9196204fc8fb8ceb10be186c2da95cf0d0a22540f58cbf0cce31ec290811d113e29ecab286b728ce1624c5f8ce3287e288c5108a1f296e26b42f484c12d0a630c66a87a10a8e153425a966b305216040c087c90fa2337461986d3087a63142ec89f7090a0dee1bd938f1899631623c916ab18733ac44a86d1108227dc1ae848b08f25c0c46d56858db61b647b18cdd19aa175c2ec87852d0962feb8e879b2e2a08bc2a398b18dba1b6403f84baa8cf32c442f8bf90d0a086c9978ce32e2a166c822532fa87e4cbc36651f7914a19a40f58cbf0cce31ec290806517f2613cae78cb10c3619fc2269467191e234467187390b1e4be496e9689238e07540e5912523ee03eca80568982ea180cc108656914b07ac0328ca10cd6325463585212d122292c27c5bd0d3e1942b44c11d089a2344a338c9d18fe1ce42c796890d3e573c64988cf193e187c8ba848d090a122c95492cf309e4af2b44c44d10da1944c5885bd192522963358c6b0a4229345258be90436328c34296890caa19440c4882d103e17142de98c5143e2894472892908f2229462a98bf034a301cb8793292a8a30f2452c43b12d62294c6158c59926217c5f48685318a22ec21a9346adef24a451256898cd631ac2908ca308f25a2464e971d045e06040ba8be90d0a0edcc628a1f144a4c8c47289292dee1d544528795180e62fc62a843b12d60fd40c4835d0cae207c1dd56f78a425c74117818102ea328c08e889f149a292c5f4821b2dee195c0c498c718aa068c1b481a527e60eec43998c9ae2a1adac63c43b2cf625acc618c3d082620444108398b18b1a14a28959d193609f4611568997d21a143358c6b0a4204743c387af2d121ff442f885710ba324c64f8c9b0d3a31fc2c798c5142e283c4e2930b0fb2567438a963b1845631645384132a0a30f420b932918aa301cc5fc3692b315a263d7878717d21a143358c6b0a42047410d943f1446288450f89c513862394b7b98bf10ce21c464f8c9b10661c74b4458bf8cd631ac290865703121a14a1f8a251252287c4728a211386288c4e287af0f0e227c5268a4b318631540d183692b3206949f9882f180e20c499488a7187a104cc5f58c3887659ec0ef8c3d027e63061e89398adef2934525881f2dee3154b3d8c3d07a24e640ba8602823b05ec09b9623023a195ac5fd505271e327c64c871f2d1162f6015802f0b86069c32b58b98faa236ac5bc81907755c563cd87c30b365c542a3849526fe138c305872d315b12343fd5687818610f488752d9813e131c06d92d9223d59c6080942d8126262239cc109285a16ba032c06503d762b432d865f194101960328cb5045608b466596af0a4207aca3f840d105a207cb438c97107a329cc5e87393172195239cca5d14b262dc44f8829103e205cb38867103e61a9439c58bd8d4e2634b2788d1119e32146628cc7199262ee430861d2a5d62e60f39586b16f20b4b7b970cb16b0f6c1dd58b38f0e59eaba9c8332dfd4c0e05782b901451ce640f882d199a316c64b8ca7190a20f442f87b90e72332430e93028e7320b47f497532dfe1e343c38cc30e72331aba9c413082e4cd46215687ad5e1484a3f98b32d0e067c32a56af992e19b46385687a8fe207c2d988170ce21a9c3528ccd192e18dc28885090a0601d403686350c3219b46538c8518e21ee4c5a96870eca1e6c661870d2ea6) (q (ReplayFast.packedGroup 6 0x4ca4a71894f143163861cf95ccaa7754ec9f158dfacf65164acf56ab86be1054b554e938e3e3a4a0a0c0490281570636d95c0880f2284203400389de000ab87c2c32e1d566e36d959aaf931d9cbe4566182d25982a97c8612a5d575e3d295d69d8305bc76054f5914253d2a7bc05529ed623e03b9622800b05c400254a7822a529ac44c28931116006075988eaf1b13bcbc6575390ae5d4a70bc6bd300117b630e85ec9c1b385c70657f98ece5fe2b58c7b92d615906154964090171d5c40555118d2254429cfc039273d4cce14b9332974301445d0517587a245d2c0ec169303962460759890b07703acc1d583d81d660f2c1ac4f7306961fe14e987eb08313fcc20581f82ca607ac5ec52b31795fa614197e8af3b05bcbce565985125962b36c28d2cd9546e42c951aaad31a0cab458cf90d2633ac54c56f31511bce15186f286f3109c1bc40638546018ac6ec18330b54c0e2919302955305cc55458258a4e6092aeec2832bb95c6628f9718a6fb1d9c9be568f8f0a5a3a802c7672009601e1019806ac7b0f54b1e4a1d8f6e2872ae3c8712b8d032607280c8abb70a7caed55f781d657daaf9c0f72be5541e42e9506940b217450249fd82be27f24fdc85d13f50c3614c830c93df219c4f74c1dab563072c15c0913055636e0bd96228c1713fc30557a581f25e92b9cc4652e7163662849776ac9f21a4b27555d90a25572a9ac4ff2a694e8e27f93a2a71b010c9c658d78fa2035c19458d588b24c9a96cc36725b118b60b5862cab1b0d14ac658d3a6920fd2c68c74f0eaa5822b67c36107a25b3a3b0c0c30f7a10f434c88bf144625444cd83070ec21592c67c6ad2c9d6336288863ea88f4ad413e9446b1971484a3f41ad854a06b2c64c29f04b5631e28787f7318b0a9c3a6439182fa0e42c4fc4b7313e12eac61c105017162fe3d288aeb16b14042b484e487230e44c29589b83f600443e89520802307eca80400590ee0f32001c04d0bc600440028003313562a610494deb0e701240b288eeb0b30a243718233049560c642486f6afff0afc18e94f8ae3b03fc2b782032a015c563e885808de71bcc12f56f78f3a1feab66c137027a009cc2b825513115b1e081942cad1303f4a9056878eea1dfc2c356858126586c4c493e7035d573e0db97feab9b1d943ba82eaaaa707ac65a8c9528cf19a465f539b81fe03729abc2a726ad4dee050809f0f014d860d981a6a65f042c15387f706b54c3608485b0a5b30d9401952bd8ade03fc2d451f7834600ca5d0c1751741471e4509552a37f03f49c8517586c25b3272dc50109c10c9e1938d411a4a1a1c6a54327864e396c3478ea8864f1a543458e62863f0c9c3ba831e860b1ecc18251338e5e58ea88cc5210f4a103440b88ae9efb1e7cb634379a736213c3b688ae83bb0de40ee8c9694230da4452c86731691ce651388bc8bb311241dd45498caa195c2de86b68a8b227c2a28093289a025223ad8a90a8d077603283790bb207ac65a8ccb03ba11d466496af107a22942a4811d113e233c3388ca7199a1adc42f8739198e1e1c3d796ff0826541462184170836316cb688c0c8a932974328882d103e170c2a48181118711e41dd4549a85e5594117982902121522452c1752d12056c303c5c50ca111d61bc81dd199617640f58cb500ca11d43038cc7114a230c328882d103e1714b7c844d2b0d230e653885b0c3a20f45f786a32d123214a978cc510d21134242848b27320edcb948c4304fa316c6148417086e4b12452c87511b5181e653861d2d5e047444f8bef2e3a08bc0ba860711a2333434b87390d6e19448e5882d14211ce62cd98be8c0f5c7411781750f36329c44f8bef103e207432b86512e2a321435b87c1118621a43c08cc5141a4b620eec37919965abc2ec81eb196a019423a85bd309e195c3288ccd031219c434e8c850f7222946648857116e2894494860703ba1c2e439861283bb2fbc52e942f2aca086c09f817503be07741179829086a10f405d8109020e1534b998c288c0f613c66685bd0ca21a743388657113e50bc30486070e72227c52e8a591efa040404989890f52151c30593a3092a1b6488c81a326f60adc019870b06de094412051198db206245f78c5b034e10ec4b5962d082e21446214739898232143dc8857116e288c4cd8bef0b121ce428085630aba1e6cbc380c30ea630a4ba987c52c921e0460682bd215f106462d48a58b7a194434e88a511b21ce2452c8650b7a194434e8657113e2294c5e90af0c2605d4117807b020215262a490fbaab21532857d0af00f604047be50af845e01fc27086db1efa024c4c481a70f5258b498685469efb15242a687a10c15229643285bd0cae227c52e8a590346069445286131efa151c2a887a930e522960ba95cd11493df69f9930d092a20bc1b78032914b2974ab28175305211041b49653090a10222ecc1eb196a173666585212d5d11d60c1822f00f618fc08081092b9e07ac65a8ccb113e16f4b57883d0ca215342a487670f061e843d484a3198612ec60698bd30b2310c9948247142e52dc375437983d6019445286690cce32fc63d852128ce16f432b865106f2060cc1885f9045e01ec08481010c7e15342a487a1097662f41bdc369088262d21bcd467114a19a40f58cbf0cce31ec29085bd0ca21a748fb8ceb023a01945fc83790d8a) (ReplayFast.packedGroup 6 0x660ea079983143d202e3af880a9cbb68b4d1a86990d223972d1acec50d1e39a2d19c7af2ea568c610b8213345f026406e4daf8f7236bad16cd531a861a3468d54358f8a50d2c76c7c531d916fe308860f0b7e1382d15c6d30a326682d14c1a503464fcad13d97b0d4663a2cafc89d0f9e4da2a39c13f28e5117e353845f0342657ad12c6a73439100e2018780b4471cb43fd59b38b861714cd98780abab01d4022803f00de6014aea5a218f36166ccb85a1f8b3614742a55a1d88ca4bfad0dc507097d686623286ad25fd63be36492a8885310a4c7755c58222057cae25a178d5e2632d0ad37b331d5a6e052969a92bb6334288895c8bdb04fc1e185ecb4271f1c38655fb90b657ec9e255898f4e5f2cac45a118a1212fa233c86b0f9e119ad07c84d0f3e1bea233c6ad08cd683602280430df5682e435860cb41303ec9c85a078f9e119e23388c4b40b11940ac86ad042d680e2da957eb3ff0accac5992d2c1a67fad00d92d04ee5002cffc23705d967f6290854cb3f719b463e59f990f2174437359f78da61edc28c89d0b3eb055c2e08128b3e71cb4b1d55958da65652cf8c81d06d2115c9f7819d291206649f954f590e653d2cf7d82b0b0167b63bb882e9da351dc416960486cf0d941b34dc99b9209f476859eb8f921c32cf4d2d9105d661e2da9986b3cf149c32a59e58fae4b9ab52c13f04ca0f0213cc2792d49678e433884b07aa2242cf0c6e30955677e0ad83bab3bb2124c8e59db90922242b40c8172d015bc60d1864d2de167660ff83bab3af06849f759d58e2a128c99e59d390c61c32ce8c81910422242ce7c7a13061172643c85c92d1d673602980550e25250e134894312395c2e3d6970ab3970684cae59c9a89215f2ce3c23704fd67163d6871d10b21c0ace1d485044567060c481e4b37f1e8499e59bd822604baae2d5c5028966ee38e885910f566e63d086f8b2bb0da4cae59b788b26492cc3c6d3330d66d608d813a84830dac12059b3857e0aec01959b1ac5a069acd7c5272861563e425958eb35b1184ad859ab8f221b9acd4c2650e051d8e4e18762870f20dc4ad89c3070e174c43e59a78da61edc4e859a5a6660e52cd1c5bd105d66863db89deb33f00c4259991cb33b06241fd53c5906e4f12ccdd72d06d6505aca7c837329d660e41b9982b3331f442938780b32f129cb475995812606bacc9c27d0771253e38f894ea78b216c9e2599181ea529acc7d62d035d275603f895d80fa1d324a7c78b0dd227544e0894f13da0b4c3ad87da90131e2c123871f2d221ba4404895cb31b1e1438f87d8b31716343ec5989ad1e5a4eb4987d88ebb1d744fc598790c227e2abcc951138a0c0c3ed82652af1661613283c30771660e3698859324564161b29904b30322644dd89bf13f2517c3af83fc896f142425b5905856a6412cbfc76b0efe0bc2cbec043007e0ba2cbdc7cf08c64bfacbcc18d197d65de015802f034d65d60e290f6aaff216cabf5973aaba55f428584b6b2e314742a653678f364d9acb7c86f297565b690f91cf039a462acb5c79713a165a68c981d721bd659ec83961ab2cb05f4b115963b0420eeacb0c1c5216d5c2e38e87daa7ff5c2c9ff840ea83b1f34a0e595f88221dd43bf88c5103e1962caec45908221dd4a0e595b938a1f72b48c7852d216566b4e809305e1655e3b287730a8d65563d987dab2a7115498d5951b23a649c25b53f980564fe2ca7c85b0c3a21f2ca6c05509b600caca5c36927ae5384ca4c29b04fd651e3e7941cb28b1dcc32c5943820a50b2ca0c7171de964feb4995a6b27b05e40ad593b84fa599aad8c8712b61640ec8186509dd71c7477559398142024c2a6593785de617418f593585de6174ac5593380a2013c10b5931b0e24cf42829722b25f60aca8080ff1b0d50e64508411105e58b40d29438b25b0c84a278328b0ff1d2c37b5723ae461d2c99e53b5ae5a61fc9da5927b23a02042859926b25752240195929a81609fac93c25b0ded6496993877525fd648e44b85b713ed4c5637b93150df5546637b86fb0a164c54a8c9770b17720dcc5d5921ae164ffc208591f81ae0852c8ec6fb2e46096abe7c9dd0e0939ee42b885f1cf550c63e89430ad2b0af422d8410816f024c05b533f86c65a5408c933f2c020e62b4ac3632d2a097403e82a12f9d5a5e4089696aa970ad4aa5591ba96e271437482cb0fb5646613e98e907820ee4017991782ee056ac8ac27d10e258ec1dc8715078621eab52c7cb06425a9438759138e2a1f6ac88c11702b5090615d82770481500e3c6883b0dd10d9e416836728061962c87c6530caa1714c86c52d0065642e13d8240b213170c2958650b20f14849f35905849e0902c81c8290f0164063c2871f296e2714b4785350fb14dc6b41973706620ccc511937112a2012c0238306b1ff10646035371ae6e288ca5b968f1442270cb41871f10ae63ec43c817109ea25949b858fd856e0baac7dc71f31f357fcb9b58f785521d32b41c7af0f0a5cdc38f9682b1eb0ab4a7154578f9658ec13e871528ad63ce1cf82eab1e354ecc69ca0f0eb6634ac77c2b7264d63b6159879d0f0163ae348818d117a22ec3ad8759100e4ec2c74d2b52c76639e28284deb1cb4ca49ea959c93931e7429389c883c31eec34c80c303c222fab5dd6bb0fb5638e01482b52d39286620d82ad065e))) (q (ReplayFast.packedGroup 6 0x2ec194548387f651ce9a489cca6e30d841e883b88ebb063444c8a07330225b43ae8648a20f0afc1944e65838a441a6f5ca1f26465aaa6d7c7bd0a2a277a5d1c6a5323d269e06b82168957520c0a5414399962e8c2208ba3317620dc0a18ccd10ae12ac6668c5b31e2310a265c77505dd050e5d181430957112c5f74143b1762e8c6668857086a112426589a71402283c6148c5b174610d442b87bb27c628944948a21135a20dc33683d103660d841b99553317621d4af382b114ae296c6388c0d0a425b3c661937103ba331c1a984ab0c6a329c2da861d0d2e653c9e2946b02860a5439292af2f16492a255c5bd10e64c7c3288657190a19c40c480c30955132e98593e30f7630a2255cdaf1425050e14a885b0c3a16d441b86710d6e55fc2f4946b0aa6050c27883c92cc2257c4b085db07ce260424884cb0e3212aa6d7d47303c92e8eaa99a791bd62e8c707836914b229745f78c432da26904b868c0d2b5619c43ca841b174b1eecba94ba39bd669e4aa99a57174636bc62d8439174a19b4af38c71181a310c61484172cf6531c3c38cc3198e1b64b5e4ba5942a283c4e1930b329e4fac1e18bef190a2e9441698249b5f316c5d19a571bd669e4aa998bb10ea36bcaf383d11cc936be21c8361142a283c4e1930b329e4fac1e18bef174b5abc52c8a5d1852321429086a534652e8e62d8ba334ae16d4d3c8857106e310c20b835f10152e8e62d98bb07a221d45d195e71cc92e8ed3c8deb34ae2fbc1e8836110ae554c41b8a15141e270c98593eb27c622eca0787bb1b5e19c46148527322a2e945d19a32b4af695c6535a3f8f3a0bb2d19d9090caa19440cf819b103e00ccacac27707713aae41696130a5619626f5da5734f2554c6f58eab087a0da444f96af14ba329cad585212da21a5caa0944b181a104c0d281a30f2a68ccd1f4eabab2a37acd2b9a79106e5b441b48ca7181a310c34b98e526523aacad555959bd6383eaa78369334a10841e895772a8a2044438972508164cfc3b6839932525f0c1db4debb4f26a34d3c883710ae695caca8deb0d2e18742da98bb036621d431a889320524b8c45d88db0d6e288450f87c3135a270c4fc88e52afe653c9e2813f07861c541db8e0f06a65bdc2cd9a54ab2b69e4aca9a8d8876316ad43d6cf18195656c5d9a7934ae0f441b0883710ea399462d84190f2a579caf68c291d57215c50a8a0f13864c2cc8a88bb281e1a5c7554e0fae5a49ac1bb95951bb937ae70798f11bd5695eaa99a57350d189e41b8627078e21f2c86d909321a1942d43d6af31962fbad2bda7910ae554cd2b9a8d350d68fe52c8cc72b564fccd1f5a87a63e321462196d1350e303450f88e526516a3643999a534ad6a2e1dc82653509695e62d9a7910ae20dcc788c4310e6554c1b083d107724c7c1e89a79087662ec41b887534ae39960ee8c0d085639942475a8984ee64b2d43c7b90d3222dad42c719140939961a988da9b5f215c6d799151cc9695e42b84190f2a54ecd2b87b50f7209f47325a7f8f3a0bbacd0c6d3334169e6c5d8cccb2bb1c64ad347058f6a1c12a65c419055e1e54a6559258d1234d2c78c43b082e0d7cc6898f12cf562ee6659a7908b20da4436955334965b444689a7f31766574c9292ff0342068c23f87650ee60eec0ad807f00ee16bca16854d2d5d62ee4369a7908b2554ccd29a7f11a25b44d25867131756a0eca9972504fd62ee6428ca7181a331c62198bb2652331450a87c72a796696b68836908420f44c6083b92f866692d3fc45934e956d622c886d08426304aa295b5324a047c0ff9618b3bf01f41eb99deb4f311346658c5b34f221b4aa99a4b34fe234441b8c43198e321465384170f0e62ec4538cc5142a1f1cb279a818ce254f2d3fda752aa569f630897a30c2d69e6aa99a7518b62344d3c5a7b85225cd2d3cc8750c6a0d844369a4b198e321465383d1318262ec30e83b9198a09f43e38c29344a2fbcd3bc9e334e169d6b798773309d69ce290984eaa7b216c30e85b5135a270c2f4953d27895656af38d708b8f270c41b88590e3a56542e38878b4e310dc061910eabcf1064af3556f86be55bcb3d5a6f85660d0cc9d5a6d8f0a2742c3fc25b324e61fad35c43731bd69a614c835ab4cf205436c938d072d6996a6a969cb4c721cc2de81590d421842d30c69f32f5584e1b59612b4bf1dfc295852d2fba00ca4bdc71534bd1a6e4bd869ab4a3316c6068c7134a23212d2fd63b1989696e2939a5ab4bb31c42538cc2b4b71a9432a5a598d4206524f3d45913cd695e42b8daf2a756946157879734a153ae30b850329d56956b578ccab49f227c2de8873349d694e0218041073969463dc85151171693e4279626b49b1f3cb795a4b8d462632b79c86b2de569262de86a110e605649eb93b92f461842c88c173322143de90b91a1037a43da9a2c4612689691e06b831eb48b1a5c7525a4385661e741a29934b4830684b4a5a3f8f3650d2d1ec7c30b361fea405c895101564ae3d2845706d21484ceb81a105860b0432a86570d4a207c2e185c52baa64aad1dc7bb27c566cea2699b30cad68e643894bab3df166ccf79a20ae9b0a5c13f4e559caa1a5cba64e559caa34d26d7c7bb1b5d68de38f9a35ad1e68b62e88878ad7b227c3e29368901f20641ae88af08260fd2405c80b101e27e4a2f8a212d79) (q (ReplayFast.packedGroup 6 0x12cb32570590765c12a91c8352a4563ae1a198eab5bb01e43a6568d8f221c64ad3968d2a356b6ed1880fd042d6b6628685a8b5af00b416256a785625a9ad09c869342526fe4dd89bf13f2517c3af83fab5ab32c43368c6cb5a705e4d1847518ea259ead68c4151b296b3e38a9ac0b59b1e942a05acb8f3e6832d64c72d0df16b1e38c866f2d1a5262d62c0d7269915062168540b5871e14b5cc71f2d965ae4d6056ef8f5a1c74b775ac18f62163c3ec5abf8f5a1f62b77d6ef2931570e08895c2b57b0ac41fa598d8f62163ccc65a5190de6942d5dc7152805569699194052b496ae62c787dcb56f16443c487dcb56b1ebc3ec5ab3913e1b6c3e59368b4471efcd1156d78ff6151c38a96d6b563389c98f8e2cb55f5cdc51089c32d3e1b14b6549b182ca26c2d56c2490dd55696ad28648b5571dcc2a75aa991321eec15889d0b54f2264157878b13a15b2e41a96cab54b199c63b598991366622c8dc835323535ae1578d6ab5470accc9a5a9b9826105462458eb85660baa513c0d7089e0d0c3e8958a937326e499298ea937b0acc3e28345064125c6a2f8a2712e226f42dc8689117e1d663ac8648b5331c7450e5a938b225a7ad3cc0952621694626e861685c31ee434988be85b30b64170878089ab1ccc43787bf09aa1c32ad6c32f2b5968de38e89fab467030c34c91108b93270c41b86d10b91666ec68953ab32f1474d4944078c9e101acc4c7d12b1117262e489f8aa231b6ca88596b906e68da4a7c94f144564fe38f9988b2371c7cc8d55d58f36011401f9a1f2ba9648eca687129b0f1d946c3545b8f9e516a6c3cd870a9e141c2d757cf80ee0d6a258c5a30962151ab60c7af0f72399ab5bc051009e083aac1c045007e153a6f5cdeb2e6d54462de9582a8e31484c5f940b902e19420a7c14f045668c2113c02d034d08961128059044d26bebe789ae84f30aec13c53c98d3e593a9d8d60d2e3a1532814c0e9291526861588dae8b9320dc38f85c893271c7cb60968e92f75e0c09d83710815253e44c82af0a2a65aa3aec5b50c3a40a44fc466f906e51c22e3d4f3329a184cc66870c8b6f05644398817103264fa1e2c857287d0e1e42686fb333664720a1c3c5070e16dc0a1883718b65b6cb688369084a550470782ab181a30a462184250b8e3df466145c7848e1e4436888cb199a1eec42b88d7198e253c9e443c5878a19bc1c385b7106e310c653835f10b6171c21a844b089211345f78c29199a1a443ae45c782860e1c2db83c5194e18744658ccd0cde310c1af88750c6a225c41b88d7198e1ebcd1989690872288461489c30b8e25ec9e243c58286232c66683c5198619bc621835f070e16dc41b889710ae1b4447989cd3246280c42b8143106e235cd1b8cc6878b050c1c385b70cde232c666885710ea2684d4d8413085e303415783c513262fba4d0c1430cde0e1c4658ccd10ae21d40c68bef3536264e21784130f3e2134621835f14ba29643308c7111ae667cb04940b185119bed4c866f089a10d40a188d7198e5adc666466f828610b41b0884f07a20e64be18397076e6a64370843127190f1621d86912a221d649d843878286228cd3c8387078a694465387af0e3e1e149e28a09140252dc4e2930b332e5a3c3ed87d927d6129407b85931342264c3375aa186be57ee41b85b52bf5693e21b89fe878b050cd3c8cb5070e1b841e29a4f34a2316c62196db08820da41bb82bd28325cdc60e843d17dd0f160a18cb5070e1b84d279a7934a221d452c8a5d18860ddcb9b843508760f145f75a9f8bf60eead27c87306c2213c1e8842d349e0e641cb97cb2f866a469c683bc9297252ca71438799860e1c0a19a49885e3df2cf5c87133d568ce42b9737205254921c3c3871986050c62d8fb9884a3df2707c4411c1d0e1ed4c838719850f162de86a134920db41b5990c870f69e4d289a9b02861e7c4268cb50faa226c43a8c0d18860abc1e29a330c6a329c30e85b506be296c52b9a790f5e215c2098899196a20dc2418485070e2884d4f93eb0a4e32121e2c35f14b6295cd3c87af10ae104c44c8cb5106e21d42908483090a6a4431a8ca70b6a1874d4f8387938627e41c38627278a3ee47fd83c50e5203cca4e5a9f92da28841fd88b7031219c432a5a918b7a6a42d28c14311963332d19cc0d1886105436c83e910e616f4d19882f17de0dac21d995134a265dc9955a99b532330ad4ec4392e6d5466a798612a8171124a8c940b2c2611ec1d080d1063d502e0ac9519076e0daca05827d30fd6a6e7be8142aa33056443994172b625cb4a8c5a9982866a5e3cf884d085a22bad4ac43d27c56a4e3e1859b33de182c2a35a91a63e32143dc947f0cae19445f781890ce210ec4b983fab51f10ecb555a8d8f7e21c4a9e5a79998e235c0a159d58c3a16d441b89a9138667542ed5a57b2520ef2b04c4390f760ac4b0459d5b3aa4f12d20c5bd2ba568d69bd81a6b467112cd3193b902b261c4c9897a3267a1c241db494f865e5a441ba894eb27f69f49eb43778e3e1e1442b883714462884c9f94b713861ba41bb887aad6f1c7c42b88372e6e288c51094b7138668d29e4c8952d6e27e432193c8b303112c9eb593f8e3e1b4442b8895106e288c51094b7138617244fc591f81ae1f44c78d43131771dfc192578b865e1ecc38f993f0fb55c369c683b6aaff) (ReplayFast.packedGroup 6 0x15f24a9c629144102f63df996f0e1a099405e472794462884a5b89c333f118a64e193cf360a6c1c40c8811350a6614a8d456388560baa28dc16d045251041e4449392ca255c19c4013b60a004c0a18013192d0c1e21d8be884cf106462a41e384ca09f4d428e988183215c1e295df2d95004e7078012817b13043b04013b68a6c1cda38a23143e2774472830703c619aca63801318aa6c1442b9b0708766abc05e9b23184502f642780bd0182554a05edb05360e20644088da3017a38d2060c815184663fcb5e8c9c817b0f442249a8a80276d14da39b07360a078c33583071442270c511826700261c6464d4013b60a6c1cda29b47144628844e1830703c6287c472866b298e197c42b843d355e099c39387150f1a52dc3688c5508326aa464e82b1087a6c1442b9b0706e620c440887bf29761c3413284c1275a284c3b080c1017a0d044aa8953126e146c00984933559099ed83878d296e6c1442b86d106e620c443d887928061b9c0b88629051a3154d5483c9092654244b041e3860e6d14da38a251252287c9918a21138626b451189c513366c1c428884b109e38246ff82671d32078c3df87c91d3e3a8472887853581078e158843b360a215c427881103c61c54387870d04ca130450987611ca256a473e861f0bde17a40e49b2883c70ac43dd843b109e2d745b09b0510ae0dcc418887b10f20f0c0b8862903c609949d68a13052202f4b9a41e3909e6c1430f8e7d1032204438983bd0982137409f8e510186158c36581e284cf6d14da38a231442270c5128929060e213c7048dff08762d745b089dd360a215cd838373106220644088719350a546caf1887904ca099c1e1817109de0ef409f83c912ca23c410f80bd03c537fe42789dd360a6c1c40c88111b7a37fc74c9a852a3609941e18449077137fe4279b231b790c1eda29b47144219a41839b05360e270c42b94990e321c544278dff2c7630ca6ffc84f19b90c1eda28811109e6c14da38a21360e19a442b89c30c4a5b2ca4c87150e3237fc21d883110fa0f0c51289291446266c4a888b110321eec1589b490aa6196c0619569060e0994da5870f1d9e390c1de852133816d2e2a983c3368a22c4427881910221dccda58ecf077a670609f99c10a916d2e1e19b451032204438884c1077a158c09f86c903c56d26d839b05368a6d1c51089c310ae526438c86252d9619a44279b4936961efc3e48e70b69733643e18e6eb6936c14d839b45368e28844e1885729321c64334884f19ba20444279b05368a6d1c510866910ae270ca4c87152a7a32c4ad48c8e9bff215c62f8e230f7e54f4387870d2c76385413284c11b4256a43b08dfeb68f6c1442b94511176567421d8c5f368e19a4d918d9cb68f213cd918da0b68b6d0c4278bf8b68719a45f45b418cd2327ad9dc6852b396cb642f8caeb60b6c14d9d866936594f569ea88bc87f310dc1fc5b3f887222f2d9ec2af08760fe2d9dc84b1991571e26e9a512a8e571c0ab8524abf322f445d875b2bf115d63bf857506515a9619583248be35a942f85b398d4e681a961d2c324c9568644a87b90a2a27444b78a232b420fd24d7c9af0be16cde38b8d5cadbf1084b6f45b7909616dad9ac81936196a9e3688419354e285ca635b338f5e22f2182c32f06094f2622693c8b6631144d255b2f8e2e4bc2d96c84b193d6afe38b9abeb657213c7615b0790966c1c4288cd2b65320341fe5b27942a270c50b89dd10b220c440c88110e06661443d5b0790a26c1c64c53678f8a4d9ad83db19360d6c9622598c0b6470f442249b1cb6431414151874cb63f1134b275b1d90322044cc949e793ce579ad8dc04d00961c12d8cc66902855b7e22296deb34b1104cd25b1789ae185aaa2c4472a8a1dd44625b158842102ad89c7c506961fead88c5fb0c696c3e2269a4ab61b0f44cc05b0b843a6052d84c96507914f3621c93ccb60f213c4288cd4b2d7288c51094b7138665aad82c84b109e339aaffc8572bfe0f12d3dc0f734f53a8674f8ea10e3e3a52d81c377078965ae42b996ab6030264a7f5aff8f5e1a5c42f88b6b5fb140c2715afb8a4e1a8c3285af990ca2242d7bc7af2ce650fad7ac35334fd6bce19f8291052621ead78c699285161a62879868b5df149cd625aed8cfa6bae42f943eb5d3219c4485ae7829a0f641dd599990ae22dac78c7152b4d4f4e15d9998910f20bc443863e93e3056443986ab0fa2035c2309345042e63c49e9827704e66b9caf286150c22027c268882d064a27c41dd5ae78306020c281850d0afd4f4e23086ab27a6505cc6b84d7057e584ac78c0d70fa2042408398f0b5cb00a401681aeb5c7035c35585272696135c9a659318afa160406b86b29b131374c984941923625046c45ae1810e0312171c2e32d8d6b7e2848045009e03f40d6553faa361c64a9f55578a3a166c2a354638f365a5441594632869527e15e9556a73b527cbeb4133a73a04cabf2c1112fc926e621d89b88963147c258595d8f226572d33c82b34cd68ae44b9a2aa86b2284a1a59e189ee6782d13da61344d4da644f9368b33f1e84ccf5999913e66629b3c89f26cd001614a8004b003022cc005a238f32688a170c85f05c1544644f9510b4df1124d37470590ba1c12d0fc79b343d562644d9588b3e31de4cf859af8d4a66bac85c36b3215569e3c895a6accb))))) (q (q (q (ReplayFast.packedGroup 6 0xfac0099b05360e21444258e4f1a5a1a0c2268db71cf25bcc34f9a610f8e36e43a18e97086e53ea6dbc81100260fac226881907a20eec6d18d2d1342393c6ce9b051a1e6c1c42588310bba187c31a887f1d2e6c8cd3b8db89b476c1468789a107d6004cd838831103223442298e4f1d0e1a9cd86964f1cf23a5c30f887e9b3b0fac707801311a2381a6c0d9451189343e00983eb11a23a324d0c3eb002620443219b0f1d0d190e468801287d76c1c68a878d1c1e004cd82883110221c7c32183eb1342343c7018e0135826cc46fd4d0f87d6197c68a49a187d6345432f8d0f192a367400986430f9e20546d19369134236026d1cd9d1b460fac00986431a2a19acd308e2c9b470fac3218d15360a6c1c009881510b6187cd618d811c92657c7504d9d8026213c40b9afb2aa5343e1f586431a2a6c14d83871f0f1a004c41888110832531c50b8a15138a270cd608e2f1a1e3674d988e729b3b1aa4aaf4d0f9c92698472343eb909e5cd41f58013102e6bec4d08e4a87d7383c70286431a2a6c143ea9b070f1a224c00986d1109e20447188ec3367238ec72585a70f62163428a8df9354e64044f689eb1b0a285c4e089e10566531cb4783eb0a7a1144a2d960d211d190e68a8643192e197c64a46439a1e190c4d0c5211a2a6c14d83878d002620c4c278c970e3e6b044f689c31c5e324a321db07360a34546ce8d0f13421c7c3c68893002638c46d186431c6a6b04158885913d26684d6185130c3e613c71649a18f1a26843358db69a1f3454687852f1c763a82687c0131022343cd878e269c77004c4088df73495343e0098d0f0d4631fa6fbc44d0025367668a9b05360e1c7c3c68e0f002621444188817102238146ce87b31c026b043ed87d91bf60cbc2c485910f9a692c351852708a635d42c1857d1bee19643d495210c1602c42a54e018e3e27b44e18e2f0cd63804d398df693431b444d089e91bf134564278ca090ff216c26387b71a29004e43f8013194538be42d94689c570f0ca8d4df98f6266126d3c50509c1342e3ce958c934322644d0487f8026369c685421f8f0a6b042c789ed13e627044e188e70dce1ba443f86cd094a0a3410e821f3029369ed8c9b04858b08e41624d1390b25bd2686c67b1921342e4278cea9a0f1a0c7314643909e190c6838d0d0f8e68947614d07b60a341c0a14643b60a190c0a18e310c87213c7618d07360a190cd83878d279238b442d861f1a161a8c71396b911a238da685db051a0e4f24716861f109618d440b8d0b1a266bec7134d138aa6234471b85a70b1e4be2685c6790cfe1a0cd588e2e9a0f19a4321db05109e38ec4088e0f1bf22d840a187c710966c8c22698c11b4e593cd8886431c7e1a9cd2596f31a2669dc71546438cb638ea183c7c909ba69440fd858680276c1418380131ca2190a505da632772140c50546439a166c1418380130c866cd46838307002619c442788172a926b526dad3b72861343e40b954899ff10e467f4d0b9a1e341c1838db51d123a2c98f866d1a153a2e18380131d166c12744cd0f060e004cd828e891d171a040a14e899a0e213c98f8d229b6b004c33888172a92341a687cd07002619c440b8db51a1e213c6da8d3f0cda0c1a687d5491a1d34c621d84192a75341e698830700266c146838e518d0a050a683cbed360a341cd8c83069b6b6c141838643002536ae3318ca49a0f341c698c013360a0c1c33b81429a2b1c64b5f4d07b60a0c1c009884f10326c3475386438cfa050a314c435364d0c1e0098819060e1a1433b867d0c5234a4d868e728c53004c183867d0d021a143148817366a609472346299a2a4c7c6934307802619c4d828857360e1b4440b83070c521e343218d071a6236ac3dd843927c6288cd5485130ca136ae67b86970d3236cc98f8daa9a63341c321801310226694cc54d079c1e31543218817002619c4d828629360e0c1c61188570f7634c421c93e28c873a04321801310321a24d868e748c870c1c00986431b6a1a4467b464380266c1442b87bb1d02190c9f184391c1e3942321c0130d2218a4d83878d0da2288c70786433552341a728cd070d22380a698c78d0da2288c32986510342144cd548c5492a71eecd4a4629909e004c40c86291d121a4434494411a6118a642780130c5234c434b86991cfa4c7c7284629909e004c40c8817361a39f434998251ca10c1e4278e8f1022004c1838e8107a211243488689273234ac0ac8e74860f0c1c2249b231936254ca074307886a55dc62a830731fe2854d9186291d1563fe0098671360e205ca6384130ca265ac3b5877f0ee663fc1a19934860f55dc1838c54b317341c34b86991c024c7c6fd59858e3e662acb7d63b1935078e21c96828027004c42781e32aa665ae40b88110a42194499c81ff040a6302b9ac1eb1d015abe16b80ef05a5578e22b8e42aa1314849a593ec9c8720c440c8e42a8836c3473e53adb61a3aea726c65b0285390e9eb83c31b7b2d8443e41e39c86004cd829b070da2213c40c881710224eb471d878f36565b7cc128e091ca2393428a8a2335522774225937103c636f29d6ce4318d619acb574ea19c4e19ac7254e4db60a215ca2888b70f721eec7269b231b55390ed8281430cd26c140a1884f1bff199c63d4b618c4a050a5aed96b07891c9e3c688570e321c9ca28496189ae) (q (ReplayFast.packedGroup 6 0x67c422b943710e6522445085c70816395c23e820f01ba01ec443813d33e9221e13d94f310e6221c99d45c7a76e06643b194e104f621cc1b48457291253cc0ac803326760b0ccd68a470b8e18fc3b994da85871d8c439836908ae5224a1b94e102b20614161819d03324cea9e3c6110c2619c42609214a77f1434a3a53b7a9c2115ca1b829b08fe6a0a90ad45127ea1c12161c457286e05f40c2876329c20a6c439836929120564208921533ea0b0c99d53ad8286332299dc87304f66534a8c52e799824b2e32d8ccca42b5a5469f827e94a700c413d84e0948f115c1ed94368ec7115c1c3995308fe50da1c3c387146518060a18b50870f0e1cb688a2e870f0fac22b943707b65b4400d94e1053609fcc67807100de011403a83692832056443982ad242a104c9df876d253229dc300838725ce137453e8a5314de292c5238a5f112a1eec42b85190da21e443b195e2a533106c51c5215a596115ca1b83db084a01c403a848b11ae122431f8a69065e4a6490a86c714b118061f584572da20114b6d876d070e4f44a1b83db0036538414d827f281201bc03a815910e6574c46b848b0e9a1802973c81700e201d431f8612a597115ca1b847f08ae00fc022836928324efc3b6877f0a9e3b0a4ccc7a30e5e60c2300c70d2b521804d184745ac264cea3a0c7451332287239fc73f0e82020a8b1c811102e399a778c5bd2a913b8e2de941e9daf01b403486369da711b41db4ebd8a2a5ac275dc85927953ae63dc99989d5b01a403698a29d4f140c286857c9d4350c47039ac49d2f64249a5990e8e631cc4ce94e8d86c65b7a72bc1590d56115c9f78d3f0586652ca799a509c272164d634d1f8f460944c71414f829e384c68f8e569ccf014402a86169aa32cf459d80329a3f399c6728d510d024c7c68f4e6799ca1a1434c931f1ccd395e709814f195a339434b8bf49c336444a824e1398c2384c33881a12e2629a4b884e1388ae31826fec87306d620ba0a7c44d029d117e9f9889f002620bc2e196e50065053e0a7845e9b031afc91b445fb4ea117c6c08dfd0d2a3ab26fec45f1aa23606341867b1a75117e6c0845f1a3e19fc72b4d818ce25bb4733445f8ce25bb20a7c67108be053cb9c8dfc829f19c422f88cf1c32154c33d8e1308ce4ee4d3185030c7e612c0a7445f8342117c410882d1b013a2e21d95a3264a51920f0c43d03c13a2635582129d0f33245b08d2a9cf30154c494e718efe1db4ac14e6f8a3a150c24a85808207040c08596529acb35946a386851dad359633b86791ac9398e1b19b1488131094c5f8819081139863d388ae9cb3113497f4e5184ca55fa727c36904fa512cad894470772392e0bb98209c9328844ad8a23129a52dc3c882af06be105442182472b4e0b4c1c296af07121bac27b82932991391e20c82af087238fe3dd8a1a9c77207c4168e3588966b9a716c1b7222125c634485b912e256941fe8a1f0eb622fa713d40f1c474fd45024e078a02138a701c85f0d2e22fa700c803114d348e4308d229bf7004c44f87770a5a67a26fbc89f33da1962405c5b510be202a6e9c52901a6161a6dcc6d134d936de368878d280e531a474c8e907f50fe615883f89b471b6c36c87489b3b227cd3c4a1b9436367440196069b3b4f8c3fe8a1a9ac31e1c4534d5f90060fea24dc7130e1e126cc734b9785662e5a6a4c2a304b934fe1b782c1082126de1b4801307a210841cb4759a61626dc2dc86890eb225a2691c7b7278d345645694530fb5343e3d796fe978714ac25045c786d20564439994b35ce171a5dfc13b2f06572a5cbc7cf28b925ce0498032901b227ccd14807901a201c21c897328c92e4ec68999b31a6229a5bfcb611dc6186c75e4b7b8426026410b49a190e21f24ce6827d08c2035ccd799ad063e05349ab48518026010c020839a909f525ca48439180260e5c1c8839c8d871c4cd90870e87d70d84d86421f8d864b72009c013360a39341f54013843e21440099b0507d6050c42788110cd26c3c6474851b60a0fac0a1884f28cd212e22698c0843f087cd829b1907d5087e00988d1043d1f068b185d72595190e86f81d52325087ed8283eb02866c1cd8283eb043e187442d884f3586338a2dbc7c13439087ed8283eb0286004c4688d0f1bee16dc32183eb0cd20fac0099b05360e213c1b9883110223a9c5bf8b7b1d76692c10f8e588c876c141f5862500266c1c427986b1b3a26843219a6111a22e4a321c9a11b3a004cc359b0507d61894d8388511096213c1b988311022190c3a18b930d3e4dc4aa28265172e39bc7388859338a54acb654b978c4a2e5c5e18bbf043e3bc25cbc68310b21c64d6192e71ba610dc7114b939cc23b3c6d18ed293433674009986b360a0facd83884f06e620c43e396f3172e2e4c730821f11a23b4a2dbc3eb1a4619a46fb85b71a1e6c141f5862500266c1c427881913423a9c353964f1a2a368c75c45b78b6e004a691cdf71a1e6c141f5862500266c1c42788111a4636746a48d3f2de61f043e38d611abe368e42c9ac29b3b19a41f54d239a4634ccc358d189a47692c6914d2d894a1c94373421f8d06189438f821e9a4719a46914d1591a24eb2687c65b07d52686009884f2e7239642dbc6ad0b6d0fae4d083eb1a2a190c32f8e8c93430fac00989a111a23a1a4d0c01311a2368c6ce8d0f1342) (ReplayFast.packedGroup 6 0x9fa1a7c82b103a10d41dc83bb06e62f5428d947d1d3609143b787790db61b7c36e843326a60d4c1a797692e8e00fc14e88d90fe609fc6d183250a22024401985c7023e054c7cd81b917f535f66b6946926a611b47e4900707023d626b6c46d205d2f6640e876f10561d9c3fd88d908da5dc46d14bd5905620741228eeb0ef24cb440a851b10560e5c36c876705d6123c21a844917aa313c36c8bd91c4a4f2ca704bd98db24ca420d8a0f1f8e4d2412396ab1c412f566c98d951ae635b46be878d31bd146e74d82450faa207441586d90dbe146cb01825f04c20e7cbbe8281058e0ee41de9013200611b423c901f1f8253ec0b6895512c65f841e4451b848a1b6436f94ab10562054a0f83991dde010ca3e8e9b048a1f543b787790ece54b480987fb2006407c9c2829102e6045c9f9851b17aa2f647728ef71bae0b1c1778fc32a32024427490571e8e18ac8144dd79d36207441586d9271a36541dc82cf08923c7c6eb809127a1146e021947d105620541cc9385022e4fcc809900305220dcc40e86d91dea4e341dc847908963f04079851b0d8e1af4a0c90569deb1de43b382ef015e3bd2a96d41f105620541cc952baf8651a2a0fc81d10561b64215938d283d546e40e88150fe62242a8cc50d105620541cc817f1f8553ee14880f306813a6e12288d91d353f0e02187790ece0bbc12a81050105150e2a184b886ab1b6436f8043053e0d5412e45fd8db61b742fe84e29ea73f0c3718fe09d373a6c7a954ab853e0d4c12e4eeb86ae0d2ca048e0a9d373bac36d85c70cd23a6a9c2c6d92c164e141cf4ef5b3f6328a74dce9b0e323a8a777c8d904893bae12286d91dde1b6c77a871911b23bda5edc81d10561b6c36f83bb061a582a27ad7931f450d3e3bc876705da0d141a79408848b1b6436d8ce5048a13d477588d532823bba27acbdb103a20ac36c86df09ea0dcca5594fb2f960984bb493530776582c224940900fa04f2a7dc24519d5539e9e58d9529c310547e354ab8db61b643a1824511aa33aa27ac4f529565382a29d453045d52ae5ed882b28d22054a5597c3073152aea34882b0db21b7c40a842b1a9252aaa70c6db0db21d0c12288d51be913d627a94e1085a313aa70c4f5048a33943b787790db237d42158d9529c2400c1978dd708920c84192938d30563f641668f1ea9c32f6c40e882b102a11a4a2e83bb29575f0c1cd44f597b6091440e882b0db61b7c40a84f51bea0e641cb94ab04aa53841a1827f1c1553861228779265a38945eb901f17b651f440e882b0ece1b6c36f900305de5f247d083ed205e112413f8dd7077a4f4408b809127e552ae40a8bdb10560e5c1228ce5103a1b6436f8d9534ce09741dc829f0892400c1978dd689eb2f6c809881d10561b6436f86dd102a5f2c46a8c4f07320e5cd33825d07723fb40408281053e11e402584bb2fa2400c7e0903b20ae03cc0b684f536112f6e1228ce50db21b6c1ed83d12e921d0c7758fd917b637d4be58d7308fe407c165848920052f6e23f86db0db20f6c3a18ce51dd60f44ba48fd9048a1de4996901f2bb22f6c239848926da40bc8018fa105960fb46be53cb9dde091c6ca4bdba03e1de43b397cb05d60bc45ed8e2508de5d0c81783ed1f414ef61c096609c1711dc1dc4245848a382ca5593cb28d23d4ca7088892f86403c38a882b102a4ef47b1977d1be60e047ea54e18cd2328a9e5cce51c164f2c36c86db19be1c5c66b53cb902a207441586d919ae5384be193bd189e5da49e5839f283e407aa70c81d10560eec9c2846d189e4f2c80f54ab9146236a705cce50db21b6c1ed83d10e863bac62793cb1c1509166728245094652ac1e183db0f0e1b6436d8ce919be335c419953ea95752ac122861929c21b6436f86dd30f65ddc03f8081027a097cbb48c4ea957091441586d90dbe20549c297c32eee0e6c1cc8081292310ac12e42458c3253844158815048a0f447a993bd2f864e161e8881d0ef220ac3b386db0dbe0eecb05844908da699c9c2827e9ea71b6466b4e0b88fe407a122c6d919ae1864a7088a319ca205441d8e0b11b621d41ed93ab28d24d4c2498fc5048a104ca0194ab1ac1124e6f986691bd10916a3493530c32207441586d90db609141238fc5090611b424283b92e8e0a74a04979d0e8e0bd4287849307025f6c66644939ea63d441e680f3092551a640e882b0776582c22494689c17207441586d90dbe090cbbe974904c20e7ca01903b20265b441dc83bd139a524421a844926a64d247b48de91c1636fc1bf89fea9c3339440a871527563baaa64c46d0775524640e882b0baa3da49a9813d2ec20eecb05807d08925022a3acf510baa3fcaa34c29d28113bce36c86db1ddb01ec03c87469b4f1b6c36e8da69dd71b6c775871f0e2e3bca775c6d90db63bac7765467903a20ac189830f0771517636c86df05ba516e14f825ca8a71dbc3bc84612eda07bc19254419f825fc47d354378a9a12f29cecfb11e263e5407681672739509608f97f2a83f11b41dc5419b02e4162381c859106a1c64a968702a80f03ec19253ef9e8e40bc17f9002a7a35e7c7f653cb8836105c60c96d118cd4f26426884931714edec25933b8a1a16ba2e3c5c71991395e2878da2948f337c674871d19c9221e3e294e68b8f050c74842c3a84a53841f593b705860da40ac99ad0ec6))) (q (ReplayFast.packedGroup 6 0x32e13790330536502406580f701d63fcc1878f3684df13a413740cb81960ea47ba815f074a4084a7d803911e22474bf581bf09163ec2065c29b28120bd41d2902107523dd436c86df098a247c48e8959120e0cf47f9830f1e6e0754d7080cb1e26154c2ab95db20623f2c6d3828f20750cf614d940905ea1b6436d86df05160a4c7e5903b2fde09743a182c70faa0cf2262c3a520420ea47ba829b28121dbc3bc952b2fd63fcc19281d9037e072c145829320723ec47ca8fcb207603ecc03804320624de4b19903680bf00e43b787791232017c14d83a9074a54aca7d94091eea11c48108ff32fd60c940af811103b206fc0e5814920723ec47ca85dd01f65c74c039033206203dcb1988eb206e0a4cc3b903a88e33dd436d86dd09d209bc1aa838b207613c481884e109c615a42b585dd20723cdc0eb89fc87170aa44478e5686ab13a440e882b10461b6c40a903709de5e1c9e5426f8db21b6c81984f92f6a40dc447984284db1b6436d87d50fae40ec445874280bf3f8449f8471074e017c136903b051209bc13482332f4e3f2a137d02105f612247f9426da072408440e876f1fc21ddc41487790db21b6c445935930865f9c81985050a223fcc19090310afa183481b82fb0bbe15546d6405f874e408449f86d90db609b402f816702d63ec481b988703e6605c818802704de40ec4478511308509bec4486ff1e6e09bc07d965484db0e9c810893f00721b6436f8355098a52ac81d947d2a3209b41198fcb00865d24150825d0716553c80b94e11e6e03a407294a4a9c3014436d86dd284a3e541f68c5f0dfe40c42bc860909cd09b6b37826d04d23cdc37f82f50412037c2bc9030a9570d541d3902102ee0144025893f055252ac7e582332cde09a479b82f505f6082406c8ff3002e0244c2a8f1309d2538447554ab85521b6436f80432fde020c72b84e9206623ac07880f7294b3c4caed8ff2898b0a141448ff329ce40ea1aac17700a21b6436d807b098a0a0c14282891f963fcc81d83552a391316071807b074e4084025893f0db21b6c475947d2076610cbf7888f1f9640dc11984f92cde40cc07f8f3688e33f84025893f123200e440e882b10461b6c40a8f750782057c08897eb029217742378ff3050a54b481c847100f6038ca5594f711d63cdc81882fd098a57c2238d4a508e23cdc0de8fb0a957207441588230db6205403d80e301fe53dca5588eaa94b11c47d880f3036a23ac7ca971d2066601ca52552d8bba1b6c36e85e10bce40dcd7e9030aa570a941d2940907520c3c8108f751e6e0754bf5551980960a2447554fb809601247f083a91ee9539e36c86db11165f9aa70c0f101ca40cc79b804f26ad382e132882b103a0f0c70554aba06652962769030a9471c6481d547d89d23bd427894758bfa40c2a39c82b102a51741cc9602a8d321d436c86db2fcd516e048972aa83f0f0c132813f2c15506604880b2a7e335b416380a8a7df021c36d86dd307a619481985530ab6396c81853cba9ee40c29e0c0e701e63cba9c2c7190e2e338281ed03d036a06dc7914df39ee6045c7a84bb99be6014c3b7877908b62ee46f9c82b1be540f67b681c91e5140a602086df0dba026408c8032a00f081c0944e25989e37d6675841718cd364e6c98e2535a237d27e1cf711f061bfc7bb434f869e30627accf5920793bde77b8fb29f373e6c27e84fb20893e6eaf590569eb3413c37f8fe69def3e9437f8fc09deb13dc27e90369ddf1b6c36e84e30d3a1382775cca319d619a46664edda0621b8c7e64e9ba89a3b0a710cf131e32175477f4df3833a5a526f0d77b1e95366e3718fd49b2b13d47e0419d833206749f94d91a8ea3ff26bec6d90db6143cbd0434f98ce10646754245848a235c1a74d73ab4e51ccb554d6d8db21b7ca2d44939e2614e4819434f869e35b415482450ef21b6436d83db07a21d2472b97490a2211fc6ca932d0926364cba4847f1f8e365436c848b1f565eec76e8df3048e3642249c34f07a237d4ba482450ef21b646ca932d092535b61a78e9b1ae635f41e8847f1ada407a6bec34f1d361de46be83d108fe407c9968d929afb0d3c12287790ece0f441a9847f2e920baa6b9c34f08fe0d3c74d82450ef220ac36c901f1afa5d247ec8d732f2e103c6ca8d93279637d26c9cd93294936563bc87672781364e20d84191bc135ce74d834f2e923f6480f87790ece3c7c17882d11b2a35cc99694a29afb0f441a74d6dae9257646fa4bd99e0a3e9c1668fa297ab3dac79281bd1f09221e2888da28a3701ec03c8da28927539c712434f869e11e41a7851b103a20ac40a83bb090a0e5c9a98fc5189d0d3e28d947d1d36091440e877910561b6c36f8bd5069e0b1c2498d6d06e610cc22093f107760ee408f93532ed21fcc14e8bd904fe01d403d888733e24fcc06a950089272074415846909260ee26b6cbd50a363a6c41588151afa0e6cbe384352a5635b26bec34f058e2f54a3e8e9b048a20743b7877910562bd4219844127e20eec1dc811f27e6026424983251b36502414e93ee89271b6c36f8d92869f146c40a834f1afa306440a9175092535f66fa91751b290d3e5ea851b1d360dcc710834f1af938861b9947d048a20743bc882b0db61b7c22093f12da20eec1dc811f158a4d4c9f9976901320a7413f8dd78696221a6c9c3570696) (q (ReplayFast.packedGroup 6 0x402409594731f9660747ca81fb28ce5a2219fc0f701ea3fcc2468fb0867b032c8198939067e03dc075833d1fe63cdc7f0846b85320c3ca04433f8072032c819838b00be40240b488f100963f84003805f20121b6419f839f1f960e0451d438b89d213e42769475206d0cfe1b996608197032c7ca811300be402419f83730452598219fc0cb1f2a044c02f900902d20cfc097891312ce08a41e44089811203bc054433f81963e5402f9009045205a40958039103a20a441588230db21b6c36f86dd102a0e041bf8fcb202e010ca39825f2efa5354130839f05ca3fcc040903b058e3f8478980ef00965f5447c88ef2c7e51f4818979529e1032e02f900901963ec419f837f090a405a19fc05f025620ac40a833f1e260e2c7e5839b08d6405c80282d117fd11ae02f812b105620541c5839b067e032c7d884811f963c4c3bc87671fe60bb41668bfe8717032c7d8833f1e260e2c02f9009045205a401c86d90db61b7c235977d04c20e7c81d82c71fc2589402588eb188e1c6c622446b81963ec402f881d105638e42378f3700be20ac09588150732032c7d8847d1eea11acae2447d821211c60ba822e88d70754235902088df017c021900902d2013cb8e8099284a4fcc81c8f75021e54b4b0b812e867f032c7d8810900be04ac4158815067e0e6c9af8398871703bc2468ff2867f032c7d88109285a30f4be58339989a0a963348c428197017c80481690256032c07980ed01ce3fcc7898f3728e600fc171804f2e3a50947e290391eea54b40e095c28197017c80482290db21b7c065837307020dfc7e5901700865354130839f05ca0b1c7f08f13054a02a404293f3023e507c7ba42a591f223f44ac838a84531b6436d8281052a0a4481d8ff30fee143c3a340cb80be40240b480cb04420cfc81081b304521b6c36f82a511f2255419c846f061a382c7f0446f80be04ac415881507363f2c80481691fe611bc23899431e2511c601c82cd01525894557800d00c223aa237d7cb06ab30f43348c4c8673017c09586d90dbe51cc7f9835504c20e7c163937d1fc20ce417a82fd2a423cda1aac05f025640240b4803910561b6436f881507320f24b308965021e001c005811111e2275c7ba947d1e2640ec05482c71a910a9602f82a52011032e02f9009125e24c44ab80cb1f960e2c1b983548717017c804812b28e63fcc148816900721b6436d86df0dba5df4130839f04be40ec1638fe1010258fc19c903105fa13842b58f3686ab017c804812b01963f2ca398ff3052224bc152c96302d20f22136ca0310f1032e497896302d2603a02fc6db019609b402f8ff309163ec40b38355125e0a949ac903a86ab03cc110847320420cfe0e381c320725c7479b42a580be3fcc149848b1f6203cc0b394fb0072246c477947d08e10a0e08280ff1e263cdc23780870151017e136805f121a1b6436f82831e2600fc04995db05c63f2c80b8383090e3ec40b3812f021e04449f980511ee90a0e02f88f7067e0a0c79b808701520b1c6b683551f950a0e19f828300be0a947e584871f62059cb12835585a2246219fc0ed1b590a0e1b997491f960e0c48c426f862660ca136c26f1f62017c47b8f9504da3c4c14184871fe50a0e077846f2fa909be7ca826d1e26017c47b81672fae0cfc237826f202d09b67ca811329f6032c02f890d05063ec40b3812f06e65d247e5835504da0a2c1478ff31afa40ea1aac0cb0db61b74274805d06aa0e2c81d947d09e23dd42389031123a138448385530ad660e479b4355820a00fc81b8ef506aa13bc81d817720620aa49b14283890e3fcc14184c5067f044c02f890d025e0dcc1c197491f950a0e0c080cb020a00fc02f893502d6057c81b8f750a1a4dd45d08fe105423f2c23e901705965fa2136cf950226017c4868fb102ce04bc1b997491f960e0c80b826d04df11ec7f9426d9f62059c7ca803901e623bc482826d1e6e573c17e82ff1fc20e94810426d80723ec40b380f311de24bc7ca803f019604ac414882b0dbe1b740278091006604a40bb9779207206ec11186c1206e14349bc40cb80be24d40958039105220ac36f86dd206609bc0658fe100960cf41418ff3050a122c7d881671cae408419f82f505fa3cdc027826d1d8200fc07c80910066401c06c4ec184da122c0658fe105063fcc142804b04de00e4789846f273909b61418ff301963f8401c804b00be24d419e828509163ec40b3903304de395c810833f05fa3cdc17a826d040260cca86807b00ee154c760903726f3223431f433fa06609b4137833e9caf0a1402582fb04da0cfa262c47d202d11be36c86df058e0b34b008fca850736b42628f371cae3c4c043805f126a032c7f0833d009609bc81988f70072059c9f88fcb31420a0c477892f120a4de40e1846f20414de6063858b0445395e23d86df0db2576c7e580cb1fc2017c49a890d202e0e0cbf482c72e56024c7ca8113025e059c6d6c4871f61131602f893501963f8419e890d009e0a947e584871f62059c262803f01224fcc0879419202e369e1c1812e898b032c7f0805f126a0cf41528fcb1e26131448cc47b202d0a9602782a500be23dc36c86df00865d2412e95db06e60b1c78996252faa057c7ca94251ee9131616897e8867b40cc36c86df01ee03ac0788ff31e6e3c4ca0c95db28b6405c7e582c72fd1) (ReplayFast.packedGroup 6 0x1dbc3b38eef147a14142809037207640cc365848110ee1fec2449008832f041c7d88f37045202240038f5b0ede1ddc26081970d3a1604c888f75037a093481b86c71d0d09360bf985a832f13041268089000e3d6c35b8197206611f47ba93530bf640dc1e583d1201111f60038f5b103a20a409f861303f31434be84197820e3ec42ab86c91a3606f423e8f74820f08a404480071eb61dbc3bb86d90ece1b6c0bd8197045e50bcab28107021203ec77787491fe640cc79b8581206240ec3fd87d70aae33649c28e6a832f190404486db0dba06cc35281f703da07e40f986a109ce3cdc7ca90211eea40c40458115090a405c1f68197124a249c48d8907303e624481b98dd20650cfe0038f5b036a06f47ca833d1e6d093604482290d3e1b6c36e86a309ce40c40038f5b0d4e64447ba86d9118240841268fb1037e0cfc2778d551a9e34e441a861f10b6264c4688d5a89df1b6c04482290d3e1a9c35186dd09ce40c44609021000e3d6cc888f75049a3ec40df833f0db213bc69b87190b5240ea277c6db0dba139c818833f000e3d6cc888f750db2178c26390371a3a05fc31e87190a2240ea19fcd5d1a7a131c690424d81122304114869f000e3d6c3539911050508a604480071eb608a4277824d1f6205ec084822f311a122cbb5424d89f208a4126833f1992231c0f5433f8452093436c86db0cbe1b1c81b871b118e23344448cd519ba0cfc671471b845213e412686d90db6124c66d8cd311924e143a1903a8bb305ec0fc94d689df08a446584ee89f308a436c86db10ea13e42d4c8d10e8513e6114903b11a213e2277c24d0eee1d9c2a384ee89f321d4bb344818db21b6c76c4229845221d427c86db0db212022acc11727e513e627c824d11ae1ddc3b384ef0fe6151a27cc229049a1b6436d903b11ae3b7c32f8cd50e323372277d49b1c811316bec89888927124c6644229845223646648229049a235c249c65f19cd08a636c86db045212063a19767207508a61228089103a20ac46a84811de65d0444582291f6211e4c4683ba8903093436c86db20765f0432f8cd519ba1c5c6714229811219c436d8889111640dc8048171045240cc27c80f50d96296c52b949d198a541c9fa945088fb001cbe18f5a845305c4ba08ef32eae02240038f5b00821b6436d850f26ca4d5c11485af0e8e40c47f9856f054601342778f372f6e03a49d4446f86e64d4a1e5c6d90db621d443b903b07171fcc3a1433f8e2e40ea141c81d1056561a126d5530ece5f2c2a08c0b0db232dc36f8c4104c2091c7e542198ece2054063c485115d02263bb88290ece40e432880891f2a1914063854f196a31bc35c86bd092619ac81b8fb1021258d446b8cbe818f40e40448f950c8a1ddc4148651000e3d6c020881d0ece1b6c36f86dd018e013c048985d0066151c08b8f752a5a329430b85012f29031e0448f95000e3d6c40e876f0eee20a479b82190aa6160c2c3810504921774be18f75018e1844a22817f045e3ec210cc0071eb65f0c0448f9520723cdc0e886450eee20a4328881d0db61b747ba952d018e350c69986bb0c22185c819850d09c1031e044821908f20842044c7771052194481c80071eb620743b78119067a022478997430126014402a94d31cce06bc7ba8587284654b4a4b8b6a8113001c7ad833d014a02243bb87670a9e3cdc81c876f2066160c24986bb0ab238a2044c0071eb60cf479b80e520720224084810b1f623fcc0e286bd27de240c48088f712560a0c111816d201102260038f5b049a05fc9b983730a1a1ddc3b380a50a9e0cf479b80e5010e40e4020876f0b6216a42a9858700aa17f47ba81d7018e2414480896312560cfc7d8848b06b24024044816330323f8219fc6bd02c2088a126d039000e3d6c40e8829206e093435c97c30c22329a19ec04f205109362ee85df2062092636d86dd1c0d032e07d822e80bf5f0c7ba400780be001a044c81d1056022471c956481131dbc3bc940901121124a034089903a20aca2981750bb1017e02f900902560a441468ff328e63f2a003c0cb2066017c8048169000e3dd408882491e260934097808901ee2f6c7f9424d80be402436c86df06e60e041bf8fcb202e0b941304249800e3dd408880cb2066017c80481690db203c4044812f06e60e04bc88fca81130444024903300be40240b480390db61b744858911122e23c427484ed206262142714007819640cc02f900902d204ac01c882b0db62054028838b067a2594488833f000e3cdc02388eb126a02247e5839b070260740978f95021e003c124824d06763c4c1668ff3188e0f2ca3494a286771b7c36e803f12e502260659033067e00e41c5805f201205a40038f37008e23ac47b833d12220144095876f0ef21b643b386df0dba010ca398ff301120dcc097810f0016044c0198f9501263c4c05482c71a924e3481d87fb1fc20c8c3eb82fd185d022602f812b28e63fcc023900902d200e436c86df073e5df41308fe120760b1c19d4007819640cc19f833d12220e2c028805f201205a401c86d90dbe11bc7f980071f96010ca128f95022604bc1b9837f073e5df413090171fc240ec16382e52a323c4c47b8088800f0cf4488846f1fe6032c819833f0716014402f900902d200e41c0981d025e3e54003800f284a23ac01f89351e260b34124446f80be)))) (q (q (ReplayFast.packedGroup 6 0x1b6c7c18283294e1774a2448cdb162001a317c0f301da3c2a2cbc16f02da403a111c0470096001c36d81b70a72088c17a892b12622404afa85532746165c478803b1fa262447e6459785025024a614539836e670cae7440d81ea5fd218dc76f0eee5e9406c820d0af90a0e7d0904f1f0602accc8411d903a20ac36d86df04fe0c6c1dd40aba0ae5fdc821404b800e012c08e80aa82d70a44b30411db16203ec11781f503de0a0a055c0ad009602ac003811d1e4220ac3b3881502d6122c79884851e6622bc1cc837f189a310c32f8c4082d705ac3bb8829081a233208ecf4731b23d0427e84791e6a05acc6c8f4102f620743bb88290db21d9c36e9777097a182c09b97c331b604742838f39004e043c79186131e4a3cf42a685e31312072c36297cb136211be6d58cb082d71b6436e807b11f902b61e58006809702ac00386d90dba3ca4c3d84f91f8202b47d1828f0076013c0228fb509f605acc6c8fbb00963e9ca20892501ee14e449b98731eda045c9f9809117b20ea47d2846f2bb914e607b89a331b23eec36285970a5e14e4c2e8f04809705ac7da804f008a1b7c36e804b01e23c140488033022e12245ed404b815a11ac0b58fa500963f047da84fb1f460a3c01d862f11da25147d28fc1051e1b643058ef72bd118bec6c8fbb02ca5f0c7b6416b9f823ed427d8f4b0c5e3c140788957120605a40b58fa935be3eea481c0ad1f4611ac7d2823300963f04147803b008a1b6436e88eb11ee25647c2890330d925662358fa501fa013c36f86dd013250940198f6d021e59924abc62f015a1dbc3bc876728821fec5ec82ed1825240e29784bc8c5f3d2c317816b12ad18be02786dd0dbe01140488033021e3d2c7da8fc1015a3e8c36c862f01ee3e9c2358fa50466256417a8973025e242c49e9659120525ce244974692c711ac40e882b07812566235804f0dba1b7c0228091006603e440e882910565e9406c8959025260cc1e049598ede1ddc36d820902aa6722317d85d1f8202b47d1828f00763ed427d895911e226d447789a30a5e63647a584fb0db21b6c7dd86c50ba6165c749862e92b31b64026890292af63647dd49259f523f0440e88150c3221dc4488956815b3f044928fa9052a13e47da84fb103a1b6436f86dd102a63647dd889102e221dc4ab95db1ada3c1416384bd0c1603c42978fb3009a02b24abc76f0ece51043fd8ce0924b13e436c86df05425ea412e98d91f763d2c7e0876f0eee1b643b386df1192174c2a6975f2bb65bda48cc2a9272523f625c87770ece0424b8d44ed905220ac0f781e9025102ae00380ab09da001cbbb85070db6154c9d186dd0db261ec48c98d911f9246e3c2993e91fb207440a88fd138e5d9a48cd04f0aae410a484c5530d023972483c5530d02525247fcf150ab63c6a276c6db0aa64e8c7d9855709d902ae05588fe9207182c7d948ff800e13e400386d90dba61ec05d876f0eee240c2c090430db21b6c6448c870e2e1c6464588d9191923ee47d80a8815702ec003876f0eee1b6436d84c1015613b41e584f90b02413c6448c870e2e23f4645459582be5f92063c6d90db6031a276c4f91f69031e3fb94b08157130427680070b2a02ac3bb84c10ede02ec2c48581000e1b643b386dd018e153425c8c690a1214e478c86c51909031e3bb84c10ede02ec2c48581105223fc32b8c83190a1d9c40a865f018e323a47fc77709821dbc05d85812ce25f2c6478c7f0cd23212055c7770ede02ec2c485811f0a02ac524974331b23d2c7dd85d318fd02ae07585890eee1b643b386dd0a9a3c1425c80870a7202ac28488ff1f76269436285928b2b20a43bb81890cae13043b780bb0b12160464185950cb61ddc260876f017616242c08c7e8b2b20a43bb81890cae022c260876f017616242c084ed01d61b6436d86dd120e14bc29c84b900f6142c48c983b121226942ca8c830cca321c6448c8f0e2e5f2c05c8f1e923320a429787770312195c48c86d90dba12e403d81890ef220ac641818d18a6104464797cb017211e478249198cca320a483c8290eee062432b84c10ede02ec2c4858109da03ac3bc882b0b26267c48098913002241c209840f18a606346414907920e12142368fac920f3eac23c901492071b6430548fd8ede1d9cc5648cdb16208ba464c6d90dba12f22a1c6d90dba141c2a148c788720912445d48f29291786ba2888b0bbe17847bb488ba07e179c7bf471b82ea56ba2d4c051023e0cea27cc5072eed13be0c1822e89030404117447d91121d0a1e5c6d90dba61ea19fd77700fe04da114c1e7045d07e6b0a80a8832f2074414805100aa184a083ce851dc23a6432d8ece8113013cac0405f8a1a18da003c107045202240038f5b0eee20a436d8657067a3cdc02381971f62039c02f86c7206e28f4c288889111a40c47ba903b2012058419f84f1052a07e4ba1805314ce1bfc7f041f99e2600dca21405f832e3ec40038f5b045220a43bb8657067a3cdc02086df0dba29749a58bef037a017a0cbc0071eb608a43bb811c820f065c66481071f6207e4364903283f3041c7d88197199207e4363903683f3001c0fc8f5a832f041c7d88197045202243508635206e2d8481b80071eb601043bb88290dbe1b7432b86c716a64d2a0cbc3cb206208a40cb804f000e3d6c814944c8797041c7d882290112) (q (ReplayFast.packedGroup 6 0x124404b83cb1e8e1b8c02e80e30db21b6c0c98f412f0e178c2648eb316e6262c37f89811e5a12b414c85d517b6020c0be8f208327039c003809700b6038c0c78f2d306a1bfc4c789452bd1063e02980b2828b016402e82248263001c04b83cb01ce00047a386df0db2576c79586e301c60924280808f0ad23d0c02a80070db24c7c09885a90bfa3c947a086450ba23a0a098c03f103a20a430880b3835a2f6a000c001011b15ac04740018ece025c00082e3102a22bc003804f2e8620a43bb971d0ca216a40c4803f01224fcc087846b07961b7c36c95db01ce016440e86db0c2e02342a980b302623d247b28f4d1e9e3d7437186ff0bce3aca098c05900ba001c36c85d70262242c48883e7130605147418e950cca12ba0a2c00709463b74c1a8f5281673e0c7ec838b1ed2407c82181c10bce0e0cae1408d903a16a404b882b012211aca27820107810006027803f01224fcc04b846b07961b7c36c95db00ae038c41580b30002513c06e82f5061602340478153021e001c3bb88290db63dac7b78f711eee3f0c11984912cb2317c32b818f127d023e36d86dd1cb5023604b809101c6000406e82f50166013c01f93f3021e11ac1e586df0db2576c02c805b1f063fb47ec82831ed211f4097890b127a6262000c0b3009e00fc04893f3021e025c23583cb0dbe1b64aed805700b2017402d80e3000e00f440e876f0d9e154c2b7856b028a10fc8218f831fda3e847ec8efb09220a0c27c81bb04663da4462902f048a22cc45a847d025e242c48883e71246237449c84c9011e023400098090bca1a244e886e503260fc447a447d9ed21b7c36c95db1fb20e0cbb4847b203d10fe36f80970db2576c1e58091009e00fc9f9810f0166154c2b7856b028a038c23e81bb087d11f62358007103a1dbc3bc882b0db63e2c7c48f6b1f2e60d411984f90dfe263c46284111f22317c4a282450872596221fc6df012e1b64aed83cb0122013c01f93f3021e02cc2a9856f0ad605144158815103a20a46fb846b00b6038c00384a30ede11f427c88c5087e091406c82f50a863d4c76e98350dfe583a2a1c6d91a8a19dc6a644f9840e0c4c06c447d800e1b6436d8f6f1f861b8c3228ec6887f0244027803f27e615bc10d81530425063e003803d0db21b6c11986e311be063c76341459056205440e88291bee025c235805701c6001c01e87790db21b6c7f58fd71f3a3e0482090590466051424886e30dfe60d46aa8ec71316081c46f8411031e38721e5c50f018d05160d981b901b20c4c81540b3816606cc0da81c12c1a15bc7ce40b3812e0244027803f27e6043c235805900ba038c00380b301ba154c2b7856b028a3fac7f184910bce08961e58146828b043c02c8145012e017448e891712fa24ac21f90410d7a089221fc13f000e124426498350bce178482c850d018d02ce36f80970db2576c048804f007e4fcc235805b05ea10fc48f80b3128a3e2cc4c8f88887f043c02c81448167025c18982f5012202cc23586df0db2576c02d891f12f2251423e843f1f9262647ef447d9fba62647e3443f87da10fa1f9c94302890f2e48e897d0991025e07993c10c5e03d47fb83cb08fa013c01f809127e6043c02c800707e6175c7a897431f1a025c2a9856f0ad63ffc7fa86bd0c8a179c34d8146812f03cc07a8ff7000e0fcc2e88ffd0a1a175c7a8817f0c5e4f04027974301c60f2c23e803f01224fcc087876f0ef21b6c36e960d01ba138427c8fff041a16bc31f83210e7e21d404b900330ce3fba27ccff510521ddc32b8f8d027e207433886bd0c8a179c30b8ea487e703cc31793c101ea3fdc1e583f308fb06cc0e0960d0ade3ffa1f9c3cb009e00fc04893f3021e3be43bb88290ef220ac36d8be908fa3ffcb8e820d0ade3e342088ff1193660ac63f8c552f961edc1f983ed09f2195c64a44f999421b6464c86471b6d11f635e82251256245cbc785dd0bce09247fa43cb809e00fc04893f3103a20a441588151ee616a4bbc8f8d1bee3ffc0dd83cb0c8a054c69443cb809e00fc04893f31be6175c00342238db21b6c111438b9f423d1cb8e9058867f1b6436d838a84471fcc23e404b89e223c2003c00731b2001c27c804a815b1b6436d8da32a361d1a04bc76f0ef21b6c36f829b04fe4dd41d2810b2a6d012e00386d90dba1d9c0258777286d012e025800710561b6436f88150a86025c07a80f3081a41147fb80912bb602cc7e89019079602b47b0839d0ba60e0c61e40ad8a8660acbe5846b0eee20a436c86db067a195c3058f59020d025e02580070a865dfc36c86db015a3e6c11188c90a5e5ddc305806d067e415c82790431ed2174c64d85970156131c2d485931f42268c48780968b2f174c31689b3021e0cec7d0433f800e20a4bbb804b0a8602b4bbf8777067e195c36c86db2aa63b7c66488d32f81156664c947919a914e66498c9b098e31fa19fd77f00f650b43b78767067e0e361a987fa867f1b6436d97c084472334b1188cd027a088c3b3838d102a22bc41487770cae554a141c0510ab1088e0038543015a3e6c025977f008a207436c86db0dbe1b7440a88910b2e23b419f82832ece014408b8fa1006602447a3853904460bd4aed90032e9a4f4219fc0070a861dbc41586d90ece1b7c40a87fb2bb60e5c0598027067d23b6466813c85075eacbb3804b000e) (ReplayFast.packedGroup 6 0x5ec1174149812e3c5436d86dd02923c6c0c8824902e6139a0c8c0971e2a052478d8a3d00023c1436d86dd285e1384bc381738af23c5c0758efc8293025c78a80011e0a038c40e88290ce2052427786108293207441588230db62054a1794f6812f3c04003881d1052130424880971dfe04440b986710bce185c0c8819302923bf40eb855b028905262f380070922016402e80e32a02154c2648991124205220c9c1910bce19c40038491103a20a441588151e0637dc0e681451a6a19d469941918bce19c4003849109820004782881d0ede20a441588150366051447f8efd03ea07a40c7c8c51bee241c122417380023c1478d81731dfa07dc0c78f1701ee3c2c0c8818117b506460008f0501c608ba0c7cf1b00023c140b98efd03ee025c02c80e3031e14bc2778f011dfe044400384a31c42591a0c7c1f7285e4af20b9c0971dfe001c2488f0100023c1402e80eb01d23c5c78583cb1e3e05cc3718f07090e51ca0b9c0070bae12b44c389152c51025e78080011e0a05ec04b85dd0bc63c640b98efd01d6017c78b417380023c140b98f1701ee05f62468f0a812f025c78b80f71e1600042468f04812f000478280971dfa03a47858155890e2f6a04bc0011e0a001c24884c11e02038c40e88291056205419e8f03022a025c0a2855302aa3c6c30b8df7000e128c3bb87670a9e61243228f190ba239ca0aac17b026307dc1174097867a3c0c0e581cd1e22176478d400180ba001c07680e7012e0004bd98efd079611ac78f8f09011a3c5424886ff02623c040be8f03022a06d40aa8173099a1614bc74173811a3c542ee85e31e321434b3b4155800203b40988f0100ba5ecc0738efd012e11ac78483cb1e3e023478a86ff02fa3c0c0da8155000e124402780e31dfe05cc2f18f190a1a02ca0bec007011a3c54248833d2e3a3bfc78d81c10bce05cec4089fc826303b400080972f660f2c78f80e71dfa11ac784808d1e2a1bfc0aa804f284a04c20aac0070db21b6c021817d175904c600080ed012e039c77e846b1e125ecc1e58f1f011a3c5437f804f000e2074414877910561b6436d8f03026201040b981551e1e103c62f83ed1e220c4c1038aa93152183478d93bf03760a7c6aa817d8dc63c1a0aac13100820a0c00080ed012e039c77e846b1e125ecc1e58f1f011a3c5437f800728ba3c1c37184691e0620743b7877910561b6436d8f11082206e462f8d550412034446288c71b9504c607680011e06025c0738efd08d63c24bd983cb1e3e023478a86ff009e038c00386d90db604c4a2e8f070dc605545d684f927e63c440dc81531aa9055600080ed012e039c77e846b1e123c1c11980072f660f2c78f86e31dfe044c0468f150dfe124402b805d007a1b6436d808502aa3c440dc801511c235544c88927041260d426681910d0e3c6a0aac00707963c7c78386e31dfe20ac36c88150626081cc5483a71e363c341cd81bb0702340a098cf0308d63c241e58f1f0ef220ac40a8f0f081e04c40aa8f110626081cc5483a71e3651cc1cb8fc503762f820aac6db07da06e462f8be30dfe034c0478f14826311ac78483cb1e3e013c36d84f91e220fb40dc8a3f18be2f8c9f986ff02aa092478a4001812e03d402c80e3000e128c3bc882b0db21b6c36f8815007e576c000840d28323f44027809108d640649f98fe7021e04c4371904f031e08947cc840f03260a0c27c817d073a3d84812891307060fb40dc8967273e3404c0c8209201a590482942258dbe1b64aed8fd12e863d84bf482c72d8d064e07a8001012e001c36f86d92bb63f4409886e3209e1034235804f007e02449f980e3103a20a4415812907820a9c048803f103a20a436d86dd0626036418d820d30f24d8c0bf8610831f03d400086df012e1b64aed8fd1081a11ac7f38233009e00fc04893f3021e506402c805b01c624cc49c891102fa595c7bc417da03200fc0c7413181ea1b7c04b86d92bb600047e8840d08d63f9c119804f007e02449f9810f2832406402c8131126624e4488817d1ef2063e1418da71ec105f602c805b01c6595a098c23300b6092c163972a80031b7c04b86d92bb6039c003881d0db620541e580011e8e3cac37181311e7205f40c78f41044a014c1868f35061616a41d48f2511223cc40c981b910ee39b46ab84c702b23ad2185cf351e823ce410d8007103a20a436c8f230c26178cbc681bf1e4234dcba1820e844b039c000818f02623ce4003809707963d1c36f86d92bb63cac3718f2d0dfe12240c9cf411e8e207436c86db102a224479888771dcd063e073800102623ce4003809707963d1c36f86d92bb63cac371803f01c61b6c2868193031e3cb437f8baf0165064e286817d000e039c00081311e72124404b83cb1e8e1b7c36c95db1e5600fc071805102f2020c14c8f2d0dfe064c4c299e10a5e5d3a0c9c23300b6604a0bec0e7000204c404b86df0db2576c795803f0ede1ddc2c3817d307e00fc00086df012e1b64aed80e71e5604c40be85a90aa63ce400383cb1e8e1b8c3bc882b0db6064c1d4847b1e5a3ccc20798350dfe262c62f893530121054c2c419381ce00047a08007012e0f2c7a386df0db2576c79586e3103a20544488f3110ee334a0bec55301ce3ce4003809707963d1c371881d10521b64791817d0a1a3d0430985e3195105f60738f23000e))) (q (ReplayFast.packedGroup 6 0x215c02c8c570116314c45b94510f76317ca158c1c811b316c02d8c67011e318c42b808c812f316c02d8c67011e318c42b87af0166317c38e809700b6319c62d805918ae022c62980c78cee4c7c62c40b380b2315c0458c5300b6319c62d8817016619c433b868518b22f8c2938307265502ce02c8c570116314cad4871500b6319c3d78c5b011e318c42b8097916e023651089c32932315202ccc5b00b2186c62a405980b6319c62d867d00b231840478c630182023462e405998b6025c02d8c6710be316c33e883100b2317c063945080b3023462e8059016602f646b8c648167316c02d8c670cfa197c0598c5880b3316c02d8c6710be19f44188819142a283c4e1930b116e22ec3dd843500b102ce0458c530a4e1e343e1805b18ce316c0098c371062205c40a8813265219ac6008c510f3a0d4cb3498250b3630745f196d729a25672046c08d18b5022e62d808b18ae023c631861f0166038c63080bd18bd02ce62d805b18ce1a040478c630116315c30f80c1016502f6418808f18c6016c633808b18ae217c62d861f0d023ae451089c310f21c5443e963b183a0f0c4d6881910221efca5d870d04ca13043b085ef17c604fc22583ba8117316c04b808b01c6317c62d805b18ce1a0441888191022215c75c8a21138621f443c83c30e2a58eccc08c1d17c602f463080c127923172071cc5b00b6319c340883110ba023c6318eb9018f28844e188790e3202ce62e808d909a0232047c08f18b5022e62d808b012f318c047c847011b31943348c5481172d8462a40898702459a02ecc590cb6315202dcc5518b619a44658c6480b3645460e400f8002003c7b6881d1056005624588c2801f0054007881d1056230a02bc1eb19690056245800f801e0004414882b0db21b7c04b8f85022a04c400080971f0a045404788a3001e016402e805b01c6001c3bb8829105600540108027025202d4297865700ae3e9c0748f29011a3ecc248808b1f46022428780b31f4a08cc48c8fa92cae257c4bf83cd363212a2044c001000e128c6ca80888167143c14e93930239022e046881d10565ea4045856f2c1a08341dd408b9f6620744148fbd0c2e179cc52408990521ddc32b88a30db2156202bc8290eee195c00384a30db21b7caed83cb1b2a156200ac0011f0a003c01f80e30db21b7c0448f2901d2022c7d395db07963e8c02b801500aa092428080b3028d015e36f86d92bb6001c25183cb1b2a3e14044903d0db60c341078bf0802b001c0008fb309223f0402b805b007a3e9477b8233002a237c4c8893f306a02fc1354097801e000400384a30db21b6c36f80971f6a031c19d808900a6015479480e91f4e576c1e58d951dee2eba063c001012e3ed400786d90dbe04640a28f2901d23e9caed80c6828b001c000800f012e3ed408c8f4b0bae043c071961b0a5e016404696471f65031e0038f4b0bae128c36c83cb1b2a326204bc00101c6031a047c00101c6023c04b8fb5018f03ac07b8f291f4e09bc4b14097801e038c047942d2f960004003809702323d2c2eb8ca0812f000436d833b011201b40298055178a3ca477b80e9018e3e9a047c00f0002001c25186d90ece1b7c40a81450292022479480e91f4e576c1e58d95011e120c457408f87963e1481e86d91ab2025c1088569011d05260a28001001e038c00384a310521de44158767004e04a44c497cb02aa05f4ae8850d02923654063856282fb001c7dd81470ba2092473e85e31f650556000802701c62624be580072f7a62547dd85d11941052636c8cd4828b00047c28115001e20a441586d90dbe04c67da80eb01ee3ca47d38091011260acaed8129058e04c40008fa308d63e94119805900b6038c1b995dd2cae24ca098d76117b5025e7c2903d0db21b6c36f8d591dd2083c1868ef6811300fc36f86dd0111003e04b80ef026205240a38249001e3fd47b980ef1ffa178c003849101ca3cbc0008fa701c620743b78829105620540aa833d02f63e341178115036607dc0fa8145031e3ffa0aac0ef000e128c6c88c92801f2f6c04b80e50002003c23584871e51003e5ed8149079604c40a382490002016402e805b000e05542438fbb1f4a3bdc7d984910bc61334c41898f001e604a0aacbdb0002121c7b64147903a20a40a386128293025c07780f100023ed40aa8ff68263025c09880f100023ed4077848d1fed04c604b80ef01ca038c286814902fa3cbc04681910b5e23640c1881d105259140988616832305f404b80ef01ca3cbc04681490306143440e88290ade185c31b417d82aa0526286809701de039400080e31e523e9c0a4856f0ff216ba0a4c08d00020f2c2358ef71f823ecc0278f6d0a1a038c00384a3103a20a436c86db1f7a185c2f38eb316ea13d40d6829f28e605fc9df413d8eee1d9c2a74097812e3c540008f05029204f451e81f71dfa03ac78b8249028f1404bc3413d8292025c78a80011e0a207441486db0dba0644308813d0a0613840a38efd01d205f20a3c05500023c1436f86dd09da034c06b803300e6051a0c8c81d0ede1ddc41588230db61b7440a824909ce53dc2c194310102051ea0497b8827b0004782817b029206cc04b8f1500aa3c0402c881d10521774308850331b618fc7818115028e247c4b3887500023c140bd804100b2016c071813d07ca0dcc1e78f0c82e7) (q (ReplayFast.packedGroup 6 0x836525820d04d709ac4658bcc84d719a45d44249898e4eea106c8d10292292c038806f007e0114039807504922c0ccbd846310da18fc3008b6104d604545e4866b163608343d092b5341a4d9440c854b288e15ca135c899106e0104022807300ea1d345d8963b0da22eec42c8719293245e497a91ff25ca280c2e783f113ed092652581431496007403980750cd209243a5874d022a689c32d8b948493292c334807100ea18fc3128041008a092438f91790bae4bd2125c2d11559092644e806f007e010c02280752c7609243c187890f161be458b8abd176a5f2cb3485af0aa10926465807300ea2f045da88592dde08342c88b1e84672c0408a8b06840f216438e94988293052453e41f9ac9e21a4d4041eb80de005c3519b3901b506b635180da82931174cbd944b32a60da4436847f077601c400c8017304207fcd2681a881c7021c07281f935c1022e338997b01c6020c0a48b650292038c041808b169619f45a8408b811606b406b80e3010619c4c2a9857268a4c7c12541ad8292038c04181eb2c6219c40718083003a022c230823302b206b4021804527721384cd68207049108ce0f5814901c6020c5928693169507ae0a480e3010619c4cbd8b648293022c23080e301060074338997b0292056411981ad0c7e081c27093b903d62d1c5d58675173507ae0f58b870d022cb2125c763035d092640c947f2c761dac3bf86fb32760d2c3a64233829219c404580d7268a038c041876330aa615c119947f035d08ce29381ae844b2bd4575867715d1083602180450f420832103d63b04fa223c1db41eb8cee1a3459841ad90e6056430885bf105a66b20a4c0e3010600fc022867132f6052452781ad040e687c0f58b470cf62eaa0f5c03f008a687c0f54207964219f458941ad81c6020c0458149035a293c230801d0ce265ec1128b21162e1a243498b1116126bbc06b84e32c7609f438a874d31ae0c7ca5a82ab05660af41958ae11566081c57b422581c6020c0d68a4f003a19c4cbd822531d2137c3a382330492092c3498b390e2e2cea125cbcb0e2e2f1a124c041008a07ac5a38bc7098e45cc2eb92ec84672edc3498b34844b022c23080e301060074338851d1d4209f473898d684132b1433e8aba840f569c20a894a835b0524045846101c6020c02180450ce265ec08a81ad17062c3c5be87a1341a1be4b2888490e2a2b9c5bc820716ea1d2c3da94c5364e4ca455b4207822a1e84d0688490086011437c872d11b506b607180830292022c33881ad0cfa1a4c10391332759081e00e8043008a4eb442486fb0ed61e847508b08835b00fc02180450ce265ec59087a1341a1be440b884917a606b43a59a1f040e55245cd41ad9032118495a9b1d2b6213042f641498116038c041801d0ce214bc0a48209035a149ccd78ea12c761cb42d841ad822a06b43368b7c835b19c4cbd8a7d022a1a4c0d64207840e1a243438b46840f081c5c1420984120454338997b044a2f5c3318b9a844b0454344866d17290836d0686f910921d2a0a4c0e3010619c4cbd8a7d0292082433e8689170d08263308b68840f1a3459441498ce265ec07180830116052453e8895003a138cd77820716522dc45ba8515094e1e3c10494c5156e0834cd089cd0cde4c645bc94b515cd083615582af33ae2bf2104cb7516e22ca429780450b561d1c5bb858d365d081e338997b01c6020c53e81eb8d2619f459841498a5e118400e86712c761f2c95a827d31d215d406b9431063e1fdcb26408b81c6020c338997b0116052455381eb263e2a4433e8a9883d72a243408a98835b19b45a1419390e6004c1b0880c8293038c041808b0ce265ec0a481930d2e1a1498f8b6c832719c4cbd8149175619fc98f8b82831f0d0ccbe414982921a643428b3082932d1c3418baa811719c4cbd80e30106615cc2a808b02922a9c33b8a98829319c4cbd80e30106615cc2a808b0d2219e45d54115909a6b2a045c67132f62e6c54a86970d322da4596808b031e2a5421d811503220524574419186c20f444284149957250ac5c689d32d5504562178114811765ec5cd942b171a1ed442e8a95008a2e540c88b91106605f457f843b01160554a078ab915d228841b088512aba05220c8cb9532f62e6ca158b8d0f6a217454a94b515d22d344228155031f2bfc0bec1a92895055621d835f082e666a0a4c9c31c562e2a0a2c01306c2694a08ac2b30f4e5f72071c67132f6013c02a811501c62d249a685270a3a2e74591866116cd038e338997b022a014c027805101c60514553413180a60144416881f078104a6029804f0efe1dcc194411580a6013c0288671022a04a4098814588c20c7c1db8487042d04c60988a930d262a2a098c6970d322caa094c05500a6014433888730c2e20b42de83c108c2047608e86910d322cba08eca8b0d1a2a5a08ac05500a6013c33887d1269a149cb43832908c2045454b86771535045634886851711038e02a80510ce21a3c34a8b9d1dc62e12063c0fd34d102f614e85050e121d1a059c08109a609fa04bc19906e25a52047c037008e5e62046d5d10026614a045c7951a61016e9d68c9680b3316c02d8c670116314c02c8c57018e025c63080bd0116314c04b8c610f86316c0098c37011e287c04688e50e2a4ca43358c0118a21e742cd838c811f016c633808f18c6) (ReplayFast.packedGroup 6 0x27143d099130df1150e418883d107611ac5aa4423807e010c15b84232e4114ce521866d1495132621c855a8953217c2ac414f8aea053c3c985430116010c02284c90322158c29986f50f321be42548ae516b62b4455a86fb0e2a2d5c20d932910ae1eec314953a8a67150c0458ad10992150c55a81910a862d54038806f00e601d494c82ad0f76053c44a807100de01cc03a94c71b6e285ca5b85930a664c6451c4593a98e285c4a6814f055a1e4c2a182d7048e2b92276d47b299d13260c8879d029e1e4c2a184ed0b0a158c26483e9299a57b2264c543007e010c2644585811628ca276c54309d9089642f867d2dfd053e2a1814f032215d45858ab5044a13b6045803f00862b4421c84c993ea2bea112c225011613b43c68ae515a22d542548b57281e287c99184c92da22bea276cae5007e010c41f858509da287c47288a7082665fcaea4585811621745688b5116ae637c32f86db0f7e2becc838b4c8af31efc39845758a862d622b9c2b72fb9156e1588e3e829f06440a744af8832286a0a7c55b0ae61e542a1808b0aea2b642578aef19c21eeca658a0f0836215cba98b032616254c0a78a9f171e1d8c4b48b768aeb15cc045803f008a2b949948a0f26162d6c5688b0b10ae532c4a99a1f15f62a34592876327d62d2a2b9c833107e2bc22b1c83f15c9156e2a188d916b1156633e88b68a8729a446c84ee89f32bdcb688ab289eb39c499644ef8cd24eb2276c08b007e0114d1d93e315961ee4d0f8acc899310e4acf44af81162b6402194cb26522c0c4db8aee8953010c0229ac8844b1e6c3ce8ab281170894045866914b1129e9a4930b0d0a10ecafc4225844a29da243c159076d11f651189c5356911ee5618115157911ae02180450f421bea234c03f008a2acc55f85510b126ad20c7c7af0fb5023e15e84553275022e112818f296a01cc038806f00ea022c0478ae516be11a455a9329142e283ca5b930b28a22d5c899963b31e22d52234c22516be11ac0c794b515ca20fc039807100de01d4045808f056653145ac87af0f0e229cb7f8a17141e21744e2930b16ae11a445e446b831e52d45728413082e654c57d422591aa063a0f5c0490b29063e0c781eb011e01c4037807300ea022c23e8a17141e52dc985945108d62d5a0c7c1eb011e089423d883300e201bc01f804500e601d4045847d0e4e283c98583c51d72063c38a963b17762ce4d0f866d1631063e047822508f6215c23e8a151386285ca5b81eb1066063cd1699aa861734b44e182af10ae22541af824729c6189c2e496af35e507ae047807100de01cc03a808b08fa283c985945100e601c40378075011611ec047822508fa283c98583c5142a270c4198857061607ac38a8879090e67cc5b08b56890f11ec047807300e201bc03a808b08fa283c98583c503d61c5475c8a1513862d545d68b35278a50ac5b8447d844a063c3ca847b1066229c2099953028a10fa185c07300e201bc03a808b011e11ec42b8895078a22dc45d8eb903d62d645dd8757086a2cec38a887104fa1034a15937116062ddcd508aee83d7010c022963b17762eb43cc86f8831f11ec112808f00e201bc039807503d62ad4a62818f16b2104c3d7878701165d4a0f5c1eb061628ba0f5c22503d6104c0c78ab1028a51ea0f5c08f044a11ec419885700e201bc0398075011611f40f587af0f0e5bfa0f5c03f0086121c15994c5068607ac58d4487844a198c01f804515662ae455f8521300511f6336822488f7089401f804316b611ec56082b306860bb43d4866d163911ee038806f00e601d404582250f2a2d6c41e808f112a00fc022844908f6229c50b8a0f296e27149859451177a58ec13e88710e2a4dc457895a7176667cc67087af35d650fca2b87d916f22014155876d0efe1624a1589df0a962cfc28a8b1c88f7104c20d814515e111a621a9456844b29dc08a846914be023c458848708fa11ec338814515c251c4112447b94de121c23e84a7011e2d84060814508f5129e5858ae5002662fa23eca4b14de023c038806f00e601d423e448794de023c038806f00e601d42168a4b147211f60459b0311ae29a223dc8d715dd11a62348a4a88d71124b1d827d10e269bc38a9371156a569c57244698cce4eb221fd329114e106456f440d857a512c1b4942b04fa21c4c6b934687e319dc1e243e78d023ae21e6c6810f725bfa1c6c71d17590e2e5c7871f171505260a4854e86771b44a43431b859e4962189c61f10b621f2186c7830f1a1e1cd068bb08617108c0c7430783a207248ca4283a1c2073485a426ba40a0e0c911420da3aa56f48c7408f811e233c53e41eb8f520bb20a4c51d0b5d023e53e8149041a023ccbd81eb164a2d6c038806f007e011403a826b0d3e193c31f8b511696601430f85511616162c84e853d25dd09ae33881eb164a2d6c0c48019002e007403a81b1169a119c28c8b4b09be2d4442d85b90c3e19244dd89ad0bd2131c95a8b5683d7006400b997b0d5e1a8c0d8408f8292083400c801726c209ac106814900e201bc00c8017003a01cc03a828303626984d13997b011621b431d815b1522138c54e86a303d618740478a888507052410687cf0032005cd1281ae811f1edc020803f008601142da84c7213649d48b892eb23864d6c88f815f2fd613dc147808f123909be06b968731ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cacd11446b802e0b048fb4469855e10646af88a6887f15ec2bb87808737004c1cd442388462d84664861b1a79108e6958d270c3e34ba1eec1770c0658821d2c0172c26505a1c6c99d13e50e2e00b93a528650e262a7854d0a0e03fc2d74387802e61a219bc49109d612b219ac4f3007a03d40b688ea85f300dc07288e285ef0f74a3b42d390e6183430981590d69078e03d80790e9506461db9591077504b642b885d1d990356419883f1bcd028e34986991a6502360bf808c81171e1442d861f2d71022642d861f2d9501d628a87b10ab901ce04c936a80e31e2c156832f05a501be015802f035d011615f80d50145010e1ff811f0781010615e8320807f1e9c17482ef0472097a01ac4732b310076bb1854e802f064400b401b8eca1dd41784019a1c60bf49084017802e00640f1806f007e011403a85af0036154458d401b80de01d400c81e3006a16bc4678017007e011400d85511639006e020806f00ea00640f180350b5e233c00b808b00e2010c022807300360bdc38a871f003a2b2c5898b170b1e1be431f8b0b0f462d841ad8ab3065e4aa200ec03500360bdc38f871500de01d400c81e30b5e04b4038803f003a01140399663066e2ed45cf80893426137c22696f30cbe0e2a00dc78700350bde0208017066a04b417b8b1f16266b044f588e5265262cc27c42f780de01d400c81e30b5e0e1a020c06f00ea00640f185af002e00fc02285511611005e00c812d002e2d0c3358b30802f161400b81e314d1005e00b801b825a29da00bc58d0f1201bc03a81e3003214bc2d583350082010c0228893107e005c453801b0a7a49c41c1916e8037010401f804320ce0e0c83c40178b1a1e243de851500de01d40f180190a5e16ac01a80170116037419a801b00e6285c507899b138a1f743ec871505f2157c79d84c11b5e684c17b827f21dd0be62c687890082010c17f82f905fa36bc7f290231ebe3f3c1d2838120150e1e01f80450aa10e163bf854a829f0cbcc7a4019806a5ce40a7844730d60064038815b002e21b41b49a4b077611fc0d495b6861b1e1cd35414f825a29dcb9c814f066a022c038806f00e601d43c38a2b147e69acbba414fae720c340f188cf19c204b45e487cd066a01c4020804300ea1134c358ba70c7a053c5bb861f22d649ac23f838325890c360f1812d179210d44369a4b174e19a432f8b4c8497070c0ea918a829f21b497f8671003201c40ad833503c6022c00d807307760edc40c836904fe0c34467814f049659ec50a838534d62a84548953d15190e160458adb15a654f4568424b8cd22bea119c3812405082643684592971078e4688034829f18045d4408981120e32096c8cb006b00d453e411580265aa2044c71f0e322eea01ac209006a235453740358412022421280350f4e15ca01ac035041202242128073070a01d408a88750e9a215c0c8812d0f76022c037835b03c6297c01f8043106a1e1438f925b2d76421c94e837d049500d60f182090656053c044842500e60e1403a811510ea1d340c8812d006a022c197847b155a1b443c2871f2db656e422082ab031208cc21e8a81070e068455b8ab90eb24c3c28b89e908d108ce38f883510ae010c02298fb25860df4937408980e60e1403a8209022a21d43a68857032204b401a80410086078c044832b065e053c23d8ab1155a20d438f8439028a63e41be837f2299078e1c28a688113082408a819103c610bc52f8073070a01d4104811510ea1d3442b812d0f76010441a87850e3e5a0c3ed96bb087227b456f89c101121ba20f1c385025a00d4045806f00e60d6c119847b03c62ac2119c073070a01d4104811510ea1d340968035071208cc57684391bd50e26021871f2d06496c21c824715bd0e1646b8209806a29da0a2c35f2c1104b6096808b006a2b742168145025b022c01a8add025a235c56c412d811604b4568414f885e65f2096c08b158e022c01a8add022a2b5c3c287af0faa210c020803f008601cc03a814f155610bc174832b11aa2b6c3a6812d10ae1c7cb5d808986fa02220a7c08b006a2b7408a8ad7048e2354096c08b006a2b7408a8ad70f0a1f5442186d1112a0104021804500e601d456d874d10ae1c7cb4886e9229a49cc4e685cf2d6900d62c280350a66150c0a787af025a0cbc104433780860114cdc42098f0e00fc02285511ce216243ee89eb11ca5b646b0412d829e14cc01a8543025a287c4728d61082613d2096c14f0a6600d421188b1025a2adc1049aea825b14cc01a842301160e1c5409b3b157500d62998543029e1e1c01a812d03220cdc2768ab0866f04b4299814f0f0e0cdc1858afb070a14843318afe870b14cc3d49582866f064419ac07100de01cc03a8a388617105c264412d811604b40c88ac6825b022c0a78ac93166285c4e28533006a2aac3c387af007e0114096832b0fba16242a8412d8f5200fc0218e7105d900d62998543029e1e1c3d7808b006a0b1c21f8a2915a22b2420c82af2bce286c50b8a15086a10eca5b894d138a256c4e1819115062b1c1af8559066a0cdc2358ad70616091cad38721070a04b41c4446b81162b44299801b008601143d0846b33ba1be456d871510ae390c9e28ad28ab3022c02180450fb6538c38a99b915ad10fe2998543029e1e1c3d78043008a532c197819115be10fc50c8a171602) (ReplayFast.packedGroup 6 0x185a4a1c6750cf219dca4b8d25169236c449cc46102b24ad413e87cb2b62136c46680d1220d24d6116822b010524ce1979954924f042cb9e95290b5d147e28f84a090ef00dc01e9099211221dc84b49258126069a491c3710a49248601b803d0a2a1e242c6853e923f28749fa93ea923b09944f749198896123a00bc017277d245600b8bb8833b005c0ce445f802e117a487c0171bf5242600b8e788e8b005c3a24907802e6482481c0171d2d23fe00b950891fb005c4d048f5802e571a476c01735c5238600b946291bf005cc9148dd802e5c42469c01727fd101e00b8406919b005cb0948c9802e4d2a463c017321922d600b8eaa911f005ccd9487f802e53d2429c0172de1214600b994c9097005ca1c4367802e0d9a423c0171741202600b92d8900f005cb8747f7802e4d5a3dec0172e951e3e00b96e28ec7005cae04761802e57923acc01729e50d2600b83488eaf005ca564755802e52023a0c017260d1cfe00b93b286b3005c1ac4731802e4c22292c0170a491cb600b94008e4f005c9fd470b802e4c12384c01726e91be600b93628067005c0194083802e020a1f2c01707c91bd6450889f03551b9616782cb20f11b3e17782b9056e069a170cd2327ea0b82357c01713e11a6e9ea8d608d0f1f3c3e3827e8cdf1e44c8d45978026165a234c79508d1198642f89708c8f1e146fc4645906a21fa2b9c7c30ae511ae04f846a8c7b209404640758b1a01d231dc8a1293d02b628780ac845305d4114462f9162242224dc773093518b636f8dfc8c531eec403461d8d42282a300c6691bfd13e641a84f8825f057c09745fd82265fb2022c5290089031e18780c6881b115420645ed8d4a6bba2f4c86d1095179e2288b9689631e6c25845e5802655822f1c013238d17860099174872f004c1cb439d80260e721ccc01307311766009885280c7004c03145d588920d1c139831e8b9f004cb8245c98026548a2dfc02933fd16ae15999368b2f0d84be2459580264cfa2c9d37b26dd161642b9aae8aef1dcc6c3457584064ec22b9c51d33dd158e3cd99968abf20e4404455b90e264622acc1012d09150e21e9a328a771dacd2f4533913e640a28bc85731f113e642b98fa80070594001412f822204ba24cc49930f5133620d8c4e884f4cc4cd8423591ca4c8c1af967b0eaa0fd2091c3c10772048cc8b417d8f4a4dda08ec017034a1dcc2939a00804b005cd14944c80472974011811d00aa013c2bf86b30a4e08d4012806d084e12442a3817d14f512465228667149905f60be884d097505f60118055009e15fc08e86b30a4e08d42a698bf085e05f208ec023263e2954248811d0cba196c58644b9908e22ba248c11d00462c5498f8b890cc22d4a08eca5d00464c7c08e84910cbe196c5b14491969e19a45cc411d804614740278055046a1534033801f004a01b4aeb811d115d08d63b2876b0b01008e0118a7e823b10bc4c4402394ba04740118a870cce2a3a08ec235148a008e08e85210046019c00f802500da12ec23a42718bae04440af9646846b297452486810f72008c44a805500a60094027806d0a5e162c28a84b909f25374893911d21de3cec88b899713361adc29d849109d6278451185dd046a6ceca2884cd128e09c227cc58b0a5e014427c91bd0a7a5eb483544f98b1614bc0de81d52f5a13e429e923f08f24b5a27cd08f08f241d227ac811102e184a011c02309db2974213c6691499008e52e8023084e2d1434086d9023a2d14029805103260d841e884f9077a219c5e744278db2297408e806700aa014c010801f0f3e109c2188989034e67f42a48773032657bc03686b70ca6550ca81871514922914533874114a1008e01184ed154a235455144ed89da3df453d44ed804613b453d841314ba0474212851709ea2354579451791aa2c1227ac6810f7210ec253835f285227a450f932313fe0fdc1fa818905561d542a487730a4229cc51a8a4511a653942c5941514d513b65a288d51681008e52e84ed15162d145718f7d00462d845934023882620e442b805300a2008c50084f480471a140298021003e008c012804f2616129cd9d83c515f22b3ca608d5089db215c52e805300a20f9c51089c309da2a945428f7d1072145c30c84f589ea21f228bca5d0d02047402a804f00a2145c97b86b70b7a1c2a28bcb61151d13b652e8681023a015402884ed09f216f4756870a89f321d40348055009e01b435b8b810c7a187c97b44ed94ba1a0408e8f7d09f21adc28b848509d913e643a806900aa014403685bd0c7e1c2a27ac3c31da5109e2138f7c89e705bc0b6887c82fb019c00f8988823b1ad453f811d02fa2a6c5c48b33263a146427984ed09ea50a450f940509f2015402881bd238a155c8e444f997122a6c010801f009e014486181b521a219240d885b30b722dbc8b195d289eb013c02881c3037e430a279ca9b00aa014c027848d08f24b6c18f843d15a905f60be811d00a6014427984f909ea145e02780510d92449c0de91c889f32a5c32f8aa489e72cbc32f8b4482fb047446b88d509e62a2c597817d09f23df4209842513722be227ccb4110ae2cf4d578b3682fb2a2c010801f087a10ec567817d15f113ce029805109e613d6276847909160eda279c04f00a21b2489391c9037a28b2276c055009e491c8708557248512b6362924688f7)) (q (ReplayFast.packedGroup 6 0x450c0f591968303197c66041178f36555a065c7a310924cf200ac01501963edc35d8fbe820311fca6440fb8cfa19cc66040cb8d7a1b2482640b3904e206c1dd401581661aec00a80b301f6032c362905481f7227c3bd8769113661f2065c18330dd005600a80b3090a060200ac0150196079c37a40cb8166227444d8117091a122c06588db10ea1aec80090111f3e3d9c1bf82910bfa05a417940cb904e045c40d80fb002a1234144848b08f2032c3b887690ff60a6c080829d07710a6e41384130732227c44e877d0ed2228444d82ef1b260a6c0ac862e85373c7480090111f3e3d9c81682cf06fe05a420e4117822e0052144c89d10361dc43b4881311360a243fd88db091618c44484289904a206c28885050c19005640d88270029060635d901c81971dec3b8857d09a2160c07d80cb104e060207dc825103605d40c1861081971dec3b880cb0b0502ce44f877b0ee24134059867d0cee0a2407d81590c5e11c42c14289a09a227c44e877b0ee22284345884f1c1a50c42c18dc103ea52ca07dd04d0166227c413882510361dec3b886170c2203ec2c1862f0896122c9eb40fb8306209c40d80fb12120f5c461418183ea03ec9eb8709282d02ce0598479204d02ce44e882710361dec3b88769102610d4144857d0b0603ec37e943103de0eec1e0818105361c2448486f9016613fc268904720a208dc81a933d1ef63f4c3718eb68dfb41343bd87710512160c07d857d086a227c44e88271036271c268847107760f040c0870888e303ec2384289a09a227c44e86fd051219e46834289913e227414446fda09a524c40d8827086a522444f889d104a1df43b893d702b2505c0c086170c220a6c28189090eaa294c07d8ff9064a09fc79f82ff0dfa250c6e44289b05a3492143c89d113e1aca08bc1172cb90a16143828905260a149414289850e49ec1449296850f0a1c14a829124fd14de1bf838324b90cd60239069236646ec8da8087052a14dc47b833492ef0884a4280c49227376c6f684391b311076cde83ed122625dc20e4aa7a75a3a043488d2a90ff0da443f49238886550431d972512452a9638f8d7295474ad4c74953500626472550d18123aa06f48664a9f953e073c0dc81cb21692a7e10681b7036a42ea005c2fd00150c1e1418307036a06ec8614283953e0c1c1414a9fa18a45ec0eb91da953b47048d39131237a41ac8c181690a7a608a54dc5d70a7a31aa54cc07903212a5e33b8ca4952b05b4c0a4a93835e2f0c01943f588320abc3ca8e0107e92a4638e8d12951f004c36d88712c4d2a3639393e695170acc544c6d90f461e02543d4eb0ec112be15784ae950b1e547234017809e005a541c23904b52a063bb876f0b0129f604c809f0649259e01c97b088c7143cb084177823e645a021c1212df10046ca9944b06d20af4231886d0f9e0ee41e083210652010c0bb80fd12ce004253bc8932add0c1e0db830694df01f4be74a69a18e473c0de917c94bf1f44c984a59908221146224a4fa3d244d41c091de9497329c3448cb4948708ac0c34a3f96f606ba519cbef13fb316c0c68cb48d17271c4fe8d531d621a2c7624a2f8a3a1f242c04a2b80a2014c1db4a298e2a5ab250ed32536650a76029829d0105282e0ac8190847708ec13049fd93fa69146a149fd8d2264924f8d71f06370c6c16582d121090c6e18d907c92b345b4963926d12b227c24fad82f0d221a64641458b8b22162c645458d998e31c42c68c8493e7210437449f187062ffa4f5cc0f082a31124efc2d10dc6303a4ebc07b01020d6a4e9d2cd07da47d24e3c9c70d0a19fc33c8ea8938f271c6a586731a81271e33e86771a6526ee72a86850d0219f468b484fa92e213a317c62f0cee1a1468c49b5a30e06f4868488b810201f431b484f9116213c7624319863253b43c049b399de10f46b349b19b2e10f468049a58d0a6cca4c8d7c31321268e93292b1070245724c8d63d271a26424d0c43b12d5267e1b2825c933b54bc38e880126b5243e295890e8e8306843a099d6932f1a9446e49938722004c03e82a130a60e624c8c36107aa0e6a1b8c7172b4d06661b881990815263e41b8dbc931745941c09268930f17dc31a4985ada22354465842511ae261460c99531efa335c6728ce92b561e44bc54985919626147078de8930b261446588d50cce171a4c2c8cb130a383c6f1498591966b346274983b2b6288a405c84506be202a206c7cb057a115413e944b081a64b404c832892ff01fcab142a985460aa41cd497d86be0cea4b1c27d12c525e63da87af1b9d25ce08993bc92e3041416d8095312d25a642b8677116d08d620b823491eb16f434e88f492cf61acd0b815a823b0af4a258455025204724a0c6d9109220ba482c7a330610fce1b0839680170a144a08905018a002c00683f2829706fc0a549638f9257bc26c80d708c20ca415f82bb119a00cc0a999ac92b710e4adf4959a1220b449364957982a312cb558c629297094cc944947852e671a4a2d8712a05034e71a89cf01a623323f6cb7b1199033e2d080ce8e6b09d439a9a388fcb143c2d8452990e21f24ce6940d09ba56a413d829d128a23d441287590a52551c2c3850f01fe026c04193910fca53643d087ec91eb56a4a06829d04f6137443887c9339a23d43069a5102ae05e429280170b0d25160ac8dd30eb2) (q (ReplayFast.packedGroup 6 0x2c7433a8c910cee320a33ac6750d02330258fc8d52aa52c766668c850d1a32d258dd11b09e2445258cd0a521ea0e048724b17adfa309a58ac82710560232589d8bb111d1ba6b4986e8862f0c5c11e4b11a0963ffc3eb9058961f5834bf1985d30561474cc44b0da7ca4fa40c74b0782da05848d54b03a5be679494f4a978eca1db41904a4b9afe0cbc6d240f7a49e487c3eb924681eb03dc07a80f3255503de90f80f7248d244e6658787160d03ee4898ccd01f632ca489ca4b01f62a5a482c2cb059e41b2480cd931226240421c84151ad1240670a8e111aee28646cf45ef90be22dca0885ee918711dc5158756904b0a7c581429d9156221446d40e790be0512062c15f044224ac48b890105f2039c41288c3271a031414e425784ae2412585d6790fb92c263c2878b181d2c1e6668c291996316c1858c42960b04d41dd4b03933e098a580d0d305fa478256bc0ff2a412a7e28897230e85181e04981ab0c0e069a409c2510df50c6618c939089a32a7c56b41d79026075a072c4d101c92b1e9a8933a9027204ccb091a29217242ccb6438387062b1a57fd06b037a418257ec093124a659c0d44afb812610040d3446f88de324a57cd3390aa267f42e185092ab10e0e1c1914f06fa451257bd03d17a9134607984d095eb1ea417742918eca6aaa106c20d05212bb60748aec95e705840b6919e95e3450483a8a9b247d29a65348af1036e06d485b4af1a1aa07248c54ad1861e0eda09cc139308e009c4c4813c93cf2f8c5f48bf913ce2f72552cbe317ee2f745f08aa517e1271e56891f3036a46ea486c90d246e46440e591d6921b243457787d7138e072c8ee4aefa42e072c8e7454d8a3a1e942a64aed82c6002a1c2c76d07092baec6c8ae095d30a440c14ae78aa200ac29190fa95cb0bfc9704ae3ac761632570c7670eee151a4cfc399133e0e5256fc36107312b76b96953907712b6e404839895b3233c31a4ad7a32e493c0e691dc87072b1c1c1837f24a113fe1cc839510562b0a27dc04909fd060e27d81830bae490490c87d7247d2abe01e8037155d031604380c49217242c0e081b523c92a8699d854a85172a841459251051e4a5a238c17908e12b566218ccb082e316a569cce718c6105c6254ad1837206fc8c44a81947a2a02567c16d274d27de22982128c5f1dacab344cb8eca132a136c83913ee09b22c6c7d5159d057e317815e8b171f542c6858b0b1e31a2567d79b2ec92b36159955095971ea42a64ac98f0a20d4b6496ca958f494c948838122a12b1622c95ba95870b9cc4e4ac1b2f611942384abf89ee13c4974416782ce05b48ac40c5818a0bf417f928484d709ac89b913b06fa44f255bcabf156e45841c09266846744e41199212957f2adc1bf837d22952af60e381c522192aee3c396e9157320fc6b04ab7a4be45641c192b2807300e401e803720c92aaeb9786f1155503be128803281db03b407744ff809a13fa0afc15f2256058c89d4133826606e40da91a08267478c0df917c81cf039c09991a70702466a17cd0ad05f20bfc8b44ab19562070c0e292de956b4894911922d240a277c838492d956a24b2550c28b15412ad60b0816d233e1f5c8d64aaf955e41fa559c7d50db61d0ca2040ed81e603b2077c0ed01ee03bc83a403b807200ec01b906295631af48934a9f953e06d40dd91cc953f46240e0920094a7294c90949c7a47a1f5c91b41d5938e355c38e8d5481e303c40ea49c78e3e6cda496c16102da469a238c86d032103e607c809108e25832486d18b0fae465a0c1c18309f51f7e0e290b283074e049ca8183138d083607987de83ab083454f90c503aa45ea27dc4fb22810a4614887de921745f40dd91a28fc306d40df81c123e1039eb14890b121a245c496822101ea039c461462f82ce1f82255c16109560882148c0f70c5d0a2e149828b05222aa49314aafa1321f5c84a4a53a0de48648c592211286435401b816309ee294a556caad254613ac9534aad89ee13c49504aa195522a8211dc23b04c22aae36f882e95530a04b98828495430a3414a925a904b4aec8d392bf09ee0a4c0f544fba2721f5c8a141838b12060c3eb84fa879f0a341c083ce8e130dfc1e742f981d642b4384882481930be448080c894a723bc04388f93099271e9c081eb2321250e024894284d709ac1bf8381240d250e02390b485370a5414d48f7a30a06fc8f7414ba21a052c85f415f82d2059c0af918c866b06f40e1833523490a7684f909520d60a5414e40f1953e2a840e181bf216503b607880ed01ea4202078d06f01e2486a3bdc525269903963bd90d501ca41ba075c8f7128603c4075905a928741d407290dc91ef03b407a80e720c1012e956804b254913ee90d9221231613ec0f548c3afd642fa412d067010e25da409c1bd038243f23f0c16d02c244b23efd5f72be643e2099c16702660882179c6c731dd0a2617982892145075e86a918b03ae487a3bdc0ed01ce41723a7c7e10e9e1f7a0a4c1490b611d563b4877b0a991c268a09131037a42b237ec291079d1b8e3e599cc879f05a4b2f83ce86470afca7c83228c5f03a486e45fd8d921b1c97d439d80a60e7227fc0472179134607480ef20b511c6d0380dc873b20240198237073910761f188da85e706f40e1912e80970134025429d89ee07aa14dc4fd2f7d0a260df90a88307) (ReplayFast.packedGroup 6 0x11b4042848501b6008c30c9553119610b42128245035603b410882810eaa1a1455342818db61f5436c874336220a045599767138d084636d86d903aa23b2076c6b504221b6c3ea86d90e864edc0768b1081b7036c01180850faa121423f846d34ea236c14e88ad085e10b4212804bb17a69d498f85bd0faa612c9db95d100960a2ca80942d33fa12dc19a98cd12ba2a7c03e86fb2a72544219ac7d5276e016c2c58af115626c44144833515fe2a6c88b428bb096194c2a49b11302203c2025d31f0faa4edcc2588fd009650b4cfe8be90307199c5f2404baba24c7c3ea93b7309662f4d3a85bd0ca64ce42a49b110bf217dc25b80b93022012c4298a9e81ef23341dd40ed81da32143478cb481b7036c465955281db19e43418c8281b702143ea802311b61094236842d085e22b414e80ed090a134406d40df851633343488cb481b706ac44d87d500b6036c14580df0a2263344ae807d02f21d2c07887c9281a60acb96809b32e21bec21f818281bf56a406f80f6851719e43428cc081bf226cd889397121a0a2c2c689c681b7016cc2587d50d6a19d407b8511319a01f40bc874b01e2036c06f82bf2ffe599a07bcb0301ee06e436491f891fb33240a18d2a91db2fdc5f68bef17f62f843d7885712d220e4b6a485397ee2fec5ee8be117c637ac95a97fc8acf047c42944d1804602143ea84d101da1214286863f12ba4edc03e897f02f21e84236874b30d6503446d889b085e10949bb81ab013603c2268c0ed010a121428680230faa18fc9db807d02f256a4236986b11b60a7444d88ad085e10b421281ab01e215bc2b384d115064c542c640ed810a0842011c86501da223423688d500461d9c41587790eee1dbc5758ec3353e14ca011cb1f263e008a34dc7af0d35048e416812291bf23f4b1d489791da4caa183c189060d223e44b99f6819f1f0c067486f8f1624ca346c7873581028e34680a2862f1154727409b81360c5a0a5ca810295214e4368ac4890305ec240463d903e18f212bc73d04ad17ce35399ca871728ac1c545cf8f6655e224bc84d1a290fde42c85ce82ab20fc0aa4389913e223a11fc1a510a5067643788de804702144328885090a2c7c44f85bd08da23542a880232c1a125c07885fb0329008e04288d510ca03b444284850c622c7c44f85bd011a15444678eeb101a0d742368413033a162c01181892c5a2c841c48583034e2bc411f80991579008e04280ed110a2c7c44f85bd119e008c32b852d0a561d120cec89f15f22b9c1fb40ed8faa18c407685f303391d568158f9d03723ef20cec5a72c960672387c70f0376071c7c9470fa05a06e47cf45ff97da2fec33b8bee81db03b42f9d31f163d03b63ea85a7163e03b444f88650b7a4ce43388085110a4e5c59085f2849743dc12590b7037e43522f9c8d50b7a4ce41ae818934e6104c77585510b0608fe21d823e8b07315462d866918c915465fc8523b6862fba24bc82f2c5a2bea1fbd62d1642069a1c4d387096e2c84c5e42818bf615bc57b423b84764a7a11fca1d07ed08eecba921684232fa45f6865b17dd021623f808481db4c7c77885a6810b03b4042838881db03b4242808508da10bcc15823a81db08440429a591d8603b421695d084230844076808534b21544284823f2aa5084607680850faa1434140930d2c6a169c07f86ab2f860842140c08501da0a041c4da592aa50be627d80e5155a294c57994428503143411fc89b02fe18fc432808d033b636409e40ed890a0214076846d2841060e28498a681db08fc0429a5903661ab435595530faa067414e85fb0bee17e42f9889b11aa22b4217842d0502162c076882f000e3c5c54d8f6081db162cc25889b0faa06742ee80ed0a222574c66807d0c5a1d2cca892b5301903b6076828b34222a7425581828517540c9ef85092ad654e2140c7d5033a17cc02783890aa22bac24b85230e8908fe042846d0477083c2fd82148443112c10b4201a72a294a0cec0ff26750216042809903f60804101819d10d6685cd03964f153203720cec7d5053a021404c8203009e067446d889b084a08842de99090f7a1d12110c099040206bc09293d6833b1f5414e808503f6080c02786311112220458f889f033616f498f947f32121ef4463882f0c2e13843b9823f0e1d0216242980b010a11b4a5493b8810b11b4042414b8eee1dbc2c1410f8c2e043628184e0818b2aa41454085963a52a406280850d5615fa062c5f90bfe085a042c08510324f5a042c159010a612ca548b1d03661f5410b86ad0be6236c44d88ad084a10bc216806f285a043425b804b0a226334ba0807d272e54e437d874c809700e444d84fb02be08340c195030b16088411d892f12620a2c477804b157e0be406285d725e104365758577342902160ac88890c6252a458e820d0366057c10b84fb0be61d54042819d1642014c9c397b528825ebc7ed9442810b06cc58e86311112085c3aa86332952177403784b7010a58bc9eb408589f6057c106810d155e162c0c182211256245c0a58b23010a06bc08797cd2c5902161108931010a61544bb82812886012c55f8ae49647226c76147558be62bac59087552c5e4e5c44d95528eab2b9c3aa998e96432284ac24b1d88da2c843558b1c96431f5458f93b6880341cc1669208833b2284200819d272d2c760ac82168ceb)))) (q (q (ReplayFast.packedGroup 6 0x680c67b4037892a2894473834f15f20a1427d80e50b4e154c2c485b1097e01e412e82310006108c3668a8110ee12cc17c801919ee33ec67a8e1319f90066275856305fa456ca21400389fa000c01e803714c6424c37f90988007125451288e7050a13ec072800309e209a4366893f127a0874578897512be238c20f83c9155a0b3c8454003892a289449488e7050a13ec07284eb0ae61b1c10081df000600622b9c6cd3616158a275caad05fa13aa2b1d10305fa4a5227ec495144a239c51189dd12a213f436690f1037a467227ec4fd09e313c4312861b1b8513c66dd861f1b6512ce944928f09e212ca27ecd8313ca33646708e9d0c4a6a1473b44b3a5022a54366449592f222f21a7c9d72c99075691786c7258904ae69d8cf919e20754437400583aa358a001c4fd02ca000c478922712ca0012057c89f015e2c441a784ad0f1e1adc0958b370f3611eccfe43dfb2a656aa1a7c0af16221cc459b859b0d6e2cea105c807265904ae3ce835313921adc4b840af84162cdc290879b02564ce4416881f015e0f7c1a78aaf04cf19a4133447b8f361f0c2b18573012a11ec506434f91ae2abc1a788d9113e339c6198c651962305c21c861f082a2ca46268473121e264c59f40af966e04ac99c85c30b8a207c41685210f360f7c10599fd11b22abc46b889f06a62c9c39f80af0f7e57340198251072260dc569849516723baa24accb1191e191466e412b966e1484105879b0a8e67f446c84ad113e64e4c2f812b06961f1435d93110b4a1fec464807b00f2125425992b50e9104ae44f820b166e1e6ccfe84ad30be64e429085470946236446b85db2d8e04aa2edc89f04162cdc3cd99fd095a617cc9c85210a8e128c46c88d706a604ae2d28205091e176c09544b186a6123c3cd954b2c6e0f8446484b10105176e775866907a22cca2d2c79b0a8e65dc35b87c30df61604c3d9a23141904ae0c484ad0ce2339c6758c3318ca328442b862512b610e4314883714422ca44d4820508e6176ccbb85a502562b6a5a0c3d10b2d2cfe239847707325f0c1de8237271a688c13f4b3d840a0f442474b2faffa1fbe21d843d183916966758c3318ca2fe462685a390ae0d7c74543df8f8a0e22105cb370b362cbc2908549167a082c1ef844b2e2d082e29086550b464ce42e1881f105a205c44f85a530061fcc3f7989f15065cb4150820a8b4b1694290889f2a9a1fba59ecb370a422cbc3cd87e70e7d2cbe59b8b2f1677168c2d2879b0a42227cc8486510fce1fcc3f788170b8a4dec01982b5047250b4c4f9802965f168c2d2859b0d6e081459743df87c20f7c5794b398cd22cca59bc8d71589099e1338c06966b0f4456d4b339cf6308c61e8c55082e0512598c5070a021282597cb252e2d2cb6d6b87809657106420d8dd8921f0e5cb4b882d121e195a162c781012a0b12594d2dd0d9248e2593c7c30a4e1e7439f49dfa1424bcc93c89df25f92c961ec83d7010526ce20c841b186d26c65908b231362106c4d94b23882e106421d8cec96432c84684843d1b412c8621d8cfe963b0d7ca328d6b07f921ee42b967d10f525c644f8651095a1dcc4b896388c8b187c3224b1baff2024c8024b1183421cc24bec89912f92c0e3338c7c95ff378c3338de895f748ec36392e295f33bb43f243d59c320d841ea958f10ce6a4257bcb7f1cfe187c30d8ea28757195c32985270d6d0dbe1b7845f049e64141d5969695631ee441e96fe8d770aec9b343f5a64623941fa44ad8d7612b2554cab115512bce2d285a301052abe55786c70d924b3a578c6c7235e06f48844ae5856a00ca4b8c9710c5d2b163008ca10cd631aa560c6c7221e06f48db4abfb3a2219ccf194ae956767441dd44ad956612b49254abd913e50f235dc6b90d7a1aec9224ab38d8e1b2497c4391849e0e42558c6b90d7a48ca557d2330d8a48c2554d2350d8e4b4a553cccb18e2310c62d8ccd18521e4c1854a9f97e22fdc38c8bf2953b1b2488681bd23692a6e6708c49182633944a48c609533339463089a119c51fbe3f387ee950334443338d2e94a7294c334866b1c6d294e72286671d3d002e89392ab2516002c8e44a1d8d5a68640ac87c71581271e61c865d188126d663c865d197925de64f865b1979257632d8cba8a7b001c29e85351e2d2526342843b2d564c94ad944eb963613dc27591228fdf1fbc3c04933a2fe43240de91d092631e54495492f8f725d4a288c5110a1a1fea495c2af11d1245e3e18586921b0564476c273076d22b63bb87bd27d9214e32d86671c791ce6a2f8738900b09ec01947ed834e03c23efc7ed07751e5e41f8de48eab225442e952528a11c3e3e280cd2b1516862d080828df71e6cd1e45f791b217da33ccc5518462a1460345ffa64a256a113c029044d17de0118c9d0bee008c26845f791aa008c67144d18cd2331a25bc7b90f2e0abcb5595a128be2014a7e443f82b26b6a18ac31528c1008e2418022866b20641dc41d183a2436a183ccc9028638c2141c6590a5a22d20e0c307050626d40e087de851f0a2c7cf81c51e4d0a2e0db81bb1e890a064a4807084230a3c14a8285073e4942076c70f1f7e3e1c0e98fae81bf037c2ff40db97ce32443428c84810b1c342c6404b8b7a4ce2011c0db0eee1d9c40a8023010a1f5424280ed309e236cbe5842d084a11fc236804a81db) (q (ReplayFast.packedGroup 6 0x142c98594b135da4ad448043298966364a179c0af02be236c077832884630bcc118921a865312b421a864d0ce22abc44f886708820be46c981fd3666287c2248441086a2abc0c49323083e319458e8c4c85ef1e1c3c58c1684a733ac2668c1882bf03bc0578253091e042c46d886705ee057c0cf836f3212240c466959482bf02bc0778253091e236c17b995310ce042c0af889f0652212449387a10fa2095a194c253091e02bc07788db05ee0d1cca9810b02be0d543b2876d0f06118c287973d0e8e4ad413e856b0651118e1ea82f732a612542c49ae92d020164328867108c60754775843b0aa1118e1958d9303fa12cc3d7898336650bde085932f06b6674414c82f684a702bc07784490896118c23b84bd11b6004c9c7836133c6563c43399110e5e1bbc1299a56897b112c22084350b12062444f88db10ce21249d5962d0e2a1cf427e8925034e2aa40148d9303fa096c4f3868513e212f43c38c1688c7112c224844101de02bc21a85890312236c1ea84630e2a13f45548d9303fa2c2425e868513cd13f646d8867113e220cb168715086a16240c486710536164c3c189e7097a16c454c44bd9b2611f40fe446391b60f5443384952d026ba42318650892b148429385a688c710d40c4867105361adc2b4870d00b25a9c24a44078b264dec59640ef815e03bc20396d1113e12b432688db10ce0be42478343069a118c0ff83bb0802674439b87572f06290a231c89f095a236c433864f0792118c441962d124a12665658ac488c76ba422fc0592ffa10dc21d8c34880f02bc07788db091e101c42487a306860d341a8889f2da2219cb67815f275658b43fb872f08020534d1a8925034e0a4400d80290de5101e05780ef11b6123c1a896d102be14843d4835506de1944b408e3b0fed0dbe43386a503fe118c55943558a42219c44f82570536181c328854f09325a0214dc56d0d6d095ecbb937b346a047c07b415f90ce169c4bf87e50a4e5a04ce899630ca103be057889f01de12b446d8477040a057c3d188492da2219cb1689250d9d057e05780ef02be12b432787a90a8e227c1028acb2cd664e435b864d08ee236c30585812b9a4f0ca7f829a82bf02bc07788db08ee12b4326815f040a644444f84fd01de12b40af820502325b4449242318d8a48720afd6d101de12b41028477015e236c0af9821023e01f4a8281a7124a00a412f82e882bf03bc256820504ae02bc46d86b70c9a193c23b8435113e13f4cbb84bd0eca236c55782c703126174492961b05ce13fc2c0807b03fa6114b16888305a24524106815f155e0164c1b8ae904621c8c39082f305621f5ca8a8ab71475095e05780ef095a081435b864d0c9e11dc44f96d1095a081446d843504ae0ba4367811f0535095ecbb88db155e0624c2e89252c36024c016807b00f22b6c12f95cd32b2160415598452c5a07f4118c4ad0ce20d5450f9b331dd507f66248ce3082e3182077c435015e03bc102890311b611dc0fe8d1f046107f61028903056a07f429087a90ca2552c17782eb2d025e0c08282a30a1e290c041423192060ad446d8aa93212067c9aa85890b4e25fc2b198252c460ba4177968115b6090c3c18715306e294c2d88e250f5e19f43748a59192503be05782310f46236c23b884904ae0dbc07781192f061b3cbac955c81df14843d1889f080a642432885c50d9e5d6404980ef2ab5101635b856d0b3216742c98083023e061a1b7c8490f46227c2b186cf10ce58b2118c0af046214843d488db08ee101c08c86cf2eb2249404982b7080a2efc22f836f103e218c0198651316a147a203c23108ee02bc46d87a90a42101c32685c52d021b3c28781050c0e592c57e98fd0f925a62203c0af113e08c446d87a90a4210d40c486510ce21adc2b685690b26101cb34878126f600bc09282ab15b6566c433962d092b3bac24a8a1f06ab4c8c02c94ef06a908c6057889f12fe13acb11856308ee0ba42b984cb102e20b440f968130c60e6457c839f04625c9a2d8c47d1dd515ce2b1897f0b4e149c44f8651304213f223ec47d3665158e082961a89fb0a6c17444eb815e236a25fc07b35b912cea5f84b3164612fc3348b2a897f19a46ba44b3912a12cc25f8ddf1c2a387c704885f35da16d430d824714420cec1ba9260897f10ec20a8d04896733cc21d8d7a88470dac4338940883f19a45958d6f046a35d2200c86703210f2659486c50d8e48da14dc86705f20a6c55f42f98026589a167c31b059e0be218dd09d0d9241da100c20106360bcc362921a86371b94365890485f30bcc90e42d18bfa4924362924c8537220c151893a84d31e9425d854e83bf1b1c0ef425d958248e2118c86706d60ef2100c20121060b4492b4201859e0b2c83d41df837e070c86041638636360c4ef412b95ee360c21184f1049610f4560840081031ae435e9238806f05c414d4005903e0ef2001c34f01ca0fcc1b0801306e610d40c485a7113e19c43268569151e20bc43383b311b6228c7be8af9050a000c57b80053436020401b887717a102066ea8dbf1b5237447098dcc806f13ec2b184eb302a05b400cc16323250016878928f233a48340de800480070d3c57c828509f603942d385530b1212545118a21144a27144d688e7006e0204274850704ba08c4001842302561b34540887709660be4a21801902c2) (ReplayFast.packedGroup 6 0xc05780bd092a195c01a9a5b0b4e1ea439f88db2d02143cb9e964b099500d624a865505361cfc3d48ac4800700ec0d181a51622020401a8f7d0006122423983792e4a5c1c396803332121adc0af8aaf02c6095c1008c070cce300a0b1d909113e617c05b87a50812151c3ba8e6e82bf2c440d181a508e65c9401999090d6e170c3968f7d166215a42509a1b0b3a2c9201dc0350102235400180af007612241e88231095a193c3388aaf1efa5c1c1b7832905e62c245118a21296e270c0958201059602dcc5f87a50a8e20c402c84a30dd627aa095cc09182a0224607403b806a020446a8f7d000602bc24a803b28e22aa4328848908e6205c45787650eda1e0c1e88037092a19442e285b332125dccca185892e0e0dbc194812b1206642c9ac858d02c66ad4459867d13da315c654897d187d04ae0bb81a7013229f4095815e80770f44b8e8e4b32863df49b69707007603be7be97070ce212542c488d50786122423980ef0d4a169c1a798bf0f4a153c02c85070c1663dc27d81d5068e58ec0ef8b0905e61ebc2c6967283bf33846098c4919a25a3466c41d583aa0ca44f582f32d3e30547248c4a81df19c42c48f7d0d6e0a6c15385691612077cb9988af102220c402c808501de080c60c8ce906de313c2af8cd6840710ecaff8bf6810b1c5404241df8256057c12e8aa482bf5ff40ef864281df075423e836e806b020446a8f7d000602bc73087a70862205c40c848908e625c401a864f00b203bc1e4815f0d4a080c1a783472b12638418f434f869e33921a3c439184a308c6188c1b185e3084615837727d5057e35b998908bd03be001808109121e9c730881712e2392c40c803508e620442188f7d015e03bc0cf819b0d4a590c01f9759020a4d9454982b531e60f02077c003010212243d38e61102e25c440c80350c9e11cc40884311efa227c35b829b331215a4d1a83d907ae00fc9ae8105070e67aa05ec3db11b5020600183db09d500de0408afa800702bc0778f7d11aa000c05e815f091e00dc4c28b1132a60fa41e484ad13ae29bc60e98c530425ca421e8a9f05a1095e3d299fc806f02bc07788d5000602f40af848f006e0cac1e484ad0ce22abc7be82570d4a07fc1a38b0901d622bc3b68355069f324466b8cb3011633a21a3d70d068d095e3388f7d113e1adc3e8834f1612095cc5f88af0eda0d54202cb0319450dbe6338c19082a313a1aac7af05e6288c4e294570b1a063a12bc8111152095a1a7cbf518c210ec672434787e60ca201bc4ad0ce22abc7be89d714de6314c1080370d4a588c4128adf01d662fc194858b156e312c57f8c3d16ba3112194da9b18c103ae40898b6806f0b4425698212d8e0f247be99772d1212ecb1180eb104a00e4bfe81df0c8609ac4a180371569057e224815e859f1b14363907482bf110425682050d6e11dc46a8231086a12b43278aaf1efa227c0af98bf016e09a4194832f09e20b3a194cc03181e3064d498c1484d36a9464e415f895a08147be8811002622a41539783080e057c3e48742817b000c256864f01de02bc7308811103202f424795990686676422f83c8817b10c473087a7095a23547be8477040a1adccc48441095a081435b82312f060624cbb8269102212b4338805902be02f4672415f85a21f5c0af42698e8612fcc3d87c93066151c2c0961b36420ba20afc2d10b1a58741cf8ab718961c7c62240bd99c22fd461785a31891000e07780af092a000c24780bd02be650c13483290d4a035c9a694710a025932194c5a72e761e94283854e84d30d3c4eb94710d4a5cea0afc0bd000603bc05784951cc2204440b881933b2194205ec00301de123c08580af092a057c05e81a503465c9401985c332122cc435b964d317e1e9440888191246677c1ad40bdb28623547be98c7065612542c49977017a20941ca82a704d22b8c184c74f13da27a44e0930b06126bb4179868517d50c2666b8c192b4e313a179c3c535da32ba134c34f13ae09a20afc00301de02bc24a889f1cc21e9c408881710321944acc829b04ad000e2208002817b588cbc19acd12fd000e23b844b086a02bc24a80ef11aa3df400194711552194430385a712fe609cb118817105a207c2e2815b1cc222bc1cc83bd034e1d94153938d0132161c55280bd02c61af435c99688007112c2248435015e12542c480ef11aa3df444f86712e3a0a6c35b856902be650c20387830f4a25fcc108003054e0bcc23e8cd718ce30646b98c4e85e71c54cf5858c854f2a6c5fa415f88960a6c3388449086a162407788d51efa02bc44f8e610f4e10c440888190b265e0c08f83bd04ca0e7c1748563080a09d40af858d054e335c61a8ce915ee337c3d98702854f6ccc23e8a230f0a27745028cce82bf33846178cd1193a336467287bb0c4a1c0a077c0af02be12b446d864d06522124b70832901de0bcc247815f079212b405788db155e2124326864f113e219c21193ab274a0a9c39d872f068e067c35281ff09ca0edc2008a9327420c243768780868f0be46c986b732ee109c4d884e301325c52194c15f05e6123c256864d015e236c1948b11034a068cb9286b70066544c4f799530532606a194c0ef05e6123c0af83c9095a02bc46d8aaf0656193444f886705f2364c0fe8b090652067c0cd81ff07760edc1b599d10e2a02f40c78a9313d2))) (q (ReplayFast.packedGroup 6 0x195200ec01d2aa501cec558cb4803b02dc001801d120601cc1b281432c4669542908e3b0ca1050e1e8839880e7000c00e814305e602dc48199092f060e1cd2a85210ca2205c1658c9704ae01cc3d082031dd60a6e65386931909080e9e982de80e701cc46d4143803a066c0cf80b7120664240a18365320a093c1ce9965072d050e05b801d12060ad400182cb34aa14843d48651102e050c12882e7096a0bac71d87568287236c290865132125e0c56a814304ae325a0a1c81700e761ec9d5401d816e0624001801d0722050c1f1807306f6149c328882d103e080cb4040738006062400e8355054e0bcc14d8eea803b0d5405b99090006236c1c883e3069e0074abe950b04b265cc397873b101265fc174801b159601ccb9d401db212695429087a9003a2b2a1c8c00307223334653869717dd0e4600180b703122b54bc1820125a6174c8b2435580060b2a0a1c14306a90e1e969978322ca174c64b41439992171c47e81430d2e39d21bdc9bb1d62354c34a8e6886f31c7c2e440b780060d8c05b436f906a1c7c3d783c52bfe288c1e189c52d46123a1b1c8d500b50d566648143054d0c461a18449017902deaa980b70e62227c338800306223bacd2a9339102e20b440f83550d4a332c6538c0d18b6325c642879510be10645584355b4aa3bac33886b706aa016c1ed889106c666d4101c20307e50d8e99a836f192d0d56d10859b08f50d1e38a887a862302dc00183470d6e112cd2a852126721ea440b882d103e1cfc02d83db297a224446c848f0e0e0c443e943478e62227c338852734b62c9c32b98bd1dd66954416881f0b8a1ea439f857b260600cc1c88ad50536325a173c7a3102507fe1e8824f07e502de0ff80b71622554a05bc1ff32a6110417380b700061adc1b180bd14de60841a3423d87a25c341f941ffaaa6000c17380b706f208f410281ff06aa099c33886a51dd65b046658ca7181a325c41e885f2e010de611e81890ce21bd4359864d1dd60a9c9d6886705f20dbe133829a85e7332c8578c0c847b0dbc11e86b134423b0a11ec20503fe227c327819f047a0f6c02d423d891e0edc179834b0fd208f43c0436f8d6e0d8ed109a5485e71fc424740bd817a123a173d5532da20b9c05b8003113e193cd2a87a91596153c28382f306a61d5cb9d83e10d4a15b4cbb9a3526f6046456d42f3913e0ba426582590976016c01783e30b26123a05bd553113e0bcc1b780b72d8e650ca16837916220d8c35b988f08f64cd446d4379967a0d3a1b7d6d105e6000cd2a80b1069e07fc10284b106ab59fc46d434f81262494cbb811916690bce44f82e7016e650ca16807730420bcc58886b708f60d1e18488da8653332c621841b18190c26433837a85e70b9cca196c7016e227cc2f864f0006099c1798205091e0b2c05e42f39dd6062433885a505360a9a173d6d100060b9c1028c97275a2364179834307b6123a179cccb12261342173c00315aa3bac0c486710596080414dcc5b19962fbc14d8cc685bf244c66342cb91b2016a153ce8f1c0a361420c8200853720f421d869a8403080469542678536099c20d8d78853737c46ee84191ae1099e6c784151c35097616f848e84af1f042e885d322bd08067478e0513423a420c3c83f06be23a2057c61b195d000e057800311ae23547be80fb12ee08040c3895d25ce196c5ae8cb6830f327464c80c1194505c60c38c9e82cb05940b8420192ee18940c3c61f192504ae082812b318505c60b8918c82c705b40b091a8825755341df40efa3b6072c8ca40af8006554a042c48f030e1d5a040d2af0d8e487a01cd72d1506635a01ac59f0b41001621c94648007000c040933711aa3df401a8731015e00e45578005091208c41e884ad0ce25c1c1b7832905e602145108591138604ac16592770d8e482a002c4ad0ce22abc99b88d51efa1cc4077854115be243c3b597c306c24e34002865681df0dbc19482f30f5e288c5108a1f138a270c991812b010a6adc195848f086a255c33789eb18b9021663c8c6b18726c0c6394039a66e23547be889f0b121254c6185a712fe195c32a9a5b0ad215b42b78603304e205c416881f0ce222bcc2987830072021423998c101dd02161cc82a7010a0c24195848f086a11f42024081815e020446d8aaf006a000c398889f0402004c20e890f04ae696c5628521267220b440f85c32d024cd4c2989932c3e01fc2a3995709be058a12bc201075620b440f968104074cd4be180130b2e0f541de84490dde1cbc4a5420184ce077e6328c4d082a305a0eacc6119c610646094163a7061e849c687128103000c0578035017a02020afc59d0b322c92040c4950cae207c40b88db1122143c04085492e762462040c4950cae207c40b873111b6224438a86550ce21624d2d808105ee3bac2c18551087611f2040cc9d0cd2338a01dc545131100d600180af006a3df446a93371cc21e9c2188811102e195c3bf852d0a4e1254b4e839f09361d0c168858d04d100d605788db07b602bc01a88db000600ecd2d8ac50a424ce43d485470e7e170cb40987b2c3e2664ae683430fa500ee01a84ad015e236c00183ab0d6e192c24c96810b8a12b4325881f105a1cc4c5e8aaf113e00ec7128ac50f52151cb34873f2c3e573423b8b2f079100ee44f890f266a0e44a8582db05ce04dc3b1973e806b) (q (ReplayFast.packedGroup 6 0x1946068ccb199a017c5428c2880bf017c6658065181a1e541798a5d199a236401a8cc9040624bc642405f99960194606879505e6316c0498013199a329c42f805f198e1ebc257843501ce03ecba99aeb1a1e3324511883b27562774661872f06223312073c065181a316c6658ccd198e2a14614879505e6329c42f80e70406343c41e8c9681cf227c04983610026332c6668ca710be17b4cd788df0a023314a7b834910ce3322032c0930856297402f80650005024e6658ccd194e217c52e8c43107e039c0cd8093268630343ca821501f632d46878665198e31c4470829b1851085610a82cb198d085666580e70336024c6668ca710be08520cdc2cb1996066c6068795199a329c6218ad501ce20fc42f8a5d00be331c16f8d0f089e19c410180fb0ca62e8c2f6896300b6170cc3c8fe883370b2c1f040e781ce068402b40e78312332c621883f18b62b541af80e712623032073cccd194e332c6218c5b06be2b540cd8189107e217c52e83e101ce30a45138203190a0f9465a85b90a320d9432443e58f7a5af2073cccd01ce329a1f0cccb198e1e1c1f0419b999631c40cd81a10cca32d20cdcccb18e21e4c0c48c43107e297462d8ad506be199465a819b0f7a0f944958c0c87cb332c6388665196a1e4c1f0889f154e112cc7689bd04ee04a21f0cccd194e332c6218ad5107e217c66382df0f5e289c10196fe812f245404b845b07c250d21f1c45707390f8669f8128878365241e043d58e3e569a094c52d0a5604a401942158f5e08543c396ff2a760eae3388435073b0684b8988dc806b112c01a439186be19821b2c899137d00d6352834b01ae647c2ea89cf00690d663498355898e48521a4c78710661ebc6b096ff142e28544ee89c30e3a27ec2ef88788623004c9d5963d0e2a66a214ec83f14ed085641e8796840b134ccf541438856165a06ec86310925aca02fc05f0c69024e9a184451cc60ca202fc8cf11aa037402f86191996325c0a1866301261a9465a41439996325c41e8ccd194e217c52e8671198e1ebc3c386632dfe32d420986a5158e19b46388aeb26722c44416863d02862b520b6c4390bfe27fa06ec8d9198e03740d08cb5192e198c46a8cca81bb329c02f9851040a19c462d8ccd11aa332cd758787143e2394b3d967f1885034e4ad80c9a64a001202fc8cf00bd031e4c592b68127329c666885f040632149f58a21135a4eec2608579098e331202fc44b111223641c8809307b6219c069805f053a0e44064821501ba4d0c06389ee81bb024c1c880c9042a035c14e821302a60f6c43380d311aa04dc2418adf05bd0326049839107b6219c06980c901ba0c22069d93300fa034a064c86707b6024c1c880c900de0f8406ed351111607ec484857e8193024c1ed99af0a4e4d4444583d50c6d024e14e839101920f6c04940c9b2661434085973b06966b4c1ac409381260a741c8821501fa2354442955310ce0d92049c8d9053a024c04c80dc81270a74241839d072264cc10b89cf023e4d4404999532da269a44f740938906213c46a806f035e6184049835507560bd4188834905e613a491a92d122164adc96a92cd211a05b414a855701910eae241886711aa165c16f439d853a067c1ce80dd81fa07ec56880dc873b067c46a89cf26a20eac31b429d91120f6c9a8839111b20a7499d850d110264cc1ce43e1b2661f7a1cec88b0c6e034e0bc89a701a50a7646a955311160e4444088d9091e0a74c998365073a66bc29380d301060f564848ea70afe67acc4d840081a705e4069819109b267aa1cec3913266235424788d9053a22041b2819f11160e74d18817901060eaed2a85090a4211d21cec39132660e7418f827712050e761c888d911aa64cc46e848f053a22041b287bd113e07ecd2a85212cfe0edcb2d843286cb0e44c998213042a054c1b299e701ba00a4481436581a222d46fb94770b860d92180c2ff060249f21c8c635070f235403240ef882210ca058c0ef016248ea0ecc0b723aa07648bd4293945603da040c6b9010108e611c806284230a4c10842a185420eda0e5c07f00ee16ba042c08523b248e40e5919286f72a2c159975082d7205440e8890803b007491c801d23b2073c86f4113822605aa1b3c76b0ee61fea1b2c27700650d560268047224103be05880ee869f44448f881c923710b9e97191cb039647f212bc36b2e05082e43382f882d70dfc0b54201840206e47164201a3e2070c86840b181621f848c381c7230107363b687750ff502de0e681d3231d02c60dc81b523710216ab888f6803b00748f781b7221d00760dc81c3219d000e00188150ece22bcaa98003102a1d9c457876f0eee1de436f86dd289a009446485330ce20074d2a8189000e128c40a8767115e04f4ba1834f15aa095c100401d80061de43bb87670ede14cc36e86df289a232435b8007094600740428ae1328604f2042c8150ece22bc562401da89a001c25188150ece22bc40e877910560074570813d022e02c42cc85a92e86236c1f29335010a224423b977d05d50076a26882b102a20743b388af1636007446d933507c65d54b11401d96361de43b3995904aa1dbc46c9af506a6158cb0d87fb00f6368a001c00306c60074adb9553003a02dc0d1820a85371eecb7f42038536333200ec003003a02dc10142a786ce0e62101d5530b9a) (ReplayFast.packedGroup 6 0x2b8205cc0ad067e02b4bb783070a7a695407780b8829702b4bb34149815a1b6436d8e328157065c05684fb00aa014436c86db14a229cc5308a670e3202aa077c51b015b03bc3b384b903ba02b2077c485015903162a28006815b03141ed882b01de052c1cb80ad029205fc36c86df2bb61d9c25c9623000e128c3bb87670a9e3a6a0a5c14926a603141ed8bda82930f6c06280ef10561d9ca39839b1f8a12e46268139854a30f2062c0ef015a001c251882b02922b8409e850d020a052c0628399072e05fcb6640c58db21b7c06281392fbe098209cc0070946052409e80c5015a05fc570810501de1d9c40e877910460bac09c40c5815a052400384a315c21b6436f80c504be222c077850d027a1d9c25c88d92c964c7caa940c5800e128c0a58815015a222406280ef10ea05ac7a58fa91f56175c384416b81de052c00384a3102a02b444480c511b23f1400080070db205ac62284a5187905ae43a8007007a5d7451d9013159e3f020a5c88d015905260a480ef0ece12e405688d92c6a169c9a8931f1d8505260778767097202b40a4817f2c463a6a0a4c767015a03bc25c888d10561b6436f83990292098458d8e9a829302b4444888d01de20ac1cc87670ede1fec7e28c391892310cbae8591209d03be24180ee826f1b6436f82e502d503be05685f701de143429440ef91aa001c2518ae1015a03bc09b81490a7a17dc4678ec3000e128c570877710525134328833d029629143de86b682935eb446a8148826f223400384a315c217dc13388d51dae222c3bc882b0ece3b0c09b802507360852133c5f726a2001c2518ae12c36513446a8ec282d70e4c1304149ae863a6a09bc0070946207441488230db21b7c40a9491155503be44480ad829203bc1ed816b000e128c3bb87672c4604dc03e9743015a152c2ab414987960f6c0b5882b02920e64bbe8fc51885052607783db082605ac38a8007094620ac3b386db04ce1624056951b0a1e01e41548149328633146638c432f961eb455d8cca84cf001c2518ae10a8103be1ed816b1056103c056806b054603bc1cb826726a6051c467800284cf0f6c415816b081e02b415180ef072e1d9c25c851f10ea131413343cb87b605ac20780ad054621d41e7816b015a0a8c1e58875000e1b1c7b1900f1faa3ff42eb83810df91316415839b000e158c3638f63201e3f541c0978881df001c2518767081e0f6ca8d816b015a01e4287814900fa147c26283db02d6103c056851f11aa03ba28fd44d0a3d103e00384a30abd0f3e7a585331f520f3c7d142678ef220ac20782670a6d03be1ed816b10560aa43bc882b01dd158e415839b0a665d6a2afcae10aaf5dbc2a045558d8e415a2a2c5d10bae3d8a2a0c0070db2697464b4537800e406c7aa94a11f1d14ce00384a31bc114a6415863702f22074080451faf96554a05cd7cb01710b1656182c48a33047c492450b9db6332209bc02100d204da283d39907e60edc438974c89ff5184078423d847a0f443cc8013047a0fccc6083b710e2252a27ec3d107e513ee036806b1b4511f6143847c897f1d0c25f874d0df2143c51744ebaf8617a2274c8211629139635a804b0d6d06a634f81a889c7132c174862f27b2097a23ec6b328261ada099c13315de462a22fc93308be435c0e4918c88bf06dc0da90b8878315bca6f434187820eea050c0a10c9e06a20b2c3b72e5209fa0b1c0eb115d013631a800280130d04a458955126e0134023800908be11f4855401982ca058c00c922889bf046449244cd80462b6225ec8730779098e54193e104c512ee0ac88730586698cd72849481ef21cc07b4427845a08ac21344b59b1a0cbc6e344b3a2a64a4c1c0925482571f9c09544b1a8de5534a3644a1915a4f4c44b445b90e6064220ed5fd08b61072077c46d01dd100e450840289375e8c9dc449980661d64d8b44958c1e01543b0442782b2109a110c159044105be8ca921f2456483c57690e082cb05bc0b2446590e61192213c87333021194416842688fb59b4875447b8db614a223ac6330c62020a232c1592bc24f5a231c537228e0df48ab445f809a011c880445b8d821afc918444f8a0216ba213c6172ada2422211c7c53485107e123879105ad025e0d08096849321841244065905a16cc2638861135a4f3c032413baf0604ec2e29338883b4b443659234880f10e439c9abc880b10bca3844018342696a1f4c61927550f96424873b0196142444843e18f0a1ba21b2c44527ba120c98d435b90e267acb0e84d91009040e081835a862f21c418b42dd8f6e131c4cd89dd0aca39446914241848209dc16e85ad063d0d263c5832f055a0b52188c71f15910bb6369875485bf0ac421c88b8840b1ccc102426d90e209b2137c7ad0e3a67143808265098209ba14dc2652c7909b63718962842b0bb4219420390ae68ea0cdd37f09c9050e507930b28a2285c4e289dd10ba1c042aa9ab481cf0d7c136409384b22662039c3db2cfe050c4c8405780ae5ce404980571196332c2f980728127015c46883630126329c02b8cc719961e1c6628c850f62316c52d8a57119e33244199a990e3a54bc4ec93cf13ba188c31088e513da2824c5987db0fb269eccdd409380ae119402b88cb1996015cb2786a700e501962f88d2280bf1b542dd89f880af0d8c02b805f1d1a024a02fc05718b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c0838082808b025402244dbac32635223dc69f15b109e6467805a833b50ac23d403b898e00ea0abc87328ae09f495a87cb04f20afc26d819d119a055cad8455f80ae2fba2acc9f5305e33043478c9086f70ba4265862f06f5155e15499948aab6174138982a8a974b041bf91768a8b0ab419785ce8a8317dcd7c453d802621fc210932c8a6f51444fd86712a610d6ecf5805506b500e601c972d053e691a275c4eb028d14d6342843b082e129c11a8a0f143e4c5a287d5510a1e0382299d45119b10a0e21b843d18cd081642b95b3033f577ca4c40e790b2039a041cc29162e14cc61a8c29183a020c20996fb185e067c5fe8419082a30cc60d88d51862215c0c984fd184a090c30f83110409067eb7d8c2f0106104c2998c35185230740cf8c1b082e30cc46a8c3118460a0c610931f184a19f43339b03183e30ac292c84d317d0a0e0418c1d033e306c20b8c3311aa30c46118b610a6630d442b96fb185e104c6149ac3040b3df4615419f8026020c2098c291cc25a82067c0ad028e5f0c29240838a6630d46148c1d146a14d49858537185e14f461883e7094e30845ef85270d4a033c22580830cfa309443993b934c60564995850309ae067c5928292810714d42998c351852307429e8c31094e2f7c98583e71842149c3528537185e033c42b9349146a22dca28875b185a21c439a8205010638d471d835d333a0a0a29ed7090a6f14d44d5930b0a6630d46148c1d35da129c6128bdf0b7a4ee422586a102b2130429b8c3107b6095c3299981090e04940cf826510a21c146164537a61614cc61a8c2935da30944d583e7346e308447a8c2c8a6b14cc61a8c29140214a461988d51862215c611898f29322d841e187150a6a307c3d29acd2df630bcb658207185630b44268f7d337e1bdc438842f08da5cb41db87113082182477845359846199c6144533919630cc294d675185114961e88506892f333432e8cc0864f1e5445341df9816310465b82470621073e0b58cb310b633a20e2c243092d057615c8ae4816f073c0ef40b18162057405b40a3864e071419380a30d121a4468b451f8a4a2584019451b85d653b4a37450f813a088a145c26d1545098e04c939a842b08541458fbe838b028c0e240018002098a23ec00108f914360009a0888070004201412b800204aa105c0010415142e000936689f7000455e42f980020be2162c001058913de0009a34898b0004c31431980020c62257c00115190c8e00083228087000402143dd80020f72252c0010c750e2e000838a85b3000416c41938002064a046c0010119103e0008d9c880f00043a243cf800220321e5c00128690efe00096bc873700049bd439780024da21c9c00132bd0d1600091be867f0004425433d800259a2175c00131d90b9600097fe85c700042ac42df8002178a04ac00101290aa6000962c854b0004c2942a380021812090c00102410a3e000966a84e30004b24411580020452133c001077d098600093908237000408d424580024e92111c0010f010866000882e842b0a3c7c3421182ae1252100c44926e107fe45b945110be32aa0f5c001113e082a018c02b006214ac38541d9884217920e8c7b50e32344a0e7c9b31802105c5ff41c59ca61a5c68c419b939665720cbc37f22d5039e369871d01cd061e469846d120d02de05880b703b21f848c0418598c610e4618416b90ae6cb20aec1c703b105260a4814b03a6071c0ed90c48297052410091db039e43820a4c149029607448ea414b837607148664149840248ea0a3c3d115bd04f60009a40826f1ebc3dc8c8a81ef28ac07b4123882e061a08bc7bb05bd041e3dd8406810318640404105a602066a05bc1bb016d03be230890c818b0d1438740b9903e048a056c42b03fd02aeb998b12807b399c543403b90c226ba012ca970b55003e24488c280131e542574007851a25ca000c00104320772000c00100d201b4056863f0155000600384a301de2b8405c850d015a5f44003800100123f0427b80b9094603bc570850d015a3d2c31f85d7030a05e47d4800f1eda0a540f54009800e128c0778ae1044602e2000c007094603bc57080b90a1a02b4be880c50e2a001c25180ef15c204f408280b90a1a02b440e88290ef220ac41186d90ece2054ab6863f030a05e400088af0732554c555944d17b64b22000c0b9015a03bc06280012fa6554a000c0ad0c6a008c00384a315c2143431f818502ba1b6c36c84f70e2a000409e8105007a1dbc3bb882910561d9c36f86dd289a1944012803b11fe1a7c34e8eef0aea4d7c17182c72f962a7c122839b0422160c236843b00123fc2062c007094603bc57080b90a1a14bc05697d1000202b4003956d0c7e03140bc8f691f06175c70b827120b228f482140ef81de02e40568635309655b40628fc1020e413cd6c9635263e235c7614107815a001c29a86c9060d03160568886817302b400384a30db21d9c36d88150172142c0a4813d022e19a432d85d1018a5d0ca268107115e04dc6cd8cb6820f02b436c86db1daa041c38c8eca822f02e4baf88d7015a1b6c36c80b90a165dbcbaf80070946052408b813d0eee20a4aa9944d0ca21ef42d4814711a21ada0a4c0b901df03bc46b814a81df02b436d86d90a1618040a4866b194102e605c80ad1f82155402d40b9815a001c25180b9067e) (q (ReplayFast.packedGroup 6 0xfa0a5c42f005e060c0ce814b1cc105460a8800e807f10bca179565091a00fc0c8414bada210bc46a805b28e206ac3ea884d0e861692017c42f030601b401788111cc100be21782670d66235431a805b005e057c24584ac805f10bc13386b32da206ac46a863500b61a1444d833d0f4e00bc0a5848f068a15c4597819f247500be31a805b0a3a226c19e87a7285e5594173884700865be401795d685cf1a140c882e70f9213c4286843d069d099e46a98bf266e0134408881909161c6c1dd403f807e05d4239406d885e08140368182840b235498f8479009901b621a88d5085e016cb6887d5035611e423b83b109ba16a42d5806d040a398446a884d0b1a168c8ee86c923f508164d28a1f26461a1421788d5113615b413384311cc23df415580590b1a168ca778c4b040a30f2036c42f2da2226c19e82e9128e020c21788d51cc23df42c685a300d916ae44d833d0f4e2c3c1e099708b531f5421783b109ba5b440d588d500b6398442685a58d0a16342d1920089bb10bc46a8f7d0e850ec621787d51efa11e421788d51cc20134ad4940d09ba0ec44ea98cd09e9168e34280590b1a063464a804f19790c1e63e83070f4e235421796d10b42307c6288c790872215cb9b8a21138631ac1038b61293231d4b65871533d6251463945a18fa211241a19aa28b3f502c730430791aa0c1a2cec43b1349152e2a592d285430a5c15044958ce21a2c439849485e34e244a382f087a70f4c12a83f28b371c5438e996e89f31624338806a863313e464c40ff81fe0c622ccc3d126e20edc439991086231e1438f88350f5e215c1b084fd0b92090c1e283110d7e0f822cbc67d1c5e577ca2845938842110429e83d1028e6444b94458790da4dc22c0c11f0065158e63d88cb18f915463ba876d01fe098225cc1830aa10b063dd9b3e83070b045fd8bef03062f9c34084b9010616045f088d517ee215c2c38bdd0b262f8c21285628b2710540b64587885e158e5f482c117f62fbc0c18be711aa2fdc1f38a23138a199c5f298bf11ae21345fa998d17e1060e25c808317de16045f082c117f6161c2c98be306be158c5ee88d5085e2fdc42b80d303122fa432d8bed266e060a2b1c58117c2164c5f1835f058212e42c385628b270b045fd85870972020c3dd88d517ee215c45b8a23296e16047dc8bf117c25b445ee83d511ae2fd22c3cbef05822fec06f867d0b0d12e65f782c117f612e434080df0cfa2f9c2c3d31f17d512e625c8bdd17de0b045fd88d517ee161c5f387b907ce288c4e288d717ea1e2c2c787d90e2a1c74b1d8bf28b0f235c3e882c1264223542248bef17f62fdc42b858117c220e45f184b917ba0abc20a835f11362fd4a1f8a231442287ca5b89c326460f541fd8bf103121e7c022858717e6081c5f44587a56a645426c84ec89730d0c25c82b326822c3c4ed44b985822fec5f787d117ce1a043e28bf50f4e10bc25c8f7d17ee2fa45ae8bf08b032fbc2c08587359a2f922c3cbed0cba2fba2c0c8d517ee235c5fa842d05822fec0c98beb0cfa187c0608f7d17e10b061608be8859f0b3c13842c197de232c3348bf8803f007c160415d803e05720abc01f02ad15fe00f89388af7007c3a0453d803e14f2018c01f00610a9e00f82a6830f007c0c3415f803e057a026c01f0099128600f84a088eb007c23a4499803e12622bcc01f126900d600f80348007007c0014573803e2bca2b7c01f164902ae00f80aa8a77007c4cb4533803e1dea257c01f095d0e9600f83a4880f007c2034529803e240a28fc01f0d5d13b600f88cc89af007c29d44bd803e231a1c4c01f0711124600f887e847f007c11f433f803e0cfa239c01f30510ffe00f87588637007c39642cf803e1c9a117c01f0e1500ce00f8032843f1b1c36290dc835f0b3c18d41a784ce12b20cfc19f25c61b2c96f419f8d82087a098c78b0a8903c6046839880db2c048f3406b8f5e2c2a034c67d35da14ca033c785357d014e4c1973680a3215c5c9404f878a215c0cf402188766bc200fc06d00d2019c11784ed14f629740368a2d00d6008400f804f00a2014c0e081a729a60ffca38849080a701ac2208a5d09da29ec46a8a7300d610d44658a7f0ce256cc50f932300da28b40298021003e014452081a70892020c236847301e229543598a0706ba12f2078c4ed14f64cdc248406d889601ae2768a7b00d2019c010801f00d601b428f85291196235426b8a7f14e603c442b81311456069c0d7982507860f443508a491472297452883e71072187caba40f1809e014407896b7145914a626b851f0042007c027805132661fb4516451f8a3e28b429481a114aa297432d8a4c86df1e141b7452989da56e453d451f8a3e29ac27688d714f5147e0d9806900ce08bc2768a7b0a3e28c43c5898511aa29cc2128a5d0d0a0dbc7dc8a608a3f109400f82b72a9e1e9c7dc840934c9135e2458a2a871b1e54264852880eb1a341c6807488d71ec4d5c42c1a65606940d185270d3a227c3e187990446129423582c109ae147c56b89168ad728fc109408181024abc35e921c82bb004c15c815d02362b6a137c26f279e27b406b856b2e160aacb52456b8da61eb438e826f13b24f3c4f089ed0a2636d2057cb61015d015602a803109cd15a642299868a871eec70140e18aa603842a145658a02592a2b1c41517f6) (ReplayFast.packedGroup 6 0x1ac4f4867126160f8c1b743b18606232c64743498606323c3d7834887571c5438e963b19110dbe4a984b8869f2354646434991963242185c52f0b150c0e3368c7e85cf31a46918c7481bf037c28f867485ab33243408c8c858b4f8c1d588b685776c6cb1d8a64814b1e9444d851d0f16104c2a680a505aa0d2415580830fa2088a146c9e50105063e3d0818e825f147c642406186c6332a024d63b18e90036024828d0702259c09780611222003447d4131994e0dbc0ae813084e300d425c426f84da12e2101c7bb010505761008cad11ae080465688d904e20804656826f0f3632c462b8caf10660aec04184390406288c50f94b7046a30fcb67842b06c2178465482430da21e341fb86eb355232ac25185130f7e153c0ae889f05890aee1df815c84e3302462b8cb108320e341008cad194e2364657883302ba0c9c507930b094e0f9c25c8035190109be6588c6d0cd6329a100c075194d07fe100827082bb329c03a8cad11ae11ba098c8cb1965024e3be815c80eb01d45118093010608041b7409380ea288c4e281310f5e024c62b845706de10a4604832f356e31b4c95812c81270dbc21c8075144627144a888d5195e024c604878b065e2794437846b2e16099438a8c812c5632aa049c8d5195e22c4017842f18da6a4c7be8ca880eb07fc9f2816b00ea23546584075826207fcd998671116203ec1f18c5700ea024c04141ff80ea020c09888b10872315c0ff867107c603ea0ffd43f02d623541b7407582621ebc23082bb03fe50fc137826d2c764ad413e87fd02d632c464087150e5e1304b1e858f0cbe01d46548c3f194a31b41f09ab3048e302215dc131116219c407d8681190217b4293826d1d421274c1240938f0e04c42258439150a0c2c9f2940f181230fc42a816b1956024c03942718262282451182bb010609bc13842bb944604c445888d5195e0f14b9b867101f610e41f18c5684df09b464083e705cd08061008cab057604c423089c513ba1ebc45896ad13f631b4260802f18121e2c181826f0fb232042c4851d14bd08064e282012c7628a4636426f8f1604c444a885d060632043e886a504de0b9a181c78b35820aee38e82e684031e944e2889b02621f2c1008c090f160c0c2908223057614a43528c81359e58ea181c99b02621ebc4588ca501f609b495a8c8109825b72100c8b1005d04c60988c6d0cce324a098c36f0606288c25c88b1069e0804041843d12a200bc4388c09026256b43e48c8086df0dbc6584385887600221b7c66919250d3e3d7868503fe28844e182719956235465782071925080665987cb0606288c4e2889b09721a143d7840d2c764ad4438827d18ae1c5428296ad18da4e2c1388c090322080461f430389721a141e282e791aa32ba10fc1591d1108169658ca283bf235462541b7843e449436490de831f1474252412d930a04b464a88d500b60b9c0c789770cee1e143d789690e3e030451189c50d8a1f620c7c12d1f723262096c8d5275a077c212812d0cb6654c173818f130904b632d842532a623540ef8d47130a0b9c3d788cb1aca04b445b8a23138a2544102412d83be23544658d65130a0b9c21288550cb6351c0969321036e5b449e18dc71446363421e813083bf3ee446a805b0cb6235402d8cbd130a0b9c42b84250c4a0da42229725081656642ca81de85cf235c64e88d500b6235c4ae42b78436078211bc8531939063e42b84252da24f0c70782b71f722c2411b871f031e27b44e182e6856f5b4421293c31c1e3ee411b8857056e2824173d6cb16c2325215bd6d1084a4f0c7078fb9046e1c7c41a8b09265a0aacadc809f08825c9446a87af11622254a5b89c51b721b9cd5a8531094616245258385285a59c4b0c984b06de047c24a42379612215c6e28d45181e10f44a9832f14462c34a5b871d046e21c42a242379b1637bc1ea8ec6840b23543d78dc72db610f415582b7096a36347dc9573060621bc7648e5f04ca1c5438b962b1d9906de1e2959d264223546e34191b51e10ec39c41718b1e21743409af6805f14bc0a5802f359a10bcb6888d50f4e0d8c0b88521317e101499b8f7d00b219c42ba818903220d7c064808308920d0cc7585d5063e08dc12f40c981920b020c8cc4b187a311438f804e82e30d8c0b88183987a196c62041718cea0d8c46a81710cb632f4d818f7d196d05c633a836311aa327c63f83c514462714cc68f7d1931052e01788d5085e33a464887b10faa1e9c65196d106c6052c2c7865b19821484c5f859f266e3df435b8cd71236128c2a3854f0aca4edc28c84f48297328c1b1865b19824464c65804c805f0c1c017842f024e23542e3806d80da328a093c205263e099a036c65b198100be183889b067a2354217802f089601b402d81270ce21a94067816b015e50fc51089c302960f0c4bb815f931e21f441c8c3c829710bc225814b01d639820a5c8d5085e01b40f9804c824f00bc036844b085e5b4446a889b067a51c402d8635010603ec05792e308720172057c05b015e05c2036c44b2da2235444d833d319621cc3558159033a00fc2459a7d1d12049c2b5403f82b21194ab6845a805f5b4444d833d00da060c017814b165e10bc44d96d10d3a06ac7be88731682235419e87d50b5600fcad4940d13aa09d425f403f91aa1f543a1858d23e6444c0db923d0916))) (q (ReplayFast.packedGroup 6 0x77e2768218817f04e46268363027231340ef8139189a30ec11f8c3f051230dc14e8c4f0c3e0f9c51089c3135a288c4a888570d0228dc51d8c3d02be16d49a793c504920b3414a946b0982130c6238c49302a4ad401780832d4e2ffc21c80bf06090a2661d81390512313211fc139189a30ec11f828991ae0a7462783e714462714624998d1f72311211fc139189a632c25c8c3b053a313c1f38a1f2646288c4e287a5186e10ec439823f189266340178c4517fe2134157880f079d08fe14e8c4f10e604e462698cb317a012c77885bd051208fa166c9ad04926a3462342c9909204f214ecc3d11960ce2144c84d188a1b8443a88d70bb108fe0c48671113e08fc10c8c3706ba13b4064809f0a16020a13cc6691879097646b8c4884af31ec0438ce282d3150c34b8a21142626b40e485ea82230444b30400d82d20b340064241a50e4a7c17e9110824710ac091421d8dea13da105c8351d7501161cd804484031df42a841ff889a161a0bec1fb3601059e44d817c82cb0dac120403d87fe00f2032c81f00c901ce43380728157227c0554161ae5a0f941cf4155ae4a654c0b2414388c6268a09ac811066904bed8988da824713f41e8825c81e304d4b62409181222b9a065d28d2252472c9578aed258102a6144913e80c309e4008c3632aa602a41b080cb01e2020c1658ccd0022316c0308cc70f0e064c0918057194e157c6619aff10be1a5c21d896b0826051c2248379322259fc66440cb999a02a40658193025e217c65340cb815200444fe80cb146504be1658cc7199a1ebc054801118b6018444f8193194e157cd7f8385143e303447281231986531c20983ef0285048e66682cb00c2331c3d7801118b602a40c9855f070a6a1a078c2cb198e33343d783630022316c0308787099210e420982f3024604bc6538e0310be03c41f789fd113e050e51080a900c20b2c663878711265b3c1b08cc30da220ec1bc89f9199216cc10540f1999a0b2c66387af0246004462d8439025e329c7018a23296e1a5c42f81b300c21e1c1b184c905e6104c05480c906ba13f4b6783d10486330c1bc940319921c5443399e301e21bd41438f9e825f0d8c05481932aa5048e0548bef01970fac2af40a98022316c03082cb198e1e1c1b18ad50152020c13c84c9199902a662180610596331c008836315aa032c55c8a17138a2774091875b01523034159878708a2233c2f38cc904ca6714a2b8cc48197048c3af875b015230340308c43107e00441b18ad518b60b2c6638787199a2ae450b8a15141e69bc4ee89c32616331442e945102aa0a743388bef0abe16cc5138159025e21cc5488617028633249d1871501965f02091c0a9181a0184621801106c62b5462d82cb198e1e1c13c8ccd0f5e048c55c8a1b0312285c21d9a6f17de157c662861d025e223c65a40a9815209e466640a98022316c157806118860d8c56a82cb198e1e1c3d79329070a048c1c68a0f17de157c0c49a590afe04bc65a9a2b1989004602d88cf015206ccb688c0d0596331c0088083065e0d8c666843d088227bc1ed8309022e5cb4be18c430652268c24184b280235b44606836900c20b2c6638787057a11540088ccd0f5e55dc6219329142e283ca5b89c52616515c662945106e2330c02d886713de212413b833f01be03ea008d95308265b4460682cb198e0184cbd8011062e099466288cf199220ccce296eb064d045eabb84210882164c4db8147128e1662054cbef0586157a043c0a9010e32843358c9681eb1a841ed81590896095c29440e981d2021c07a88cf19cd03d6074866d119e327a074c08710ea02a4650866b00b502a6043852f0cda180403040879196011e46a88a3008e0184029c667193d011e0238f7d1146018402980870cce3262043c667010e6632023c8ab008d01ae4a484b8808f10b421784251196104c46a8053061614bc1b1804718c630546258ce905aa12dc0c2843b097201ac0119a63136901ae6748c4b14e229b460a87b1039e07fc45b8ebd1c92336c669879f0515011e1b1852f0faa169c216842f084a232c02985150f620c2c3c481170cce01ac04386470fb211ac38a872b0e520cac054889507ce1a045119049132a266c4e8848508fe24842b0855d275e491c07a804702ce0d3a054c8cb1945021e4f4930b07ce328a035c363119610bc2168667194619c433385150f621e2444a885707ce01ac5118a21143e2894195899513362714c8089ad1386239c49085610aba6ad405d804701d21cac39481612c7e23ac47c8981066e14fc04380a9065e0b24166808313c23f3cb96846d063d058642b86710c561b342798161043a200425c85eb0d4208020b3c92d26a6059a1a7c8eb2a2a260416483370a7d045e29787d50b4e104c02987b1061619d41a786b10a2a1ec43c4852f092e19744e3889507ce302c62c84b71446045c1578435138a020ccd3815719710d3e82484970cba0f9c605894f18b10d2643285f735f216f4b7386130d420f72181da630971014e1818c8f069e0c0c647830b076232441b78c5300a630141d5808308725a7cd248c8680a70ec41b78c5319220d24185878900a60eac041405388720cbc02943ab8762324442b830b0f120eacd5a89ed138631fc41b8b6110f10dbe1d88c9110ae0d241818c8f06161e24b688c05025a10941ef832f0fba) (q (ReplayFast.packedGroup 6 0x199c62a40e7885e398205fc061017e199c64a40bf8cba018204dc09b00c1029664c866f180d026e297826880bb00fc46a805b0072014c333805791ae3272029c8570f5e199c64c871f2d5a27b44f489c326160224b658969078a01d430c8c950d0a0c0a022c7c910e20114224826d28564ad413e84d90172077a01fc8cb00c200fc3338ca2807f232c63e803f00a6015c46a805b0cb6328a02bc7a5113200e446a8cc119ae328cd66813b017e213441b8f7d11ae0d7c209842f090611fc6728b611832015cc658cb3039e18d42da80e719be0a2c041832f22aa3fec94a838111e60a0202bcca3007221345b088d719ca3df423f8483085e11b42429acd017e14844c288d50f4a226444d84b900ae32cc31a85b501ce337c438824500ba195c2a4801d0172026c0b3405d897208743e4992f0f963244d38808280af2134ccf8ce51efa14843d2889b0b7a3bc4025931f0046101c3168c910aea64e41cd809f324e69c4b2193b50106599cc3f403f807e232c029c98518cd00fe46588d71146158c672803f040a330201fc03f0296306201fc521359a226401c88350da22354060835f07aa00fc4e681890cae012c2d981cf11e500fe1af83d5055e1054a41403991aa232c674803911aa235c6708cc91196305464f866700b900e601c82c700ae235446b8ce101060cbc02984b90896029401f96c30106235446b8ce10f5e332463181850582288c50f89c526466adc4ab9acd18f100fe225805711aa3324338867d05aa0f8c09885bd02b221cc47a9a7d007d029604188d51992104c242842d084a120c6258c63030a485c1af86bd020d014e46a88d719c200e4041832f0f161ebc02b8cc911961a1421e959d144625344a889c52b5a6adc3ee8c8d18f2162405281268073014c01c932111aa235c67087af19926b346258c6309721a140c84039a6421124163889500ae235446b8ce11992232c0299acd0f4a632c6258caf04ce29b45388c6335da104c455835f193e2884724880b0ad2334c66d80391545014e46a8cc900a631e202bc8d500ae32f202ec02f18f1015e46a8cc90cb6235464f400b82de1b2c00540078896001c10f4055a6325a6c20f40398d4a149c426879f086a061401c84a1358a0a2ca249a0e80770e1c003c48b08f21214018822b07d6015435086ab000e3b0c06088d7090e03ac07885a700c208dc2c58ab71cc25cb2003c007090a1e9424584790062058a003c05503ee00ec24584790062123411688db0f3602cc02e8007010623b43e284b10af20a24b8c80f6800f00c4245822b08f203c402a81f703da0fac0608485091a0bd402b814307060bfc87f90e72196001c853405788f2122c243803100ad0176018848b045611e40788487058600ec46d805503ee1a841f58061018212146fa80b728de020c02e84390286015e150894709aa15e202ac48b08f2109a01dc46708f21ab4b27848b007d00c60ac81ef03e21234018831f03e6065c01d82f3010500ee02b805503e6079c0f8803b006207c4416881f09160ee202ac1f103ce07cc24282288077015c07d839d2c0a0bea018c485032e07c40f781e703e612340ac8153076a0ebcadb83a900ae08f4018827304fa09e42bc80550a662d04b99805704ca04fc060935302620a9c089933302c251bcac588db039e1dc43d597fb043216cc120806919be00ec6484241944226b405785ea822704c4c7582410b66044a120c24118be319c62987b50075044e08980fb018e090405b805911360862089c1290cb1015613e815900ae0ea41d783b50a061404c8f801500aa213c273849d04320be4060935300b2152c0898241818e0fb4527411382c202ba018c48d03e6079c0f8815900ae08f41d495b7076a054c0cb81ef022609d413d85791682015c06093530262090407d867d0cf600c464880330f92134c6e94241810609040b08635015e152a120c383018e0bfc882837d21d9044e1d48159128e0fcc060935301060e0c17f8241018e293c882811321610906098805701f619f433d9a5b192108f61d495b732f6593c72c88cb128e57341f980c126a602dc11480c6832f12140f8848b047a05641da8b4101824d4c1208143073e0a5c2bc83e5032d090606093532e5a050a11ec061090a07c40f781e703e6123418f8083048208a411e815901f508f60f981e703e2121403081ef091a0c7c04182410452122c1ce823d01ea04c433e867b1da2324217dc131054f19f4686423daf860a9c0608159032f02bc31a92b9032e4b12114d4552e7208a40ac95b7026108a633d86731905088e3f187eb04450426abb82fb021211e4aa7957b045208f217dc3d108825c5a179c30121e60bec87e417f82fe000a172c31919390b3625c8083265a0a0a15fc5b50cfa0bb214ec3990bca267c092879904390a5656f80c085130afc19182e5064909e61b5959484bb5c94271423f85660bbc3b4837a84231634bc08ce0833f5c941134183833e48e46c0923a8233046426f86ce82bf417c83481bd20e504e6013802d10e60842045cc8f19ce022c6714111a8a232e2060c061030602fe0308279189a097414e8c4f00c202fc98f8c3f0cfa04e430f80c1188a1e7c426829d189e018433e83c51442270c4d6861f0182311442b8c3d02be4c4c02799d5052a044209ccc4b0272235462640bf817e30e403086671879) (ReplayFast.packedGroup 6 0x1562051c0b12f86256404ad1ed037248d2049c15b01720f6432c80a3018d00de0128ec2803300940a481b328c202f200ac4b9002a06f410d8061006e0f24363971d221d005603086c7236d002e215814704aa093c00a87c50f7e09fc3ce88d10eea11f421588d906c20e3cc8883bd103e00649e187e706a664443b984cb2fc6137c32c81c10d162fbc106816f160e002c31a80ca803305ec240959334fd005621593fd0856093c01c83d10296141c23c842b06a6051c46888d9002a69fc00c81cd025a61d4001401988560d4c00a9a7f0efa0f4412780390296141c0a388d90f3a0b1c3f980ff01ca046400c83b3128e024c17c849d0e190066126801906e61f5414284b914d2523422f40158856052c1a981470072234412c825511b21e7416d84df2fc611f40e08bef002a206c4388095016a054c3fd40b58e925e1403d81a7016900563ce88d105b611f41a9842b028e093c46c801302a65bdc00a822305f2046c04a849f0065054e12680028297051c68584490902048a09dc3a732222b7a096c17b02fd04a61af88931442287c4fc88e50ea1049e1b48455077504860128ca50cbe32c2089cc69010e322a07bc02501ee3b9433f8ebe81ef009434286971d5d03c601281dc81df0484c9e40e98b4e12b2073c0dd3251038e1f2825e81bf06bc07181b681b71a0c06d40bf8efe1dcc296852b351213b409485c50431029629387d10711026e30c86c5095a07d496f408190ba0dc4a68943e80d71a9c0d6405d90be16d4422952680af06341c8405587a20d8443884493325014e14f8adc809f03a463c404788962292022c7cf27b500fe11d803f03b6071c86a403fa1fa070c90f4039b222051a017c8db004b01140129acd0181009646b8045007e009404187bb0072215c44a88d5005e10940968fb9317e51c499b8061102219c40d088b70972288c510843d296e270c027805306ea0154b6880471826334498c85cb0675011e51189c512a2011a02acc9d2da20292029c857131e0b92027c03f004a020c3dd803910ae235446b8045005e04b421294710ce222dc51189c512a22534a5b9337034262fc4088fb90f4a5b4425c80610a42011c6098cd1055a0152023c43d0b0a303c43789e52b5a1c5410882652c3a321a017c04711ae00fc01280830f7600e442b8061009e10e40a293e3082610547be80530cb600bc64e4053992a32ec1bb8cb6805f011401f88b1005e301a027c0450f4a01644578061007e235c6308039008e31641f88a23138a2534a5b802501061eec209842f18020cbc3c583d500e2071462e404791ae01140128083007200fc42b88d500c2011c02c8c61317e10bc242848318020cbc3c5804f046213e4040404f804618d2023c03f0f7600e442b8439056205149f18413143e4cdc991818929dd011646b8047007231dc022871f18e6213402780e71805013e0238c770072011438f8c73004a020c01f804f18a210e46f59a971871013e0238c77008a00e438f8fb918e5011601c803f008e31dc01280830f76215c0228c03065e21bc3c589e9161a4c2c21c843d18a212e4162812c808b00fc0238c7711620c1c0088039007e011c63b8c690d02013c6354025808e00fc01c8061008a11240298c03085e1e9cd3783430b4200942118c7518d2099463b871d1c460f9a029c8d7008e011401c8053018200fc41c806110ae31dc3d7878b0092017463783f11442015cb45405d8072011c022803f2642314463b80490f161ebc03080530182252425c883900ae1f642c499af0b15015e42b89ed13d2270c98588790d720f12024c7150e3a0122022c045057a110c2044045808a017402b404580ba00e402980c1107200fc030806b008a235cb1d8c6119b20d7c32d8949197612e4c6582bf02b9011603582c700ba1e9401c8053018200fc030885711361c54a4c8a09140252dc98595a707ce235c6308c8b19a2196c4a4851d109a667c65d84b9008a632c3528ea080d7017401c803f00c2215c44d806b2932280498583e711ae304c19e8c8a80d7017446a871511ae58ec6098211085e149202ec039007e018442b88b1005e017404d8a2100d6270ca4c82070e2a58ec608409b80c200fc4588039078a6bb434281310972632c06f406b8f161f5401c8053018200fc030804710ae23545118a21143e25344ee89c32646526431382070e2a1cac394963b057608445318c5f27be0d7c157841504860fecb5782d711de23e4c36405d807e22c4017803900a6030441c8857180e01740358a211386166c43c406b807e22c40178c070f5e018401c896935da01ac098405d8072018430f8131007e22c401784490f4a014c06088d500d60fc45118a21296e0f5464c884d13860172035c03900a60304030803f192a3154c65806a80bb1e2c3d787d5018220e41f88a23138a055c02e83c33376326a02ec873018209e4c3f8c5501de01aa029dacd11ae10b401c803f00c2011c63b83111efa31ca023c8d70136011c4268039007e22c40298010808f01747dc80f100c202fc02e879f0a5e00fc45888d502261f5402380f70cfa04c46c493b88227015c333806081e300fc030805d09721a1446b80f101ee039c60940f78a5e00fc4588039008e199c1e28a23138a5ab438a871d2a0661c4cf58c9a81e303dc07880c081ef6a5c02e40f180c200fc25c80391292)))) (q (q (ReplayFast.packedGroup 6 0x9e01285dd003a23640e7806102c6009c0658c9f0cf2301c4198795064e197c1e68a0f192a31fc2538270804f018401288d90bba02bc00e81cf02c6009c33484b90896018433e85dd003a23640e7816301de196c076804314424fac16080b5006a020a021c8370b6a19f44d689c3351a4c4cca780c7027e0f0c176820b01d60d7c02c95c50f326752013c0610cfa17740578635087622ec5108a1f01e213bc4d6932301ca4c4cd9e813f031206d4042846d246500960a4801d919e018408d85dd02962b643ea805f0972058c00e80ef089a21b430f9a4b016a061401281410316016406380830ab6689cd3780551032667a00ec16f08a2017c25c814b0bba2b640b1886d3496010c0608417107e2ae450a89c3004e0e4c04980af003a03c49629233037e46ba013c087009e0124717401d8bba017c0a5816f08a221b4d258ad90faa03c400e802b004e689c0ad807f00fa072c055874b0a32024200ec14b00be17740b780af01e211444369a4b32f62b6444e94ff0156131430188190ab6021c3ea84b9003a01acc4581e32672065a055c5dd015e21b4d25997b09722b643ea889d00fe01f403b817503960074147806b0056689c3a58091810e2b9c0cb404388a221b4d25808732f61f3c56c87d5113a004c1e898c1168201540ff8115048a09e40ad8043090609cc2e1864d006601fc0e5874b015602440cbc2d10092013a0b7c14b0bba2b643ea805f097222740b18083086e0c340608013089a21b41e898c1048a692c0ad804303960f220a5c14b11a2028a0a5c14b038201820a5c8d100be12e40a5808308a2018433f87cf119e338443688330c3e692c645866b18ee0e4c609816f193a0c9c50a89ad2a7a09240e9414b80c2052c4688c8b0f9a065c0e0c8d10381052e0b1805f097219fc21b85dd119e2344670861f0296230431a818b8aa60bd4d3889e32a1a5724042414b8c6a1134971405f91a201840a597390316322c22988cf0f0e3234419885b0c3e017c4538a15138621e438e8c8918fe1f1c0fc418b919e01840a5818b03bf19a464e418b8296062c0e980610cd262bc64f41d380c207163348c9a8317114cb2786a70315070632f8cba831701840a58669192a018432f814b88a65ce405a88cf11a20504063964f0d4e046a0a0c0a3098e1edc030867b01de187c4ce40f7ac76031a06cc8710026227c152405f800e030420984ea800f07040e28373016e031c003805f089a052a02fc43501b20d7c3ea9737089669bc4388a21143e12e40419323140e03b402f818511ea1f2406d86972a7a032a02fc35f2e6e287c99184b9140e03b451088b10196017c05a88f50f92036c07b953c80bf0d7cb9b8a1f2646281c07680050312032c0c582b11442270c4d68a2312a2215c3d7889901fa20e434c957306620ccc02580db00be01749e29a030dae1ca40a0400781b20d7c0e280c706e602dc43a87d503a60254d378083353a287c99180050312077c00381850196079c25c804b01fd079eb698e4d01d9001e0c488f5000e03fc25c41df81b20dcc05b81c5018e0d7c0e99a6f01060254d4e8a210872215c44c80db03bb270c41c8373019616d4ca7875d13f20dfcae88f5683a703640e981d581da018432d80ca83a7018443487c72c9e22743ea9a4b0d3e1a9c0c280b501b62b6425c9ab30f52187c041850f34e107160e081bd029603641af844d0e3a036436981c4839b131c05a41c59132046cd3a80cb2bf6036a0e0c41702c506f643a88b1035906ee11a8a1f082e57e4a2c931683731a8ca0e41afa41246640de90e8835b1f5401740e79092039a0d3d329034319a4603408b8116543420841978d4639620c6c7c30c7e63341b38ea682e74d440b9803109d2011c31a408b857a5542012c025011504be012812e830b009412b40b7804a02da0c1c02504a505fe0128e2482f7009459040bd804a02f20b7c02503a9059e01282f682c700942c1415d804a2b4a0a9c0250925052e0128df482930094775411b804a554a08cc0250c0103fe012997881fb009453a40ef804a339a076c025197d03960128c1681b7009465840d9804a3192065c0251941031e0128cdc816b009464740b1804a31ea051c02519c502760128a78812b00946754093804a10ca02cc02519a900a601285d8803302c4be18029028e0062014c0930052071c0e991d2805348bc0dd91ea803303b40a481b3051e0064012886d25fe66dc4c68315099602da00cd5b7004a389405b80ed029206cc14780b10032030404a876d0eea1dfc15c82b3056a09841a2822f0fde01dc24782e907b60ea41d18ad30052016411c841706be58ac6508cbf3306337204ac0251c4a02dc076814903660a3c05897c300326bd40fe809501fa0d0c1a680d9059a027405187650f9215c41788489026a236c0088867030611d407740a3804a0cac05b80c115120b64c1b81432d060f6c5694095804a02dcd7a81fd1c4a0304247823f05de0ba426583c307b60eb41d482cd0f461b0c56982111072145a014c76d0eea1dfc1598201068a15f424782a3075a131200cc025029206ccb0695b7003200a424783d10596025404980b7159a6bd204ac1b301b5024e04a92c680530d2ca304019804a02f400c814906860c3c01281b30292513c013802901fa53a4adb960d01625f0c0a398c9016e030404980a32a3e) (q (ReplayFast.packedGroup 6 0x2340058489033e1fa414e80493192017a039c8d908ee016c24184b906a60d5c24680193016067c24487e9053a0304c64806480d3071c732401180222abc16180b680cb5c5c13586c9156d017e0a1839501810176598973a80af00ec009402d86da00b4439819d068100960fd802480ab0fac009404f90e6282a024c1550505011e2489326807304741e54031883224c2012c099284d00762848aa08027000c098400b891a13fa004c0030262064c08d4003804a217c001816300122364009800b06ba0d84060883f082e58245c98083087669bc25c8a27026e105c41f885f00c201a411281290f0e16d464e400b801619f4030400b802600241ed88d910be000c0b1800b086a10ec21c88a50972020c09f80310686289c2478137082610ac45b80610182288450f883f135a23946b093131939002e009800910ce0f6c42f80030bba058c45d81bb144603044a8842b0016099400e844b364a00c424783430406011a00ec5dd0012058c00981bb0182000c215800b07a602b400e80392cfe112413f8b1f08560f6c56f812d01b1004e00483db11b2217c00181631132028c3d7801301820d7c02484b908761a5c7018a21143e4c8c0278265019616d42b4805d12fa031c3af805934de09eca7787a301ce020c30c8168809f058c00980c10006002402484b90876015c07683db0bba013c041834305661124190831f076e02e43b9817d0cad013e46c80a30f5e012425c843b1c062884060805701da1a5c1af886707b6217c0a280d30826062402783bd105a0db41b584d70cad013e4d6835f113204fc06585b50ad225f42f580c700b2186406e40498182219c1ed885f08960124a3b83b7026a0dac09f814d26a600c4027808308720514209848f02860d34071800e809f236405187af144e69bc05a80c70d26247c263871507d217ba024c0c106be2364051885f04ca012420996090106289cd3780b506b2031a024c265089603043d7886707b60184d768a2312a2011c247822b006202cc5828049028658e4ae682e90872020c15985550649012614b81610af1011e1958343279a020a009c0090006058cb678013089601ca009c5dd0856002c13285e104865b3c02c83db15be004c46c80a30f5e219c42f84b9007210ec34b8e032cfe288c22494b70106284c05d80470e2a4eac23c808d0dea0a1c10a40478f0a27cc065400b86c2219c1ed963d297a04ec1de40098016112c0048003008e10ac06740478016112c030867d10be058c004808308721eec9f18a1f2646288444c80c106be05b4acf81dd02b9002e03084b90016011cda080ee808f19f442f81630012020c21c87bb27c628844e18003008e030429a816d000e028a023d6cf008e077c0514047811201643348c988017217c0b18009010610e43dd93e3143e000c2ee8047046a030400585e0808f12e4030867d10be058c004808308721eec9f18a1f264628844e189ad00061774077861f008e032c2da934f351a4f140b486ff018d011e25c82b107f253bc20980c1001613f2004c00306860acc0048049089269bc02380c7137a09941708e27016a1c5427d86fb01da018432e80b080930024001801d02c6018422483430bba19f40dd80c1085617841e883d3028e00bc005848f02e651bc211822b03ee15cc04d92e28013000c1598343003a17740b18435087612e451380610cfa01243ce87c528de03140278055018210acd3f8423081e1ac4d378009020a07a44e986690a710156027804900c2000c0b1843b0972289c21a9a6f107e197c20b867d0566217c02a8c8919061ed428596ff0f2631a202ac83f0cbe105c4de82650f8a19f4159885f27d619ac1e68a230ea6277416e82e7077e32e2027c435000601244de826500c219f40b1843b0972289c05a9a6f06aa031a024c01d005d011e0518043837a03ba004c2b3068610ac0918af480070074001802f00c2007402480950006028cd768a23138a27744a894b7013a03f443a803502c6017c25c844b00120164724804f0182031cb1e805504ca020c21c89e48013058c03080350092007404a80030146017c25c867d0012019421c80832266031c021835d05da16d40654043803a0254d768a21135a19f442f8043008d01964339aed143e4c8c51089ad0cfa217cb5580c100866c9202fdaed143e4c8c51089ad1446254433e885f08766a3c060805f008704fc021405f86c2219c1ed967f077a1124132828c809300240b18035000600740248148809f218438b804f10de1124041404f86e24fdc14d80c0809310641938a0f26161e54030885f071a0f342539aed00d209bc64540098012012441d883d1931012600480591082032a021d3130195002600180090146059c0b188990ffe00d4157801d012a1ebc0309aed144627442898a1f264628844d689510cfa200c3fe80cb02364c4c4228119027e03043d081eb105a010c0c48049008e1522024c18902c60abcd2d80a50972020c0bd81c90609010e1fe84352cfd00263ff8163006a0abc0018061003a22643ca883f107a03040218083009219f408d8c9d0f5e6bb41c280091446288450f84b9086a274499188e50a2611a40c49a5b0cae31fc03280551935012600e8ca2808720f40b1841910061ff4b048ca2806b01840d080e4804f20d438c85968007177400e88d90c6a009c20980f10005) (ReplayFast.packedGroup 6 0x155c06f401985660c84167826518fa4f1c63a401780260184350867102c6015c002841300e60564439844b002e0acc03e809704ee040440c882707420e2c01b401786be020c008c10700d9003e00980030126015c0ac88730896084c5bd84bb0906008c0078011005a12642b582b501490046225815904262dec25d85f7003a00ea007c0730076112c43981590a3e15fc066804f00fa00f404e80910ade02ca002c41308a60062001c00500c200bc001400582c6004c0608417000a1a840ea4005802602dc060800f02fe00bc0b18417002200140304011802603040b18417000e004407740058896015c0b1835f0026123c04583c301de056401d883910ae2dec10984bb0312186443e8a0314024c8c985800507ce020c06b80b4801f1ab400780b88007004c001845300ae0062001c0570146004c225803b02b2027c247821316f6022c1ec83d70976005c07180570896028c009815904262dec25d809f0116123c02980a30006004c0d9867500ae4a6c91a80f3095605648d840a38182004c33886ad0d561a8405180b50cbe320a051c05702c60d7c055809501da1ee42258107010600dc24783c3013e0f641eb83db00d6028c0a9812f10720d1a055c181107e0d7c32f87b90cd6041c0dd8c6f010610d404f848f011601ac1e183d907ae32f4051887b0e2a02f2031c083065e0392022c2b3113e024403e80ab014a01cc06780452c1a16fc05f806301b900fe4e189ad329e680c1e1813f2e5100963ea802480731f5401f400f8faa003a015c0390055038e0c6802a80d301a401540e18faa061206eda3f0055007e00f802a81b350ec015400b801600aa067c51b00550316095802a817b6c4c01540b98b6e00aa057cdd7005502b6285802a815751b401540a589f600aa051c5730055027e3ea80bc813b1444015409b8df600aa04cc7d5148d025e4de802a81230bac015408d8faa4d92045c8d9005502263f3802a80fb1f1401540778f8600aa039c79d005501ae3cd802a80cb1e64015405d91a200aa022c7fb005500cec6d848e804b00940198082804b654c43687cf00e6111c241847f008a512c53e805d27f20094149405db28e21b4d2681a300d601dc0ad8126807f1dcc3b2937f27460a44b259956806700fc24199b7088e00fc2419725011201f418d81a3034a00cc2e181b900ba122401782f52d12123423d84b900c206dc061811300ca0822044c03f090656da03ec03f090600bc26d803f0912159a01fc02b007e0cbc03cd6d1006900fe17a808d036600fc03c88c100fa092c099950d0d522b6404b407d9182121424581b32aca055203cc03f011a06cc03c84852aca111c245815480f300fc04681b305ea21b448581d72836543201fc08d03660bd40448079036611641b4941d011600fa03cc86d011a06cc03c807d0c060b7c46080892f860bd4015809107ae03042668209012e0a5c04c4079918202340d980892f860bd4436802b2da201e4060809108fe133404b8add013312cc11981c31631025e03083c10461024624798d52b6e05dc04f811f03510226be1942f090a55940ba8447091611ccb92808903b2096c1c180c0811b02340398522811b12e42f981d48113553c12e407f913e0d2202dc1b300b500e604b8038807700ec1104079803656d2022c45d008901a6210810880bf20d40e8405b85ea0382029c49b0c69013e2308164809b197cc55400f88a600ec007402b993a1344051401988ce1ab4c358159340a27dcd18826300f2006423f8a1c801f1ab4007401b9d1a045a00cc86b118a1f3cc3580190036233c030841d0032681443588c50f9e61ac00ed84b345d006ea8684b9003601a488581c3258d006e91790d903b648d2007c01d003261ac007886b01f2006cb2799b7340a1464cbb810e803b0064007886b0036184408f99b710d661ac07c9a051249006e41685c10b7a5554cca400f919e21ac462986b09960d4402d800f0aee03a2007c86b118a1f3c265800f105a55542de986b00320d44d1785f5042e06aa007d64f30d621ac46284cb003600ac1a887730eca0134086861702f2003c00e886b118a1dd49938052809b233c02d886b30d6013200dc8cf2c9e017c44e801910d623143e784cb0912013c00d834d00520aa403f821906c21bc203fc82d0b7a55540d8405fac9e006443588c50f9e132c244834d00361dcc128805f08e20ffc1a68351001e2424a6d85810c2d017e1ff886b00321844d05811f0066133c0a8404f89960d3402740198032084c0ac801310da545a00cc019097100be02f802f00e717cc08d406588ee5c9400582990d0e12bc081932c80bf11dc0179739091a004c3568467087d014e0099a75006d0136005848d095a1834085844e80931854169402f805e004cb61811a805f002c017801181ea046a005c477091a0d5c46c834b11a2002c241804d00221aac244819d009d004623b88d111b21234241804d00160d2c21f87f908ee234446c848d090601341a9805b00160d2c1ab84890fea0124557801107d625ec05b401195be0042024c9870bf2565c027400b8ff2002cbe188d900b6120c1a98477091a1224468829515be0134439805300c9002e00588d900b6120c25c834b01060d5c23b848d0792122446880488017120c46c863500e6046c2fc85fb08ee234425c834b01060d4c1ab889f0d3a))) (q (ReplayFast.packedGroup 6 0x4400981170059004600e80210972018434280230f2a19040028013002e00640b58029022e030406a801131ca0094b7f8a17142a0194035875b0f6a25344e18cab19b629946678a6318ea38bc189841f29c61c941e380a735e500a600e802300c2008425c8685002e002c01084b9000a004c00e8117011e020cc7280c08047001403c80128043001400996d100c2008460480230836030474681208047001400980192da200846048795195e20cc00b800b003a05ac03088b1079a320420093dd01f62e940414021800a004c222801700160074030867d004212a4a2893eb0f561eec04193dd008209f46444021800a004c50f88e50042383c0604021800a004cb6881a700c10016026802105860014010c0610972007400b8685004214f4b6880c10046019401a80258972007400b932931ca283c041930b0056103408840238042005c045811b005204f2010c0170116007425c8685001622c40018163032610ec0d58cbd001a56cc35a8a23143e52dc1fa866b181631bc2f096cf0136090cd5d8cb6803b005c02e81488033022c00bc019003a004c00b8421088a18e401783d100662b7a00ec01707d6006600b81170011005e00196d10046020c060801700322ae4507930b0042000c0309aed3676007403a40218046020c3d980c1002e006455c8a17138a2534001802518322864197886f00e2335c38a82430042673c0309ab718f9008601080028047000c01281490006110c00c80c10f5e0af400b8ab9141e4c2c50b89c502ce515c0309aed00ea0b0c25c868528a20712010c0250359006600c8003004a010c04a4019800603940b38019004200c401b80591092008c0308025012a1c5439780c702e200e4a28403780c2000c01280950f5e03044218247006e1c541f095a70b1216442c789cd016202d44d5851d0fa214dca1580c6806f000c0128095018200dc34080398d0a02d41b284b8806f020407b40318006009404a8021088600643d780e502ce030451194b7138a00c402c837102ae031a018ca23138a00840018025012a01840b380310e2a6b04b5680b5031e02c2018c8490006008400c8023b2a611fc2a04021803221940018025012a018407280170182020c0188a23129a25444e2814f004221bc02c802308fe1c54ced4031b676007200cc003004a025403087af01ca005c06080db35da288c4a689c50032020c031814f00e221bcd5b805904861c54ce780b08033000c012809500c2036cd768a21135a110c06d885f0cfa032c989813f1421005e00180250826005c01b81830032036c0d6806135da288c4a889c532a6008603080e50f5e059c012808300c611acd5b87dd016a02c42c4851d004210d421e84b9005e14ec0cc9327278656dc04f82e32ca5008648e89e4802f104c00183df006201840018025035a030401b8183023603d425c86852b3a10f451189510042005c0724037ada2000a018c0032da2000c01281ad0826060c01680e50062031cad48883006d00c60308003004a06b401880ed0cee03040408059109200de22080468063030400180f511ea12e4063868501020b2402c402d8182008620d8034803b0b0c25c40198182106c03c8002802f56b405a401181aa229a004c0090005003608d8187032a004a003c15f015200340d7400587d6000e00184b902c603041af80050116004400b8019107e105c00e8cbd000e330200ec1630182006420b8017000612e433189b91945006600b8003002206ac002808b02c603041af84b901fe03b4077809508761a4442b80d3010611248f88f9300c2025442b84b901fe0d7c076869101a6020c32e89490d6a02c419e80e4802f001402e4011800a017406080030972058c002801100c214d40a4401180ba0044030808b01de058c1af801309720254342894910e6039400b8083019206240ca40178016005a008c0610016022c0778163002612e434e869f012a252443980e50022020c00bc4490089004604a84b9016a0084511899b00c219c41af80c92ad20624007c4e50161001e21d8050800b03c4009811b0b7a03040b180030972001400780950d3e21ac467955f01de020c41c80070f66693c4b7896d13ba270c5489b1f018d003e060801300064c7c25c87af02c60184342819101ca167450f93231446271421d80130b7a227c1af80b501c2163c3d4800f0312543c06494ef0826001c04182ab01de0d0cd5982ef10ca031c4928067024a250402c400f80960382002c013023616f4030816301820d7c00184b9107e105c29a8ab9061a285c04189c5000a003c34e808718fa4ce4030878700261a74648846b06561a3438a858f010e31f40b18189006254cc60c8435072e6acc04f8cdf013200e4033807f1092335a007c0c1000612e40b180610a6a046c0028417061a020c3c3883f002616f41af81950312089c0189533183210d41a1809f004604e425e40058182058c00184b9061a020cd3080128007030400981630006104c02b8005001e19c435080610022005c041401186be004200bc003002621cc0ac800f0182024c00b8057000a0404009857f089621cc0ac80230d56021c02b84830d420b1c40c8827105a0dac1b680490032007403d80cd09c201bc107401d80260bd4225887302b2008c02b808d003a034418e83a5090e133c2b7401d8026018435081b3041e) (q (ReplayFast.packedGroup 4 0x25400c80ef10ae000c25c8189000e020c15b8000800f00140098095003203bc42b80030972006c05a86990f7222fc511899b0236002400b82bd015e02b405d94dd01610006030801d0012046c0d181a5031200640098005012a03bc42b80030972006c05a86990f7222fc51289291442270c511899b12a2228400880e5002e020ca8682ad018655ccab4805b065a07840f280b1014204fc00a80cb2ada2a74c05898f00d203140448001000d007622080088037001400c80ef0236002400184b90026025400b80610d0a56cc5118a2113ba270c00d80db0b7a007c34e88f500b2031c439805e803700140098095000612e40308685003203bcad98a21135a215c00485dd0c3e032c31a80f12626006c09f84410109006e0028013012a000c25c80610d0a006407795b31442270c00484410012046c0d181a5002e002c030852700ee001400980950036030441c83131c5e0f0c38a848f06b6100c0638065004e0162001c01d00aa000a00ec061088a005c00580050026025404582c302d603bc06d867d0c3e383c0608839004228844d689c3019638bc00e803f27761c5405880c701360732010c01700160014009809507ce12a405a87bb27ba020a00ec00500c219742bd80ec8027005c02e4011ada20022002c11b000a004cb688021000a) (ReplayFast.packedGroup 2 0x17000a00440728013012a000c25c80090236000421a843d0032020c077800b057a55dc06c840d0056030413280c700ca01640cd9a848003000c000800d0032004c0308005012a03bc42b84b9003602d434c87b9117e288c4cd8007010655a4007400180c2001400d80b50026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40531 : (runProg 6 (evenMask 217) (s40531,get4 s40531 0) p40531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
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
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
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
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h91 h96 h106 h112 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40531 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z2917 57),Z6484,(R u1 Z4 1)⟩,⟨Z745,Z3858,Z7395,Z745⟩,⟨Z1479,(R (R Z4754 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2226,(R Z5542 u106 106),Z2226,Z2226⟩⟩,⟨⟨(R u68 Z173 68),(R u128 Z3084 128),Z6823,(R u68 Z173 68)⟩,⟨Z970,Z4050,Z7583,Z970⟩,⟨(R u96 Z1646 96),(R (R Z4850 u14 14) u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2409,(R (R Z5761 u106 106) u112 112),Z2409,Z2409⟩⟩,⟨⟨(R u68 Z371 68),Z3382,Z6985,(R u68 Z371 68)⟩,⟨Z1146,Z4398,Z1146,Z1146⟩,⟨(R u68 Z1851 68),Z4938,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,Z5962,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z589 68),Z3633,Z7179,(R u68 Z589 68)⟩,⟨Z1302,Z4616,Z1302,Z1302⟩,⟨Z2026,(R Z5138 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2752 117),Z6222,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2938 121),Z6570,(R u65 Z25 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z3883,Z7432,(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1527 96),(R (R Z4773 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2250,Z5576,Z2250,Z2250⟩⟩,⟨⟨(R u65 Z219 65),(R u121 (R u117 Z3149 117) 121),Z6875,(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),Z4110,Z7660,(R u68 Z1010 68)⟩,⟨Z1706,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1706,Z1706⟩,⟨Z2440,(R Z5786 u106 106),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z427 65),Z3430,Z7019,(R u65 Z427 65)⟩,⟨Z1177,Z4510,Z1177,Z1177⟩,⟨(R u117 Z1905 117),Z5009,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,Z6030,Z2678,Z2678⟩⟩,⟨⟨Z641,Z3690,Z7229,Z641⟩,⟨(R u91 Z1369 91),(R Z4652 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2066,Z5233,Z2066,Z2066⟩,⟨(R u117 Z2785 117),Z6286,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z2954 57),Z6642,(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,(R (R Z3996 u14 14) u78 78),Z7466,Z859⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z4791 u14 14) u78 78),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2295,(R Z5691 u112 112),Z2295,Z2295⟩⟩,⟨⟨Z295,(R u128 Z3247 128),Z6912,Z295⟩,⟨(R u117 Z1067 117),Z4178,Z7724,(R u117 Z1067 117)⟩,⟨Z1765,(R (R Z4882 u14 14) u78 78),Z1765,Z1765⟩,⟨Z2461,(R Z5818 u112 112),Z2461,Z2461⟩⟩,⟨⟨Z500,Z3501,Z7076,Z500⟩,⟨(R Z1208 u32 32),Z4544,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1954,Z5028,Z1954,Z1954⟩,⟨Z2710,Z6082,Z2710,Z2710⟩⟩,⟨⟨Z712,Z3743,Z7272,Z712⟩,⟨(R u91 Z1393 91),Z4702,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2125 121),Z5277,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),Z6342,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 Z3013 57),Z6725,(R u4 Z156 4)⟩,⟨Z915,(R (R Z4028 u14 14) u78 78),Z7517,Z915⟩,⟨(R u91 Z1596 91),(R (R Z4822 u14 14) u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u46 Z2353 46),Z5730,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨Z333,Z3323,Z6943,Z333⟩,⟨Z1115,Z4266,Z7785,Z1115⟩,⟨Z1814,(R (R Z4898 u14 14) u78 78),Z1814,Z1814⟩,⟨Z2560,(R Z5845 u112 112),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z551 4),Z3582,Z7131,(R u4 Z551 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4583 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2001,Z5052,Z2001,Z2001⟩,⟨(R u53 Z2735 53),Z6146,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z729,Z3803,Z7330,Z729⟩,⟨(R u96 Z1432 96),(R (R Z4735 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2196,Z5339,Z2196,Z2196⟩,⟨(R Z2885 u64 64),Z6418,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2922 57),Z6502,(R u1 Z10 1)⟩,⟨Z749,Z3862,Z7402,Z749⟩,⟨Z1495,(R (R Z4759 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2233,(R Z5549 u106 106),Z2233,Z2233⟩⟩,⟨⟨(R u1 Z180 1),(R u128 Z3095 128),Z6831,(R u1 Z180 1)⟩,⟨(R u4 Z980 4),Z4078,Z7613,(R u4 Z980 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z4854 u14 14) u78 78),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2413,(R Z5766 u106 106),Z2413,Z2413⟩⟩,⟨⟨(R u68 Z378 68),Z3390,Z6996,(R u68 Z378 68)⟩,⟨Z1156,Z4470,Z1156,Z1156⟩,⟨(R u68 Z1859 68),Z4977,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z5978,Z2649,Z2649⟩⟩,⟨⟨Z599,Z3642,Z7186,Z599⟩,⟨Z1313,(R Z4624 u112 112),Z1313,Z1313⟩,⟨Z2030,Z5162,Z2030,Z2030⟩,⟨(R u53 Z2756 53),Z6238,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z2942 121),Z6581,(R u65 Z29 65)⟩,⟨(R (R Z784 u14 14) u32 32),Z3907,Z7439,(R (R Z784 u14 14) u32 32)⟩,⟨Z1535,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1535,Z1535⟩,⟨Z2259,(R Z5656 u112 112),Z2259,Z2259⟩⟩,⟨⟨(R Z249 u14 14),(R u128 Z3195 128),Z6892,(R Z249 u14 14)⟩,⟨(R u68 Z1016 68),Z4120,Z7673,(R u68 Z1016 68)⟩,⟨Z1734,(R (R Z4870 u14 14) u78 78),Z1734,Z1734⟩,⟨Z2444,Z5795,Z2444,Z2444⟩⟩,⟨⟨Z436,Z3465,Z7028,Z436⟩,⟨Z1181,Z4518,Z1181,Z1181⟩,⟨(R u117 Z1913 117),(R Z5013 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2683,Z6042,Z2683,Z2683⟩⟩,⟨⟨(R Z647 u78 78),Z3710,Z7243,(R Z647 u78 78)⟩,⟨(R u91 Z1375 91),(R Z4662 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2078 u112 112),Z5257,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2789 117),Z6306,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u121 Z2974 121),Z6661,(R u4 (R u1 Z90 1) 4)⟩,⟨Z885,(R (R Z4008 u14 14) u78 78),Z7477,Z885⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z4795 u14 14) u78 78),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2321,(R Z5709 u106 106),Z2321,Z2321⟩⟩,⟨⟨Z304,(R u128 Z3292 128),Z6921,Z304⟩,⟨Z1079,Z4198,Z7739,Z1079⟩,⟨Z1787,(R (R (R Z4886 u14 14) u78 78) u112 112),Z1787,Z1787⟩,⟨(R u46 Z2469 46),Z5825,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z517 u27 27),Z3527,Z7087,(R Z517 u27 27)⟩,⟨(R u96 Z1216 96),Z4552,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z1972 u110 110),Z5034,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2716,Z6102,Z2716,Z2716⟩⟩,⟨⟨Z716,Z3762,Z7280,Z716⟩,⟨(R (R Z1415 u27 27) u32 32),Z4714,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2138,Z5291,Z2138,Z2138⟩,⟨(R u117 Z2844 117),Z6366,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 Z3036 121),Z6755,(R u68 Z161 68)⟩,⟨(R Z938 u27 27),(R (R Z4034 u14 14) u78 78),Z7528,(R Z938 u27 27)⟩,⟨(R u96 Z1634 96),(R (R Z4838 u14 14) u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u46 Z2360 46),(R Z5737 u112 112),(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R u4 Z340 4),Z3341,Z6950,(R u4 Z340 4)⟩,⟨Z1123,Z4282,Z7797,Z1123⟩,⟨Z1818,(R (R Z4902 u14 14) u78 78),Z1818,Z1818⟩,⟨Z2582,Z5855,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z560 4),Z3589,Z7139,(R u4 Z560 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4590,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2008,Z5064,Z2008,Z2008⟩,⟨(R u117 Z2739 117),Z6162,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z733,Z3826,Z7350,Z733⟩,⟨Z1447,(R (R (R Z4741 u14 14) u78 78) u106 106),Z1447,Z1447⟩,⟨Z2210,(R Z5381 u106 106),Z2210,Z2210⟩,⟨(R u128 Z2894 128),Z6430,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2930 121),Z6524,(R u1 Z16 1)⟩,⟨Z753,Z3874,Z7421,Z753⟩,⟨Z1499,(R (R Z4763 u14 14) u78 78),Z1499,Z1499⟩,⟨Z2238,Z5553,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z202 65),Z3102,Z6853,(R u65 Z202 65)⟩,⟨(R u4 Z987 4),Z4086,Z7633,(R u4 Z987 4)⟩,⟨(R u1 Z1663 1),(R (R Z4858 u14 14) u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2417,(R (R Z5773 u106 106) u112 112),Z2417,Z2417⟩⟩,⟨⟨(R u1 Z389 1),Z3417,Z7006,(R u1 Z389 1)⟩,⟨Z1162,Z4482,Z1162,Z1162⟩,⟨(R u68 Z1864 68),Z4999,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z5994,Z2663,Z2663⟩⟩,⟨⟨(R Z621 u14 14),Z3651,Z7196,(R Z621 u14 14)⟩,⟨Z1330,Z4638,Z1330,Z1330⟩,⟨Z2044,(R Z5177 u112 112),Z2044,Z2044⟩,⟨(R u53 Z2760 53),Z6258,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2946,Z6602,(R u65 Z33 65)⟩,⟨Z811,(R (R Z3980 u14 14) u78 78),Z7447,Z811⟩,⟨Z1544,(R (R Z4781 u14 14) u78 78),Z1544,Z1544⟩,⟨Z2276,(R (R Z5665 u106 106) u112 112),Z2276,Z2276⟩⟩,⟨⟨Z270,Z3211,Z6898,Z270⟩,⟨(R u53 Z1038 53),Z4134,Z7688,(R u53 Z1038 53)⟩,⟨Z1739,(R (R Z4874 u14 14) u78 78),Z1739,Z1739⟩,⟨(R Z2448 u112 112),(R Z5801 u112 112),(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3472,Z7047,(R Z462 u14 14)⟩,⟨Z1189,(R Z4526 u112 112),Z1189,Z1189⟩,⟨Z1925,(R Z5019 u106 106),Z1925,Z1925⟩,⟨Z2697,Z6058,Z2697,Z2697⟩⟩,⟨⟨Z651,Z3725,Z7254,Z651⟩,⟨(R u91 Z1384 91),Z4678,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2082 u112 112),Z5267,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u53 Z2809 53),Z6318,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u121 Z2981 121),Z6668,(R u68 (R u65 Z116 65) 68)⟩,⟨Z897,(R (R Z4016 u14 14) u78 78),Z7501,Z897⟩,⟨(R u96 Z1588 96),(R (R Z4814 u14 14) u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2342 u110 110),(R Z5715 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨Z321,(R u128 (R u96 Z3299 96) 128),Z6929,Z321⟩,⟨Z1093,(R Z4214 u106 106),Z7756,Z1093⟩,⟨Z1796,(R (R Z4890 u14 14) u78 78),Z1796,Z1796⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5831,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z3540,Z7108,(R u91 Z529 91)⟩,⟨(R u96 Z1222 96),(R (R Z4562 u106 106) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z1976 u110 110),(R Z5038 u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2722 53),Z6122,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z720,Z3778,Z7296,Z720⟩,⟨(R u96 (R u91 Z1421 91) 96),Z4725,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u46 Z2147 46),Z5306,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 Z2848 117),Z6378,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u121 (R u91 Z3040 91) 121),Z6782,(R u68 Z165 68)⟩,⟨(R Z943 u27 27),(R (R Z4039 u14 14) u78 78),Z7540,(R Z943 u27 27)⟩,⟨(R u96 Z1638 96),(R (R (R Z4842 u14 14) u78 78) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2401,Z5748,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z347 4),Z3355,Z6966,(R u4 Z347 4)⟩,⟨Z1127,Z4302,Z7806,Z1127⟩,⟨(R u4 Z1828 4),Z4912,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,Z5864,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z566 4),Z3595,Z7153,(R u4 Z566 4)⟩,⟨(R u121 Z1280 121),Z4598,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2013,(R Z5081 u112 112),Z2013,Z2013⟩,⟨(R u117 Z2743 117),Z6182,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z737,Z3830,Z7367,Z737⟩,⟨Z1459,(R (R Z4745 u14 14) u78 78),Z1459,Z1459⟩,⟨Z2215,(R Z5401 u112 112),Z2215,Z2215⟩,⟨(R u128 Z2900 128),Z6458,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2934 121),Z6546,(R u65 Z21 65)⟩,⟨Z757,Z3879,Z7426,Z757⟩,⟨Z1509,(R (R Z4767 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2242,(R Z5568 u112 112),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z212 65),(R u57 (R u53 Z3123 53) 57),Z6861,(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),(R Z4094 u112 112),Z7647,(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2421,(R Z5781 u106 106),Z2421,Z2421⟩⟩,⟨⟨(R u65 Z418 65),Z3424,Z7011,(R u65 Z418 65)⟩,⟨Z1169,Z4494,Z1169,Z1169⟩,⟨(R u53 Z1885 53),Z5004,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2668,Z6010,Z2668,Z2668⟩⟩,⟨⟨Z637,Z3683,Z7206,Z637⟩,⟨Z1337,Z4644,Z1337,Z1337⟩,⟨Z2057,Z5199,Z2057,Z2057⟩,⟨(R u117 Z2780 117),Z6270,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z2950 57),Z6618,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z3986 u14 14) u78 78),Z7456,(R u65 Z843 65)⟩,⟨Z1568,(R (R Z4787 u14 14) u78 78),Z1568,Z1568⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5669 u106 106),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3233 u64 64),Z6906,(R Z280 u78 78)⟩,⟨(R u117 Z1059 117),Z4158,Z7700,(R u117 Z1059 117)⟩,⟨Z1761,(R (R Z4878 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u46 Z2455 46),Z5809,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R Z490 u106 106),Z3493,Z7070,(R Z490 u106 106)⟩,⟨(R Z1203 u32 32),Z4534,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u46 Z1939 46),Z5024,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2703,Z6074,Z2703,Z2703⟩⟩,⟨⟨Z708,Z3735,Z7262,Z708⟩,⟨(R u91 Z1389 91),Z4692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2095 57),(R Z5273 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2820 53),Z6329,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u57 Z3001 57),Z6702,(R u4 Z152 4)⟩,⟨Z908,(R (R (R Z4022 u14 14) u78 78) u112 112),Z7509,Z908⟩,⟨(R u91 Z1592 91),(R (R Z4818 u14 14) u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2347,Z5723,Z2347,Z2347⟩⟩,⟨⟨Z328,(R u128 (R u96 Z3308 96) 128),Z6936,Z328⟩,⟨Z1103,Z4238,Z7777,Z1103⟩,⟨Z1803,(R (R Z4894 u14 14) u78 78),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5838 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u91 Z538 91),Z3550,Z7122,(R u91 Z538 91)⟩,⟨(R u96 Z1228 96),(R Z4574 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1986,Z5045,Z1986,Z1986⟩,⟨(R u53 Z2728 53),Z6134,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z724,Z3786,Z7302,Z724⟩,⟨(R u96 (R u91 Z1426 91) 96),Z4731,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u46 Z2155 46),(R Z5330 u106 106),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R Z2880 u64 64),Z6394,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3073 u64 64),Z6800,(R u68 Z169 68)⟩,⟨Z956,(R (R Z4043 u14 14) u78 78),Z7558,Z956⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z4846 u14 14) u78 78),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2405,(R Z5757 u106 106),Z2405,Z2405⟩⟩,⟨⟨(R u68 Z361 68),Z3375,Z6976,(R u68 Z361 68)⟩,⟨Z1132,Z4380,Z7834,Z1132⟩,⟨(R u4 Z1836 4),Z4928,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2609,Z5907,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z581 68),Z3611,Z7165,(R u68 Z581 68)⟩,⟨Z1291,Z4610,Z1291,Z1291⟩,⟨Z2021,(R Z5108 u112 112),Z2021,Z2021⟩,⟨(R u117 Z2748 117),Z6210,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z741,Z3837,Z7385,Z741⟩,⟨Z1471,(R (R Z4749 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2221,Z5530,Z2221,Z2221⟩,⟨(R u128 Z2905 128),Z6472,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2918 57),Z6486,(R u1 Z5 1)⟩,⟨Z746,Z3859,Z7399,Z746⟩,⟨Z1481,(R (R Z4756 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2228,(R Z5543 u106 106),Z2228,Z2228⟩⟩,⟨⟨(R u68 Z174 68),(R u128 Z3089 128),Z6824,(R u68 Z174 68)⟩,⟨(R u4 Z973 4),Z4054,Z7586,(R u4 Z973 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z4851 u14 14) u78 78),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2410,(R Z5762 u106 106),Z2410,Z2410⟩⟩,⟨⟨(R u68 Z372 68),Z3384,Z6987,(R u68 Z372 68)⟩,⟨Z1151,Z4406,Z1151,Z1151⟩,⟨(R u68 Z1853 68),Z4946,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z5966,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z590 68),Z3637,Z7182,(R u68 Z590 68)⟩,⟨Z1305,Z4618,Z1305,Z1305⟩,⟨Z2027,(R Z5148 u106 106),Z2027,Z2027⟩,⟨Z2753,Z6226,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2939 121),Z6577,(R u65 Z26 65)⟩,⟨(R Z780 u14 14),Z3884,Z7434,(R Z780 u14 14)⟩,⟨(R u96 Z1528 96),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2252,Z5582,Z2252,Z2252⟩⟩,⟨⟨Z225,Z3158,Z6884,Z225⟩,⟨(R u68 Z1012 68),Z4112,Z7665,(R u68 Z1012 68)⟩,⟨Z1712,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1712,Z1712⟩,⟨Z2441,(R Z5787 u106 106),Z2441,Z2441⟩⟩,⟨⟨(R u65 Z428 65),Z3441,Z7020,(R u65 Z428 65)⟩,⟨Z1178,Z4512,Z1178,Z1178⟩,⟨(R u117 Z1907 117),Z5010,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,Z6034,Z2679,Z2679⟩⟩,⟨⟨Z644,Z3691,Z7235,Z644⟩,⟨(R u91 Z1370 91),(R Z4654 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2068,(R Z5248 u106 106),Z2068,Z2068⟩,⟨(R u117 Z2786 117),Z6294,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z2955 57),Z6646,(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,(R (R Z4002 u14 14) u78 78),Z7471,Z864⟩,⟨(R u96 Z1581 96),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 Z2297 46),Z5700,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨Z301,Z3256,Z6914,Z301⟩,⟨(R u117 Z1069 117),Z4182,Z7733,(R u117 Z1069 117)⟩,⟨Z1770,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1770,Z1770⟩,⟨Z2463,(R Z5821 u112 112),Z2463,Z2463⟩⟩,⟨⟨Z506,Z3503,Z7080,Z506⟩,⟨(R u96 Z1210 96),Z4546,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1963,(R Z5029 u112 112),Z1963,Z1963⟩,⟨Z2713,Z6090,Z2713,Z2713⟩⟩,⟨⟨Z713,Z3756,Z7273,Z713⟩,⟨Z1394,Z4703,Z1394,Z1394⟩,⟨(R u121 Z2126 121),Z5282,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2835 117),Z6350,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u121 Z3027 121),Z6734,(R u4 Z157 4)⟩,⟨Z916,(R (R Z4029 u14 14) u78 78),Z7520,Z916⟩,⟨(R u91 Z1597 91),(R (R Z4823 u14 14) u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u46 Z2354 46),Z5731,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨Z334,Z3327,Z6944,Z334⟩,⟨Z1116,Z4272,Z7788,Z1116⟩,⟨Z1815,(R (R Z4899 u14 14) u78 78),Z1815,Z1815⟩,⟨Z2576,(R Z5851 u112 112),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z554 4),Z3583,Z7132,(R u4 Z554 4)⟩,⟨(R u121 Z1268 121),(R Z4584 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2002,Z5053,Z2002,Z2002⟩,⟨(R u53 Z2736 53),Z6150,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z730,Z3805,Z7334,Z730⟩,⟨(R u96 Z1433 96),(R (R Z4737 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2198,Z5362,Z2198,Z2198⟩,⟨(R u128 Z2890 128),Z6422,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2927 57),Z6509,(R u1 Z12 1)⟩,⟨Z750,Z3866,Z7405,Z750⟩,⟨Z1496,(R (R Z4760 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2235,(R Z5550 u106 106),Z2235,Z2235⟩⟩,⟨⟨(R u1 Z186 1),(R u128 Z3096 128),Z6834,(R u1 Z186 1)⟩,⟨(R u4 Z982 4),Z4080,Z7620,(R u4 Z982 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z4855 u14 14) u78 78),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2414,(R (R Z5769 u106 106) u112 112),Z2414,Z2414⟩⟩,⟨⟨(R u68 Z379 68),Z3412,Z6998,(R u68 Z379 68)⟩,⟨Z1158,(R Z4474 u106 106),Z1158,Z1158⟩,⟨(R u68 Z1860 68),Z4991,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z5982,Z2658,Z2658⟩⟩,⟨⟨Z613,Z3644,Z7190,Z613⟩,⟨Z1325,Z4626,Z1325,Z1325⟩,⟨Z2032,Z5167,Z2032,Z2032⟩,⟨(R u53 Z2757 53),Z6242,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z2943 121),Z6590,(R u65 Z30 65)⟩,⟨(R u96 Z790 96),(R (R Z3974 u14 14) u78 78),Z7441,(R u96 Z790 96)⟩,⟨(R u96 Z1537 96),(R (R Z4778 u14 14) u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2261,Z5661,Z2261,Z2261⟩⟩,⟨⟨(R Z250 u14 14),(R u128 Z3197 128),Z6894,(R Z250 u14 14)⟩,⟨Z1023,Z4122,Z7675,Z1023⟩,⟨Z1735,(R (R Z4871 u14 14) u78 78),Z1735,Z1735⟩,⟨Z2445,(R Z5797 u112 112),Z2445,Z2445⟩⟩,⟨⟨Z440,Z3469,Z7038,Z440⟩,⟨Z1182,Z4520,Z1182,Z1182⟩,⟨(R u117 Z1914 117),(R (R Z5014 u106 106) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,Z6046,Z2684,Z2684⟩⟩,⟨⟨(R Z648 u78 78),Z3716,Z7245,(R Z648 u78 78)⟩,⟨(R u91 Z1376 91),(R Z4670 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2079,(R Z5258 u106 106),Z2079,Z2079⟩,⟨Z2806,Z6310,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 Z2976 121),Z6662,(R u4 (R u1 Z91 1) 4)⟩,⟨Z887,(R (R (R Z4010 u14 14) u78 78) u106 106),Z7480,Z887⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z4796 u14 14) u78 78),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2332,(R (R Z5710 u106 106) u112 112),Z2332,Z2332⟩⟩,⟨⟨Z306,(R u128 (R u96 Z3294 96) 128),Z6922,Z306⟩,⟨Z1087,Z4206,Z7743,Z1087⟩,⟨Z1788,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1788,Z1788⟩,⟨Z2472,Z5826,Z2472,Z2472⟩⟩,⟨⟨(R Z518 u27 27),Z3530,Z7089,(R Z518 u27 27)⟩,⟨(R u96 Z1217 96),(R Z4554 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1973,Z5035,Z1973,Z1973⟩,⟨Z2717,Z6110,Z2717,Z2717⟩⟩,⟨⟨Z717,Z3763,Z7284,Z717⟩,⟨(R Z1418 u27 27),Z4718,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2141 46),Z5298,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u117 Z2845 117),Z6370,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u121 Z3037 121),Z6758,(R u68 Z162 68)⟩,⟨Z940,(R (R Z4036 u14 14) u78 78),Z7534,Z940⟩,⟨(R u96 Z1635 96),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u46 Z2362 46),Z5739,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨(R u4 Z341 4),Z3351,Z6952,(R u4 Z341 4)⟩,⟨Z1124,(R Z4286 u112 112),Z7798,Z1124⟩,⟨(R u4 Z1822 4),(R (R Z4903 u14 14) u78 78),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2585,Z5856,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z561 4),Z3591,Z7140,(R u4 Z561 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4592,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2010,Z5071,Z2010,Z2010⟩,⟨(R u117 Z2740 117),Z6170,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z734,Z3827,Z7353,Z734⟩,⟨Z1449,(R (R Z4742 u14 14) u78 78),Z1449,Z1449⟩,⟨Z2212,(R Z5383 u112 112),Z2212,Z2212⟩,⟨(R u128 Z2896 128),Z6438,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2931 121),Z6526,(R u1 Z17 1)⟩,⟨Z754,Z3875,Z7423,Z754⟩,⟨Z1500,(R (R Z4764 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2239,Z5555,Z2239,Z2239⟩⟩,⟨⟨(R u65 Z206 65),(R u57 (R u53 Z3110 53) 57),Z6856,(R u65 Z206 65)⟩,⟨(R u4 Z989 4),Z4088,Z7634,(R u4 Z989 4)⟩,⟨(R u1 Z1666 1),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,(R Z5774 u106 106),Z2418,Z2418⟩⟩,⟨⟨(R u1 Z392 1),Z3418,Z7007,(R u1 Z392 1)⟩,⟨Z1163,(R Z4486 u112 112),Z1163,Z1163⟩,⟨Z1871,Z5000,Z1871,Z1871⟩,⟨Z2665,Z5998,Z2665,Z2665⟩⟩,⟨⟨(R Z622 u14 14),Z3661,Z7197,(R Z622 u14 14)⟩,⟨Z1331,Z4641,Z1331,Z1331⟩,⟨Z2052,Z5182,Z2052,Z2052⟩,⟨(R u53 Z2761 53),Z6260,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z2947 57),Z6606,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R Z3982 u14 14) u78 78),Z7448,(R u1 Z814 1)⟩,⟨(R Z1551 u78 78),(R (R Z4782 u14 14) u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2278,(R Z5666 u106 106),Z2278,Z2278⟩⟩,⟨⟨(R Z275 u78 78),Z3230,Z6901,(R Z275 u78 78)⟩,⟨(R u117 Z1053 117),Z4142,Z7691,(R u117 Z1053 117)⟩,⟨Z1744,(R (R Z4875 u14 14) u78 78),Z1744,Z1744⟩,⟨(R Z2450 u112 112),Z5802,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z466 u14 14),Z3488,Z7048,(R Z466 u14 14)⟩,⟨Z1192,(R Z4528 u112 112),Z1192,Z1192⟩,⟨Z1931,Z5021,Z1931,Z1931⟩,⟨Z2698,Z6062,Z2698,Z2698⟩⟩,⟨⟨Z705,Z3726,Z7257,Z705⟩,⟨(R u91 Z1385 91),Z4682,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2083,(R Z5268 u106 106),Z2083,Z2083⟩,⟨(R u53 Z2810 53),Z6322,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z2998 u106 106),Z6678,(R u68 (R u65 Z117 65) 68)⟩,⟨Z899,(R (R Z4018 u14 14) u78 78),Z7502,Z899⟩,⟨(R u96 Z1589 96),(R (R Z4815 u14 14) u78 78),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2344 u110 110),Z5717,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨Z322,(R u128 Z3301 128),Z6930,Z322⟩,⟨Z1098,Z4218,Z7760,Z1098⟩,⟨Z1797,(R (R Z4891 u14 14) u78 78),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5833,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u91 Z531 91),Z3545,Z7109,(R u91 Z531 91)⟩,⟨(R u96 Z1223 96),(R (R Z4564 u106 106) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1977,(R Z5041 u112 112),Z1977,Z1977⟩,⟨(R u53 Z2724 53),Z6126,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z721,Z3780,Z7297,Z721⟩,⟨(R u91 Z1422 91),Z4726,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2149 46),Z5308,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2857,Z6380,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u121 (R u91 Z3041 91) 121),Z6784,(R u68 Z166 68)⟩,⟨(R u91 Z948 91),(R (R Z4040 u14 14) u78 78),Z7544,(R u91 Z948 91)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z4843 u14 14) u78 78),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2402,(R Z5753 u106 106),Z2402,Z2402⟩⟩,⟨⟨(R u4 Z351 4),Z3357,Z6968,(R u4 Z351 4)⟩,⟨Z1128,Z4304,Z7809,Z1128⟩,⟨(R u4 Z1831 4),Z4919,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,Z5867,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z574 68),Z3596,Z7156,(R u68 Z574 68)⟩,⟨Z1288,Z4600,Z1288,Z1288⟩,⟨Z2014,Z5087,Z2014,Z2014⟩,⟨(R u117 Z2744 117),Z6186,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z738,Z3831,Z7368,Z738⟩,⟨Z1461,(R (R Z4746 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2216,(R Z5402 u112 112),Z2216,Z2216⟩,⟨(R u128 Z2902 128),Z6462,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2935 121),Z6550,(R u65 Z22 65)⟩,⟨Z758,Z3880,Z7428,Z758⟩,⟨Z1518,(R (R Z4768 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2243,(R Z5570 u112 112),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z213 65),(R u121 (R u117 Z3136 117) 121),Z6864,(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),(R Z4096 u112 112),Z7649,(R u68 Z1004 68)⟩,⟨(R u65 Z1698 65),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,(R Z5782 u106 106),Z2423,Z2423⟩⟩,⟨⟨(R u65 Z421 65),Z3425,Z7014,(R u65 Z421 65)⟩,⟨Z1172,Z4498,Z1172,Z1172⟩,⟨Z1893,(R Z5005 u112 112),Z1893,Z1893⟩,⟨Z2669,Z6018,Z2669,Z2669⟩⟩,⟨⟨Z638,Z3684,Z7209,Z638⟩,⟨Z1338,Z4646,Z1338,Z1338⟩,⟨Z2059,Z5207,Z2059,Z2059⟩,⟨(R u117 Z2782 117),Z6274,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z2951 57),Z6622,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z3987 u14 14) u78 78),Z7458,(R u65 Z845 65)⟩,⟨Z1569,(R (R Z4788 u14 14) u78 78),Z1569,Z1569⟩,⟨(R Z2292 u106 106),(R Z5670 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨Z281,(R Z3234 u64 64),Z6908,Z281⟩,⟨(R u117 Z1062 117),(R Z4162 u112 112),Z7706,(R u117 Z1062 117)⟩,⟨(R Z1762 u106 106),(R (R Z4879 u14 14) u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2456 46),Z5812,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3495,Z7071,(R (R Z491 u78 78) u106 106)⟩,⟨Z1205,Z4538,Z1205,Z1205⟩,⟨(R u46 Z1941 46),Z5025,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z2706,Z6077,Z2706,Z2706⟩⟩,⟨⟨Z709,Z3737,Z7263,Z709⟩,⟨(R u91 Z1390 91),Z4694,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2097 57),(R Z5274 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2821 53),Z6330,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u57 Z3002 57),Z6716,(R u4 Z153 4)⟩,⟨Z911,(R (R (R Z4023 u14 14) u78 78) u112 112),Z7510,Z911⟩,⟨Z1593,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1593,Z1593⟩,⟨(R u46 Z2349 46),Z5724,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨Z329,(R u128 (R Z3311 u112 112) 128),Z6937,Z329⟩,⟨Z1108,Z4242,Z7779,Z1108⟩,⟨Z1805,(R (R Z4895 u14 14) u78 78),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5839 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z541,Z3566,Z7123,Z541⟩,⟨Z1231,(R Z4578 u106 106),Z1231,Z1231⟩,⟨Z1995,Z5047,Z1995,Z1995⟩,⟨(R u53 Z2729 53),Z6138,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z725,Z3787,Z7304,Z725⟩,⟨(R u96 (R u91 Z1427 91) 96),Z4732,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2160,Z5331,Z2160,Z2160⟩,⟨(R Z2881 u64 64),Z6402,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3074 u64 64),Z6801,(R u68 Z170 68)⟩,⟨(R u91 Z958 91),(R (R Z4044 u14 14) u78 78),Z7567,(R u91 Z958 91)⟩,⟨(R u96 Z1643 96),(R (R Z4847 u14 14) u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2406,(R Z5758 u106 106),Z2406,Z2406⟩⟩,⟨⟨(R u68 Z365 68),Z3376,Z6977,(R u68 Z365 68)⟩,⟨Z1134,(R Z4382 u106 106),Z7835,Z1134⟩,⟨(R u4 Z1837 4),Z4931,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,Z5947,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z583 68),Z3613,Z7173,(R u68 Z583 68)⟩,⟨Z1294,Z4613,Z1294,Z1294⟩,⟨Z2023,Z5113,Z2023,Z2023⟩,⟨(R u117 Z2749 117),Z6212,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z742,Z3839,Z7386,Z742⟩,⟨Z1472,(R (R Z4750 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2222,(R Z5532 u106 106),Z2222,Z2222⟩,⟨Z2908,Z6473,Z2908,Z2908⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2920 57),Z6494,(R u1 Z7 1)⟩,⟨Z747,Z3860,Z7400,Z747⟩,⟨Z1485,(R (R Z4757 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2230,(R (R Z5544 u106 106) u112 112),Z2230,Z2230⟩⟩,⟨⟨Z175,(R u128 Z3090 128),Z6826,Z175⟩,⟨(R u4 Z976 4),Z4060,Z7599,(R u4 Z976 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2411,(R Z5763 u106 106),Z2411,Z2411⟩⟩,⟨⟨(R u68 Z373 68),Z3385,Z6989,(R u68 Z373 68)⟩,⟨Z1153,Z4412,Z1153,Z1153⟩,⟨(R u68 Z1854 68),Z4950,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z5970,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z592 68),Z3639,Z7183,(R u68 Z592 68)⟩,⟨Z1310,Z4620,Z1310,Z1310⟩,⟨Z2028,(R (R Z5150 u106 106) u112 112),Z2028,Z2028⟩,⟨(R u53 Z2754 53),Z6234,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2940 121),Z6578,(R u65 Z27 65)⟩,⟨(R (R Z781 u14 14) u32 32),Z3885,Z7436,(R (R Z781 u14 14) u32 32)⟩,⟨(R u96 Z1530 96),(R (R Z4775 u14 14) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2254,Z5586,Z2254,Z2254⟩⟩,⟨⟨Z228,(R u46 Z3178 46),Z6889,Z228⟩,⟨(R u68 Z1013 68),Z4116,Z7667,(R u68 Z1013 68)⟩,⟨Z1726,(R (R Z4868 u14 14) u78 78),Z1726,Z1726⟩,⟨Z2442,(R Z5789 u112 112),Z2442,Z2442⟩⟩,⟨⟨(R u65 Z430 65),Z3445,Z7022,(R u65 Z430 65)⟩,⟨Z1179,(R Z4514 u106 106),Z1179,Z1179⟩,⟨(R u117 Z1909 117),Z5011,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2680,Z6038,Z2680,Z2680⟩⟩,⟨⟨Z645,Z3696,Z7239,Z645⟩,⟨(R u91 Z1372 91),(R Z4656 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2072,Z5250,Z2072,Z2072⟩,⟨(R u117 Z2787 117),Z6298,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z2956 57),Z6654,(R u68 (R u65 Z65 65) 68)⟩,⟨Z879,(R (R Z4004 u14 14) u78 78),Z7474,Z879⟩,⟨(R u96 Z1582 96),(R (R Z4793 u14 14) u78 78),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u46 Z2299 46),Z5703,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨Z302,Z3263,Z6917,Z302⟩,⟨Z1070,Z4186,Z7736,Z1070⟩,⟨Z1773,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1773,Z1773⟩,⟨(R u46 Z2465 46),(R Z5822 u112 112),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R Z514 u27 27),Z3505,Z7083,(R Z514 u27 27)⟩,⟨Z1212,Z4548,Z1212,Z1212⟩,⟨Z1966,Z5030,Z1966,Z1966⟩,⟨Z2714,Z6092,Z2714,Z2714⟩⟩,⟨⟨Z714,Z3757,Z7275,Z714⟩,⟨Z1409,Z4704,Z1409,Z1409⟩,⟨(R u121 Z2128 121),Z5286,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2836 117),Z6358,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 Z3028 121),Z6740,(R u4 Z158 4)⟩,⟨Z917,(R (R Z4031 u14 14) u78 78),Z7522,Z917⟩,⟨(R u91 Z1598 91),(R (R Z4824 u14 14) u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u46 Z2356 46),(R Z5733 u112 112),(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨(R u4 Z335 4),Z3331,Z6947,(R u4 Z335 4)⟩,⟨Z1119,(R Z4274 u106 106),Z7789,Z1119⟩,⟨Z1816,(R (R Z4900 u14 14) u78 78),Z1816,Z1816⟩,⟨Z2580,(R Z5852 u112 112),Z2580,Z2580⟩⟩,⟨⟨(R u4 Z555 4),Z3585,Z7134,(R u4 Z555 4)⟩,⟨(R u121 Z1270 121),(R Z4586 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2003,Z5055,Z2003,Z2003⟩,⟨(R u117 Z2737 117),Z6158,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z731,Z3806,Z7340,Z731⟩,⟨(R u96 Z1438 96),(R (R Z4739 u14 14) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2200,(R (R Z5375 u106 106) u112 112),Z2200,Z2200⟩,⟨Z2891,Z6425,Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2928 57),Z6510,(R u1 Z13 1)⟩,⟨Z751,Z3868,Z7418,Z751⟩,⟨Z1497,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1497,Z1497⟩,⟨Z2236,Z5551,Z2236,Z2236⟩⟩,⟨⟨(R u1 Z192 1),(R u128 Z3097 128),Z6845,(R u1 Z192 1)⟩,⟨(R u4 Z984 4),(R Z4082 u106 106),Z7624,(R u4 Z984 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z4856 u14 14) u78 78),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2415,(R (R Z5770 u106 106) u112 112),Z2415,Z2415⟩⟩,⟨⟨Z384,Z3413,Z7003,Z384⟩,⟨Z1160,(R Z4476 u106 106),Z1160,Z1160⟩,⟨(R u68 Z1862 68),(R Z4992 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z5986,Z2660,Z2660⟩⟩,⟨⟨Z615,Z3647,Z7191,Z615⟩,⟨Z1326,Z4630,Z1326,Z1326⟩,⟨Z2033,Z5169,Z2033,Z2033⟩,⟨(R u53 Z2758 53),Z6246,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2944 121),Z6592,(R u65 Z31 65)⟩,⟨(R u96 Z792 96),(R (R Z3976 u14 14) u78 78),Z7442,(R u96 Z792 96)⟩,⟨(R u96 Z1539 96),(R (R Z4779 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2264,(R Z5663 u106 106),Z2264,Z2264⟩⟩,⟨⟨(R Z254 u14 14),(R u128 Z3199 128),Z6895,(R Z254 u14 14)⟩,⟨(R u53 Z1027 53),Z4126,Z7676,(R u53 Z1027 53)⟩,⟨Z1736,(R (R Z4872 u14 14) u78 78),Z1736,Z1736⟩,⟨Z2446,(R Z5798 u112 112),Z2446,Z2446⟩⟩,⟨⟨Z456,Z3470,Z7042,Z456⟩,⟨Z1185,Z4522,Z1185,Z1185⟩,⟨(R u117 Z1917 117),(R Z5017 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2693,Z6050,Z2693,Z2693⟩⟩,⟨⟨(R Z649 u78 78),Z3719,Z7246,(R Z649 u78 78)⟩,⟨(R u91 Z1377 91),Z4674,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2080 u112 112),Z5259,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u53 Z2807 53),Z6314,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 Z2977 121),Z6664,(R u4 (R u1 Z92 1) 4)⟩,⟨Z888,(R (R (R Z4012 u14 14) u78 78) u106 106),Z7481,Z888⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z4797 u14 14) u78 78),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2334,(R Z5712 u106 106),Z2334,Z2334⟩⟩,⟨⟨Z315,(R u128 Z3295 128),Z6923,Z315⟩,⟨Z1088,Z4210,Z7751,Z1088⟩,⟨Z1789,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1789,Z1789⟩,⟨(R Z2479 u64 64),Z5829,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u91 Z525 91),Z3531,Z7093,(R u91 Z525 91)⟩,⟨(R u96 Z1219 96),(R Z4558 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z1974 u110 110),(R Z5036 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2718,Z6114,Z2718,Z2718⟩⟩,⟨⟨Z718,Z3775,Z7290,Z718⟩,⟨(R (R Z1419 u27 27) u32 32),Z4722,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u46 Z2143 46),Z5302,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u117 Z2846 117),Z6374,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u121 (R u91 Z3038 91) 121),Z6779,(R u68 Z163 68)⟩,⟨(R Z941 u27 27),(R (R Z4037 u14 14) u78 78),Z7536,(R Z941 u27 27)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z4840 u14 14) u78 78),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u46 Z2365 46),Z5740,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R u4 Z345 4),Z3352,Z6956,(R u4 Z345 4)⟩,⟨Z1125,Z4290,Z7801,Z1125⟩,⟨(R u4 Z1825 4),Z4905,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2598,Z5861,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z563 4),Z3593,Z7142,(R u4 Z563 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4594 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2011,Z5072,Z2011,Z2011⟩,⟨(R u117 Z2741 117),Z6174,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z735,Z3828,Z7359,Z735⟩,⟨Z1450,(R (R Z4743 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2213,Z5389,Z2213,Z2213⟩,⟨Z2897,Z6442,Z2897,Z2897⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z2932 121),Z6534,(R u1 Z18 1)⟩,⟨Z755,Z3876,Z7424,Z755⟩,⟨Z1505,(R (R Z4765 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2240,Z5557,Z2240,Z2240⟩⟩,⟨⟨(R u65 Z207 65),(R u57 (R u53 Z3116 53) 57),Z6857,(R u65 Z207 65)⟩,⟨(R u4 Z990 4),Z4090,Z7638,(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2419,(R Z5777 u106 106),Z2419,Z2419⟩⟩,⟨⟨(R u1 Z398 1),Z3420,Z7009,(R u1 Z398 1)⟩,⟨Z1165,(R Z4488 u112 112),Z1165,Z1165⟩,⟨(R u53 Z1874 53),(R Z5002 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z6002,Z2666,Z2666⟩⟩,⟨⟨(R Z623 u14 14),Z3675,Z7199,(R Z623 u14 14)⟩,⟨Z1335,Z4642,Z1335,Z1335⟩,⟨Z2055,Z5192,Z2055,Z2055⟩,⟨(R u53 Z2762 53),Z6262,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2948 57),Z6608,Z35⟩,⟨(R u1 Z823 1),(R (R Z3984 u14 14) u78 78),Z7450,(R u1 Z823 1)⟩,⟨Z1553,(R (R Z4783 u14 14) u78 78),Z1553,Z1553⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5667 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨(R Z276 u78 78),Z3231,Z6902,(R Z276 u78 78)⟩,⟨(R u117 Z1056 117),(R Z4150 u106 106),Z7692,(R u117 Z1056 117)⟩,⟨Z1750,(R (R (R Z4876 u14 14) u78 78) u112 112),Z1750,Z1750⟩,⟨(R Z2451 u112 112),Z5804,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R Z487 u78 78),Z3489,Z7065,(R Z487 u78 78)⟩,⟨Z1195,Z4530,Z1195,Z1195⟩,⟨(R u46 Z1935 46),(R Z5022 u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2699,Z6066,Z2699,Z2699⟩⟩,⟨⟨Z706,Z3729,Z7259,Z706⟩,⟨(R u91 Z1387 91),Z4686,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2086 57),(R Z5269 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),Z6326,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z2999,Z6680,(R u68 (R u65 Z118 65) 68)⟩,⟨Z901,(R (R Z4020 u14 14) u78 78),Z7503,Z901⟩,⟨(R u91 Z1590 91),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2345 u110 110),(R Z5718 u112 112),(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨Z323,(R u128 (R u96 Z3303 96) 128),Z6934,Z323⟩,⟨Z1100,(R Z4228 u112 112),Z7766,Z1100⟩,⟨Z1799,(R (R Z4892 u14 14) u78 78),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5835,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z532,Z3547,Z7113,Z532⟩,⟨Z1224,(R Z4566 u106 106),Z1224,Z1224⟩,⟨Z1982,Z5042,Z1982,Z1982⟩,⟨(R u53 Z2725 53),Z6130,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z722,Z3783,Z7298,Z722⟩,⟨(R u91 Z1424 91),Z4729,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2151,Z5311,Z2151,Z2151⟩,⟨Z2859,Z6382,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3052,Z6787,(R u68 Z167 68)⟩,⟨(R u91 Z952 91),(R (R Z4041 u14 14) u78 78),Z7547,(R u91 Z952 91)⟩,⟨(R u96 Z1640 96),(R (R Z4844 u14 14) u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2403,(R (R Z5754 u106 106) u112 112),Z2403,Z2403⟩⟩,⟨⟨(R u4 Z352 4),Z3359,Z6971,(R u4 Z352 4)⟩,⟨Z1129,Z4310,Z7810,Z1129⟩,⟨(R u4 Z1833 4),Z4925,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,Z5868,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z577 68),Z3599,Z7158,(R u68 Z577 68)⟩,⟨Z1289,Z4602,Z1289,Z1289⟩,⟨Z2016,(R Z5105 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2745 117),Z6202,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z739,Z3833,Z7380,Z739⟩,⟨Z1469,(R (R Z4747 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2219,Z5417,Z2219,Z2219⟩,⟨(R u128 Z2903 128),Z6466,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2936 121),Z6560,(R u65 Z23 65)⟩,⟨Z765,Z3881,Z7429,Z765⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4770 u14 14) u78 78),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2245,Z5572,Z2245,Z2245⟩⟩,⟨⟨(R u65 Z214 65),(R u121 (R u117 Z3142 117) 121),Z6869,(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),Z4102,Z7650,(R u68 Z1006 68)⟩,⟨(R u65 Z1700 65),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,(R Z5783 u106 106),Z2438,Z2438⟩⟩,⟨⟨(R u65 Z422 65),Z3427,Z7016,(R u65 Z422 65)⟩,⟨Z1174,Z4502,Z1174,Z1174⟩,⟨(R u117 Z1900 117),Z5006,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,Z6020,Z2671,Z2671⟩⟩,⟨⟨Z639,Z3686,Z7222,Z639⟩,⟨Z1339,Z4648,Z1339,Z1339⟩,⟨Z2060,(R Z5225 u106 106),Z2060,Z2060⟩,⟨(R u117 Z2783 117),Z6282,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 Z2952 57),Z6630,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z3988 u14 14) u78 78),Z7459,(R u65 Z849 65)⟩,⟨Z1573,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1573,Z1573⟩,⟨(R Z2293 u112 112),Z5683,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨Z289,(R Z3235 u64 64),Z6910,Z289⟩,⟨(R u117 Z1064 117),Z4166,Z7718,(R u117 Z1064 117)⟩,⟨(R Z1763 u106 106),(R (R Z4880 u14 14) u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u46 Z2458 46),Z5815,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3498,Z7072,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1206 u32 32),Z4540,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u46 Z1942 46),Z5026,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2707,Z6078,Z2707,Z2707⟩⟩,⟨⟨Z710,Z3739,Z7266,Z710⟩,⟨(R u91 Z1391 91),Z4698,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2121 121),(R Z5275 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2822 53),Z6338,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u57 Z3010 57),Z6719,(R u4 Z154 4)⟩,⟨Z913,(R (R (R Z4024 u14 14) u78 78) u112 112),Z7513,Z913⟩,⟨Z1594,(R (R Z4820 u14 14) u78 78),Z1594,Z1594⟩,⟨(R u46 Z2350 46),(R Z5725 u112 112),(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨Z330,Z3317,Z6940,Z330⟩,⟨Z1113,Z4246,Z7782,Z1113⟩,⟨Z1808,(R (R Z4896 u14 14) u78 78),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5842 u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z546,Z3568,Z7128,Z546⟩,⟨Z1235,(R Z4581 u106 106),Z1235,Z1235⟩,⟨Z1998,Z5048,Z1998,Z1998⟩,⟨(R u53 Z2731 53),Z6142,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z727,Z3789,Z7305,Z727⟩,⟨(R u91 Z1429 91),(R (R Z4733 u14 14) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2189,(R Z5333 u112 112),Z2189,Z2189⟩,⟨(R Z2883 u64 64),Z6410,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3075 u64 64),Z6803,(R u68 Z171 68)⟩,⟨(R u91 Z961 91),(R (R Z4046 u14 14) u78 78),Z7575,(R u91 Z961 91)⟩,⟨(R u96 Z1644 96),(R (R Z4848 u14 14) u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2407,(R Z5759 u106 106),Z2407,Z2407⟩⟩,⟨⟨(R u68 Z366 68),Z3378,Z6979,(R u68 Z366 68)⟩,⟨Z1135,Z4386,Z7846,Z1135⟩,⟨(R u4 Z1838 4),Z4932,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z5954,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z586 68),Z3620,Z7176,(R u68 Z586 68)⟩,⟨Z1299,Z4614,Z1299,Z1299⟩,⟨Z2024,Z5114,Z2024,Z2024⟩,⟨(R u117 Z2750 117),Z6213,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z743,Z3841,Z7389,Z743⟩,⟨Z1473,(R (R Z4751 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2224,Z5538,Z2224,Z2224⟩,⟨(R u57 Z2914 57),Z6474,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2921 57),Z6498,(R u1 Z9 1)⟩,⟨Z748,Z3861,Z7401,Z748⟩,⟨Z1487,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1487,Z1487⟩,⟨Z2232,(R Z5547 u106 106),Z2232,Z2232⟩⟩,⟨⟨(R u1 Z176 1),Z3094,Z6827,(R u1 Z176 1)⟩,⟨(R u4 Z978 4),Z4076,Z7602,(R u4 Z978 4)⟩,⟨(R u96 Z1649 96),(R (R Z4853 u14 14) u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2412,(R Z5764 u106 106),Z2412,Z2412⟩⟩,⟨⟨(R u68 Z377 68),Z3386,Z6992,(R u68 Z377 68)⟩,⟨Z1155,Z4414,Z1155,Z1155⟩,⟨(R u68 Z1857 68),(R Z4969 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,Z5974,Z2646,Z2646⟩⟩,⟨⟨Z595,Z3641,Z7185,Z595⟩,⟨Z1311,(R Z4622 u112 112),Z1311,Z1311⟩,⟨Z2029,(R Z5154 u106 106),Z2029,Z2029⟩,⟨(R u53 Z2755 53),Z6236,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z2941 121),Z6580,(R u65 Z28 65)⟩,⟨(R (R Z782 u14 14) u32 32),Z3886,Z7437,(R (R Z782 u14 14) u32 32)⟩,⟨Z1533,(R (R Z4776 u14 14) u78 78),Z1533,Z1533⟩,⟨Z2258,(R Z5653 u106 106),Z2258,Z2258⟩⟩,⟨⟨Z244,(R Z3180 u64 64),Z6891,Z244⟩,⟨(R u68 Z1015 68),Z4118,Z7671,(R u68 Z1015 68)⟩,⟨Z1729,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1729,Z1729⟩,⟨Z2443,Z5794,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z431 65),Z3446,Z7024,(R u65 Z431 65)⟩,⟨Z1180,(R Z4516 u106 106),Z1180,Z1180⟩,⟨(R u117 Z1911 117),(R Z5012 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2681,Z6040,Z2681,Z2681⟩⟩,⟨⟨(R Z646 u78 78),Z3707,Z7242,(R Z646 u78 78)⟩,⟨(R u91 Z1373 91),(R Z4658 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2077 u112 112),Z5256,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u117 Z2788 117),Z6302,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 Z2973 121),Z6656,(R u4 (R u1 Z89 1) 4)⟩,⟨Z882,(R (R Z4006 u14 14) u78 78),Z7476,Z882⟩,⟨(R u96 Z1583 96),(R (R Z4794 u14 14) u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 Z2304 46),(R Z5708 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨Z303,(R u128 Z3291 128),Z6920,Z303⟩,⟨Z1076,Z4190,Z7738,Z1076⟩,⟨Z1782,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1782,Z1782⟩,⟨(R u46 Z2467 46),Z5823,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z515,Z3506,Z7086,Z515⟩,⟨(R u96 Z1213 96),Z4550,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z1971 u110 110),Z5033,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2715,Z6094,Z2715,Z2715⟩⟩,⟨⟨Z715,Z3758,Z7278,Z715⟩,⟨Z1410,Z4706,Z1410,Z1410⟩,⟨(R u46 Z2137 46),Z5289,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u117 Z2843 117),Z6362,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u121 (R u91 Z3029 91) 121),Z6742,(R u68 Z160 68)⟩,⟨Z924,(R (R Z4032 u14 14) u78 78),Z7525,Z924⟩,⟨Z1599,(R (R Z4825 u14 14) u78 78),Z1599,Z1599⟩,⟨(R u46 Z2359 46),(R Z5734 u112 112),(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u4 Z339 4),Z3337,Z6949,(R u4 Z339 4)⟩,⟨Z1121,Z4278,Z7794,Z1121⟩,⟨Z1817,(R (R Z4901 u14 14) u78 78),Z1817,Z1817⟩,⟨Z2581,Z5854,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z557 4),Z3586,Z7135,(R u4 Z557 4)⟩,⟨(R u121 Z1271 121),(R Z4588 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2007,Z5059,Z2007,Z2007⟩,⟨(R u117 Z2738 117),Z6160,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z732,Z3823,Z7341,Z732⟩,⟨(R u96 Z1439 96),(R (R Z4740 u14 14) u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2207,(R Z5379 u106 106),Z2207,Z2207⟩,⟨(R u128 Z2893 128),Z6426,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2929 57),Z6514,(R u1 Z15 1)⟩,⟨Z752,Z3873,Z7420,Z752⟩,⟨Z1498,(R (R Z4762 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2237,(R Z5552 u112 112),Z2237,Z2237⟩⟩,⟨⟨(R u1 Z193 1),Z3098,Z6850,(R u1 Z193 1)⟩,⟨(R u4 Z986 4),(R Z4084 u106 106),Z7625,(R u4 Z986 4)⟩,⟨(R u96 Z1653 96),(R (R Z4857 u14 14) u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2416,(R (R Z5772 u106 106) u112 112),Z2416,Z2416⟩⟩,⟨⟨Z387,Z3415,Z7004,Z387⟩,⟨Z1161,Z4478,Z1161,Z1161⟩,⟨(R u68 Z1863 68),Z4993,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z5990,Z2661,Z2661⟩⟩,⟨⟨Z619,Z3649,Z7193,Z619⟩,⟨Z1328,Z4634,Z1328,Z1328⟩,⟨Z2038,(R Z5176 u112 112),Z2038,Z2038⟩,⟨(R u53 Z2759 53),Z6254,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2945 121),Z6594,(R u65 Z32 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z3978 u14 14) u78 78),Z7444,(R (R Z806 u78 78) u112 112)⟩,⟨(R u96 Z1541 96),(R (R Z4780 u14 14) u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2268,(R Z5664 u106 106),Z2268,Z2268⟩⟩,⟨⟨Z264,(R Z3209 u110 110),Z6896,Z264⟩,⟨(R u53 Z1032 53),Z4127,Z7679,(R u53 Z1032 53)⟩,⟨Z1738,(R (R Z4873 u14 14) u78 78),Z1738,Z1738⟩,⟨Z2447,(R Z5800 u112 112),Z2447,Z2447⟩⟩,⟨⟨(R Z461 u14 14),Z3471,Z7044,(R Z461 u14 14)⟩,⟨Z1186,Z4524,Z1186,Z1186⟩,⟨Z1924,(R Z5018 u106 106),Z1924,Z1924⟩,⟨Z2694,Z6054,Z2694,Z2694⟩⟩,⟨⟨(R Z650 u78 78),Z3721,Z7252,(R Z650 u78 78)⟩,⟨(R u91 Z1381 91),Z4676,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2081 u112 112),(R Z5261 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u53 Z2808 53),Z6316,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u121 Z2979 121),Z6666,(R u68 (R u65 Z115 65) 68)⟩,⟨Z895,(R (R Z4014 u14 14) u78 78),Z7486,Z895⟩,⟨(R u96 Z1587 96),(R (R Z4798 u14 14) u78 78),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2336,(R Z5713 u106 106),Z2336,Z2336⟩⟩,⟨⟨Z316,(R u128 (R u96 Z3297 96) 128),Z6927,Z316⟩,⟨Z1090,Z4212,Z7754,Z1090⟩,⟨Z1793,(R (R Z4889 u14 14) u78 78),Z1793,Z1793⟩,⟨Z2507,Z5830,Z2507,Z2507⟩⟩,⟨⟨Z526,Z3534,Z7107,Z526⟩,⟨Z1221,(R Z4560 u106 106),Z1221,Z1221⟩,⟨(R Z1975 u110 110),(R Z5037 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2721 53),Z6118,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z719,Z3776,Z7295,Z719⟩,⟨(R Z1420 u32 32),Z4724,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2145,Z5303,Z2145,Z2145⟩,⟨(R u117 Z2847 117),Z6377,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u121 Z3039 121),Z6781,(R u68 Z164 68)⟩,⟨(R Z942 u27 27),(R (R Z4038 u14 14) u78 78),Z7537,(R Z942 u27 27)⟩,⟨(R u96 Z1637 96),(R (R Z4841 u14 14) u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z5745,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩⟩,⟨⟨(R u4 Z346 4),Z3353,Z6965,(R u4 Z346 4)⟩,⟨Z1126,Z4298,Z7803,Z1126⟩,⟨(R u4 Z1827 4),Z4907,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2599,Z5862,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z564 4),Z3594,Z7146,(R u4 Z564 4)⟩,⟨(R u121 Z1279 121),(R Z4596 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2012,(R Z5078 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2742 117),Z6178,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z736,Z3829,Z7365,Z736⟩,⟨Z1453,(R (R (R Z4744 u14 14) u78 78) u112 112),Z1453,Z1453⟩,⟨Z2214,Z5392,Z2214,Z2214⟩,⟨(R u128 Z2899 128),Z6450,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2933 121),Z6538,(R u65 Z20 65)⟩,⟨Z756,Z3877,Z7425,Z756⟩,⟨Z1507,(R (R Z4766 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2241,(R Z5559 u112 112),Z2241,Z2241⟩⟩,⟨⟨(R u65 Z208 65),(R u57 (R u53 Z3122 53) 57),Z6858,(R u65 Z208 65)⟩,⟨(R u68 Z999 68),Z4092,Z7641,(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2420,(R Z5779 u106 106),Z2420,Z2420⟩⟩,⟨⟨(R u65 Z415 65),Z3422,Z7010,(R u65 Z415 65)⟩,⟨Z1167,Z4490,Z1167,Z1167⟩,⟨(R u53 Z1879 53),Z5003,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z6006,Z2667,Z2667⟩⟩,⟨⟨Z625,Z3682,Z7200,Z625⟩,⟨Z1336,Z4643,Z1336,Z1336⟩,⟨Z2056,Z5194,Z2056,Z2056⟩,⟨(R u53 Z2763 53),Z6266,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z2949 57),Z6610,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z3985 u14 14) u78 78),Z7455,(R u65 Z840 65)⟩,⟨Z1567,(R (R Z4785 u14 14) u78 78),Z1567,Z1567⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5668 u106 106),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3232 u64 64),Z6905,(R Z279 u78 78)⟩,⟨(R u117 Z1058 117),Z4154,Z7694,(R u117 Z1058 117)⟩,⟨(R Z1760 u106 106),(R (R Z4877 u14 14) u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2452 u112 112),Z5806,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3491,Z7068,(R (R Z488 u78 78) u106 106)⟩,⟨Z1198,Z4532,Z1198,Z1198⟩,⟨Z1937,Z5023,Z1937,Z1937⟩,⟨Z2700,Z6070,Z2700,Z2700⟩⟩,⟨⟨Z707,Z3733,Z7260,Z707⟩,⟨(R u91 Z1388 91),Z4690,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2089 57),(R (R Z5270 u106 106) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2818 53),Z6328,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u57 Z3000 57),Z6682,(R u4 Z144 4)⟩,⟨Z903,(R (R (R Z4021 u14 14) u78 78) u112 112),Z7507,Z903⟩,⟨(R u91 Z1591 91),(R (R Z4817 u14 14) u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2346 u110 110),Z5721,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨Z327,(R u128 (R u96 Z3305 96) 128),Z6935,Z327⟩,⟨Z1101,Z4230,Z7770,Z1101⟩,⟨Z1802,(R (R Z4893 u14 14) u78 78),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5836,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z3548,Z7119,(R u91 Z535 91)⟩,⟨(R u96 Z1226 96),(R Z4570 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1984,Z5044,Z1984,Z1984⟩,⟨(R u53 Z2726 53),Z6133,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z723,Z3784,Z7301,Z723⟩,⟨(R u96 (R u91 Z1425 91) 96),Z4730,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u46 Z2154 46),Z5312,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2878,Z6390,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3072,Z6788,(R u68 Z168 68)⟩,⟨(R u91 Z954 91),(R (R Z4042 u14 14) u78 78),Z7552,(R u91 Z954 91)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z4845 u14 14) u78 78),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2404,(R Z5755 u106 106),Z2404,Z2404⟩⟩,⟨⟨(R u4 Z353 4),Z3373,Z6973,(R u4 Z353 4)⟩,⟨Z1130,Z4374,Z7824,Z1130⟩,⟨(R u4 Z1834 4),(R Z4927 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,Z5872,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z580 68),Z3603,Z7164,(R u68 Z580 68)⟩,⟨Z1290,Z4606,Z1290,Z1290⟩,⟨Z2018,Z5106,Z2018,Z2018⟩,⟨(R u117 Z2747 117),Z6206,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z740,Z3835,Z7383,Z740⟩,⟨Z1470,(R (R Z4748 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2220,(R Z5522 u106 106),Z2220,Z2220⟩,⟨Z2904,Z6470,Z2904,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z2937 121),Z6562,(R u65 Z24 65)⟩,⟨Z767,Z3882,Z7431,Z767⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z4772 u14 14) u78 78),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2248,Z5575,Z2248,Z2248⟩⟩,⟨⟨(R u65 Z218 65),(R u121 (R u117 Z3148 117) 121),Z6872,(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),Z4106,Z7657,(R u68 Z1008 68)⟩,⟨(R u65 Z1703 65),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,(R Z5784 u106 106),Z2439,Z2439⟩⟩,⟨⟨(R u65 Z424 65),Z3428,Z7017,(R u65 Z424 65)⟩,⟨Z1176,Z4506,Z1176,Z1176⟩,⟨(R u117 Z1903 117),Z5008,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,Z6022,Z2677,Z2677⟩⟩,⟨⟨Z640,Z3689,Z7227,Z640⟩,⟨Z1340,(R Z4650 u112 112),Z1340,Z1340⟩,⟨Z2062,Z5226,Z2062,Z2062⟩,⟨(R u117 Z2784 117),Z6284,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 Z2953 57),Z6634,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z851 65),(R (R Z3994 u14 14) u78 78),Z7462,(R u65 Z851 65)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z4790 u14 14) u78 78),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2294 u106 106) u112 112),Z5685,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨Z291,Z3237,Z6911,Z291⟩,⟨(R u117 Z1065 117),Z4174,Z7721,(R u117 Z1065 117)⟩,⟨(R Z1764 u106 106),(R (R Z4881 u14 14) u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2459,Z5816,Z2459,Z2459⟩⟩,⟨⟨Z493,Z3500,Z7073,Z493⟩,⟨(R Z1207 u32 32),Z4542,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1947,Z5027,Z1947,Z1947⟩,⟨Z2709,Z6080,Z2709,Z2709⟩⟩,⟨⟨Z711,Z3741,Z7267,Z711⟩,⟨(R u91 Z1392 91),Z4701,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2123 121),(R Z5276 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z6340,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u57 Z3011 57),Z6722,(R u4 Z155 4)⟩,⟨Z914,(R (R Z4026 u14 14) u78 78),Z7516,Z914⟩,⟨Z1595,(R (R Z4821 u14 14) u78 78),Z1595,Z1595⟩,⟨(R u46 Z2351 46),Z5729,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨Z332,Z3319,Z6941,Z332⟩,⟨Z1114,Z4258,Z7784,Z1114⟩,⟨Z1813,(R (R Z4897 u14 14) u78 78),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5843 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z3581,Z7129,(R u4 Z548 4)⟩,⟨(R u57 Z1242 57),(R Z4582 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2000,Z5049,Z2000,Z2000⟩,⟨(R u53 Z2732 53),Z6145,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z728,Z3801,Z7317,Z728⟩,⟨(R u96 Z1431 96),(R (R Z4734 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2194,Z5338,Z2194,Z2194⟩,⟨(R Z2884 u64 64),Z6414,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3078 u64 64),Z6821,(R u68 Z172 68)⟩,⟨Z966,(R (R Z4048 u14 14) u78 78),Z7576,Z966⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2408,(R Z5760 u106 106),Z2408,Z2408⟩⟩,⟨⟨(R u68 Z367 68),Z3380,Z6982,(R u68 Z367 68)⟩,⟨Z1137,Z4390,Z1137,Z1137⟩,⟨(R u68 Z1848 68),Z4935,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z5958,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z587 68),Z3632,Z7177,(R u68 Z587 68)⟩,⟨Z1300,Z4615,Z1300,Z1300⟩,⟨Z2025,Z5130,Z2025,Z2025⟩,⟨(R u117 Z2751 117),Z6214,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z744,Z3854,Z7390,Z744⟩,⟨Z1476,(R (R Z4752 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2225,Z5540,Z2225,Z2225⟩,⟨(R u57 Z2916 57),Z6482,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40531 ok40531)
