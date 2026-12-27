import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s36826 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127525053) (lf 747678908312502292) (lf 155653)) (node (lf 1297054836638056472) (lf 12482723847) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 105015911211163) (lf 113261912113206) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020317460381850) (lf 1022418281220735008) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 1384581) (lf 3195173) (lf 792721505682587680) (lf 1384581)) (node (lf 15637749927) (lf 963857187447488540) (lf 15637749927) (lf 15637749927)) (node (lf 11953832472922519257092) (lf 131955220676686) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071983720075411622) (lf 1130511271226540092) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715087) (lf 3227993) (lf 990879885260718112) (lf 10805715087)) (node (lf 97318524510351) (lf 113260301500446) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285601153092) (lf 8855419057754612645974) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194637) (lf 990876589812842508) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805780629) (lf 1089564) (lf 8560280146579838173246) (lf 10805780629)) (node (lf 99517816152213) (lf 8412526041208705155118) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449541) (lf 1022425976594284558) (lf 16443449541) (lf 16443449541)) (node (lf 2007251) (lf 855768601125699598) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335429) (lf 8523849841) (lf 891794096388620308) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 14630838362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 9150566945342316298294) (lf 68723570810909) (lf 68723570810909)) (node (lf 52232909938767) (lf 1022421580024102948) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11476787339) (lf 3178801) (lf 96767358779440) (lf 11476787339)) (node (lf 11745452195) (lf 1116991671687872540) (lf 11745452195) (lf 11745452195)) (node (lf 127007486189767) (lf 139652607492186) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404901) (lf 1044959920871243838) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013723795) (lf 3506533) (lf 6789194543922755797030) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 9150512888952648220702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104501263) (lf 9372081016405773746266) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 738667311011233804) (lf 16980484269) (lf 16980484269))) (node (node (lf 981886983952621714) (lf 1134993976576671774) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 30239992635415) (lf 139649654702126) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1022424877485293588) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 7305649321597894688782) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 565253) (lf 3195149) (lf 7010483406417541988374) (lf 565253)) (node (lf 56628540203047) (lf 17046741118) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705583) (lf 136351925076026) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 1022435873809694758) (lf 827491) (lf 827491))) (node (node (lf 112711552868493) (lf 3309881) (lf 108861986684998) (lf 112711552868493)) (node (lf 103915460059301) (lf 17046683676) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028805) (lf 7896134317226884448332) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 1044959922884509788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47832447049751) (lf 3285391) (lf 8117423173124600873008) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 9298194927933650157598) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1974479) (lf 1022399588180606988) (lf 1974479) (lf 1974479)) (node (lf 16175194319) (lf 8560136003903971360780) (lf 16175194319) (lf 16175194319))) (node (node (lf 18144022421519) (lf 11678031918) (lf 18144022421519) (lf 18144022421519)) (node (lf 855784546461073558) (lf 9150620984139798331438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549304248486510616) (lf 1022420479572934678) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8523800631) (lf 891790797853736974) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 204807) (lf 3162391) (lf 7010609507207108591638) (lf 204807)) (node (lf 8486322024707362447494) (lf 1117012563281772634) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200551768223) (lf 9298276008120105762874) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229092) (lf 1044959919931719728) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 113810124955787) (lf 3260743) (lf 7010591498306157215776) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 1117019159478976540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107553867) (lf 8412679181188222074958) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 7896026205551422750854) (lf 3506557) (lf 1044936275599802424) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 112161729380396) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 76972458491916) (lf 1728707) (lf 1728707)) (node (lf 132507057856689) (lf 8117234003248553295886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521357582479) (lf 963869285229969460) (lf 88521357582479) (lf 88521357582479)) (node (lf 833265998702641304) (lf 139650057355316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16711885001) (lf 103364428587068) (lf 16711885001) (lf 16711885001)) (node (lf 136904768684216) (lf 855768601528352788) (lf 136904768684216) (lf 136904768684216))))) (node (node (node (node (lf 155655) (lf 1139548160517701820) (lf 792714904586289172) (lf 155655)) (node (lf 10805829785) (lf 1144016568389681159) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150619963546) (lf 131953610063926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 1022424878290599968) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1646737) (lf 3162407) (lf 882793498230161440) (lf 1646737)) (node (lf 12416589993) (lf 810742494416699420) (lf 12416589993) (lf 12416589993)) (node (lf 125907840311491) (lf 119861129461846) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 1130522266342981692) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3359067) (lf 7010510435711887654948) (lf 11879456909)) (node (lf 105015240155279) (lf 126454441230366) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980237) (lf 9298194958719975735382) (lf 13758980237) (lf 13758980237)) (node (lf 7315693613) (lf 6125039685380314759180) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563942553) (lf 125353251864604) (lf 8560280150977884684358) (lf 14563942553)) (node (lf 103915996881045) (lf 102266258800686) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482261) (lf 124804099981326) (lf 16443482261) (lf 16443482261)) (node (lf 2056371) (lf 6051252710184853962766) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335431) (lf 3227907) (lf 720660612841209878) (lf 1335431)) (node (lf 95119098552483) (lf 15436128358) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021037) (lf 9150611981338590085174) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909873183) (lf 1130524463755657252) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 855787293628678204) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 12482723868) (lf 12550758539) (lf 12550758539)) (node (lf 127008023044291) (lf 138553766936676) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404841) (lf 124807723860036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 7010591501604692099110) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 8412679154799943008286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 9298240002412830916708) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 7010555458514021908492) (lf 7584211047) (lf 7584211047))) (node (node (lf 33537319477269) (lf 810742499852582956) (lf 33537319477269) (lf 33537319477269)) (node (lf 93696104730988573316399126) (lf 9150512897748741242926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 1130524462681915412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 8117360104038119899150) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1613957) (lf 3326221) (lf 8560009908611962896406) (lf 1613957)) (node (lf 88859811120685952419553286) (lf 1117004866834595916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216672799) (lf 9371864826031473524794) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 1044959919260631078) (lf 1859779) (lf 1859779))) (node (node (lf 918828891447050372) (lf 3473723) (lf 1044956070164627548) (lf 918828891447050372)) (node (lf 130304007577765) (lf 981897974504865820) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270279) (lf 9298122895628379537484) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 5903597691702104670220) (lf 909421) (lf 909421))) (node (node (lf 84023517546408279848181766) (lf 3424627) (lf 990888681353740336) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 6715398563727063498796) (lf 1466419) (lf 1466419)) (node (lf 16174915785) (lf 1022407284762116108) (lf 16174915785) (lf 16174915785)) (node (lf 16040911023) (lf 8560145011103226118156) (lf 16040911023) (lf 16040911023))) (node (node (lf 52229017165839) (lf 927837189810274350) (lf 52229017165839) (lf 52229017165839)) (node (lf 66524279136297) (lf 9150404814656219037748) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777879) (lf 1130512368188047382) (lf 1777879) (lf 1777879)) (node (lf 2039929) (lf 1044913185855619086) (lf 2039929) (lf 2039929)))) (node (node (node (lf 335889) (lf 3293463) (lf 846759199626461206) (lf 335889)) (node (lf 3288670247) (lf 1117018060839911524) (lf 3288670247) (lf 3288670247)) (node (lf 1144019321196232862) (lf 117661435084876) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 1022424879901212728) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3440973) (lf 846764697184600096) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 94568603549726) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 9371909873022863589454) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 693636815382560780) (lf 2056431) (lf 2056431))) (node (node (lf 3825410071) (lf 3408255) (lf 8117459208518689669180) (lf 3825410071)) (node (lf 33538930286613) (lf 125355869110316) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1022399588314824718) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 6493929531958414721038) (lf 958563) (lf 958563))) (node (node (lf 105014032031895) (lf 1144013270325116980) (lf 105014032031895) (lf 105014032031895)) (node (lf 1116994424494424216) (lf 8486529193584326639668) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357961290) (lf 138001461231678) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 1044919785878257684) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 286731) (lf 8523604031) (lf 7010609506107596963860) (lf 286731)) (node (lf 2885984291) (lf 13825515598) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 9371864823832450269238) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 1130524463487221792) (lf 14832853197) (lf 14832853197))) (node (node (lf 7379454317793767374980) (lf 3309863) (lf 1044923084815794208) (lf 7379454317793767374980)) (node (lf 1400875) (lf 11677319196) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 136353804124246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 1044959920737026108) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1450129) (lf 3490139) (lf 8560081973902582349860) (lf 1450129)) (node (lf 105015105872015) (lf 139648580960286) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906480325) (lf 9372081014206750490710) (lf 15906480325) (lf 15906480325)) (node (lf 16175177957) (lf 7010483400919983849484) (lf 16175177957) (lf 16175177957))) (node (node (lf 120407194820755) (lf 126452897726492) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002839869819446395028) (lf 113261375242286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 124804905730068) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1126034062429536434) (lf 7010483402019495477262) (lf 1126034062429536434) (lf 1126034062429536434)))) (node (node (node (lf 1335443) (lf 3383707) (lf 882790199426842646) (lf 1335443)) (node (lf 99517413531813) (lf 16107044871) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150198964) (lf 9372080996614564446262) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418591) (lf 1022418281623388198) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 42334217805837) (lf 3473717) (lf 1044938477978583100) (lf 42334217805837)) (node (lf 26941055082509) (lf 13825064988) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 138553901154406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 124807858077766) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 7231979452087373643814) (lf 83417800140907063963435012)) (node (lf 97318524526737) (lf 8855419026968287068190) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714383) (lf 9298240003512342544486) (lf 16040714383) (lf 16040714383)) (node (lf 8523735143) (lf 6936804511016068513804) (lf 8523735143) (lf 8523735143))) (node (node (lf 51131384602653) (lf 11543830572) (lf 51131384602653) (lf 51131384602653)) (node (lf 101717107859607) (lf 9150548926545760272430) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761685926086) (lf 137999045279766) (lf 118761685926086) (lf 118761685926086)) (node (lf 16443547829) (lf 7010591488410552565774) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 319495) (lf 3260687) (lf 7305658333195195957270) (lf 319495)) (node (lf 127005875314855) (lf 981902375571374166) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 8855401027962940342330) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280644) (lf 1022425978875985968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43432789811215) (lf 3350935) (lf 738678306127511584) (lf 43432789811215)) (node (lf 103915460010125) (lf 981902372551442460) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 9298185946023162839116) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 6936615359831718608908) (lf 909387) (lf 909387))) (node (node (lf 100615985488019) (lf 3449251) (lf 8117414170323392626744) (lf 100615985488019)) (node (lf 3959873587) (lf 98967589650476) (lf 3959873587) (lf 3959873587)) (node (lf 1974473) (lf 1022418279878557708) (lf 1974473) (lf 1974473)) (node (lf 1974385) (lf 990868890144440332) (lf 1974385) (lf 1974385))) (node (node (lf 52231030431767) (lf 1035923580867362862) (lf 52231030431767) (lf 52231030431767)) (node (lf 11511308765289616048152) (lf 113261777895476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384969) (lf 137998776385558) (lf 14564384969) (lf 14564384969)) (node (lf 66527500640313) (lf 6936651393026784149524) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 79791760605869320014184452) (lf 3490079) (lf 855766398881218582) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 1117019159478976517) (lf 3825541157) (lf 3825541157)) (node (lf 13624713411) (lf 131955086458956) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 1022435875017654328) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3408207) (lf 855771896439357472) (lf 1187857)) (node (lf 25841409253391) (lf 9297942726354516951070) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698504387) (lf 9371927887421373104206) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 8117243009348296425484) (lf 1859755) (lf 1859755))) (node (node (lf 5972893717) (lf 3539327) (lf 8560262131081817030716) (lf 5972893717)) (node (lf 93091568025198314593337364) (lf 138550008840236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352197) (lf 1022405085873045518) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 7305586271203111387150) (lf 974931) (lf 974931))) (node (node (lf 720663361889681550) (lf 12214919222) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11585104751533025091626) (lf 8855473082258443518004) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 12765696389844703002698) (lf 124809334964316) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056411) (lf 7010483405318030360596) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 548899) (lf 17114808510) (lf 7231979442191768993812) (lf 548899)) (node (lf 12013854883) (lf 14362001415) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860077) (lf 9371873831031705026614) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810637) (lf 1022408385884373028) (lf 1810637) (lf 1810637))) (node (node (lf 10403029131) (lf 3457325) (lf 91269800640550) (lf 10403029131)) (node (lf 11745468587) (lf 12080021532) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 126458467762266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 1022435875420307518) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 3514795) (lf 846766896207855652) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 9298077834343338311710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629901) (lf 9298239996915272777818) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 6493992581253686394892) (lf 16980484325) (lf 16980484325))) (node (node (lf 120409073868947) (lf 139646432673799) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930791) (lf 126455514972206) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1022413882368851988) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 8560009904213916385294) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 3260681) (lf 1044919786012475414) (lf 1089541)) (node (lf 8412490009117514285188) (lf 16912523388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148527) (lf 119859250413626) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810593) (lf 1130507971215212582) (lf 1810593) (lf 1810593))) (node (node (lf 81000834017453136196747268) (lf 3178809) (lf 104463940173886) (lf 81000834017453136196747268)) (node (lf 90673421238059478307651620) (lf 15435874332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 4899528773) (lf 139654083887216) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 124809066037336) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12147925139) (lf 3441003) (lf 828759094768107568) (lf 12147925139)) (node (lf 132503030833321) (lf 8486529181489698734110) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695949) (lf 9298276037806919712880) (lf 1695949) (lf 1695949)) (node (lf 8523735087) (lf 7010609501709550452748) (lf 8523735087) (lf 8523735087))) (node (node (lf 51131384569869) (lf 810743599364210734) (lf 51131384569869) (lf 51131384569869)) (node (lf 855785096552530086) (lf 9298140893534214635566) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 118211594469526) (lf 1130494776001740822) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147479) (lf 8117414147233648443406) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1368199) (lf 3227925) (lf 7010591492808599076886) (lf 1368199)) (node (lf 127005875364007) (lf 1144031962157006934) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551866527) (lf 9150566947541339553850) (lf 140200551866527) (lf 140200551866527)) (node (lf 134705812644037) (lf 1130524464560963632) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81605370723237347941498886) (lf 3293509) (lf 8117360113933724549152) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 1144034160575987740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 9298276018015710412876) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 6493920523659648335884) (lf 614443) (lf 614443))) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 855785090578890808) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 9371765739143089799212) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1022424876948422668) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 5903624714399380570126) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10551960982613777367054) (lf 1144009971319816199) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136901614297257) (lf 126455917625396) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043033) (lf 124805576867876) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905574121688) (lf 720660612706992148) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1384583) (lf 3244321) (lf 972859989193064470) (lf 1384583)) (node (lf 7046897705) (lf 1144050653720461432) (lf 7046897705) (lf 7046897705)) (node (lf 14161633475) (lf 117661569302606) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999238) (lf 138001058086968) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214731789) (lf 3424599) (lf 8560172043696106668064) (lf 2214731789)) (node (lf 91277957943850287122137102) (lf 102265185058846) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688581) (lf 9372026966613175435342) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023323630321834) (lf 828747003227209740) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893333) (lf 95666571690012) (lf 8117459209618201296958) (lf 10268893333)) (node (lf 101716973740197) (lf 9372026947921477763116) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 1022413881966198798) (lf 14161584277) (lf 14161584277)) (node (lf 679987) (lf 8559964868217642598414) (lf 679987) (lf 679987))) (node (node (lf 855771350710796430) (lf 1135007170716205110) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559963) (lf 9372026952319524274228) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020867820241098) (lf 127558583795816) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389566525) (lf 6936714443421567451156) (lf 8389566525) (lf 8389566525)))))) (node (node (node (node (node (lf 286725) (lf 1139548161054703836) (lf 6936768486617095995412) (lf 286725)) (node (lf 1297054836638056464) (lf 12483354682) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 102816351084699) (lf 117659958689846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1022420480244023328) (lf 1810525) (lf 1810525))) (node (node (lf 1646725) (lf 3227941) (lf 828750302701617184) (lf 1646725)) (node (lf 11879653541) (lf 981871586225405980) (lf 11879653541) (lf 11879653541)) (node (lf 97926681079912863791333380) (lf 136353267253326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1022425979681292348) (lf 1908841) (lf 1908841))) (node (node (lf 11879456911) (lf 3277145) (lf 8560280130087163756576) (lf 11879456911)) (node (lf 105015240155303) (lf 117658348077086) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 9150566962934502342742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194605) (lf 84671791349772) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416393365) (lf 229383) (lf 8560280149878373056580) (lf 12416393365)) (node (lf 103916265447589) (lf 8855247898978539700270) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564237461) (lf 1130512367651176462) (lf 14564237461) (lf 14564237461)) (node (lf 2007219) (lf 882790198889971726) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597573) (lf 8523817073) (lf 972858889681436692) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 9298140897932261146678) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364451415) (lf 1022424878559035428) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624270987) (lf 3211569) (lf 846777895350665272) (lf 13624270987)) (node (lf 12550791339) (lf 12214255644) (lf 12550791339) (lf 12550791339)) (node (lf 127008023060679) (lf 126459138850916) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835916005) (lf 1022425980218163268) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3539301) (lf 8117360117232259432486) (lf 14161207443)) (node (lf 1450033) (lf 9298086841542593069086) (lf 1450033) (lf 1450033)) (node (lf 12322920488879339946054) (lf 9150621013826612281444) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906480301) (lf 6936723446222775697420) (lf 15906480301) (lf 15906480301))) (node (node (lf 981886983952621706) (lf 1144001175697211422) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638307581975) (lf 8855355985369596788782) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1022425976996937748) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114405) (lf 8560027918612425900046) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1155205) (lf 3244301) (lf 7969714098252183502870) (lf 1155205)) (node (lf 88858040197222780681601030) (lf 17046683655) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705567) (lf 138550948364346) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 1022438072832983078) (lf 843875) (lf 843875))) (node (node (lf 774698310208405636) (lf 3359035) (lf 990910675612827736) (lf 774698310208405636)) (node (lf 103915460059277) (lf 1117004865827602460) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047159881) (lf 8043708269816829296716) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 127558583386206) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 84022336846697872777953286) (lf 3457393) (lf 855780692532379696) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 9298239963929923944478) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1695889) (lf 124804905664524) (lf 1695889) (lf 1695889)) (node (lf 16175194287) (lf 7231979437793722482700) (lf 16175194287) (lf 16175194287))) (node (node (lf 34636831121431) (lf 11677319175) (lf 34636831121431) (lf 34636831121431)) (node (lf 1515577) (lf 9372026949020989390894) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 855766399216762902) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798679) (lf 972855591146553358) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335879) (lf 3211543) (lf 7305757412386998288406) (lf 335879)) (node (lf 8486322024707295297670) (lf 1035953267547095140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860289795624386718) (lf 9372062984415078187066) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8707908163813707907236) (lf 846777891659677752) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 113811198697611) (lf 3293511) (lf 828750298675085344) (lf 113811198697611)) (node (lf 1433647) (lf 1117024657037197340) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 8855401038958056620110) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 8117234002149041668108) (lf 1941707) (lf 1941707))) (node (node (lf 1253401) (lf 3539325) (lf 8117423179721670639676) (lf 1253401)) (node (lf 12550824083) (lf 113261241024556) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 124803965763596) (lf 1728659) (lf 1728659)) (node (lf 16175177905) (lf 666610816484802574) (lf 16175177905) (lf 16175177905))) (node (node (lf 105014166282391) (lf 981883683739484212) (lf 105014166282391) (lf 105014166282391)) (node (lf 1116994424628740264) (lf 9371873829932193398836) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16711884953) (lf 124807187480636) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 972862191840198676) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 286727) (lf 9335178535360133824700) (lf 6936804515414115024916) (lf 286727)) (node (lf 10805829777) (lf 13691297868) (lf 10805829777) (lf 10805829777)) (node (lf 9224218816401005428890) (lf 136351656640566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718491165) (lf 1022425977802244128) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 1384601) (lf 3211559) (lf 972865490777735200) (lf 1384601)) (node (lf 15637815465) (lf 11543085084) (lf 15637815465) (lf 15637815465)) (node (lf 15369543875) (lf 125358687682646) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498665) (lf 1022438074309378108) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187981) (lf 3391835) (lf 6936768495413189017636) (lf 1187981)) (node (lf 131404458762415) (lf 131951999451166) (lf 131404458762415) (lf 131404458762415)) (node (lf 112713566560397) (lf 9372026971011221946454) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 6493974566855176880140) (lf 8389501005) (lf 8389501005))) (node (node (lf 14564139161) (lf 125351036682247) (lf 990910671586295896) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 7600896323561772761134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 137998239514638) (lf 16443285653) (lf 16443285653)) (node (lf 1859795) (lf 6493974567954688507918) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204363) (lf 3416479) (lf 828747003898298390) (lf 1204363)) (node (lf 99517413499043) (lf 15435874311) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 9150620988537844842550) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451359) (lf 124805576376356) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1155085) (lf 3326257) (lf 972880883940524092) (lf 1155085)) (node (lf 1417261) (lf 918836583665713180) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 139653278580836) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 1044959921273897028) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3457383) (lf 8560118003799113007142) (lf 1220629)) (node (lf 11216124826914795094032) (lf 8855401012569777553438) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 13893197967) (lf 9372026978707803340900) (lf 13893197967) (lf 13893197967)) (node (lf 8523751535) (lf 8117360102938608271372) (lf 8523751535) (lf 8523751535))) (node (node (lf 51129505521685) (lf 810742494416699399) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015777091763) (lf 9298086850338686091310) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 124804502634516) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072821) (lf 792711606051405838) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1105927) (lf 3162383) (lf 6936714444521079078934) (lf 1105927)) (node (lf 127004935774371) (lf 1135019265344110668) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216607263) (lf 8855364999165921312826) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859747) (lf 1022418282294476848) (lf 1859747) (lf 1859747))) (node (node (lf 918828891648401540) (lf 3506491) (lf 127553684439134) (lf 918828891648401540)) (node (lf 103915728511117) (lf 1026933971449659420) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 8486484170782192386124) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 6051171644292049518604) (lf 893027) (lf 893027))) (node (node (lf 100615985504407) (lf 3506547) (lf 8560280138883256778800) (lf 100615985504407)) (node (lf 3691421747) (lf 6862972516317008347180) (lf 3691421747) (lf 3691421747)) (node (lf 1974477) (lf 1022408384273760268) (lf 1974477) (lf 1974477)) (node (lf 17114718415) (lf 891789698342109196) (lf 17114718415) (lf 17114718415))) (node (node (lf 52231030448159) (lf 963865986695086126) (lf 52231030448159) (lf 52231030448159)) (node (lf 11511025036863824265240) (lf 9297978767246163886132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 1022435872735952918) (lf 14564384969) (lf 14564384969)) (node (lf 8121032793) (lf 693636815919431700) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 598033) (lf 3326231) (lf 7305766419586253045782) (lf 598033)) (node (lf 3825541159) (lf 1117018059967332359) (lf 3825541159) (lf 3825541159)) (node (lf 1144019320927797406) (lf 119860458373196) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 57731273252903) (lf 1022425979412856888) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842263877932630150) (lf 3457357) (lf 8560136014899087638560) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 95668115193886) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198019) (lf 8855419053356566134862) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 5903633720499123699724) (lf 1958091) (lf 1958091))) (node (node (lf 5972893719) (lf 3441023) (lf 891816086621175868) (lf 5972893719)) (node (lf 31339638464533) (lf 126455380754476) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 1130485979371716622) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 6789077437138304417806) (lf 958547) (lf 958547))) (node (node (lf 105014032031887) (lf 837769590141796359) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 8855464075059188760628) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185298) (lf 124807724351556) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1007675) (lf 6493974571253223391252) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548875) (lf 115457101795695841518534718) (lf 8117414150532183326740) (lf 548875)) (node (lf 11208532131) (lf 13825064967) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 7896134305132256542774) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 124805307940896) (lf 16980353243) (lf 16980353243))) (node (node (lf 1138699) (lf 3375405) (lf 990882088310505508) (lf 1138699)) (node (lf 3154485291) (lf 1026916379263352860) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1130531062436134972) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1204243) (lf 3539291) (lf 6936804524210208047140) (lf 1204243)) (node (lf 131403384938639) (lf 8043699237328807100446) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758931085) (lf 8486529214475047567450) (lf 13758931085) (lf 13758931085)) (node (lf 16980517101) (lf 8117288045344570212364) (lf 16980517101) (lf 16980517101))) (node (node (lf 102815008776331) (lf 131948911755271) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 1022405086275698708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007157) (lf 7969714093854136991758) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3178761) (lf 891797398681600022) (lf 1597587)) (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (node (lf 138551150198956) (lf 112162668904506) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364353055) (lf 1022420480646676518) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 891817190159335486) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 14362001436) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489772093574) (lf 139653412798566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789388457) (lf 138001997611078) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10182728842672787832836) (lf 3342697) (lf 8117423167627042734118) (lf 10182728842672787832836)) (node (lf 132503030849709) (lf 9150566932148176764958) (lf 132503030849709) (lf 132503030849709)) (node (lf 113813078204559) (lf 9372026979807314968678) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 7010591487311040937996) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537050976269) (lf 1026915279751708679) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015642841239) (lf 9371909855430677545006) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761685926038) (lf 1022405086409916438) (lf 118761685926038) (lf 118761685926038)) (node (lf 2007221) (lf 8117396132835138928654) (lf 2007221) (lf 2007221)))) (node (node (node (lf 581639) (lf 3293455) (lf 747680007824130070) (lf 581639)) (node (lf 100617059360931) (lf 1026938371710943318) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866551) (lf 9150548933142830039098) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280612) (lf 1130512369932877872) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863667727) (lf 3547567) (lf 6936723457217891975200) (lf 43433863667727)) (node (lf 130304812884133) (lf 1135024762163740700) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777865) (lf 9150621000632472748108) (lf 1777865) (lf 1777865)) (node (lf 909355) (lf 8117206980551277395980) (lf 909355) (lf 909355))) (node (node (lf 118208171532435) (lf 3187075) (lf 846777891324133432) (lf 118208171532435)) (node (lf 12282405043) (lf 6863008545114027376684) (lf 12282405043) (lf 12282405043)) (node (lf 1974417) (lf 846753702403866636) (lf 1974417) (lf 1974417)) (node (lf 7584210993) (lf 8560280119092047478796) (lf 7584210993) (lf 7584210993))) (node (node (lf 52231030431759) (lf 1080959577006932014) (lf 52231030431759) (lf 52231030431759)) (node (lf 101717107974313) (lf 117659824472116) (lf 101717107974313) (lf 101717107974313)) (node (lf 16711885015) (lf 1044959918186889238) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 7010438369321756573716) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1106053) (lf 3522847) (lf 8560145016600784257046) (lf 1106053)) (node (lf 7046766629) (lf 1144040758250029158) (lf 7046766629) (lf 7046766629)) (node (lf 14161584323) (lf 136353133035596) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 1022438074040942648) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140973581) (lf 3440975) (lf 8560145022098342395936) (lf 1140973581)) (node (lf 34637770743823) (lf 98966650126366) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698504331) (lf 8486529207877977800782) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 675616916227932172) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 1089543) (lf 990895278423507004) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 139649520484396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352149) (lf 1022407284896333838) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 7969669057857863204878) (lf 974899) (lf 974899))) (node (node (lf 855771900802187414) (lf 981884783385329718) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11585104750433446281258) (lf 9150620987438333214772) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 121510733439131) (lf 138003474497628) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056379) (lf 8117288049742616723476) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204511707326) (lf 8117423157731438084116) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 14362402902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860061) (lf 8486466144289054965814) (lf 68723570860061) (lf 68723570860061)) (node (lf 2072797) (lf 1022413883442593828) (lf 2072797) (lf 2072797))) (node (node (lf 11476770955) (lf 3522861) (lf 846773497304154160) (lf 11476770955)) (node (lf 11611234467) (lf 1026919677798285340) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 131956025983066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1022438074443595838) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 3375461) (lf 855774095462613028) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 7896134291938117009438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 9372026973210245202010) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 6936714439023520940044) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868939) (lf 10604290078) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638441930775) (lf 131953073193006) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587207) (lf 1022418280415428628) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 6125057700878335901710) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 106501) (lf 3293449) (lf 6493974572352735019030) (lf 106501)) (node (lf 8412526037914533249156) (lf 16912449543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576148511) (lf 125356808634426) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777825) (lf 1022424878693253158) (lf 1777825) (lf 1777825))) (node (node (lf 81000834017453136398098436) (lf 3211577) (lf 990899680496549956) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651596) (lf 16107044892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 138555109113976) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803241) (lf 138003205570648) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147957909) (lf 3457387) (lf 8560118009296671146032) (lf 12147957909)) (node (lf 132503030833297) (lf 9150611968144450551838) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174932173) (lf 9372081032898448162936) (lf 16174932173) (lf 16174932173)) (node (lf 7449731119) (lf 7305757406889440149516) (lf 7449731119) (lf 7449731119))) (node (node (lf 10478164998020038557708) (lf 819750793317302279) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 855785096552530070) (lf 9371927869829187059758) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1777753) (lf 1022413882503069718) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 846754801579950094) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1630343) (lf 3277077) (lf 8117396137233185439766) (lf 1630343)) (node (lf 6715398561535624495238) (lf 1026940570734198874) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015642808479) (lf 9371927876426256826426) (lf 105015642808479) (lf 105015642808479)) (node (lf 134705812644005) (lf 96763667791920) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 96216999387275) (lf 3342661) (lf 792721501656055840) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 1080989262411497500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 9372062994310682837068) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 6789068428839538032652) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 891813887597920312) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 102266124582956) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1022425976460066828) (lf 6107586627) (lf 6107586627)) (node (lf 16175194345) (lf 6493920524759159963662) (lf 16175194345) (lf 16175194345))) (node (node (lf 88521357615255) (lf 1144009971924451374) (lf 88521357615255) (lf 88521357615255)) (node (lf 136901614297241) (lf 131953475846196) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777865) (lf 124805711085606) (lf 1777865) (lf 1777865)) (node (lf 136905574121656) (lf 792718206745051156) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1646727) (lf 3277089) (lf 990874387702579222) (lf 1646727)) (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 8338874188302428700867) (lf 119860592590926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999206) (lf 1044959920468590648) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473613) (lf 3473751) (lf 891800693458386976) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 8855274911780210950174) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 9298276019115222040654) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 846761401736724492) (lf 1941613) (lf 1941613))) (node (node (lf 10805780631) (lf 98964972404764) (lf 891817186132803646) (lf 10805780631)) (node (lf 101716973740181) (lf 9298276000423524368428) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836805) (lf 1022418280012775438) (lf 14832836805) (lf 14832836805)) (node (lf 111830139851395718072385586) (lf 720660612304338958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 1144014369366392839) (lf 1318945) (lf 1318945)) (node (lf 103916399648939) (lf 9372062981116543303732) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020867820241050) (lf 1022407286104293408) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389500989) (lf 7010501419716539875348) (lf 8389500989) (lf 8389500989)))))) (node (node (node (node (node (lf 548869) (lf 1139548161054703804) (lf 7010555462912068419604) (lf 548869)) (node (lf 1297054836638023696) (lf 1080966172666970119) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 9224227824150620029098) (lf 119858981978166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 1130506871300915232) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1253521) (lf 3260709) (lf 846764701211131936) (lf 1253521)) (node (lf 12416524453) (lf 1035914782559158300) (lf 12416524453) (lf 12416524453)) (node (lf 11953940559313576148996) (lf 138552290541646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 1130512370738184252) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187983) (lf 3293529) (lf 1044923081460269088) (lf 1187983)) (node (lf 97318524477583) (lf 119857371365406) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601153036) (lf 9298140915524447191126) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389501029) (lf 1044919785341386764) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877013) (lf 1105948) (lf 972886377472131142) (lf 14563877013)) (node (lf 103916265447573) (lf 9371756733043346669614) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449493) (lf 1022435872199081998) (lf 16443449493) (lf 16443449493)) (node (lf 2056419) (lf 990876589947060238) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1138823) (lf 8389599345) (lf 990873288190951444) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 15301640199) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 9371927874227233570870) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938719) (lf 1022435873675477028) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 11476885643) (lf 3244337) (lf 990893083426783288) (lf 11476885643)) (node (lf 11745452171) (lf 918834384642424860) (lf 11745452171) (lf 11745452171)) (node (lf 118211393151171) (lf 131956697071716) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803303) (lf 1022435875822960708) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3359079) (lf 8560081975002093977638) (lf 12013756563)) (node (lf 62125695688749) (lf 9371873817837565493278) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920488879339945998) (lf 9298194966416557129828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007367613317292) (lf 747674510265991180) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 981886983751221386) (lf 1144001175831429150) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 93696104730989123407855654) (lf 9371864819434403758126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1022435872601735188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040053) (lf 8117315068041846112270) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1220741) (lf 3260685) (lf 8117288050842128351254) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 17046757502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638307647519) (lf 139650460008506) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876195) (lf 124805710594086) (lf 1876195) (lf 1876195))) (node (node (lf 918813498284261508) (lf 3391803) (lf 118757591335000) (lf 918813498284261508)) (node (lf 103915728511141) (lf 1144026463994478620) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 9298086866831360507980) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 5460875833932270125068) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 8560145030894435418160) (lf 84023517438318590189256710)) (node (lf 1080961229026295952) (lf 9372026940224896368670) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174932113) (lf 137999045197836) (lf 16174932113) (lf 16174932113)) (node (lf 17114718439) (lf 8117423153333391573004) (lf 17114718439) (lf 17114718439))) (node (node (lf 52229017165847) (lf 11678048302) (lf 52229017165847) (lf 52229017165847)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691900403601495359512) (lf 1022424877619511318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798647) (lf 990869989656068110) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 598023) (lf 3227927) (lf 7969840199041750106134) (lf 598023)) (node (lf 1384489) (lf 1035953267681312868) (lf 1384489) (lf 1384489)) (node (lf 1144019321196298414) (lf 9372080998813587701818) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9003056068993060733092) (lf 1022420481854636088) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113811198828687) (lf 3342663) (lf 7010609512704666730528) (lf 113811198828687)) (node (lf 34637904994347) (lf 1144046255204073500) (lf 34637904994347) (lf 34637904994347)) (node (lf 13758980291) (lf 9150548944137946316878) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 666609716973174796) (lf 1941675) (lf 1941675))) (node (node (lf 1677910037) (lf 3359103) (lf 855787289602146364) (lf 1677910037)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1044959917515800588) (lf 14698602707) (lf 14698602707)) (node (lf 16175145137) (lf 693636815516778510) (lf 16175145137) (lf 16175145137))) (node (node (lf 105014166282383) (lf 1026919680013271092) (lf 105014166282383) (lf 105014166282383)) (node (lf 1116994424628740248) (lf 9150566944242804670516) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1794139) (lf 138001327013948) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 990876590349713428) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 548871) (lf 2089087) (lf 7010591491709087449108) (lf 548871)) (node (lf 88521290481808) (lf 13690830855) (lf 88521290481808) (lf 88521290481808)) (node (lf 9224227823600260169882) (lf 138550679928886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287601692) (lf 1022435873407041568) (lf 1567320846287601692) (lf 1567320846287601692))) (node (node (lf 1646745) (lf 3227943) (lf 990879889287249952) (lf 1646745)) (node (lf 15637881001) (lf 1035922479140667420) (lf 15637881001) (lf 15637881001)) (node (lf 13758963909) (lf 126458199326806) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642343) (lf 124807186989116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3440987) (lf 7010555471708161441828) (lf 11879587985)) (node (lf 96218744414351) (lf 136350046027806) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849485) (lf 9298276023513268551766) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389500973) (lf 6789122472035066576908) (lf 8389500973) (lf 8389500973))) (node (node (lf 7969822190145161576596) (lf 125353386082332) (lf 1044953867785846872) (lf 7969822190145161576596)) (node (lf 9002857885867424759972) (lf 9371783754641110941742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 1044959917650018318) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1859763) (lf 6789122473134578204686) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335435) (lf 3482023) (lf 846761402407813142) (lf 1335435)) (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916332548268) (lf 9372026953419035902006) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418639) (lf 1044959919126413348) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 42333143932939) (lf 3375413) (lf 990895282450038844) (lf 42333143932939)) (node (lf 24741897609229) (lf 1080966172666970140) (lf 24741897609229) (lf 24741897609229)) (node (lf 7896134315035445444742) (lf 131956831289446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915945) (lf 1022435875957178438) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004465171) (lf 3506535) (lf 7010609516003201613862) (lf 29139004465171)) (node (lf 11216124826914660876304) (lf 9150548917749667250206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16040714439) (lf 9298276031209849946212) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 792710506539778060) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537319477261) (lf 11543814188) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015777091751) (lf 9371873826633658515502) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1044959918052671508) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 8560081961807954444302) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 122887) (lf 3211535) (lf 738672808569372694) (lf 122887)) (node (lf 100617059377319) (lf 963883579015348302) (lf 100617059377319) (lf 100617059377319)) (node (lf 11732696719070564040734) (lf 9298086856935755857978) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 846773493613166640) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3522875) (lf 6936714450018637217824) (lf 1171471)) (node (lf 130304812916909) (lf 1035941170838618140) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646789) (lf 9150566957436944203852) (lf 1646789) (lf 1646789)) (node (lf 893003) (lf 6124958620587021942796) (lf 893003) (lf 893003))) (node (node (lf 118208171548823) (lf 3252619) (lf 7010609525898806263864) (lf 118208171548823)) (node (lf 3959857203) (lf 95669054717996) (lf 3959857203) (lf 3959857203)) (node (lf 1679505) (lf 792710506875322380) (lf 1679505) (lf 1679505)) (node (lf 17114718383) (lf 8560181039900245147660) (lf 17114718383) (lf 17114718383))) (node (node (lf 34636696838159) (lf 981880385204600878) (lf 34636696838159) (lf 34636696838159)) (node (lf 94300641405253634983526424) (lf 102266661453876) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885015) (lf 1022438071759241238) (lf 16711885015) (lf 16711885015)) (node (lf 8121032761) (lf 5903633724897170210836) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 598041) (lf 3473693) (lf 7969849206241004863510) (lf 598041)) (node (lf 7046766631) (lf 1144039658738401380) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1130512370469748792) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574581174406) (lf 3490125) (lf 7231979448788838760480) (lf 7600842271574581174406)) (node (lf 61027123601455) (lf 8855220868584682405918) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698537163) (lf 9150566958536455831630) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 6124994649384040972300) (lf 1958059) (lf 1958059))) (node (node (lf 2214797333) (lf 3473791) (lf 8117540273311982485564) (lf 2214797333)) (node (lf 33538661720085) (lf 131952938975276) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 124804905680910) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 6936651389728249266190) (lf 958515) (lf 958515))) (node (node (lf 105014031999119) (lf 12214902838) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550665770) (lf 9150611980239078457396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844770185290) (lf 124807858569286) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2072827) (lf 6789122476433113088020) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 286739) (lf 17114808558) (lf 846758100114833428) (lf 286739)) (node (lf 12013838499) (lf 13825531982) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860085) (lf 9150512902146787754038) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 137999447474208) (lf 16980353243) (lf 16980353243))) (node (node (lf 1006739467) (lf 3391789) (lf 90170289012772) (lf 1006739467)) (node (lf 3959791659) (lf 1035923578652311580) (lf 3959791659) (lf 3959791659)) (node (lf 56630687899719) (lf 139652339056726) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 1022424880303865918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1543675923) (lf 3342685) (lf 7010591500505180471332) (lf 1543675923)) (node (lf 131404458745999) (lf 8855355976573503766558) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 9150621008329054142554) (lf 14832738445) (lf 14832738445)) (node (lf 16175177933) (lf 720652912501719052) (lf 16175177933) (lf 16175177933))) (node (node (lf 120407194820747) (lf 136348368306204) (lf 120407194820747) (lf 120407194820747)) (node (lf 9002857885867424645268) (lf 119858445107246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 1022407285298987028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389599349) (lf 8117288046444081840142) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597603) (lf 3211529) (lf 990876590483931158) (lf 1597603)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (node (lf 138551150149804) (lf 113262180548666) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810649) (lf 1130506871703568422) (lf 1810649) (lf 1810649))) (node (node (lf 81000833945388945089052676) (lf 3473719) (lf 972881983452151870) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 14630469660) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1044959921408114758) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182836929063844724740) (lf 3359083) (lf 891803991993270310) (lf 10182836929063844724740)) (node (lf 132503030849705) (lf 9298140884738121613342) (lf 132503030849705) (lf 132503030849705)) (node (lf 131405532684431) (lf 9298276032309361573990) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 7969822179145682452492) (lf 7449927727) (lf 7449927727))) (node (node (lf 51129237020685) (lf 1116987274514333740) (lf 51129237020685) (lf 51129237020685)) (node (lf 100617327796375) (lf 8855419035764380090414) (lf 100617327796375) (lf 100617327796375)) (node (lf 972895731106496662) (lf 1022407285433204758) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523817079) (lf 828740403070435342) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1171591) (lf 3178773) (lf 792716004097916950) (lf 1171591)) (node (lf 127005338427555) (lf 1117010364392734806) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015911243935) (lf 9371909862027747311674) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81604190059559036492267526) (lf 3195205) (lf 747685505382268960) (lf 81604190059559036492267526)) (node (lf 130304812884109) (lf 1144031961552699420) (lf 130304812884109) (lf 130304812884109)) (node (lf 1908937) (lf 9298239989218691383372) (lf 1908937) (lf 1908937)) (node (lf 811083) (lf 693635715870916620) (lf 811083) (lf 811083))) (node (node (lf 118209782145171) (lf 3219847) (lf 8560136028093227171896) (lf 118209782145171)) (node (lf 12550840499) (lf 100067101294636) (lf 12550840499) (lf 12550840499)) (node (lf 1080977173958426768) (lf 1022420478901846028) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7584194609) (lf 5534689832924518449166) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960982613844549654) (lf 1116988374025961518) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 101717107974297) (lf 119858847760436) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 124805308432416) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238713) (lf 8117243013746342936596) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1187975) (lf 3178785) (lf 882787996645490710) (lf 1187975)) (node (lf 3825606697) (lf 1144046255204073479) (lf 3825606697) (lf 3825606697)) (node (lf 13624729795) (lf 138552156323916) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1130524465097834552) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731791) (lf 3457359) (lf 7305793446681575456800) (lf 2214731791)) (node (lf 34637770711055) (lf 100066161770526) (lf 34637770711055) (lf 34637770711055)) (node (lf 8043708269824413548682) (lf 9371981930616901648462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056363) (lf 720660612170121228) (lf 2056363) (lf 2056363))) (node (node (lf 5972959257) (lf 131950321729543) (lf 8560280145480326545468) (lf 5972959257)) (node (lf 93091568025198314593222676) (lf 9371873825534146887724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832787653) (lf 1022408384407977998) (lf 14832787653) (lf 14832787653)) (node (lf 811091) (lf 8117243010447808053262) (lf 811091) (lf 811091))) (node (node (lf 855771900802187406) (lf 1035927978913873974) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11585104751532957909034) (lf 9371981916323250487348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733373595) (lf 15234973790) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 720657310548230164) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 140204511707326) (lf 855765299369590804) (lf 1138821)) (node (lf 1351717) (lf 14630821978) (lf 1351717) (lf 1351717)) (node (lf 33538661785629) (lf 9150548930943806783542) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353229) (lf 1022418281489170468) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624254603) (lf 3408175) (lf 855780696558911536) (lf 13624254603)) (node (lf 12550774955) (lf 1035926877187244060) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 136354072559706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 1130524465500487742) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161191059) (lf 3424613) (lf 891802892481642532) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 8043708244528061857822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 9298276025712291807322) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 837756402512576650) (lf 10604306462) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772698647) (lf 136351119769646) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 1022420479438716948) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 6936714440123032567822) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 172037) (lf 3326217) (lf 6789122477532624715798) (lf 172037)) (node (lf 8412526040113556504708) (lf 16912539772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 126456320278586) (lf 69823216705591) (lf 69823216705591)) (node (lf 14765719712) (lf 1022425978204897318) (lf 14765719712) (lf 14765719712))) (node (node (lf 95117487743115) (lf 3227961) (lf 107762475057220) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 16643981340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 139654620758136) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063176) (lf 1044959922616074328) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 810731505810817156) (lf 3506539) (lf 8117414165925346115632) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 8855473070163815612446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1695945) (lf 1022395190134030348) (lf 1695945) (lf 1695945)) (node (lf 16175194343) (lf 8117414146134136815628) (lf 16175194343) (lf 16175194343))) (node (node (lf 85837127663781805736230924) (lf 819750798753185838) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 828762948696850582) (lf 9371972905825460846638) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1549304248486510664) (lf 1130500273559961622) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8523800679) (lf 8117423154432903200782) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 57349) (lf 3293461) (lf 828744801116946454) (lf 57349)) (node (lf 8486285992611741450374) (lf 1026940570868416602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833775) (lf 9371972912422530613306) (lf 140200551833775) (lf 140200551833775)) (node (lf 130307497435301) (lf 124806381682736) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 96217938927759) (lf 3211591) (lf 8560081971703559094304) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 1117018059967332380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5167996995) (lf 9372081008709192351820) (lf 5167996995) (lf 5167996995)) (node (lf 1958125) (lf 6936642381429482881036) (lf 1958125) (lf 1958125))) (node (node (lf 7896026202252887867526) (lf 3441021) (lf 972878680890736696) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 9150422824656682041388) (lf 12282388643) (lf 12282388643)) (node (lf 1761491) (lf 1022435872064864268) (lf 1761491) (lf 1761491)) (node (lf 16175194289) (lf 6789068429939049660430) (lf 16175194289) (lf 16175194289))) (node (node (lf 88521357615247) (lf 12080685108) (lf 88521357615247) (lf 88521357615247)) (node (lf 136901614280873) (lf 136351522422836) (lf 136901614280873) (lf 136901614280873)) (node (lf 2040025) (lf 124806382174256) (lf 2040025) (lf 2040025)) (node (lf 136905573990584) (lf 828747003764080660) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1187973) (lf 3293473) (lf 8560280124589605617686) (lf 1187973)) (node (lf 11879653543) (lf 10603446300) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 125358150811726) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1022421581634715708) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288604689) (lf 3178841) (lf 8560181050895361425440) (lf 3288604689)) (node (lf 97318524510375) (lf 9297996769550045495326) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458688525) (lf 9372062995410194464846) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194661) (lf 855768600991481868) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416393367) (lf 98965106622492) (lf 8117540274411494113342) (lf 12416393367)) (node (lf 103915996995749) (lf 9372062976718496792620) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443482329) (lf 1022421578547707918) (lf 16443482329) (lf 16443482329)) (node (lf 2056437) (lf 828747003361427470) (lf 2056437) (lf 2056437))) (node (node (lf 10625473221738958618640) (lf 1144014369970962486) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399648923) (lf 102266795671606) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020867820175514) (lf 1022408385615937568) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8389369917) (lf 6936723450620822208532) (lf 8389369917) (lf 8389369917)))))) (node (node (node (node (node (lf 90119) (lf 1139548161054572732) (lf 8117360107336654782484) (lf 90119)) (node (lf 1297054836503805968) (lf 1135009369739460666) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 9224227824150620029082) (lf 126456051843126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398229021) (lf 1022421579755667488) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 1384593) (lf 3309861) (lf 855771900465889312) (lf 1384593)) (node (lf 15637749925) (lf 1144001175226662940) (lf 15637749925) (lf 15637749925)) (node (lf 13758931139) (lf 139651802185806) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 1022435875286089788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3342681) (lf 6936723459416915230756) (lf 10805715085)) (node (lf 131403519221927) (lf 125354929586206) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 9371927891819419615318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 6051252709085342334988) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416458905) (lf 117656804573212) (lf 990900775981645894) (lf 12416458905)) (node (lf 101716973625493) (lf 100067235512366) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832672917) (lf 1022438071222370318) (lf 14832672917) (lf 14832672917)) (node (lf 2056403) (lf 84671925567502) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1204359) (lf 3195139) (lf 8560280123490093989908) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 15301927012) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 8486529194683838267446) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 1022438072698765348) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13624369291) (lf 3260721) (lf 101165405290552) (lf 13624369291)) (node (lf 12550758563) (lf 1080963973643681820) (lf 12550758563) (lf 12550758563)) (node (lf 127007486173379) (lf 136354743648356) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404873) (lf 1022438074846249028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 3408231) (lf 6936804525309719674918) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 8043744273325080887326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 9371981942711529554020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 6936768482219049484300) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 783720902088310828) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104703966975552176150) (lf 8486430111093989425198) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 1022438071625023508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114357) (lf 747675609777618958) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1351813) (lf 3293453) (lf 720658410059857942) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 1117004866700378188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672815) (lf 9150503897146556252218) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 137999850127398) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3440955) (lf 120956614590556) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 963883575726948380) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646791) (lf 9150548943038434689100) (lf 1646791) (lf 1646791)) (node (lf 9150666052578913616040) (lf 693632417335984140) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 972874282844225584) (lf 84023517546404981246148614)) (node (lf 1080961228892078224) (lf 9372080983420424912926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1679561) (lf 1022405085738827788) (lf 1679561) (lf 1679561)) (node (lf 16040911055) (lf 855760901323079692) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636831121423) (lf 918829990421299246) (lf 34636831121423) (lf 34636831121423)) (node (lf 66524279136309) (lf 8043600170231632674868) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248486395928) (lf 1022425977131155478) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 7986667575) (lf 8560280120191559106574) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 204817) (lf 3277079) (lf 8117414151631694954518) (lf 204817)) (node (lf 2751782949) (lf 1117018059967332357) (lf 2751782949) (lf 2751782949)) (node (lf 1144019321196298398) (lf 113263388508236) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9003074083391570215076) (lf 1022421581366280248) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6420178585566483398790) (lf 3375437) (lf 8117414157129253093408) (lf 6420178585566483398790)) (node (lf 34637904994343) (lf 1135043453861691420) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698520779) (lf 9298122896727891165262) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 8559955859918876213260) (lf 1958115) (lf 1958115))) (node (node (lf 2214797335) (lf 3383707) (lf 7969885255928744820796) (lf 2214797335)) (node (lf 33538930286629) (lf 119858310889516) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1022398488803180558) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 5903633721598635327502) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87421577519247) (lf 1116991672560844852) (lf 87421577519247) (lf 87421577519247)) (node (lf 1116994424628641944) (lf 9371927873127721943092) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 52232909905995) (lf 124807321698366) (lf 52232909905995) (lf 52232909905995)) (node (lf 1040507) (lf 84672328220692) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 155659) (lf 8523735135) (lf 828743701605318676) (lf 155659)) (node (lf 2617548835) (lf 13691314252) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 1810651) (lf 1022438072430329888) (lf 1810651) (lf 1810651))) (node (node (lf 1646761) (lf 3260711) (lf 87971265757216) (lf 1646761)) (node (lf 8560118009301034123428) (lf 1116987273641295900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15369609413) (lf 131955757547606) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243913) (lf 138001326522428) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1319057) (lf 3473755) (lf 792723700679311396) (lf 1319057)) (node (lf 105015105904783) (lf 138549069316126) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832738501) (lf 9372062999808240975958) (lf 14832738501) (lf 14832738501)) (node (lf 7315497005) (lf 6936696424625011425292) (lf 7315497005) (lf 7315497005))) (node (node (lf 102815008776339) (lf 126450682527751) (lf 1044956066809102428) (lf 102815008776339)) (node (lf 9002857885867424759956) (lf 112161863598126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679371776148) (lf 1022399588717477908) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1728691) (lf 6936696425724523053070) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 3514795) (lf 855768601662570518) (lf 1597579)) (node (lf 125906229436579) (lf 16107217008) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 9298276005921082507318) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232641437727) (lf 1022413883576811558) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 42333143965709) (lf 3424565) (lf 103364428546108) (lf 42333143965709)) (node (lf 33538393350181) (lf 13690830876) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 136354877866086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 1022438074980466758) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 29139004497941) (lf 3539303) (lf 846767995719483430) (lf 29139004497941)) (node (lf 97318524526761) (lf 9371909846634584522782) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 9372063007504822370404) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 8560081960708442816524) (lf 7584210991) (lf 7584210991))) (node (node (lf 51129505521677) (lf 11543085063) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015777091735) (lf 8855401021365870575662) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 124804905746454) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 6936804512115580141582) (lf 2007269) (lf 2007269)))) (node (node (node (lf 188423) (lf 3244303) (lf 6936723451720333836310) (lf 188423)) (node (lf 127005338443943) (lf 1080977167783411719) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911309487) (lf 9371873833230728282170) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 1022424879364341808) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 25840603766799) (lf 3162431) (lf 7010501426313609642016) (lf 25840603766799)) (node (lf 130304007577741) (lf 1144027563506122780) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270277) (lf 9371927886321861476428) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 6493893502061884063756) (lf 892971) (lf 892971))) (node (node (lf 118209782161559) (lf 3424633) (lf 7969840217733447778360) (lf 118209782161559)) (node (lf 3557187603) (lf 9371729710346070769708) (lf 3557187603) (lf 3557187603)) (node (lf 16174915729) (lf 1022413881831981068) (lf 16174915729) (lf 16174915729)) (node (lf 16040714415) (lf 972854491634925580) (lf 16040714415) (lf 16040714415))) (node (node (lf 52228882882575) (lf 981880385338818606) (lf 52228882882575) (lf 52228882882575)) (node (lf 11511308765289750265880) (lf 112162266251316) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14564384921) (lf 124804636852246) (lf 14564384921) (lf 14564384921)) (node (lf 8120901689) (lf 6789077440436839301140) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 598057) (lf 3490077) (lf 8117423158830949711894) (lf 598057)) (node (lf 3288670245) (lf 1080990361923141639) (lf 3288670245) (lf 3288670245)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 972878681226281016) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7600842271574514024582) (lf 3359055) (lf 8117423164328507850784) (lf 7600842271574514024582)) (node (lf 34637770743847) (lf 9150368773764572102686) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 9298140911126400680014) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 6936651388628737638412) (lf 1859787) (lf 1859787))) (node (node (lf 3825410069) (lf 3506559) (lf 972880879913992252) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 136350985551916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832836819) (lf 137999045214222) (lf 14832836819) (lf 14832836819)) (node (lf 974947) (lf 7010438366023221690382) (lf 974947) (lf 974947))) (node (node (lf 7010483411371519295630) (lf 12214255623) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751533025091634) (lf 9371972909123995729972) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12765696388745191374922) (lf 124809066528856) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089211) (lf 6936696429023057936404) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548883) (lf 140204511707326) (lf 8560136008302017871892) (lf 548883)) (node (lf 11476983971) (lf 14362386518) (lf 11476983971) (lf 11476983971)) (node (lf 33539064438813) (lf 9298086854736732602422) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766861) (lf 1044959918857977888) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 9597722763) (lf 3440941) (lf 990883187822133286) (lf 9597722763)) (node (lf 3959808043) (lf 1080959575597105180) (lf 3959808043) (lf 3959808043)) (node (lf 56630687948871) (lf 125358956118106) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 1022425979815510078) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3318163) (lf 7010609514903689986084) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 9150503881753393463326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480269) (lf 9371981937213971415130) (lf 15906480269) (lf 15906480269)) (node (lf 16175177901) (lf 8560009903114404757516) (lf 16175177901) (lf 16175177901))) (node (node (lf 120409073901723) (lf 136347495137287) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 125356003328046) (lf 1499191) (lf 1499191)) (node (lf 1098999269854576788) (lf 1022408384810631188) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8121131109) (lf 720654012013346830) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 84672462438422) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 117660227125306) (lf 1564735) (lf 1564735)) (node (lf 14832836769) (lf 1022421580158320678) (lf 14832836769) (lf 14832836769))) (node (node (lf 81000834017446539126980612) (lf 3522871) (lf 990896381961666622) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 15301640220) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 1022438076188426328) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182836931263069331460) (lf 3391851) (lf 7969822198936891752496) (lf 10182836931263069331460)) (node (lf 132503030849681) (lf 9371927861033094037534) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071970524325265550) (lf 9372063008604333998182) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735119) (lf 828739303558807564) (lf 8523735119) (lf 8523735119))) (node (node (lf 51131384569877) (lf 1135001672419213319) (lf 51131384569877) (lf 51131384569877)) (node (lf 105015642742935) (lf 9150566940944269787182) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761685827734) (lf 1022408384944848918) (lf 118761685827734) (lf 118761685827734)) (node (lf 8121147495) (lf 7010609502809062080526) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1237127) (lf 3195157) (lf 6936804516513626652694) (lf 1237127)) (node (lf 127005875298467) (lf 1135024762902249558) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866543) (lf 8855419042361449857082) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132933) (lf 1022438073504071728) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81605370651179753903570950) (lf 3260741) (lf 6936768493214165762080) (lf 81605370651179753903570950)) (node (lf 6936768500368374268044) (lf 1117012562409111580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638143177) (lf 9372026965513663807564) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 5903624713299868942348) (lf 811051) (lf 811051))) (node (node (lf 118209782210711) (lf 3375485) (lf 8117423177522647384120) (lf 118209782210711)) (node (lf 12148170915) (lf 9297978762848117375020) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 693635716005134350) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960982613844549646) (lf 1144009971790233646) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 136901614297269) (lf 125356405981236) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043081) (lf 137999447965728) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 675621314274443284) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1253511) (lf 3211553) (lf 891795195900248086) (lf 1253511)) (node (lf 7046832169) (lf 1144046255808168048) (lf 7046832169) (lf 7046832169)) (node (lf 14161600707) (lf 139651667968076) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 124806918553656) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473615) (lf 3490127) (lf 882793494203629600) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 8412535039611866890270) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 9298239990318203011150) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 792718206208180236) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 95666437472284) (lf 1044938474623057980) (lf 5973155865)) (node (lf 103916265447603) (lf 9150566939844758159404) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832787605) (lf 1130494775464869902) (lf 14832787605) (lf 14832787605)) (node (lf 811059) (lf 675618015739559950) (lf 811059) (lf 811059))) (node (node (lf 855771900802154638) (lf 1080963973643681799) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 105016045559987) (lf 9150666023434607001652) (lf 105016045559987) (lf 105016045559987)) (node (lf 120410684874907) (lf 16845586526) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389566557) (lf 8560009907512451268628) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 1204357) (lf 8523849849) (lf 8560145015501272629268) (lf 1204357)) (node (lf 55528894341157) (lf 14630469639) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570810925) (lf 9371909859828724056118) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353229) (lf 1022420480512458788) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403045515) (lf 3457327) (lf 990888685380272176) (lf 10403045515)) (node (lf 11611234443) (lf 1080962874132037660) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 138553095848026) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751488355205353373736) (lf 138001460740158) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403111059) (lf 3457381) (lf 972867685774458916) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 8855364983772758523934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 9372063002007264231514) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484301) (lf 7231862344203410636812) (lf 16980484301) (lf 16980484301))) (node (node (lf 981871590588432522) (lf 1116979578067157022) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638307680295) (lf 138550143057966) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 1022421578950361108) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564533) (lf 7010501416418004992014) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 303109) (lf 3178765) (lf 6936696430122569564182) (lf 303109)) (node (lf 1368103) (lf 17046683653) (lf 1368103) (lf 1368103)) (node (lf 34638576082975) (lf 131953878499386) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859683) (lf 1130512369261789222) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835723) (lf 3277113) (lf 990900780008177734) (lf 112711552835723)) (node (lf 97318390292645) (lf 16912449564) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 139654889193596) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063144) (lf 124809334472796) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1237015) (lf 3539307) (lf 846773493277622320) (lf 1237015)) (node (lf 1080961229026328744) (lf 9150620975343705309214) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174932169) (lf 1022398488668962828) (lf 16174932169) (lf 16174932169)) (node (lf 17114734831) (lf 846753702068322316) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302559) (lf 837765192095219719) (lf 1302559) (lf 1302559)) (node (lf 855785096552431766) (lf 8855473078959908634670) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1549287205854838808) (lf 1022418280549646358) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8523800663) (lf 855762000834707470) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 139271) (lf 3326229) (lf 8560117995003019984918) (lf 139271)) (node (lf 8486322021408760414342) (lf 1035947770123173978) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551833759) (lf 9372026955618059157562) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074085041039229124) (lf 138000521216048) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 96217938911371) (lf 3227975) (lf 6936804522011184791584) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 1080990361923141660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107537483) (lf 8043744299713359953998) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 7010429357724455305228) (lf 1941731) (lf 1941731))) (node (node (lf 7896026205551489900678) (lf 3473789) (lf 990893079400251448) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 9371783753541599313964) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 1022438071088152588) (lf 1794259) (lf 1794259)) (node (lf 16175177961) (lf 6936642382528994508814) (lf 16175177961) (lf 16175177961))) (node (node (lf 105014166282395) (lf 12080701492) (lf 105014166282395) (lf 105014166282395)) (node (lf 136901614280857) (lf 138550545711156) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777817) (lf 124806919045176) (lf 1777817) (lf 1777817)) (node (lf 1121530463204868280) (lf 846761402273595412) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1253509) (lf 3178789) (lf 1044917583902130198) (lf 1253509)) (node (lf 12416524455) (lf 927828389891653660) (lf 12416524455) (lf 12416524455)) (node (lf 55530505183301) (lf 126457662455886) (lf 55530505183301) (lf 55530505183301)) (node (lf 1044962122311188646) (lf 1022424880169648188) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 9731956877) (lf 3211609) (lf 972865486751203360) (lf 9731956877)) (node (lf 105015240155307) (lf 112160789856286) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458639373) (lf 9372081009808703979598) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 972862191303327756) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563877015) (lf 100059182235655) (lf 990896377935134782) (lf 14563877015)) (node (lf 103915996995733) (lf 98967723868206) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836757) (lf 1022424877082640398) (lf 14832836757) (lf 14832836757)) (node (lf 2007267) (lf 846761401870942222) (lf 2007267) (lf 2007267))) (node (node (lf 10625473221738958618640) (lf 12483338298) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911276699) (lf 112162400469046) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1022413883174158368) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852565098911132447113276) (lf 7010510426915794632724) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))))
set_option maxRecDepth 524288 in
private def p36826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df497592ef8bba1f72975d2fd25de1ae414692eb25f14bf63f992fca5f71fbc3f9846525f54bfe0388223110220d297ec3df08614bee1308e38a5f3288c2a98a2701214bde2e3883980e220e448152f586760242977d2eb0dd24bbc3b352f380aa0c82441c94d11054bbe5118a2725dd4bae3c286e90fe61df435792eb0ece1984162842ea5e3041404852ef85121df43b285510aa61f64488c18b0121068e3df86230ab217ac4888919119625bc1f886d3102506860d1802b03414bb63138ce6a5d71e143d386af0fb60e0c33052e986664b9e3a1831ca5cb0fc496e85f0a5c7159423b84aca5c30f041dc811f02fa056a2cbc26f0441163e2c787810b2d4b7e23b846f0b194b7646688d31225205e3f78745102d4b3e3e392cea4bb1fc492e525b8fda496a47cc95111f1464e2af9192926f1b6c49b852291ef246447b52db83160a240888090a3df1fac30391eea5b3234c46652d7916a4b564a2892aa4c31fac21e9260a5a747444ab52cb8fe64b2a477c95712ce23ba933c64324cd4b4608180e8a59f05041d452cd892e19b2965c4050f062012964c71310093f860d58fe0a3370a241f445ff8fe6466c20585ff06c20d8c94252c7907201c28cdc7f30dee0a9c154919aa58b21e445ec94d117924de49b895b11e1230648b88c0a58715642d352b38b924aca418c83111254b0649d86daa57f114410652bd8e7e2052941c7f30f1e0d841b192830c0125662b58036905720ac4ac52bb81623d4295cc35b24a54ade15186f8a56b1fcc22b874d10394ace2ae85b2a5631e0c3c78590a55f259c48452ad8fe60aa40cd840aa55712ac8cb481b8e7e206a954c0d31f894a9e08f8160a54b1eac2c852638fe60d6c93152a38fe60d6c2288406a5431fcc95043438ac2158c01b433f8686021c19f52a188b2206a94fc7f308b2206294ec7f3032e468a94dc15707814a6638b8434a52f13bc2758036a52b190c33852938c8e1d1c2558680a523117440b528f850209ec330528d8c8e192c12e4935906224d436d528b8db60bdc49b895b11394a263ff86db12ae259c49a482f905e2442943c95b12154a1627992828333029c0cc928389e200da272c4e909ca00da8e7d1cf12154a06019819ea4ff029c23c8127006d49f6342866ea4f749ac4b552798c92192c01b48eb928a23aa8e1c61d238549de381927589b602c428252738e464882938c6470dc61ebc330526f8c8a1ea438c8660a4db039415184550639494e0ab83ba905b494c4b2451f8c862314464882b105a2274493893b05f619c428f86daa4d72544494526985260c9417b43e587ca1b6a933c4970ce1493e409924f05ed499636d890f128a24ea931c4510809472e8e58812a4c30d441f6525f852e0d441fa525d8f561854401525b8c361eac40152598bd2495e28288e79212259c47352559212494e4b38956a4a3251444f524f913e25144b6524d81de03b4015808502b5492e12d874904bd492602c825b0e9247da923c043023604f2922c3cf00e222fc41cc9411071490e1af879102460eea920c46f095d48fe023827b042608ea1cac3af07c10e2e1c58783072948f602c827d0606096a061c0430596030a91dc8572473255443b411d8aca17ea08dc11d02361e4291bc355080948d61a983baa46701141a9835f027914b6263852d0aa948c63c785b0a45f01140c18090a45b19d426592108cef191c33b86f8a457084c11c5229850e1b0a913c7b3071d489602d847509c612b2911c6450c92124287cc27d04f60b6287ad0f521fa12e487c50f5897a130487a52218fe60a7437c520d85324832908c0592421487e02c827f0121487608c813ca437118c3a68466a43309d41e552178232060c09e52158fe247e406282990e46484e27386f8a423097c01a84b0a41f061c106520d8e920c6a905c05b09960242904c2cb068d481e093855f033d481616891f8a4070f9c1f087a7072548061c183e0a3ff04641c3813ca3fb47e4062872305b147ee1fc819ca3f3010c061488192aa22028fac05923e947de13d80590426097a8fac25f004202422a3c547012147ce3f291f10bda0fbc484876d1062255c3ff51f18fca230c4658831105e255c48885eb0bda1dac36687fea3d71fac26f91eb1062230c48491ef87e647b63bc85eea3d7239c28251e98fda1c643d48804a3cf1f9c3e084491025479626a8090a3c7478c3ff89571062230c4a383ed0dae1dea8f1c6cb0d9e1dec1f691e19292254446351df8c1e47762ee863ca3b7157c30791b78fe246da8ecc7e7088647048d7881291d3225c47491d7a3561b6428351d58e9e14da8e9c191032a00da8e8c9671185473e4158968a333466430051cd894a00da8d5c70f2355472e8d783f0a34f19043cf8709234d47260ab85b2a38f0d541c951c58c8a197a8e1c71f101147063f38443082e0a541f851bf899e1f620eac14103a946f62448036a37708c404851b98fe215948dbc4ed0bf146d63f891a4a36708d48d8c645091e199a8d7c969235b256c46251ab81620af28d4c34d07d9469e10f8654a34b13b48d1c5650c01468636d896907cb256c49b43e387ca022c1f1519f86a20fca8cec96712c917fe2ff878f0815466e2ff91998ad615b401b51978c8e1d2412c8680a32b11d425a51938c2a17e28c8c4970a451afe042808b068d1af635e808f0d7d) (ReplayFast.packedGroup 6 0x230c4b3891b115a1954329836f06e613040b782792489247e38286410f3a1f9402180730042011c040835b053a0b7c20791a5081a4c9c4e089811e3a112c4cd8197143a18243ff895f12ba255c4a2895112ce247c45789090ca640643418a172536494c12e83c30e7a19e433b836f09b247b2993c81b14813c760228043008e3c728d2c40f0e0a19043ce87e5086e114c22883f9148227044c0899b0e72407c3ff895f12ba255c4a2895112ce247c45789650ca643b440987730f7e0dbc50b83c30ba61a0c3f050ed8c5618cc3188a1d1422469450b501f8c163d262a58a0a9e8728e438286410f3a1f9402180490bce4c9c40d8a4113821ce47a489ff082a0a5c1a6844107da230c4648967128a255c49d87ff0db6180c26c851b141613f427c8f429e93010c023829d05b626043b2835b080a103c20689c10e0a1f94039802101023d24225899b032e287430487ff12ae259c4849019142e4a6c12e873d0cf219dc25584d91422189c2f650198ab2188c2f548ef91de148a47ac94511e93d2602280432032193c80f8f49034e43ca80cc0450086012480c90ed034e3d0a993c9c50d4a28a44e28683086e28e438286410f3a1f94021804913821cd499689ff082a0a5c1a6932707d94cb60218047053a1d9416d532ba10a4ca60d38efaa64f230c4648967128a246c4ab893b0ca24c963ff86db0c0613e426c851b141527163d289c49aaf01140218d9f1aae069c703532380fa011402382a306aa0c841c8840d2643077490753058f4e4c1298fc7eb052e10e41f652bf86b60a741e0840d0772076c90750cf80fe01f495f4f1d9ff6433c0d38f1c91630dbc48f894511614c761ad844f263710d420253158086011c199829905b54c4615c930b923a254444b5309a4a223228f0d1e10ef54c16022804706a60f5c1c84fa3843e387a7d0c2671c912936526807086030c04184840c9f373e6c7d1866b1f413e260388a4d01753c1e19984349d971d0c151844f06413a4e03e8081067939b67368043008e3b2c07c8f889cdb010c0238e6c9cf31bb416d4e6d81ea03cc7834e5f8e7a19ea729c5d30fb1391e3228e46925324a44a888f29c8f1e8c357865e9c7f17342d84e39928a247a2f3c5e7008a01243c3877d1c6b17742c94dc98fde1fcc18484689b7b11245fe4837929a20dc0384db982fa02426c5c30304b924060ba84bf1201360e2e685b29aef23f4430c95310c135ae96a890e92031714480894d13f321e410249bd830e3a4a3f1c6030b19179e71a89f90f361c1471c86a50d761a0c32093050dea1ba43be8765137a1f742a985e70efa1f743cd87050c9a19043f187870dea1fcc048922f07be164c2c8847d0c06143c3288491123a00d44a8823b12ba1ffc20782d914a329445ad841516a1294620c841f1799215e4aa88568bcf015402c831b0bce28b2526d2f91069272643c8206937b154c3eb87650d761bd437485e30a82174c503920b00ae015402c831b1aee26f46de8dd11ad637241748521139126f602a89bd1b0629346c549bd9aee015c3c48059077a1ba437a8055063629445268e79137a397a526c5a31499294602b878900b20ef437486f500aa0c6c72989bd1cd929363f887ef149a29643138a509aef016402a80571aee36e471f8e4725f7168c2908a4ca5df015402d8536937b0e7417489bca47304540a249f98efa27e49774e8f82fe0562420d23910813a160d281f094f712c429b4a078bc64c4a4fcc6e9261238e435d93050dea3a1421b89f9140e0f6c0488105063a1fbc3f98c43197e11045cf4a078fde1fcc9838cbe93f310dc3f787890fe6015c02c8a7b140e0f0421e89f897970d341a88bca916725444594e859c721f5c98486a50d7638d498293110aa63a3c03b83df030605f41ed92fb2616097c01a8e850c9a1e1c3be853b0922164a742d2fb2616097c01a8cb10f0e12bc2da8c930fe610bc6218b71190a2f7c24b84111d094c4671c87d726121a9435d930526224c5298cc79f262f25444a4877aa62b28f4989c55301214c4637a87f300ee0f7c0be83db25f64c2c12f821308620b62987c94d1201212e4a9884aa61b24044a68878a6171fbc3c386f50dd21fcc18d831908ce03942d984b326163aec6e88eb30b42324a985c7f10fde4bb46908cff0c423442976d30b25da3412985c6230c5a33ba984c7651c714bee97d8cb1173e09046065307988610f460652fda5aa232297cc95510814bae0c48e93821a0242747ca3d012138e63be89c58bba1f622f3c7ef148a1ef439887f114421fcc50187e3138a110414b8e3907ae277c20a834d07da232446388cd128a2544469893b129225c436d877b0bce204a71cc7ef148a1fcc50189c5088211944f882411c7138d698287850dd21fcc3be92eb25fa3a3c35787670cbe1f6c330828902220124048921f00b619ec51e8a03145a38d420c8415136208d44ef4e359d2638d43358e849d1f4c143748e8f25f20a2435d8766a60b1df435c930389a61f6297cd2fd25f14c0608780909d1f4c04975877d0fba1fc43f78cab192e174c64586231d1d4c0698087f318754c06654841b156d4bf698086af25f94c063be87d903161f6a97ed2eb19521fbc65587f10fe64bf41ef8bd7192e30ec2a0841518fa189c74752fd8efa29762f187dc94b7297452d809099c3188c3138ce0a5d7)) (q (ReplayFast.packedGroup 6 0xb6a52ec7a514b934263de87bf1a11355e1ed8d568cbf1e8c8df865ea03f16cc7ffc7810fb93fe63d28f9f8b9a1f7253dc02f09de29ea7cec55d0b2538d63d28e349f373d1480d81a721dd3d0e27780e101513c760d38f009e3705fc0be87dc9cdb1f643ed818b07c115d63d285750f2136d63d2855f0f21355e1ec809092e732c424b8c9292cb25940d581af1dc9259681281a71ea1252635d83d90fb524268688ff506d6438a014c079005208ea462cf111fe206d487748c380ae01641e048ad804a009c0cf489f8f4a4c0a418c3db02960eea338c6430e6a1f14120866e86e7011402483728bef20c446142f98f0216ac3ee40738c82246c456865306de1a0c1e187da8073191c49d402394721f940248e47008a179c01c9315113e288c4ee89ad0c821c143cd87a7260a27b401189ff052a10641a88073103629043e092611186231c4b3895112ae25243ff877b0c06155c2ca407386a24c544d68419052a01247238a230f3619043f28045086e0fb4463895112924af452087c10ef6155c71a4023a60a27b43d380491c8e288c3cd87050e861f9403f807d00e6008c040808305464ad41aa82f91482103c4c0901f0ffe255c4b3890912ca19c420688c50892266c0cb8a1d2032285c2fb86470f1647d419081e701ca12bc2dc48c585460d5420689810f4e4c144b985f78df21e4446285f7143925ce03f807d0102020c3238d5723ea4c8a338d2b5148211541fc899b21da479c3988a290c8e19c2495d32b1fbd231637c879109b2155c2f7489f80724c543a18a390fca0124723879d144626b4382841f043e227c4ff834d052a23144b388c307e52316320891b1126194c15c868306461d9a44fc039113e4ad4520489f86ca00e498a8a39135a107c0248e471446087c44f8435008e445c4089118913f01fc1b280810bce00e40248e4714464c544d6821f113e0f844f6807d003e01cc023808308aa056446286471c3a36d48fa839d1c31231601c84550bce28e41b280491c8e288c98a89ad043e227c00f807f00e6056404083e113da107c03e8047010619c48fa84352226412c1ce9106913f0a8c98a931c9133251444c46718e861a9433d8303123d0dce2ee858e807328e43f280491c8e011402380390efe191c3c68373113e288c4e089ff145219c44ee87050f364c141c9839113da103c1e1843906a209043e287ff074a22cc4ae489f86e600e451c80491c8e179c3ce87e5144627044ff8705082a19c43ff895712ce230c78e843708824c9a338c78b0efe011402486030b290dce039808100724a34323807d0086011c4e08a2906e6277498282f9084a27b419e89ad048238bc6a582b11c310dce01c8647145227040398081251a01fc022804706ca0dcc4f683e1048238c46cb836b1c310dce51c80491c8e288c01c86470bce0dcc99689c4807328e40248e47008a01cc01080470102179c01c8e6d101a19c451189c113fe27743208739052e1104982825b13da119449d87c106a228a412091312212193c33789271256256c4a288c5116a49841d2840f07860e2a338ce6d0fca0124723807d00e600840408a231382277432087050f361ce498282f904b627b4207842512761f04223833d135a26045148293203e09043ff895f12ae25144b3889f1256259417d86710cde204c290868314221d043b342f9808a011c3d391c6807328e40248e4700e60084040803904b624ec78d8f43144625cc4f689c11452090422387c100e60204010825b05f125ce0218047081e107c4d6829d05bd0be63828641145227043ce8365008e0be44b989ac85f31ce43f28043008e0a7416d83231302407c3ff895f12ae25144b3889f1256259417c8671102614842a08a109e87203403f836501020f84039802104b601140238465138227fc4f68a29088209048948fff06d6442278ec297235125ce10f8435220d24ee3528e5e807301247238f1b0072288c51c87050f3a1f944e089ff0882105414b834d07da230c4b389570ffe407c4c040399e3600e451c80491c8e01f404085e712e60cf448f8a23010201cc010825d00fa0cf41ad879d06ca26b420f821f138224ec21b844b0782266c0ed843525453c6e2f38e6da57a29024b9c35b00fe01f400e80730042008c040829d219e4afc206825d041a1cf40cb92210a96150427a40398092391c5118a3906ca01f404085e700720cf448f8373085e01140218047135a107c10f90cd1e363fe40d3898086e701f4040833d0e0a19043ce836506b60dcc52089ad083e087c4e08a290e720a4c3de893b086e4c6c37687670d06194c48d891d12ce254449288970cde0b9c15c493b93820204039802104ba1c143f2807d003a011c49d910d22120ba47cf854101d524ee51487bd13820a4c39c808100e6008412e864100fa0074023845101ce266c49d86830ca6246c48e896712a224944b288970cde204c15c90ed05d20fe47ce493b945201cc011804701061d9c3a08a11095e034c7cd491f8d4a195639e876686e7114c40d40399472179c7a1891f00720dcc4e0844113fd0dce38286410f3a1f940218049138227fc39c8415052e0d341f688c31192259c4a2891b12ae24ec99286548073179c99385e714723d0c48f87050c820e5c3ce87e500fa00e400e80730f9210dc4b989c1148227fc22f8415052e0d3407383ed1cda) (q (ReplayFast.packedGroup 6 0x4dce04f80e6a513136c9445371823e4dbe0be8158a6db4a4401984aea6d70a343605369851a1b129b3c28907c1242e27085591216249a9b2c8351122090a9b1c61b0b214d8618e831f0542097a9afc5a526bb23e4486535b830604f29acc2a308094d5e9a785ec919b110c466932280e7087c0395355813e03ba99ac71b26694d4e08d813ca6a320d4454832aa2c31f3c3e59160a31b46348ae534fa4aa1ffa9a6c7a7071d4d2e0a3934990c220a29a3c7af23894d1638f8802a687027c07453418dc6200a99fc11f03394cf62af85f8a6771d3440a53398e9a207299bc71b0f5e4cd624791c4a6671c7c30b8802a6631c6492d532fa4ca4ca2996c10501d94cae47a890e8c3f1c7c30f8802a31b1f348c653298ab2181426f85e8a64f18442fc53258dd62052944c7e5052e106c944531b8f421f6a972c28b0d814b8627085e8a59b047c0ac52c1906a22a419652918b6e16c42b48158a4d315942fc525f8e0a1ffa92cc28b0d89493e3a5881491e723cc47c85a4a49b040c0765247852624f291cc46f09610f961f28926a42b05cc92240738f3e01ca28fc73b0a3d47ae30391ea9f1300ec7c452098fd64b92900c7e7249d47fe3f49258a3c71f948f151fd80aa4c6a825c645209529ee0128a7a940f154450351ef89be47ba8fdc8c325c1068e3f581a2a37f060492351998fe246628cfc0432429406602191fc8cbf191432f4f1d8f864b326dac643237d362e3f88db4937b1fbc948496783563c72180c7f30601256e0d4932892ab013c91c495380b2362a4a8c2891379253e3f390188b2f00fc2cb439582fa0e524a6c72f24d1252e02b924c928f10e492f4945830647fa4a1c2852401250604c91fa927f02649034939821248221f8c7eb07e119463208650826300f4098466d8c8619b2111c03f0445089601f8224844300fc11044838082120a240c041090112160208484816f00ec05b40b9807602e2059c03b016502d601d80b4817700ec05d4147809e051a0a2c04f0289052602781488287013c0a14135807a04d206ac04d01a9036602680d881af013406b424580a20912123c051048d090e0288242826f00f409b4227807e089a124c051049104ce01e8132924b1fac8cf449b80a6126a24ec053093912660298498893f014c24f466f8c8619ba44ac95b112924664b3893891c3259c49248d79282235a447c941111d22164a08884908b250442248a79282229a428c94110a1237e4a088e08037253400d488d929a2232432c94d10c921664a6885891a7253446f48b791a622da44dc8d3113521ce469887291db24644764871923221c2437c91910dd24f64a292c0926725144a1491d92a2253a457c951115d24564a8891c91a3234448a48db91a2236a498c8d11265241e468890691cb23444724917922e24c2454c9171151224648b8890910f245c443482792aa209a46ac95511a9233e4a988ce9113254c444477b92961dea49cc9470ef51b6e49f86da907b24f436d483b92721b6a038c83d00e120d641d8070906720d40384829906601c200dc8290035209e413801aa397110439c87e7052e472a466c8cd11a625c4409527d8e52190c93e53238c56110c1f787790fce0fc436c87730da6204c98ec9691217256c48585f087db1fac1f643f58fd60fd21f7c7eb07dd0fce3f583f28fff1f943ff48138fce204a2f6c7e90bd917c63f485f08bd31fa42f445eb8fd217aa2f7c7e90bdd194e3208652a263016c89851a580b64692889c05522253a3e02b8e8ea5a301549684e5f8c8e397a2f3c7ed0bcd4b8e02d92e2a5d30a64974481b8fde206a964c7ed25914af63f792bca49309ec924524b80b2492a061c10901854a3e322928ea483016c920526d8e9e49b2953c057254d470e3f691c2a3471fc48d1411d8fe2047291bc7f3246d48ae13d922aa42f011490b522d850248b290ec0452439096e02c825a84bb016412e425f80b2097a131c05904c512c602d84b0896b016c25a44af80b612ba256c05b095912ce02d84b2a32b016c8ca48198fde206240ac7ef102920763f7881c84c301641304239808e08e22fec7f10bf917ee3f885fa881b1fcc20646018fe218022fcc7f10bf1464e3f89192900f1fb440340c980860322062c0430189086e325821a88f7192423d413d808a04f2075c05501d503be02a80ee8d03191c340415b80ae056a0aec05702b9058602b816082bf015c0af40ed80aa03b2073c05501cd03a602a80e8818f010c06340cb8086032a0acc05702b1198632286608ccb1914332467f8c8e19fa33ec6470cf919ee323867a8cf3191c33c4237808e08da11dc047047508f6023823c8923012424844058fe61012203c7f3080d10263f9840888171fcc20546638c8a198a333c6450ccd202e3f6880a90131fb440448058fda2012401c7ed100546a602a91a8a19f1f948674029808e00a2723c7111c8d4c5638b9314a51b016494652238092488a98dc0e701424afe05186f8a54732dc5cf832516e14a6e258864908ee1e42929c6f105520a9c3c891f58ace15a401b51ed8de21bbc0549278a37f1cc433751a9820a14ac88951a58a5244c623a84aea2531dfc3ec5113814603a2886c05500b20c6a49dc64704b224ea884c7a30d5e1f62883c709043e0ae2876c35b08a24a6a867c7e90fce3482866c05b0b6d412e32586f10476) (ReplayFast.packedGroup 6 0x1e743cd8b80aa1f08ec91f82870cf554361b082a708094e0634093810cf1542e3338287238954260c2921ca27f3cfc88c82b1227d541e08093728ebb1d8c3ae86f8aa0b015c02a81f8a9ff065c94194feaa0753f4205550189ce18442fe54ff832e53f420652838f1e4a0aa7ec6f7054e0aa48cc54fb8f42505aa7cc647281153de9ad8592a9eb1c4ca00c427280150262ae9408a7b74ca430293da9e3b190c78e52c98f424b22a79c17b02b51a3e139868ea9e305f40af54ef91c2255aa76c08502b14a0e30084f3250553ae2b285b0a9d312ac2d849c9906e2722a73c71d05b9539604c8408a9c7139c8d151b18f5e46c2a70c8430165537e07d83270166537697c88a2a9b70d6c20254d9926a224a490c6510a0223b64768920a9af16342c7856326b61f72a6ac5610fb2134424854d38b1e0e143ee54d18d461f7aa67c8f50a45533638886af0cc20e1c3f054cb8fde53261a98790a98f0a541f654c5891e391aa61c683266d5306109825aa7371e3c42f939b081546ce39191b2a97f139c278849083ab11240ea54bd8712163aa5dc2350e3a0b629ebc2e105ba08ac14f8036925f0f5c91a48b78e3a4f5a1d4c671048224bc45b83a8a973056c22f815ca96f1aec0118090a96b0dac11054b382ba52c609181210f2152be04b80ff23f20314a3680e7295b138c3a788daa95705e409e87b302b248cc3c854a982fe16b40ad54a7822a04d242fc361054e102a42ec1310796230442e4481897211b4099885f090152963358244a9471c7433054a190c222240a18243037e0b8c07346578cae1444248549f834e02eaa4ec75f0eb61be283bc1a7026527663d8866691cb239443549bf8256164a4ddc053009e41da43fc83511520ca234ac9d9137e10f44dd468f80a200fc107868f048a222443f88290d2a088aa4dc4d509a6023c04683e707c21e9c3ec541f8116507aa4cc143002a090aa4bc34505124fce14587e0a5ff132c259474d8e9a118440e48db8e464fca42fc8db10bd1a3e01f868f0d0a4bfaa4ac4bd106d524e1a983b8a9231d2412c867aa91f1b8c37b82d8a91b1c843d6880aa917142428b86f8a91301640bc8117012209340ac43fd82e204542d08146824b049404c83fd0349521e42c884ea90b04943c85483822a04caa40c215047551fe32d823aa8fb14bc259406f80da01ac0378221110e2174423947b8262003c059547981320312a3bc46f095a15742c8850f28ee124232cc46f0cb21e94248854b0d8d51de25786a10aa951d604a80d7016a4be44265473826250bc0a25471812a0362a37c515018951b604b80ff01d151ae3c683bca8d3026c08580c4a8cf13b430051cda3ea513c2d8815323995196141823aa8c70a1411c5461841e0894123864d0cd21b0a00bd2c700e2219c4728147002e1262a2fcbdf16e21044621545d88ca0394233545b8aca16caa2cc6232395515e0c1838507d151560c18392a8a73ab4720866b1d7951461d7815e8d3f20d448b869ea89f47d42d9544d8f1e16caa25c129006d48e62629238a893083c1105447858e08e2a22c4171531510ea21841108262a2aa21cb5b083a2aa2a20c30902060cf2a1fc421151550f61d68303277d50e614e9439282d502e3f9940aa8770a7420454398f06102a0dec0b1037950761ad941ca86f041c065543582f6057aa19c10101d950c6098942f90ae218aa16c099033d50ae04f819ea85303fc06554278896509639c8812a8471eb42138355100a1b94205542184e64b1aa0fc08506895076227941b85461032283c4df0a0d50663d087d8a82f1c842148804a82b09641e05413823e056a9a6c3d726995046229881ca81f110c61f540d8e422012a05c35b0f214fee3d393faa8131ecc3c852018e724802a03c21f0f3e194aa02c34b262d500e36c83f48ee71dcc409534d86a64d32a00c7ad100926f63a689bca7ff1edc98b53fd887e0a5c1fa53fb87ae1f729fcc35307ae0e329fbc29905b94fd614c831ca7e70a6437c53f189c21cec29353ef8e8a1a029f6c7a70fb94fae9ee93e9a39e17b29f3d2970df14f9620d93c28cff1e8c33f53d58f3a1c349ea4bbf8e722efa9bec79d26f94f8e20d93e1a3e24c8a9efc34b0f3a4f4a9eec73723cd4f6e385934ea7b305e40ac53d7846a198296bd2d707494f5620f87fea7a7190c3e29316a7a30d5420353cf8876317a923c73b248d4f361548408a3671ebc8d953cb9232255a9e4c6f705b94f1e27080d30e7614929e2c35107dd4f0e8f883eea78305fc0af53bf84fe09829dec5910b1e4eee3d78490a773157c99353b78b924ed62ae8590a767061c1f353b186aa0e3a83cc3f903413f0e83c81c11f854ebe16986f8a75b05ec0ac53ab846a1c7433353a9852a0fc29d3c3f908cd4e9614e8404a7470d543c853a1814203ba9cfc29d246d4e76153939b85520d0a9ccc09b23f14e5e11582d8a72b061c048532789ce4c9a9c9c6070bd94cd63519334a723464c371925ca70f1d1440a528f8fb219e42dd84930b4919fe35186790cfe1b743a4928f270e096a9c7c55f0b194e363a48678a717085411b5389820a0c729c3c2130cc14e1623784aca70715742c640db854a036c18e48d591aa120a9c0c28104b54dfe08d837b02794df621087fea6f7120446d8070a6f31c643d488028cbf1ad432f537785460c829bac82f0ef5)))) (q (q (ReplayFast.packedGroup 6 0x5e02985a1000b005c002800110ce051ab35c04f02d620da111c20f044559a63d18660accf1d041a252bf854a0c4c95f56658ba616dab31c27902ee20dab30c1092c6d597e0819372acbb1bb437b8536acb70dac09b5659ac562106420820685c3042c170565782220d1ab2ac8a710f5594e08280eaa3cb0a2c8f240a5814e029437c55f9821657e2b28c357006d173e2e785b28a031c2c26f86050a014c060bd9300a7471fcc9d1564f8db21b4ca67564d820647f2b25c4db0a0159263d0861ea7974df41a593ca85f316dc17c85b099d31924323878b166f16c4597c4c7095d2c966748b2f164a188459b4ce9ac9233a43148d06ac9318bc3128cf0a31f0604106518ba3161f2c3e7918f051a457a18fc71324b50c5e18f86ed062d591e3519490ac8b48dc3d696438dca202ab20c56d0bf158fe116821a90e30d6c9ac41d790e2075ab1ec101268521c6438896eac771e0c1dd5639820e58de04c91f8a9070594a415635a9f204f2b19c17d075e0562481d2c712061712b18c7110cc158be25695e3096152160939484ac570254b15562d8d7a46c638d91b0ac370bd4b0d562b81e602d2b14c1bf0419589e0458087041958961078242ac47522c0625621804e007c0c284d3012155deabb80b4ac3f1324048561d898e14bc256546f821651bab0dc66b049158660df94aeac2f153c24842e18a2a51e216bc2d70dca0b82472c8e50939235e23683fd11ae1212b0ac1dd295d584e0c583e6ac23041c062465b8f66196a91dc16d038a48eab07c28d012158363718536ac17076ca095609812a581e07980d6ac0b1abc3888766ac0752c40ad56018316487aaffc3b30f2157f643b8206a477045491d55fb812e03fc06255f98a260312afbc1e72ba557d623685a3093157ce08b81ed02b50eae1d58790abe351b422a958c934b157c2fd49a3934a268c04855ef81324062af6c053292957ae00f8027012157a600e8025012151ee97c947aabcf11c4248411b827a1e9408d537b80a611b49bd437986f208eaaf2c28d0d85578e3a3867aabc3049c2af81a4abbf0e1490b55dd8136027437c460d8ffa1832a8ac27b2a29576e1db923cab4700f4ad1449b88da19ac24d55d983d64dcaaebc61b2bab1eac40355d382fe504a543ca7f1506189c54355d181fe47e2a46c52b0a621be229ac42b291914ce29985350df1573e2d08144ab9b0ac405b55cb899619d489855c983564c360ff930d0b7d196e32d923eab8f23041e555c580a212f433588351122091aa10c03f02d6013c2619420ab87047c74755c184e20e6c1e555bf896612d404495bd805e03aaaddc25d2b7300b4073422584ce083c11255b7851a0a1433055b58aba17343d28592800b237c96380050931551e07e9546a47706ac099c1ff247604ca8f2c11123c956ce02084bf258d256e4ad8ed4ab631eb43d4823aab5f0b6416f8109018956b62d08dd2a93f03e4a4f55ab813e49e2ad4c3d72a7d569e02b805928d5567ead08e1d1cca0db46cd50f9a1f2097a5f6c165022a050a5f5c68d19452fa6322864717d22fb43468bea9f43567c7d08e2cab4b005411055a3a58e216c099546581fe025c0734bf78c8a192ca324bf397ee2fcaad0d5a11b3a0d9c6ca55a186d20dac70f545587c651541f3559f84e609b470c559d808200fc711559b9bc606a46c8547b90ae51eaaccc03d00823682acbc10306120d12acac3ad27e9564e0128075018956461c3953eab1f01440268d74ab1b025c0754e2f9c5e39841348e489c5f09dc1368e2eab17219c0a255898ea24daaac3c93d11920fcaac2c087010a0fa256dc64515b536960b3816d1b9655d46d255838c72200aac0c17b2aff078c106552d80fa54b2abec1451aee16fa56ec685195d2b6e56e8adb0d262ada5fbc68517ed55ee90e80772a6555d60bc9574aaf3212c06a5577908207faabac117027955ce390925aaa7f1914325953eaae31354361556f80560312ab6cddf1bb20dac6c8556b82ce051246bc8d710cd55a607e92c0aacf014c0278dc6aacb0314015813caac71e2c2d94adf95be1f2c3e68e7095bf39ec3e78ebc95b719143238adf0d0e2b6aab0c6d90bdd557e322864b050e08eaaaed5132445412e03e808702160444825555b922e20d24bdc97b12fa02424bbc97712f20242aacc50f2aaf13342485555851a1d9aa99c0452a652b8e3c686470c960eec1de845b04b92b867168dad06d639ea56ec6450c8e2b74571868515c12a7e3228647153e2a743428a9aaaa725a48d683eeaaa31914323807b00f21b02aa7cec11c2e06aca9a8df91b5a01dc90e554daa96357c0d38da6aa9706ac0d78d3eaa93097c18c5547906e27e2aa1c18b01220a24aa15545a47e0c62aa1c28505b54c0e3bf84d5260555060ca819124f154fe142823aaa7b1d949b5553b9c0237ec1b58d92aa733ac475c85a11b9d0d3e1998766825b04b41a78370aa6f0a341f055359bf23b040d581af1b5a3594a99c1192a63026493c552f811a022c360552d810e0434083904aaa571dfc40155298dce2052a93c91325b20fbaa92c74b103922de3d888b6907320e42df55238dba1b9418e552182fe16b40ae551f8f6654641bd8ff894d71f443278a6aaa3b003403080650b7e1214a8dc8d7120554662d78790aa2f09fc12f5515842608daa89c7ab0c3d54461ad83ba9703) (ReplayFast.packedGroup 6 0x53fa481c4c312055d660cb9500aeaf0a7421a5719ae320fca942c35725095d56b288790aea7174ca2d47a78f4e0f5c3ef5751881a10241aa84348907193c241574f8f465afaba6ca4d2c555d2e1aa96b6a5131c2c39d9288ae931cec49e574780b2016c34057458dee0b6aba1c243111f223c4335741811e0972b9fc4df0a095cf63d893a2ae77084c12e47b78e521a343db866eae731c743315431a862050ab9bc71b0cc555be042956ead4f0d74b53573589da17f29fcc7a727f1505622d9414ae674b5478e57318c861ccc49e572f8aca1e42244c03509125afa1afc35f006d5cb636c83f0ae5702640d2572984b20ef2b93c1df04195216a4281a4ae4b4abc2f756cf918e17bc36a9316a7eb0a64b6793f524920b629a4d3492ad52566a809327032a06444ac569d86ae5a72b91c7450cf55c863f5890d12264c5c96c86d707e9242e4858f1cae3f44147cc81cf20915a7614d969ca4131384904421b8542095410d571d808e010c16b571b805e00cc0ce4cd18e021bf466857198eee24f2909c715242550163dd9404ae2f07248705715ab0a483ab89c0b10e1e0aeab88c08b010a0cf2873d0131e7a069c87350438e1e24f281fc28906793e4e82181cf1f253e3e7c7903f039e43a2b87c11f2c655c360d981b521cd5c2e23884f4ae133e5482281cf22015c1eb82906903923db2b82c1c503823eeab81d67921c640f40e78f8cacf359e482e81c91ed55c067e68ff5039e3d62b7fcf151d92073c77556fd853a0d54212840aa73f10949cf56fb89c217c27b4c1c91ed15be6043808507cd5bde1518408a37b1ec48de4d399a7234a43438d30adeb1a4c69a541b881a1bb440e445788ae506aa0fd41f2da55bce26f85eeade357740624edb835206b476d56efad12067ab76d5af01320b7ab75c91912355ba608480caadcf0a241f35643ac86102a7edd09f1fb606ac84056e58d4619ea8dec71b238a46f433056e3845e086a438c44f10e14a060179280ad5b1154b564f9b8112023410648c59f3623140d581af1dbd5b8602d84a9006d5b7e13f825cadbb1bac30056dba4ca17bab6cc10b2c6d5b5e915831906420a0cb6256d582fe056ab69c10d04195b461458346ad375a6c2fc56cf85ba57ec18b53f585ba57ec9fa56cd80ae01540fb4cfd9a3e33f43108d0ead9702c4a6c56c986324b44190550baa161b148e256c787ce0e42b62c103068d5b0ea7e928308195b0607281f4a37b08bc8de56bf8cce542c11b56bda5aa4a52b5dc35b283a15940cd856b23f6094c01b56b986b6114420656b7854611542064d539aa659cc6f056b589be1b6c49e92d9121e47bab59c899127a1d4c15d56738132032230ec61d2ce55ac626586c6a4a3494445a539785364e5ab57c2592d1a0f041dc803302fa056ab56c2a3246d540e0cb9502ad57045c0ad56a98e860ccc38b876705b21a0c10e96a4ad4f0a84129821aad4b1c143cd8652a50b1e3c1ac92850c015a8e2fd85fd0ada5a862798036ad3f15ac27885f8a8ab51541c6569d8456086ab4dc78b0df15a6614e871705ba5a5e2a5855328f1151e2a68546acef1c5c14e82d890bf5a1c42f5587852e1cd43f59586a3571c1c320821f0526107449a889323555046a0886ed2ced5a563438670ad271d0c14c83330e2e0c6491f82d8ad230a74a6d568f85321c5c37c568da32e5244b45c4cb0959075e39c863301a6075c40956898aca4c9ab43c02d0062067a9abc4df0c0a4d5ab42c7e70e720a5c220893d1192243c1fa87790bdd5366192829329b20aeaa72c02d053656ba04dc0c901365392965c721053a4b2ab41c63b0fc14c4e2a89312a5af1f1412092d72d031a1433854c7869a104c1f74411869a1044a63546184ce5182a3bc4c728ed52de35c94b6800b013c00240178976005aae3c2712b8d57260ba95c8a6f712e49bd55c584da5712a6ac57129a921760b7885ca9a71e9ca69490b8c52242a929c7f324a54a6e02d929aa3ff137c8ff448589761212b31c4c32cc557060b395c0ac3709b4b0d48d78976235aa66c7a72999075631881d4a957045ca5543a98f8a0ea232cc4c70cb152260229488a7cb18249f248cd8c5623328c6d161231959ee1a8967aacff1d149c0565b82de596a980c0572601573607d95cc8937130424d55cf82d6573a6d2c1751b4941de0b69076a8eb03cca3a54a584da5292a5ac271296951162089444a87f107ca1f465789aa195ab22c4272c8951fe143947eabe303fcaf84379850a0de2af9c1792be551261339448aa5b1b7ca96504b8dbe412aa49c3d729253c763998f1ca87310a4a1c547181e651c2a23c283288d51460be9450a66b1e8c99a53dd8c664f726dac7bd1b6925560b2895492a709f44a949478fd6251a4a2c045128924e61448938aaf303dc1959579114159be07f966eaba3025cae854c184f65302ac6c0ff2b194eae22f9524a70b1ec49d551a5898a4e12370c4c72349179e37085e6a493084c9245241898a4902915c047245559f63a780e5064159ee14a843d07d959e60e081c51f6959de22994daaca30d64b28551b834e402a9fbc33327ed4f1e31493c69223189c2f645c3a39e204a2e0c289122116f61418236890b05ac23685a1090a546c2e1406d8b7a01b42e056758216032ab39c71f101559c62bc858b0f2159be04b946d0e9e039ab36c1e72685)) (q (ReplayFast.packedGroup 6 0x1242c0ac1152b45604e26f893ca4df49bca8a867ab02310545f052b78fe64ada241c4c109055c360d3970c89131c6c24452138fe2484abecc7bf2fb15cf6322973ca52b1ef494a57618de25d82668c6ff19a1501e3849406a59710a49654379842a0de29e5c79d279522c63849407043e22c2c07c721101160363509336a5a74b4c9e2580b904a32e24b2c96522023fd40da8f14a5fb4c7c97e87b6af770d44bdd931ead9f184cc0393252d9d602620784132f522f82c03c6dd1029601637585f8b0070f1c5f05801849e0b2236bc90d12264c5c96c86d707e54d16120851e8f5b1eb49a257ed811a5fb2bffc7ad0c3d1c6638c9766affb105c5b957f5ace6032427991a2afe703948ea57ed810a1552bd6c35108760fbab4dc3c716fd4d7621d935ca63f0d4498f557d99561a4c65c548f8e2e5a3c14c9315066644343b397ad291d51ce08a9472a9bb0a5c1f654bb88de12426a9d1ad250e354a1a7c7170e860d3aa01d4dd064d4f9e3a093e6a7eb05acabe519f8f6616342c8848d2fe93f4e2c885950bb612426a9d4030be1203e3208707101d25c6375851a901f1fac39c82971279194e11594e489535fcc40f84a9104632dc21e87bb0ca64b644b885412fd9194ebf9881f09522afc4118cb7101e10f43dd83512f7a0fd44a393c516e20a445cf84130e2e1d0c1998bdf0a820b643b394bb2fda0874341854b195225b463a8e390ca512a6b4d8823103e5fcc65b880f087a20341f58397157e12a42338b0f27ea1844b44854f192650d410681410302418483781b71fa512a6bf9881f104632dcb4d820b1aa62afc407843d0952183c8cf44a9afe6207cb4d880f087a1eec3e4839725b225c48ed860f134a12a40ef8bdf07c60f1c209914c9aa75fcc40f8823196e152c6a9569b9046207cbf98cb7101a0fac1cb969b08ce2c3c2a593f5afe6207c4118cb7101e0e5c6a9871727ea2e7c4a392d912e2476cbfdd3dd19095a6e411881f2fe632dc51e8a39101e152c6a987170abe183c4d285f92d3e18f40ca91d30dee177cad782292625467e38b87f106a20fd44a38291173e1d0c199969b05ba1bbc279919e9aa7207cbf98c75157e203c3f58b71052a105cbde80b10e1e23242af91db0c1e17e464284d90e6e354c49e57f9899e1652bbed3410c4e5df2bfbc057029a4c4abfac13b0121194e3cb87070ca55fce40795d6afe31eac40257eb8c623412bf4c2990e860ccc18c480f903e208c4078cb72fd21504bf557efa5b225c4465882f0ab2188c40986d10be15fae407840f087a1eecbf593c5103e4b644b897ed990a4d0464f57eb881e10f49e2881f101e10f43dd92d912e212a6307855f0f6628e451e8c8527ba5f645878c930b920474254863d0b1a49040ed85b6afd3203c1f58430afcf1d0c18d57e5a482164abf1c5c90c7953a62ae94e8afc318544d254e98b9253a2befd37910061c4c652480fa722208cab9840f063e2db464d967b2a26232c6388abb105e181c26f880f0eea17ba407c2950fd6137c38796b5101e17b2beed7210bdd5bce30396f2afb718b464453418e6e189c40945fb8bf617f43c09340afb31cdc3168812afa31ce4be857d785320c6abeac6e30dd61d9abe9d5fb06350b263a4867a857f0afc16486f8afa31cdc5d557ad850e4c4a353c6a70e7a128c33c54e7853a539a254c5650fe25eb425485b0af9f05e40ae57cd81a618cc7df57cb883a5f2614983252e255e36bc68814af8f0a7419e57c1852e5f02bd6c6472e5d5b3ebd68802a6bb0d443f482b72d9e4d72be2c12102c15f0e38b8766af830fb4969d2d30ffd5e8639e97a0af7f0a2491752858092010c28d44a986ae4a1425491d2af7b105cb3d57bb8482231c45983a4840700c40ce42018402019c10157b9a9620582b5ed6bd11f55ede34697b5928e4bf43384317862e0a049b057a382fa0572bd0c7112f45558614b97a0a6bb55841fa52c382821894961935d0bd5410e3f5829509b6410a3dbc2410f6d478636c86d523c20fd215bc43b06a25c82156c2ad056e24f2a00c427246e1b94a0057b38e1220f2b8cc417052a1c0cb8c57b1a4560ef2985c6fd064a501c9859106af5f0264b085333a3ea16d230bc4e70c2e4cccbd6c7810bf15eae2b2940aaf531eb440357a7819a0c82bd2d1d112355e8e3508766af431cec26d8934ae931384ba4579f8dda0b72bcec71123895e6e38b82daad435a7cb5085f8af331c5c16e52958e624a52bcbc8712a1a0972bcac29707e55e4e37e893cab0f190cac35791820203a2bc7c27d06810d7e2b291c886bb0d741af53f586664fd2b54c2992d5110ae3d6872108562012bc6c6eb23455e2e0cb811caf132064bc3d21b10295e163898802af070df43c85781a64a49a2b55c047008a0e4a9c0c1792d5512ae255874727014a2e321873504824a2abbfc45b2d255df68e792e0aef707dc0f9809f01d54ade3a192b6ad1f1d0cb475779899616da2b3c5b30b6e159c2575777ab1a07c2bbac27d06795dce22f8818aee3117c40d5757aeae1032a0dc459032e506abb7cfbd20de07048775431822a0594a18576d814a5212bb5c1b31de9169e09f85a6aed31d1433c57678092011c3335765ad92094c0cc456982aa15a409453ff8c864ffabb1c74308d55d861ad84512d72064c461818f24f15d7eaee80c8aebb1bbc3c8575b88a2) (q (ReplayFast.packedGroup 6 0x24a42935833888618cc40949378e66125c3218936b0631ecc0238045072102960528c0ead8f1ecc0408047008a01fcb63582f88a62062c16d3871611006e42c801b00c204c2c15c6930d0e32b2954c629255160a61378327114a220c41b800b0441609e4128b0ab01f1facc075823904a323ab6ed6dd103960763438f1cb03715642f841d983b217c2c07c62909c2599c464890f27fb4ff43bc85f0b01723d49e354fd880253f20ecc91310e60762c04c4cb095d5ace32096b2a7ef1c5c9fb55618fd65582c01cc452fa7106c5605733856a2dcab90c103060a5dd2b1ec1dd2c795af6220844717f9313640f8b0e984712a46114c17989a12a460b56b38e12491a5c5c7370e722e2ab4cc7810b615a5693d8812a58b05cc10392c5079559de0d09479053a0b72b33c2972e915986b9085f0ac9b182420d91f2a8c3224444394608ee71f9c39b84db127a23244b6877307d921b6475886ca5a7106c21e92d2ac1f5af42d456058d0a2cfaabec82119694a263059288aae304442aa555b8c4a4ca2a72d733121d5266bf4871706660934ab88766a82f1c5495b5405904634a22e1c6230b86253a9ffc72d0e5e2eb29fac68d0d0a34b299fc5dd25b71e943ee5275a65a3dda938c08d0116492e36087e0a47b556c34e51d7813e4cfa8e4c4c90961197e38886af2c0a442432f92db0fb50d1e0868346a3271354b074f358c0e3cd289bc3830fc13cd638780b123fd39be27691929cc718240574d838abe183c2fc49638c32477248ec0e523aa14f425848e98b9223862ae91c8916715746c148b1805a00c40d242fd84fa085c17e825a8fa723d429347bb90ca2234a4c47b1812a03523cbc2c52a2919f6081964d2cce03b2338d4b102b119863d088028c7f133c0248055020617022ffc2cb2cc1156e214980e874f065c4d243a5830248721b8c36308190dbe058870f11d104b61f28670814b029465f812d266232aa178c02b010a04f2108c241196504b656080a5197e2494622812d30062f841a5831f0f2e19343d5957d0422505c5b94211883a22c2096c0a5197e249462280ad884e575a052cac130161e544928c45072e02b42a58c770e16182c0968cb3014a2dcc21180b10ffe257c475981d0a09066605887110f621a848e2866108fa08748eb40a58e7a191c63b83550fe629145208425273e5bf438b829d24425bb4052821d046a08ac6558199194253e464a85592de6243c71c96a52d321a0c91e867d0a8204be23a84f4825b152c0568925188a0e5c334812d16e61094b7e8717053a5bb410e823523ee32acbe986872d4a2e8448d88e12d2904b60968541190d04b62a58c770c161e5438584230ffe257c4759274815f156431092e0815b609c4928c450fea0bc421a8be108420d2cc0183970f920f8c3ca854b18ee1c2c3ff895f12ba23ac457836f043a17fc65084df025a02b40578504825b1c5c1a587950fca24946228559303250149ff8c870c8218fc659874119561a849389220815b1eecc018925188a1e541cb87c907c62f8417887f5086a152c63b84210e161ffc4af88eb12ba24741a588af06e20dbc09785ff1942258c09688b3148628fc64a85c9015a20e413383a5074e4fd40e89356815b1eecc018925188a1e541cb87c907c62f8417887f5086a152c63b84210e161ffc4af88eb12ba24741a588af06e20dbc09785ff1942258c09682ab0ea21f945218a3f0fa639bc13993cb0a8220cc960855b190e44dc19982cb17423cd4ba480ad0422209a4b1c79512c61f4c260850092c712fc28045ff853a1c5c30791db190e17fc1998ba1214a065c1fc8b11088a455a2ffc4db043a0b6c055850485e32f84210834b30060e5c3e483e30f2a249462285ff12c645445b982f10c3231da178c29d0e2e10848a88e631cca1f943f98a45148213dc38587ff12be2574457836f043a183cb3b95af05be53946508333067200ac04b95dd24962e849f38faf224e0bc4ba48c8692c71c34210834b0bfe4f548a8895f12ba23ac457836f043a087c30c860f195631dc65087af0e22199c058847d0a0d17fe5228a41072e180c304860b194231dc2ff96892eb2325458892a70282415a492c7c9072e0fac2548ac12d6632fc3ca88251972258c1f1980317c210c44928b73301218243058ca1277231da492cac10e2e609c560841b06a2454430c8c770e161ffc851895d12ae22bc8e8836f124a087414896ec92c712a4b598cbf104a32e43ca8ac112c61a0cc0d8717116e15046558c870c821a1c659873d304e152c3b38c7706664a245d0581b95822dccc139809852a1c3420d980892c712a4b598cbf1582106c3ca982316e61c3414a896318ee182cc04c7ff3012255a4b1c70d0836606c96c89630ffe18249dc8ca0b04712a4b598cbf104a32e4560841b0f2a608c5d0931f25b2258cc1387ff0e0a1c2cc0f58278c1660962a58c76b0471c5c14c83330a82321c2a58c770e16182c26d87ff12be38e447585052c9602ac23e82db270a0874b528caab043183c4d2581f995646cc63b5809a3a22492b59c4a915821fac30d831f19726024a89925b26f231dc37d872119562dcc3208295303602c446496b3303b137c26d8ca123b6321a283c6070a0d52f68d8848f2979606e14a841712495f4e3a1829906665f4c16e4001a7ea000441c58198c424f6ac0bc58f0ac2) (ReplayFast.packedGroup 6 0x1b7c373876709aa1914323877f255a0a040c487dd0d854bd6ad3878d07760ee40bd92ad8dce191436f86470ece13540878281296e1b0a7d1ce571c4e0ac46af4e1b9c9638741588d50919f09c413a8e1a889b0aac73d8e611c5a385c750817324320ac4c3b88b91aca233cae898730899367e7108e6706d6367a10ed8750dce1b7c10e8bf72abe1d9a10ec21d008e569c4df98750f1a1914325877f316e0e3c7d19899050605e408b823925ea49e4199928d077261340ab8469255a14fc65f8cab2d4a246c9578b111582328464398b18c1260f6270983c9f4762c4c3a8fa3050e61c2c5bd8750dce191436f864b310e62dc7998766b16f621cc5898750dce1b7c3b3823130e162d678d9898b16362c4c59c77f0fb962c6c3a80472b4e1dfc4a48a06b0d709d407e832c937f1dfc34189bf0fb661aac57c6f10dbe0b645f088af915e2dcac56c51309214bd6322864b008e0a0c97a8238b157191c32485ad09616136323864b12a66264ad3878d0c8a1dfc5fb9887288e0e3c08b93812be661348f6523d8cd648f2c35c64530d6191cc5358a582f608329ebd5a70f1a0ccc19c82cb251a622c1dc51bbb0ea3e8e37386df0ecd02f693c86df0c924f5c05e91ba937f1a0cc3a86e70dbe62943b348af883e3e8a1bac95d115e1e6c3c5877f083e087c4df8374b1530124b0b47e38f161dfc3f156178c8a192426696171aad6296c528647314e6294322986b8c8e61ac69758a799661a1c65e58a5b0ea1b7c52298a38046627e98181111aad62663c686470c960eec4a9946ab1171bc43c686df05b662641998339077a11a4c45815103da47b2c4cc6f10dbe0b6c1998339251919be3e1866e99eb1ca43968cf4b1031f7435e5875b0ea32e436f989907ae496cc405899b0ea32e4c4f957331026264c50c5dd22516266c4c9874b13f2f84a9f988f0c8a32ac3238b73043e625c716589d97c2087c716589b843e2dcac4cc6450c8e625e26a936ab0eb61d43238645267e1af2c4ac2812519624e32286473123022404386c0b013191c3249808b0eb1b7c92d9874b11f19143238cab0d0a32cac46cba1064a2dcac3ad8752af9622e3c686470c9609741dc984d08d162263c68309060a0ee2c43c6450c960b14c42c2830471620e080820cb10332f44128cbeaa5b54b4907587f841a0ee40f183bcb0fb133c2c85077801e41dac3dc7dd09ae4b92c3cc51d01d961de0e38d8d1bf256ae08f95aab0eb1dfc3ed58739b1a3a841758e60b0db1914c36530b85264c2ac38c4d5307161ae659868719554d8e2ae85c917f71eac9b14bef97f62fbc3438bf4a833174ca0c585f8dca1bb43b3557d997e32e44128cbca57313543625005a012204480250ed903e55f244ec4df235515a6228889d21da4ae413f815730be0fa42b4818b030e61ac0fb852f0b6d617ec2f976106b61fcca0453338552064cb5c4569b0be0d6c22888c3257243b40ab818b0ad2064c0c79332b0d70234c35586f89be1384633586d8aba1ebca05586b8316159a81fc10d207d4bc626992f09e733ce44b45863898e02422b4c4512572060c0c5985f21da09fc1ad88c302ae1034c31856905524cce12b96e126652276c2f976130a1225644a889cb0cf2e541928b66b0c75adc153825caeaf5d5c20358518aba6142c2fc45102ae618c3a6887130be1fd4c33892f086a4c545209869904228bac33d85f30c61d345209865903e28d2c2fd86310e243b422892b904fe617c03f83e9084e28e24bdc41f084625eac31c451004243b495c827f04ba205c03f835b30be0fa43d996ab084e28d4520881f1471618638e86a32cd1617e02280492b69617635c86bb0121616e0d0819d0abe00b4b50585996b602c4554560d8dba5832b51d69f23a65a8ac2bc6a50cf161569749853819a1492b4ccc3f188620946205521899254842d68033095914a66c186ef0dee1b8c2e4860f3042159429455e780ae016c2dc45298a5216442c787af2bcd14a62e496890fe255d490e85b7010a14a2af3c5c9023a5a242b295e7011a131490e96990b2161463d2940aaf4f1bac6c156dd832e506c3c796dc83af112c0eb561f818a032c38b95dc8a53131c29685550a521be29ecc11727b14a1602d961ea4a31bdc3729284a2c71c84405501ba2c63d140d9901a85f74b3c92882faa753105c9d4572d847e5e9a6b5cd6b24cd47ceb9691f2a727137c9c942f78e6a0bdabf7c7bf2fdd613e38684230ffd61361dc81e907794cae27080af2656149a79cd2871221354e0d38f3887eb188c2ac97ef1aa60fd44b486d31025612e4ab92af2de55bee2ac96fab0931c4c92e5847898e12c2c22c7bf0c62204ac21c6831e39499e3e19266aeab1ecc3f886ef09e65d52baec7f12eba1802c20c80f12d960fe3de8812af771f14bdd583d8c5217b2bc9c6412f2560ee3d58802a3c71dd43b4876f0eee478ac1cc6470c8a1b0ab9fc70b0c0a5cfa465c4190e1a0a5446589610c121ffc3b683f2af6719043f582952f6520f6320870709b620f2984c6810cf611d4b4542f788724c7c120930905ed43863d994c104b609fc1c64f33850e08e2153c361054e1032238c7112a1a4adc9ac84710f065afa3b8cf33201a069c87046d1a55e46742f685eb0da21dc440952678e66499a488c4e1122160de305870b26f960d604c8036ae5f1fc4b975295a52a))))) (q (q (q (ReplayFast.packedGroup 6 0x36de6db8dd30cd6371aaaccddb1b5e0e746ef42118376191c32582e304c6556423282111c6d556617181bb0c8e0844323864b03760b8c1318e3708d655641fc86470c9606ec17182631bb555ee26f8c76aab31bc43c6864b0c92102c0c9818f148a290401b554f811a023c1f3554bb11a32e2a8bd5171c1554f628e9240aa6b12f425d8ebcaa5b19143249558aa2f37f43358e16a80f13042618ea4a7af191c3259516a62329ccb5b52ad8512595a208c41124bb06ec05298a1197929ce0c7819324f129660528cbc842308445d044118c8a191c208989693fb3114be98cbe8d731e2c71a441190de1042108c211181d104620886b90fae191c0dd864b051a097c3c586450c92152c2a0855309226024956925d0376191c02b89fd14e6276cab1824114b239046db85a11c794ab6322864908221ae4373854b09221e2c14685530de2443492ed22f1c69495629d95f0a42b1b9c3788337020a0c6a437c6450c8e1354a9e47e382fa57acb1946c3988a10e4607454f8376303a208c6470c8a0a340dd86c3011a0f9a1bac89b057906ee0dd98750dce1b7c1ba8a45148210443b3989f263510465208a4506ea61d43bf894908220f6c9894411b0ea06ec1ba87e30d725574ab98b73147e290c5208a450c8a32ac325877f129208e43e483970fba1044437817f26022f84c2e821f01e2153c7118e1d1bf631dc23f88cf24291046c3a86df03761dfc1ba88030fba1a0cab98b730c8a32ac325894904721e341dd946b086e62542278c45082247ac5f04411a80e5e9420847e3b0ea0dd435c86830c8a32ac0dd957316e61c245208a450c961dfc4a482390dbe2014207925517c21f8cc2e8d573169495636f877f10061e341eb93fb23d715fc1c851bb89ae3b2e1459838915f1914325988486eb06ecab986450c9632f4655837523763ccc5b986df0efe61c4401828d10de2f8410f8e1d0f9e18d4712486f8efe06ec36f8805081e1914655957316e61c24c3a94f51582311414a951324ba31dc65080b123d50dd608883750c8e191465598a7037655cc5b98a41148a1e3436f877f10de2014401988709a638b42e0857f043e0e445f0486f86ea191c3228cab314e32f40dd957316e62904522878b0dbe1dfc4028adf310e0a24a2b8e2d043e2f841ea8091099a164a1bac28b30e106ee3c586450c8e1dfc0dd886f051a0dd445786c315c2515c26b8592915f2904522886f037661d41ed855330b91f8e191833b066e2dcc5d0821f280e0a4c9884375948232fc5228645195621bc0dd98751d9656a41eb83db30ba2f841ba833b115d0dd60dd8ecb07ae2f8443787d714822914c3a95a9197e191465583c30de21b7c16c961716e60dd43f193d49d9706ec43789bf851a61c2437ccbf1d9606ec4df864519562dcc437953f313921be52281bb10de61d2765c1bb30ea291452092552ec221bc0dd8ac1148226fc7658dad2a5a385caa781a71aca0b846fc5255837661d4522925510df0f4c1ea886ea4ab31144df981108623a42765c1bb1d9626fcaef8df89d9726fc378878d1d224954765957b081632fcc088c449d9726fc0dd953f1c5a3a4437886df1d9549564df8e9103761bc436f8387197e38b45718ecb9aca0b7cb994ae3948a1bc43c695330816600a570c6450c8e0a3426886c290df290498946518dbe628a10ecd471bfe0ac46fd41bb843a1e343bf9255072228fc5218a410c8a32ac956865115c2569c4df98750ea22b040dd83bb28d621bc588976115c610ccc45826505020aac73d8e171cc254d40b985870a2a55a4755847f18ed21be0dd946b0f1a0eec10e877f24aa0e4452092ad0ca22b84ad389bf30ea06fc765843308d2622c1889533089b36bc6b681c11ba906ee10e878d0efe49541c892ad0ca2569c37886df03762c442268dfb1bfe3754a9982db1a8e0ac45b941bb9482569c10e878d0efe49541c8811724f22b040958cbf0c8a32ac3cd87050ca22b8420786f10dbe4ccc21982db017e02ac63b860b0ffe258443781ba889b08743c6877f24aa0e4452095a7022e49e41b292ad0ca22b844df83970dce1bc436f86470c964f5c16d8b73086652241fc809f0772113418e953185020972a44cdd91bba0ac46a153d7aa66025c6b681c91be94956520821d0ca22b84ad389bf0de21b7c5f08431086a0b6c76595752ada047ca984ecb8f1a191c32583bb28d60fe4227825d050237e2570c78d0c8a1dfc1c68cab315e32fa328c21d313219443bf878d071a55d4acf8be08ca36264956821d137e61d476582cb06724954212957517c254ec5708ac12a961e2c322877f195632fc382879b26fa257c71c865108fa164c71a84d7307149563c698751d9608749eb983108613b2e21989bf30ea1e34765925507f20ee413e928ca4ab1d946fc4ecba83a626408f987531123b2c19b821d2b4e1e343bf843530620e44bb092792912066c29f8cbf2ec219146558b11190e32845b98ac10f36138431486090bda4954c2752adb0ea191c32592ad313204340bd96a504fa097419995db086650740ed820cabb761d495696a50c8e192c13e825d06666264aed817b021a0874ad389bf0de21e343bf838d29b629040488cbf14a23a44732985d09ae3a1c3e78cbcad4b4ab4c4c817b0f1a0ee40f196d2a5eb0c6c23452adab4e61d43c6810f25ea4ab4ac083bca55b) (ReplayFast.packedGroup 6 0x52de25b94058c8a191c972525d808a015c0bc92f323ca3aaa732c3c30c8a191c7658e65073a371492e84b725e63aac972c76525c949761e18ecb1cca0e746e283991d2a497470493111b42388c1b5816f2b3209ac02892c7117e09241e8531181ea03e46bf8d5903da0c2404b80f101cd4bce25b9407097a62ac751525d87863b2c73283991d2a0e746e2810d2b013b2e3c6877f310e0e3c5fb4e659b4205bc1358e23041e0dac121888911720f2a447c36517ee388c1b58da1041e04341069575027a06fc6e28113073a05a4732888f0285092612487c91d96135c3e78ea493eb191c03d805b2b4e27d47658ea30cd63aaa90ad57f1d2943e6165833e8d230b44ae842498f9a3aaa00ac015078608fc09f946b073a09ac02883cb079e0924711959d041e0d9c1218e7f11122244450869101ea03e407e8d7f1ab2393c34bc09701851a463e486450c8e20d425b90f91d561a4434b8c26a1f3191432386bd1d961d441958e4e802b0e7445c88611112399400a8143038a3aa2124c39d04d60144322864b07960f3c1b28bf7047a557c72782ab1d5603f419388a5111a399412480030d2220da429d5912a7e36841b281a702da04c224acd7f01e601340df86470c96005470f8deb03d2077c6e28ea91c1204540b38da11cfa213c44684951c76098c17188529cfb025432386492c0e14742908b2f1d45125601d8883092a39f4734449590ca1e343c286470efe09ac1ce8247106e052425b8599092a3c1e94d8ea29cfb577c73f8945242e388c1b282b528913996135839d0485214e0df8d7f01e61ec442988a90c8e192c12f91f71b3e09947118e4f05620c9a70fce951c3b1b9c70ccea9103a34b640881ba95c7191c32582e305ea098c71d4a73992e087c5b34a3f81ea03f46bc454fa1da50146964411850261c21e2c6870d0a32d2108c757196906ee1e281bb147e084421b8a7308222e8457183c50a9e1b9c378878d06322c4421d8c45080a3c1c9794dc18dce1bc470c441194e62b8c108843703762e846e084109c33015402c83209b831b9c378864723ee2fdc18c4411878a2b8cad4854f042206ec37886450dbe191c32584110732386470f8e3321f2370270ccae31c320f142184411878a2b8cad48e19082210c47324e1994e62e8452089e894e7153c10884370de21e3421c8445162231145228a4114e52b8e2a78211086e1044378878d30622b8c21c8445162231145228a7394e61032571cba1078a084421b81bb0dce1bc43238ae323ee0c6470c88ae95c70f14108843703761b9c3788ae31c3a497418c4e1d878a386619992f295c70f140dd8ae3147f2fbc6cf8a3e95c710443c6877f07220e341e28211086e1b9c378831906420154ab68300878b153c1088437082206ec37386f10f1a1914325877f2ae63864622843915c660c45228a5917421f6c5f78f3306320c841c88e9102060f12571c64b2ae6191411e8ae30421386632595730c8a084421b9401047a2b8e3bf854f082206ec52c8dc10fb61a0c70e8e2d07322fbc70c43c58efe1f6c3ee818530b90c061808432842306ec60781bb14b208445d083c51cfa2b8c52292f30dbe0ccc0dd8d9f242a1dfc20887db0fba621c3c694b7030a0e4421a52f3882255f48f5c6450c8e1dfcc3d87da9b3f191c325827d04bd27a698880590dce1bc422a92f326210f160dd91eb1cfa1b9c37883c524ba0c6a1e2cae323d65b443c68411078a27a45f08d9f03765a94aed84670de21b9c88681ed2ab15b460dd91eb2d4a576c1e28e7d15c60fe45f0842516e628fc37386f10c8a192c5f78f3306365744a4456a59cfa1a0c51f53118f1a4c424f4d83113d1367e20881bb0f1a1dfc6cf8390a89704048c7525d97de28fa6cfc6f10dce44343c5878d0c8e192c32491f707120c6c18c846701be07b40f5944a947f104437386df0efe1f6c3b3957c878b0d9437886e723d6443473e8ae3082206ec32383c5147e0c6418e8de723ee55b46cf4a3f88aa10c21e2c3650de21b9c8f5910d1cfa2b8c20881bb0c8a191c325925d2aea556418d825f17de021c0458265243a377c6b68ddd1bf20f140268435041a623c6598cab055637543448a3f2ad15566ab68de706225562ab6c0450c96192404f8119006d49761b291eb1cfa2b8c0dd86e70de2191cab691f72abe0c6421883f924ba37e2ab6c3651cfa2b8c2088d9f2ada585e1fc8430abe31bfc3828d2aabb71b9c378831917de3a8292ec68324b956862e9815ea3d708445d04e7d9cfa55cc208878d0c8a1b7c325877f100656843ed87dd1e6647aaad0c1bb14b13a46c4996d09cfb192cab98645047a39f46e08e209cfb192cab98645047a2b8c73e83f91b82376273ecae32ae610b25f7c6470c960a0412f4ae395c62fbc73e4dc197c2626c6554bef882206ec3c6877f17de3704748838f2bb64f62748d5a117c12fbead084111cca06ec3c686450c8e192c3bf839d1c66097c8fb8281071a3a443ed8beeab4310440dd86470c960d94ad08e3304be47dc045959f243a378aad0c4111cca0d940dd86450c960e746e096172be2022c0bc823b2b41585e08f8de2abe30564aedc1e91bc52b8e57195a92ae62f845b9841d158156a65f08cbf08422b02571c211082206ec378878d0c8a1b7c323864b0efe0e341c78ba114b249747999573197e2b8c16e93f730f5)) (q (ReplayFast.packedGroup 6 0x2a2a383c7071241194613b95ec892b37ac08781870dce1252067cdeb0dce044406783fd1c12061c24ad7271c310ff66f581a70356356419ec2e11d4d033e4378eab1bd6006442b812b0f1a1914325877f019e35640218099288e17fc7118e7f07260db419e8e0902da04c4089811524f2015c6e2433d8dbe17fc3bf82e110160a240c3919b07c22a7c4be8650819f21bc7558111051237ac00c92f90efe23740678d7f012a02cc15592ad067a0ff47048187241e18ec0ef8ea50fb2370498987cb14690ff646e801925f2033c6bf809501660aac0888289115e388c19e82e310de3aac13984951116215c01e86e70de205b409881151b8a4bcc41b92c7109e219c3d88bc907fa0c82067c8dd092a21bc7558deb0032215c02a80cf013e388c13989391c1205b4a3d81310556044c08a92791b8a01fc74981e725e60564b9082e3072e4d9471d4939830e0774b6948dd892a04446f5801910ae1e2c03380f901e604c47048d7f022604540c381dd013e3714074815b0c7614bc2d84495822237ac24a80f901e638249908d7e892b04446f5801925f21b9c24a80b3012a35fc75488150376204474a888f8612576224ac3652a7e388c4378eab04e6222c01e82ab043e4ab43a8849502c6062c75294070f961a7a24ac3652a7e388c14482ab10de4ab43a8821f1d5609cc445803d0c8a466c3e491290c7638240b6869f13121252445c051111e4f5c71d4863820e1f8e0c397268f0b040490744b18c8a192c15582b128c6388a1fec1bf1cca3714b878dea819f015414480190c8a192c023953f0472511c1c183650556356473f81b328f605946f595ab1b890066431801927ae0ec41d683971b8a24e474a4019803238ec3f18dc502ca497401e805110c612c441980f1022a0ff417180f110c6237426984c709aa3a947518eab2b9e168433581bf019e127cc3c8d7e803338ec3f18dc502ca497401e805110c612c441980f110c61f8c2588dc51c76222c46e83fd09a6131c26a8ea51d463aac2d094a50cd6006424e43fd9c761f8c6e2816524ba00f40288863096220cc08a878d0f0a191c3bf8f071d4a558c94d8ea307fa573c1d181bf1d2a399472780fd23d53c1e71d87e31b8a059492e803d00a2218c2588833242a04540b28955028e0e8c74a8e651c9e03f470ec63b1c1112c66e286470c9212dc70e87d71d5612f475184af096214bc2cc8ea91afe073c4aa47d7851a1f5cc384e1d896e1e343c286470efe3a9425d95631e0d2fb60e78ea892732fb40e88ea88fc749140be8e1d1d2a4a4472781110fc635649888d7f03da0c24073802b02b11f8e4268e1d1d2a521c9488e4f0fc6020c088828902fa4914b7380571c76222c095878d0c8a192ca238e232406083c1338939048a6174755866b098e3a8a988c84d1c3a3a54a4392911c9e1f8c25b817d248a5b9c71d8051007a03cc3d881bf02be175c752817128791f8e088828902fa015c3f18091037e078c0f680431c1235fc6ac93110f614a4637386f1064652dc18d8105248a05f470e8e950de21b9c19194b7063607b40af8159005654a471d8269290e0144451803d252238240b6946b10654a460be92451c3a3a5437886e7064652dc18d81ed02b200ac074929102bd54a607880fd01d23824948c52f0c764a42a5bce1d1d2a52dc07880fb01fa03dc6ac8e091afe025c0f180e6a96f38ec13494871c3a3a540be924500a2228c01e94b72a5251ac419816d02e2382475281e32b4151ae3228647096e4bcca358eaaaa53387474a8e3b00a200f432286472a5220cc25b92f32bca3aaaa94c17d02da55fc70454b79c7609a4a438e1d1d2a4914451803d0dce52dc75592f313ea05b470481e3102a11aaa5bd8930ea20caaa43ce1d1d2a4914a9482e3296e11aaa35d5890655387621b8e1ca87b497441952458dce49141d78e199c323a52942c1e726e54976134826d1c9e21bc7555245872e218c6e28165022a051c90acea92393166432386490b3e168c75291c91d4539967328d7f02060c24aec8deaa3d7483c7044e65837e07047048c29830e5b4a5e4c2890c8e192c12f943d251a0ec418283971d2a37146bf81cd17d927d6028826d1065223e028804f1c760ec46e24495a80e12f408892851d4509266bf81bf092a1ec4a4381308487000c0868243072e0e746e2817b111e0832121c2490485223e0f181e11d2a2b8c6bf4243821a0f0c11f878d0efe090c1e6888f0fb661fc605488f9c460f0c3c6877f031206040bd87df1b420e44a35836b17910f36322864709aa4b92121c10d04d60f0c11f80510c8a192c0238283288e3b2c6ac81810076090c1e6888f248a12dc92e809128d627c2447c0f31afe01548f243cd87861dfc75587db0cd627d4c318ea2848704341e186470efe090c3ed91eb145a6172121c647195d000e13580510c8a192c7328c292ab2092490a95991c12060444783cd117222fc44482430006083c9638e23288e35640798d7f00aa5676ab68deaab33556490a8249185209ac02886450c960f3c45c88bf1112090c001820f258e388c07c94471ab148560b1817302d238246e2810d0dce3aa440a81bb102248529b2c0511c4656741079364aab339941cb839d0732371474a93d9296f07a46f54c299cca0f0c11f86450c8e1dfc124925d1b8a51ac1ce94b71d561f6c61486891855) (q (ReplayFast.packedGroup 6 0x192426684910a7218ec4c449f18c8a1924268849113571914323877f0a9618ec469c6bd26d61f7224fc6450c8e1924266952d019e12446a384f70076025407980b528ea210c41f81bf10960364171849f312a37f417492e51bfd127e42c88d3009a385c25e89ab1c1a160c6c994831b66127c700816f04f220da24fc49f07624f5a24fce17097a124ca8b8dfd093e0bd42cc94511c0d26ae25e888d009a1e2c3bf85bb2cc6164470095911bf609ccb358db3022e4f64b1983970762381cb0d8dfc93131e2c2d88249071e2b1a246c78b0c8a19243bf987d0921090e083918e80e301c46ea80711242000ca9684cd0c76191c12192410f16013406680490efe1644246807904ca47b408b8def1a8637b46d784bb007603cc4bec16b1273168441c448d8f161dfc2c886450c9212440878647048649040249301091a01346f78d431bda37c46d784bb007603cc0dc816b0b42378c1c283891bbe3764138883884871bbc37380cd0a6e191432484c5048524860678002891b1e2c3bf848d0b220604af5813c91bb2374662860919852376303860b19dd125687692ec819f191432484cd315901c603880cf0f161dfc24a88a78c76164224ad52d00050e3ea9c838f0b3a167c6e3438f9d5a168c6e5424982f6582a067c071000602dc6c9401980ae047c00c40b78c8a1924266952d0922383c28981b51a8d01c600180cf0b0e160c02686450c8e1924266849109ee144c12492411d723afc6b18e131d6200ec04a80f30372060425d8e8d243a577c1c48e771c5605dc138883700e2210c48395cd016e3974155854b0b8e3a448c642498c8a192426682438a721242067c0030b0e191432480cf1c1e133424885390c8a192426684910b063adc323924119d23abc290859d0dce1b7c3bf95830a9620546738ce3104206ea067c6030006160c3228649099a124429c854b0c7a33a4377878b0c0617e437386df0efe560c40a81bb25da1824067882119d5033e3738815037618b44108d008007090c70e86e7048620540dd8deb019e3a9c45386ef0f1617e475480031afe172419e8ea30a6e14845648623158d000e02a80032b3a3682121c495019f033c0018da10c8a191c324857f1d4a090c25b84c309763aac75184af0a821af49b5933e8487000c6d08deb0afe3a941fe8d7f04920b847548d5904860e3c73e884f261e16fa124c0030492368245fc78b00ae016c2da48a7800636840d881af1cfe3564aef95331cd2015c02c95a71b8a38ec1ce89f09117045c93c487b8dbe54aa42ad8ab0b19214e2d985b909a612ba24ac78b0efe16321fec0552ad90e3e2cc859d1d460cf63238649308d09260ba857f1d49090e0018da1008a07140e48dc51afe015cad540038006090c6ac82491c1237ac0d5833c8493387c12481df1bd5092631c8e1f00061bbc3c58ea7036e39fc6f583f90bf20682121c003036a3a9c0d380cf8c72382200cc64b0c92010cc1a401584fa0c1494640039bd60064734812b00060d941b58e231d96557c1fe4003803204ac3c6877f019e0e4400a80031c1239a40b786470c9609241218e3b12a6387a124ce231ab21bc436f8e4f05b60ac454440cf8006382400a8d59019e0064734885302de00f432286470c960924aaf823d247e3aac1558e3b28f601444198a9d0d122a6a124c0031c1200546ac80cf003239a40b7878d092a35fc1c781df03b60eec74a8ae304910e3e24a8d7f00321e34095877f071e3b2c0018e091cd212c46e28bed28620e6c43d8e948963043cc52449580321e34095877f071e3b2c02380031c1239a40b78055013e0774ad592791d52371408991c9026251cc42a81d110c23a5443d8146819f0064734816f01f603cc7278d7f0486077471d83052a0d0056095878b0efe229a001c0191cd205bc095800301fa03e407a8e4f1ab235fc76580430bfe0154ad5959f1d5237148e481c528e5000e00c8e6910a605bc322864b092a07f40678e9500060d941b583691c4639fc023823b005208f491f82d1010e0aac71d8d59096202cc049809524f235fc08f95d91b8a0b8c00a44b19086211c45484b090a71914323826504f209d47558e4f0eca01be26a86c080070064734816f092a07f40678e95037e191c325885310862294445806f12a638ec00182e32cbe35fc0e48ea880df0064095878d0efe0e447118e6902de393c45f806f2db23562037c03d056202cca3d89ab002201bc41948bf8f161bc436f877f05b6229e17085949117006409586450c963b2c727888b047a48fc155904b1c760c9c17182e926e635fa445c01902563b2c734816f007a1e34322864b0efe0e3c43d83cb10ba22fc0898009001e045496389411b8a4bcc6ac8eab01660aac799487b87f2011c37386f10c8e0e5c8fb8e3b073a371402b95ab0636118a429c0191cd205bc42c8136892b0064734816f025600f4322864710ee21e443d8857117a229c24a8e231d96393c13a84b106ca04c41e880090f921f3441b8eab096e48a2258c0191cd204ac7658e4f04ea05bc01e86450c8e192c324955f047a48fc11d8eab055638ec04795ed064e3a8c17484af0a5e35fa24ac87710ae596a1fec6e70dbe1dfc75587db0ece2b6a067c1cb1d510066095878b0efe16540678e4f092a382407e83fd1bd6006442b92f90de21b7c1708d59096202cc007885305b6) (ReplayFast.packedGroup 6 0x48ac6ec43238f161dfc00184cd0b2207fc1e7807101fa02f40ba86450c92124427b892100920c8c422884713260ee441f49939aca25e62a58ada908f1dfc3ef83db15a521163228649099a12443238053009a262c4c78d811b1a1a14920853b13250ee626183b91b1920fe01d8645106e3e2442182ab056258ac9158d72879f09dc13782751c5a564473d43b98c8a192400184cd092213dc038864713e2130c920851d15c23b0a191c07101fa0c8c0ff80bd02ea19143248003099a124427b89211c5e563c16f803b077239246ba84c32e990ee603889210c8a192400184cd092202f40ff82df0076563c1918e2f01fa05d427b83b91b1a130c4e443b98076191cb1582e9108620fc41b884b13e254f4a3842df8de21b9c191831b0c8a191c6b28d3d1a960ba45498a950d0a152c54b41ff80e202f43c5877f000613342c886450c92124449086e70de2191ca028a9b065a0ee418d81ff1a9634f46a782e912f20f3c2a5988083ff000c266940500e205d43228649092213dc16f8d792c564be443b81ff039239721dcc32d0f161dfc2c8878d0c8e015430683cf077a0ee42d895f2865b01644fa42df80e205d432286490006133424884f705be59646ba42df8de21b9c00184cd280a0c6c13482df05d22a4216fc3970c8a192400184cd092201c43c682df079e35ec1de957506ca4b1216fc54b2aa102f632286490006133424884f70f161dfc2c8892100e21b9c3788d5d17da210c423883f117a22a442582df280a39544228d85065a02f402c910d12f20ba4720432d81f22fbc72082e90f6206fc0e0832c908b1e2c3bf8be90b210cb69ec8dca817b000c26694051caa27d4720826900e224846ae80f90f161dfc2c880490f1a19143258397079e21141de832d2aea045c0bc8f33114e02f24facbef08220f3cc5942df8f161dfc00184cd0b221914324849109ee24846ae807101f22fb497c8ae300763af45e489f128a6390416f89f497db58ac5f642df9aba1bc436f86471b4a21141c2959105be3a1c71282b515192f264908d5d15c63af475680710c8a192400184cd092213dc3c5877f0b222f245f6cd8517d30ff46f74bc981f200ec323864b2c56210c41f884b1792097412f82e30f62071c0e08e99076e372a5e4c26504fe2114af64ae38c8a192400184cd092213dc03886472482183428e8d851d722b860e4947495a71b9c37886470c9609fc12e825f243e0eb40889388959737c40d58d909357191c6f78dd91b5e00fc139804f107216642d092391bd9222e02b888a879f1344322864726d662a4570432d8c8a191c71282b1065a39c4c3583cf0ea21f2435e432d8c8a191c9b5875106590876b2a832681b701c407a86470006558c91c89f11356559c067849f01b635946ae8d411ab635242d082731071036e00180cf093e01c407a86450c92133424884f700921b9c323864b012a58ac421883f106e212c1328fa1043a016412f82e3006e024406a811101b6070446783ad1b7d2a861fe8d429273191c00184cd2ac648e44f895670c8a192424884f70f161dfc2c880cf00e201243259591093e216402a810507fa00dc917809304ca0a2449c8a9b81fa03e46a74939935624e24f8d5351d5a130c75a49ab82ea059c6e5493990664be405a8d4290b3127cab38d8d1b0a35cc69e8d691b02130c0ba827301f224e2424c05300a238f2422c1750a9f05cc738449f807e00ec6a4421d84ca4a347d042119d7a56b475a40b99ba612f46e340b78c8e2fa42a783c50d262fc2038c07100061e2c3bf849f1ae20154266952d019e041442c80b7135602e470b80490dce1bc436f877f0b06550c70087db1d961f346ff8767042102e670b86e70c8a1b7c325877f047222bc1428dff0ece38043ed8757109102de42c8e17099a0414067878d0efe37ec4f885831b2602dc05c821d0c7e38043ed953b07221f3455040b98b06364c3228649092213dc6a380491536216c4228885017602e407d80111bfe52d431f8e009537364c02a86f10dbe191ca41965b1b663804c55817f2a86487ca8b8a8c93e354b43c5877f13552166a96878b0efe21644d5c59107fa3752453c3892abd216606784cd280a229c6a38dff01f61914324849109ee160c3eb8d931c0202dc0b780bb1086216409b83652abe54ea453c6450c960aac799821c90931f3465a449f8c76127a306c52f2481127e00189f1093d153e3238bf317d1127e89480030dce1e2c3228649099a1244aae85390a964c9c674881503761914323854f21da4bb475c8ec30f960f1469a4071800601c424f860d000621243c5952d0efe229a468c0952af1212600180cf0c8e147492080cd0092212402b8117153647b2424c0030b06191c28e92410f1616d43228649099a124437386df0efe0e3cac1854b1356628440a81bb21da2b4a306c6470a3a490470585211c25127e0388003093e2b2c32286491c16131424884f700b60124a9680cf1c1e351c709962b28ea073c0e98849037e37546d98e0711a2047cc2d83f90c1a380a565c0030c8a191c32484cd09222b8c29c854b13562b3456598a1078a3ad2571c6450c9213342488a9f8c8e262629c9240893f01c4001849f0f161dfca9688a7030226243228649099a124427b9475037e2a76087820c953709243c585830b612a260b298149313033c6a184930c8a)))) (q (q (ReplayFast.packedGroup 6 0x133c0c58049243e365c3358d3f00e215ecaa680931b32123427b86e70de2191c066962b05d20c6c42189d1111a0244a528285041e3652049c003017a160c2678049022250140498dad016a368c05b827904da366cb008d96816f01c40498003017a160c05b8d9b02e6248469f80f90076133ca028dad03fe014c25e89c8816f01c44908003017a160c0498d3f01f200ec267857b091a50146d6811103fe13dc024863f0b82359c02b804b00b658ac6c78da31086059ca4a4093800602f4267857b0b061234490940500e21e343bf809301f203d46b28d3d0c7e3b2c1c88d511a920dac2a585dd016d024e0ff809300e205b442040b5800602f42bd8583153e1232049c003017a15ec2c1848d1242191c1968323012626246ad4093865a0c8c16f807102da084400180bd099e15ec2c1848d280a07fc27b80492c5602d40498007001e568c1dc923b0172015cc559279023e37b205cc647017218346b443b980063624323860d1d610cb61088003017a133c2bd8583091a2484a0281ff09ee01c40248d652c5637e46c680552b563b0c91d8dd28647014c038816d007a000c05e857b0b061234490811103fe13dc2678049097a0b7c54488332b46215c0078137016a0d946a08bf700ae35242e0965b1aa10b7e00180bd12420444267804904f209cc13682df1aa258046a542df800602f4267857b0b061234a0281ff09ee01c4b15949f055622bc7d080151ae5084600180bd099e15ec2c1848d124250140ff84f700e2369c6af8ec1042205b407c8eaf00a612f416f962b016a527c6c3800f05560054ad188af1f410b7e00180bd0af6160c49080711abe03e46d3816d03fe2102108c003017a15ec4908d5f0b0612340ff84f7099e191c920860d315614746c38ebf1b9a073ca3a41ff800602f42bd858300e255340ff85ff0422369c0d88d9c8423000c05e857b00e206ac0d48e8a83ff000c05e857b0b062b2c03840bd800654b405e41558206223a06cd077016902f605e878b0efe164403880d9007603e40d781ad1d6e37c4745817507fa577c6c38e73009a055476084c30fa209e497b415580e202f40d7878b0efe000c26685911be20ff46c38095035a3a2caef8e7301f21914324849109ee501419688a71cae390c4678e2705d20ac4a0195cc81b302f43c5877f000613342c886450c92124449080710092191c3258d5d1abe05d40d88d431aaa0ff408c95df1a7a354402680f503fe501419688a702aa353c6a5849f119e01e404582e9006e4874049836504221f2497b83d1097622e46ad884b2482147406c42118c8a191c2a586bc83ff35446ae86450c8e1dfc6b287df09861f4413c92f70a9629c41e28a6682ab62ccc1c40bd8006133405e86450c8e1dfc4698003099a1914324854b0921036e25d8838817b19143248003099a12442a680db00e202f40ba86450c92000c266849109ee1e2c3bf85911242191c32581ff1536055412f93d704ca1f7c4c989390422558c91c89f12ace27d41fe883e842301c449086450c92000c2668491017a1dfc06d815527ae1f7c4c9864723ee127c325825f04ca022c13181ff153605d427b878b0b22012408b888b02b2024c06f80b5108a0ee20aac1ff0f161dfc00184cd0b2219143248491124205546a78aa105bd0556717807112422a6c06d80bd02ea19143248003099a124427b878b0efe164402486470c9600ec0aa9563247227c442488331f124be415580b52c56024c10892790272046411e948884231914325807900aa08e442c41ff81b602f449086450c8e367c191805700b622fc4c8898d130e36dc10885a10d1607fc6ad432381b6367c3c5877f000613342c886450c9212444908049108e07fc4c997bf0fbd07fe06d8d9f00e202f40ba86450c92000c266849109ee1e2c3bf85911242191c01d80f902aa558c91c89f1109220cc7c492f9055658ac457885907fa26ac6fc415580e203e40ba80030092045c0bc888b02b2024c0df957681b71e2c3bf8003099a164432286490922248403880490f1a191c32581ff0646036c2a683cf132603e40aa893912a609f4917809102f20eea49cc9791cc105560018049099a1914324849103fe265c06d8071017a05d44908647079e264c01d89390c1a21140aa83b98772293249cc071124219143248003099a124405e81ff0092036c1e789930076265c0ba89f11092262c41b884302a9036e0ff878b0efe164402b802700ee569c49c959101b505560ff839700e202f40ba86450c92000c266849109ee24840248647079e264c4c780b52472024cab1815524f1265e3c5877f0b22191432582651f4238bcac8823b3132015c088919e931f00ec05a962b002236346ba95c51b01211e3c586450c96211a4c5c1ff072e01c405e81750c8a192400184cd092213dc3c5877f0b222484024864b00aa04141e7899301f2262c423c2651f42467c11d43cf8efe263a191c1ff072e01c405e81750c8a192400184cd092213dc3c5877f0b222484024864701fa0f3c1918055020a18344f888471092262c4c9898f9aae1f7a4c5c3fd007620dc4148843016a024c00780111116376ca508dae908f07fc3238003064618344f8878b0efe13342c883fd079e01c407e80bd02ea1914324849109ee24840248847132627d4029898b131e265c3438eb493eb19147c482ab0562) (q (ReplayFast.packedGroup 6 0x81e26294ba83ff26ec02890530cea41fc0268f77060a41543ab8a3083df01347bb8105009a3ddc0289053137637440f7852f01d600bc01680a1014619dcba084ae83df01347bb805120a626ec6e88dcf061a0c141888313257e14cc82a90710df203a4ae5907f0eae1d9c4dd847509b2012c4ba8a4f03de07fc8ca968d04aa205c4fb803714ea10f45028201831e0d8cb5b41ff809a014402984a30e9a29bc53a8733252907be4ba84752b96012c89884ad049e0954a4888170122513cb7089f714ea062421e81f3031e281209bc4c7026314bc2aa40d9820a131c29795bd095d033ec00860c818715cc2c28790817b1e043079805102901c6038800281732f7c40f8bdc81270b2c21a407188fa1dfc05c4069800611f43c5877f0b25019e31c800308fa1e2c3bf863b0b19006603580f901ea01c400c8d3d079a00546b28d4b017a356c33580671a82350c00180bd1ab611b41fe8d3f1ac607142d188e512a9019e07c801900e20f346b280f51a7a00546a580bd1ab619ac03380552b5601a2033c0030c8a191c023806714c501a600c80f91a85019e3278d488033192c0388645288e03d40018647079a024c6c68d730c9e019c03480c300b2367c4a98397019e00646b640cf9afa36146c081fb00061e2c3228d690b6a168446b81c31ace2ca4a9981ee818703d404980691b0a019c6c0800300e20f346c6864b0c8a511c6b9864f0c8e1dfc6ba866b01861f6469140c3879a1f2c6c6406981ea024c0338d81000601c41e68d8d0c961914a238d730c9e010c078864709a601a46b480c31aea19ac53285c1313235ec1ce8c2680d3134c067800301ea024c0338d8108da01c41e68d8d0c961914a238d730c9e010c03580f10c8e015c0bf85c1012235ec13e8d750cd633cc03488d9090613dc2aa92bd11c636240dd862d093901a6107806b00d222444438917048e08941e3869a819f024c03386e70dde14da061c0591b3e1704c4c4067800601c41e680f5012636343258645288e35cc32780f100b60cf426380bb018603c407a80710126000c1e68d8d0c961914a238d730c9e0cf426380bb019e14542cc806700d601a423e878b0efe62ac6c285930b7e05e408b813d120a59d41b288870556089a067c05b000611f43c5877f10aa030e6c4804303f61e2c3228d690b6607142e098991af6367c6ba839d15ee07c429c9478817b14bc05d409381261dfc170800308fa0154a9980b98f16165205bc7c106a20fd2049c09700e2192c322944701e2024c05b92d101d60c246d780b90e9a38ac6968e208177191c3248b2e8173000c05c864f012e03c405b80eb00e24b4402a804324f200543c5878d0c8a191c3bf888b02a65d743a6833d037602f405d8dab1b2e030c6d140bb812e4b4407880eb0e9a06ec3c6877f0f165d74001864f00aa010c93c8113002a191432380bb06da1a5c7468e331d06030e670866b1a2502f6061959a8177019c098885b110a08946ed40b980e2025c07880b701d60c2496883cd1d421d346968ec2816f024c04b8071079a03c43738df50172374c05b881d1a5a3a8205cc64b00e21914a2380970126147429780f1002a000c37386f10f1a191c6ed8dd91b5e37b424d820f016e19ac471881d081a379c61e889103761104a5240b783da0c240734093812607146fa409380e2025c02a804324f2044c00a806700d603c400180b701d6147429780b91c8a38f423685a30126051205cc78b0f1a04fc094811300e2019c07880b92ad6050c1c7839d2c420a2473b85a31cd502e6035886711be000c6fa95f51bd902de32580710c8a511c04b8055008649e43c5878d027e04a400a806905c60c2405c88691122376c6ec80b72c4902e60898071002a015403380f12ad6050c2cc833d01720e8c1ce8e971cce573c144818325e23a6205cc1131c6e38f41cd95cf1c6239041449620816f192c3229447008601a407883a3073a3884733820f051221bc0c1824501223a84263866b1d2d02d6ba181428127219c46f849880e303f451f8a9b012e01c4a378e5680e303f454d8a3f00aa02dc03880b50086025c93c81130126397205bc1ab1b3254cc6ee40b5838a3972049c20110ea2184ab585990b460cf472840719b7600646ee400380e202dc0b6803d0126000c05e857b0b06123427b80cf1536553405d80b501b221dc43c80b91a9e19446ad40d980e2000c05e85830af6033caa68093153602dc0b68206817701c400180bd0b0615ec067954d01262a6c05b816d01b202ecafe8071000602f42c1857b2a9a024c54d80b702da123427b8857017204dc6a8836506d6557c6a440bb80e2000c05e85830af6033caa68093153602dc0b6848d09ee02ea06cc071000602f42c1857b019e55340498a9b016e05b424684f70fae02ee6b295fd01734be442b80d8816f000c05e8647016e172491c40b7800602f42c18da300e2024c00180bd0b06366407e857b091a13dc322864b019e553469f80b71b5a1f5c6cd8173040e21dc97c80bb05560ac47998d94816f000c05e85830af6123405c8d9b0a9a02da05cc4bd0126000c05e85831b3209dc0678d3f007601c42bd954d00a603f40b989c8816f024c00180bd0b0636640678d3f00e215ecaa684cf00921bc436f86470316487c6cb866b016e359c02a92f12a860a146ca82b1151902de00180bd0b06) (ReplayFast.packedGroup 6 0x3eb48a282f52249194640e87231cf1193627d863f945e031c4128a388bff1e742ff460d8c424f922ffc4152f8116fe1928a2e8b7301f404184fb0a2213dc2aa453389f628ba288c023249e290227ec0c71471126e063849b141513ee95e83fc89f34e1c51442f7842227044d6832505ed120e401872108590bde10889c1145227fc4f6829705ed115e10889c1144627744d6930b145d0d06108807d008e02041558325043e0d0488843fd80462902063c483018d0ee61209266818f115c063821100fe01f40408083077227544bb831f0d8e0ff4a8989c687fb084418f89d30d26008c4eb96cf139a010c303925b0c361c847a980b1134d0ee618f83b90c8232d437e872f004629e4b678a610fd22654a89925b2bae291c390840f09be5b2c4da43b980462604a898a412d9e020404180c7063e1b1c108807d143a282c51783450c0e1a4c92d861b22961c8419289ac86eb1fa4b5a41ff8e1207fa011c02314720dd418f8a2e86eb008c51c8823090628d216fc04700925cda15ec21100fa010c02380810e460a741a282da804761a4299802330ca0b7c02480452b6a1ecc71a83fd0f1e5aac5118a1d142e103c3cd83b88047207c2998211008a012428882df00460af44dc89a713aa107c3d295b507fa16e2011c7f50e2e008cc3242bd903e01fc03e80450092020404182bd1352279c3d295b507fa27844bd83b913c50af64d68739103e1f9c03f807d008a012404080830526107c15e8a690f4a56d41fe8a530772296a15ec41f0e16190410f82bd234e0dd49ea895f113213ec49e437589f213fc1ba86da857b107c385891b1246245449a889b12ba0af427e93d489f713ec15e45118f361e7428845b993960ee44e645b58e7a615a299cf4930d1144616f89e4893f08444e0449d86960b4a24dc71500450f1629d8a1086e7011c024871b0ccd08461e28483078a1e9402480452b6a126c108807f008e02041b985dd1c6a0ff430c878f1ffe480c2078a3930d2285c5058a1d1c8e0ee43cd8a2289370f142ee849d0422126c51c83c50f4a1f6451186af30d11276108849b14720f143d28049008a56d4982879b06e60ff430c8a1d1302285c50589dd08420ee224dc483078912362ac8f348907186c1b9446d8d4a1f6222bc0c714450f161088a35103e0f1451c43fd808a01242af860f0b290f3e2af8600878b0c7c51a8a2f104608421dcc62327b50cb6027934a86470a8ca0e835b25560964b3e91fa85bf011c02487af0e22199a169c6412631091e159910e84232904108874d1335084612387f5037e01fc03e8045003e0074024820d1302084471a92b5146a27fc0ce841b05a610cc98a8825145d0b4e0228043125508464c08247037e007c00e85570f1e157c2ae8a1d033e285c312860908ae17ac4ff891308364b64bd68210848f01140248a390f56186c92d85952baa0dcc4de92b50e421e3cb63842c844f1e54112c70b26ad08863c78594843b549c2f54211937a27b20ffc641126a224c88341fd895e16e20f7c04700921c6cbb386630f461b1209bc7b306a65cba063c7a90e31017602c80550dee1bac190404b80a201344dd90531eee07bc025821d1de6031c09b87150e3648ac02e904d20fe07f482a82b11366193c288907483fb040cbc7413780a2414c06381ef026e1c44915904d043a3bcc4dd84c70ec61d7ca5d905520fe41d4158864f136504de0268f77137604c60828136818f26ec26381ef0e2e1c8c0268f7713760414098405d8502132c33a86c0809701347bb804b1de603fc063404b80960aac0fe805d072e01347bb805120a60c1482a81ef001a0024030806500c60ac4826951524560d941c183890c9a197482e8fd720ea486442e88bb01622352063c04b055601347bb809723f1012e0fe81ef009a3ddc0258ef301fe025c16a81ff018d012e0fe805d072e01347bb805120a60c1482a82e303de002c003805f00c2018c19394df114a22f4441804b1fae069c823903702020774907905d243252d41b2904d05a65452025c9bb098e0144829805d049a0964129804d1eee012c02281050a5e024425784b30baa00bca2741fd80a2414c02e824d04b201347bb8311060a4154171800700c641a4bcb821103fa411c10e8ef329be06cc7eb90370232027c0ee819c843b01347bb95fb03ff07bc37286dd1ba2373ca4541fd80a2414c0268f77060a415410881ff03f908460f7804d1eee014482982ab055e0acc8268ef324561c6ca1441fd809a3ddc0289053060a4154171800700be01840318dd11b9e0c9c454887d29be07f4b0c8ef283ff07bc0268f77035a06c4779907b0a3257ea02ec04d1eee0144829830503de1b940ff91f70422017416b80ff012e4062059c21d0409017610881ef05aa3bcc390871d0e460aac059805120a607fc8fb904d009a3ddc182905505c60174003805f00c2019403189ef146260a4a6f8a25145628ec50687c5306e53bc93e421180a2414c0ff91f7209a01347bb830520aa26bc15895d11de502ce028905303fe47dc826804d1eee0c1482a82e303de1b8c005800700be018c6e88dcf0ea25a3c38a871328523bcc1588329136e2294451888325f208840598365084210d483441ff80a2414c0268f77060a41540f786e3137637446e7867520fe07fcb4787150e2248aca14904d1de60ac44d9864f20ea))) (q (ReplayFast.packedGroup 6 0x4a824e0c17d03c601fa4ddc26104c6023c01a84ae91e71f0c24b87330c4213842ac88f30a45007600e92f0937300744f449b7803a61724dac01d2ea926ce00e96c2935f0074c2d49ad803a5a8a4d5c01d29f9197e00e865e935300748cf49a7803a4f9a4cdc01d2fed0d7600e835c932f00748e94995803a5a824c9c01d2eb5264600e9760931f0074b70498d803a46f24c5c01d2d75256600e895893130074a7f4547803a151a4c3c01d2a05260600e931292f700749804979803a59422e0c01d0b8125de00e91e492eb0074aa04951803a4e724a6c01d273524e600e9282925300748e64923803a513a490c01d23e9246e00e9252922f007493f4915803a355a482c01d25d523ee00e895091cb007450348e3803a4a5a272c01d09c90d0e00e834291bf007493c48d9803a466246bc01d243d235600e920a806f007401b4091803a0242469c7f30fe20682467c62d164922fe39c85c2915f181455a48a98482223a453c2dd053e0a740ce48a38e7e5d8a44dc0a709e922563cd925e91231fbc3c8488fa4ce49ecbec488b84c24efc14087e0910f1e2c3c387812f7122162b58565096921f6ad888048d0b09242ae8684803700f400d475f8e5e1d7a326c64d298117fe1a685fe90ef188499543f58f7e0fd22e1c7bf0b8521be3f496668e2b1f1c38a485b8dd64c2242cc737306514ce21c97ba89df041429940a986aa02a2022c4ef00890c8e227832290ab099cb12484788b25b72422c72b27fd0e9e30783a68f6303cc3d848438f664ec2420c7b3274520fe3d994ca871b1ecc1c643938f660e4a419c55d2bcd012e027804a90530774a8347c58f6651fa3d4c183030a1f823cbc7eb2e311d7e38194d88e331f949e547158ab24b0a384c44b2f99005e0b580168db701049bd46c18f02535234dc7012c951a5e1c487968d1709d4aa3468583b652aa33fc3b126dd004e0e78165022a168c009958a81af035c211842116a102fe00e848f0ac60d0c27280bf0a3519ae2ac85a927e223d447d419b803a066c37584ed2ec9198e91980c28cbb15742e68394890304540b284808cab071c0e18f768ca34c9c26392e28c9b00743a191f70d4a0d3ca8a922b0f66197a31fc11f29da4dca1c8c7b3072115261a9940885fb1c542da80390c8e179c48f854905fa48943ae45f78d52195224cc01d2325007e00f8ae71a3a181c66c401f803e182c3028ad681af50fc54c401390a2237c06b8013093117ce08a95ce8b7f00ec07988288b7357e4a37858e8a6714bc07445118dc21d7227ec293064a253444a971289f7157471f44f98fe60d54a7c449f8112021c362449b8f721cb424b868d0cda24a42914457803a1f647ff828d272910be2af9821074a16421fec0e50e9e11549bb43c58c5a18cc59343958f4a16421b9c17304090d061eb87b306b64d341c8842524550bdeb23867e85cf136c396852285bf043c8c742bd85d60ba489942b99f523e941738fbc84231e9472941458e060a4c19282b881c700bc01981a481531ecc212838c81074ee40d2408182fa19c43d983e080ff0ebc1ca87b30ce101f60f4970e80930264b779478808f05ac0a24045854a038c0544043803a04448f285c10fb5008e38886af2cd1008600e80571b71007e56186091999007600e864d1469007600f808300460844982801d0a6629044e089ed06a210e401083c325ae13e2010c01d04222704041930513da008c5208533003e0114023838b081e4c7c46492d52d0213e200ec01d13fd007e00e89ff0106012400f93851445007e04180470092007c4ec8a22803f26b400f8a23146a1c4431f401f89fa10640419305003a1ecc02380491446199438886a305ee28ba00ec0231482020c10887b3008a011c8e384251d260d5403e801d0042114c04089c11302010c50e9525283603ac508899b003e034c16f404389fa020c0109305146a1e5410889c10f66011402391c7084a26b4149870d1302020420787e50c121ffc4af88992e26282c1b98a230c822094ba483c5145d007e041807d00fe1ecc0228047238e08340408211084a3a4c021801f003a0af2040c02108a6020c3d98045008e471c21282110101008604187b3008a011c8e3842504220d0401084590103206c4e085bf135900861a0807f003e0564041807d0f66011402391c7041a007410880e706aa5b1c040802104b6109402189c1135a26044f6899b064a28bc01c849b145202c41208ecd1e1207047764341810608443d98045008e471c2128e9300fe01f400e929f01ce083492789c11302266c50880d31f160b7e02280431d9e069c7ad42bd9e163fac6ff9081036a4e8c0cf85f321b107be77481c11d8d031e14984172e2617dc98f4083818e28e42dc8a0b057a26b410889c113ba107c15e80830d060b7c108807d010213ec1a283fd018e00840238533064a288c342821f1452442c3a29723103a10bc229825a810713ec517849f068216e44ee84fb018e02040418a3914160af44d6841f08ae07bc351882514690af6108807d010213ec1a280c7057a10c4b8e43418a2210dc108807d010213ec1a285b913ba031c02180470a6628e450586ff05be288c1a089ad057a1c8c16d89ff24a20d3430185fe8a2308444e08021010208441fe881704ba01f427d83450b72007428880eb0086011c299865d064a282c32889ac8cbb) (q (ReplayFast.packedGroup 6 0x10401d8ee09afb059c0b9905e9ab3014c6ac4beb9afa3f340b48fec95bb2b745f58ca69b2b35447e481cb038a41ca6b9cb9d087231026aacaeb064a2ba259dd039038a432a59ccf991aaa412246fc8df16761a3459c4d55839a43ca69ecd3d1ae5237e349960484431e0c11041298252237a56ec69315b91b1e043849f0d8e1d1434087af1aa9364e7c181c12061364681b8d8f83923d926c4c04f1b1135ce8438f7b039a40a211ec1c3038a42e20b6c16d1ae5085610a823d0c961e426c4c05300a241426c2c05904fa02426bfc55926b935f60b7816d02ca40f269ecd3d038e070c7b24d7b937a20649278d229af320fcbc44d7791c6475207ac0f51f1603cc7854d75838207147d54d7382e6059c7e74d7195f210f45884d6785060a241c84bc19f1640ec0e790da81eb03e407a8ece976f28f45d8c8211489242e6428cb11216327a577cba917622edc577890b178113463a88d6688df134423782070d4612ba6b6c6dd2a1535a65b783251739359eabe90ed104632ea6afc7492e8d35767ab8fd903823f2a6adc9bd278135660268f709aaf03dc07d8ec89aab469425684770b2925f6027897c9aa72da41928b969aa307240e0907e9a9f07240e08fd69a97047c0ae4d49942e2e826a1c71d0f4647126a0c787138305ec0c485b287031ecc1c087909177078c4e087f30fde119a13bc8bb1a8209dc134912a9a8322ec890826d227522ee135827904ea449245cc3af2f450db61b4836d22292206182827d04b5050e138839b2b8222e445d8861110256940a14d3fa79a00da4adc92b035a256a245c48b006d34f6817908703823e02007c2e9001d004e29080129a5b3dec81481cf211d304625d8c109a470794a194c118a423042572c4a915c90bee120862f092e0bea689c6bd09964904a854d018ab24d7c057465f8f46197a679cc43128e3032675c7b30c8e5322673c4e524e5338621491c2999b18f4661c187021e1262613c5590c4a17aa60dc299116b191438e86f88fa71eccbc146d9884a21c217dc0d30e764b3c17d88b50db21f4a00ec055003930460798012826b05a408a836902692fde5818b110c462c12511ca2327012fce289810b099a0604afc96752b26024401782332aad2fc602781c12a8d288e51193d897df05d49864bed82221d9426a855497d317544bb4bc9a96253ca53cd4c7235e611249bc7bf0c62476248cd64f126d01ce48c807294eb29d453c42198432097a5dfc0332aad2e9e84681c11f092d7e8538fe706d642522cbc08d027a165a5a9c24109f91ef63e087bd0f7e306a5a5c7a10c361774a6b4b49887211046084a7994f22d7a594cf03218e06d47f3450591d61412593c05905020242345c1730d152bde9f491e695cf1ce48d54215842a08f2571c72f0e5a1ca45d34ae1836606b47fa4adb8a8614f404842b58dc61b7497742af840e13ea123d13f048e0abc15a8f2c848f091c7904ad7950e18ac3198ac894c7188c3138ac6947328e478890e503663fc251cca63035228e2569c6410d3d2b2e2238a9095433cfc80a81a721d1011e2cf8046953f57acaf481a52a091a7e20b869e95375de43ec4a799696111c5a94a7594ea29e254bc041007e00ec78f4a95ab72096a549c6a324dd297eaf495eb034927ce81b81c11f0d273e4e789f30a66297a546c73710265f644f687c118351a7e14a870f06e9130632784c10d3d2a2618791a90df129e65ac8439169d29d6220843d169129c61a596ea94df12744864a698dca1022533c7b306aa109cb214a65a22e45341b5901094c7354c8084a61a92648ac51f4a5b8c364772529c0ef01da00b4043825a8fb71ecc1eb87da949f0a5c22083f0936b13c44da4a4d8f22163423e8002948f125c520d4cf121d28fe1a983d70721101e1b1818f080d28ee80a836b223128e67f881ad1dbd28d60d98f0c94631fa4b6d43238e920a8c2278259283a0c8cb64809f064128be143828d072128ae48e845b0dee238c129967c94530d3416948a18d425e720a8c25902a1165ebfc859080371cc43958bbe80230a6cb1f400d81ee229445088831096165c00880d4801700340058009000e069c00d94e0944b5774b114a238a9255d2023c16b0b8a35dc0234a1d943a20945cf4a1d93d2208c5d04a17ad7a2e1c21e8b8894231b8c375850d2bba5842506cc71064a2e3a0cdc2a3283a113c02e819a941719143d18790940f1ef450385691611281e3df87bd19191eee48789130f2f4b643cb45a98e3a59a205ac3530719003e13487bb109e0354007801101690a961d185a8854307cca2e81f082a31d1c34084a701ca116c19082a505420d7401b815128292816220942493ff137c30385e893ef0a0c1c6491f8d461e8c3ed40438f421a9448f974726361f64269818b008527d6355889e93e316d435284930fb216ec2d249ed8e6260fa4f4d80724b5279e13d973a93cb09443548e5e845b109411649e38fd2604a4f0c13d006208da4eec34308f5275e2e99108845b08d48d9829d0e3a5bb4b7e40bf845a02fc2c649d58d5e22da4e9c10b0aa927463059186939b02640ce49cb899a15524e4c60f085f1e942ee842f23bd141e38785069263082410580908093021402448ab926222aa1d0c5590c5a125c3de87e52fb2223cbbe896b0fee23e49e983a10b5122a622388a891db23b48d349c78e96) (ReplayFast.packedGroup 6 0x39f46e5933715b9049631d801309c6356409481252a261d2e219843105a20e42092d3b90249138e3a684591aa22faa094c63b1ab21d3400987ef03e20154ac6809702521d2c27182c32ba135b631d874d0026493cac681f1102a1b9c40c84591ab21fbc04c93b90f4a52126acc0132bf6004c31d810b28f207c26a8d5252b1933467118add0d8d332ea898b1394fe388a009c63b0ea217749c380131cfa544c99b8619270e398456e8ccb220636b47fb4aefa20a3e6429090fc94ff2f043ab86c79aa25c7a15cca7f16260ae4577882515e1004e92780128ae3399499c924c8027004c110c75102db176cab840138c76004c2ee875109a618d40b695d32782206492783b713d2155436382208ab72cec848416da49e05b2110cd751cc105b63a885dd0c6a134c31d80130b7615540828751270e127c0b68221270e34fc9c88e60844337047498daf0442355495a81a1272210ca110c221272202f46d38d83116e1bacb0b881c844306842ad8e2282db35d44d28d3e81eb367450e8d68802718d400995d50bba18ec6e08e608027493c31a801281131d349c393851c665dec40e80891ad9004ebb98def1bf615c431d938709921d340df85dd0b76088440c881508b2355c36e86ed0dd64cf474b87b30b2a200c2198dfd0aae4e1416d8383249239843a886bd04ee05b466880f51ab2365c57189651b5e1d5c6cd80131b6e551c7488e94802743d482490fd1fee004c7cc4def8c6a37ba6fecd671cd537be31d929f0ea201c440c857b0f6636e46dec1f10b03176c08285548af7120c3d584308ae318ec267857b0ae237bc2c08dfd27224de42138dbc9bfb5dcc6fd84cf244617749c387510aaa041403a8dcd093e2fac2198dfd116e36f22c0c5810af63a6440186dd103a11642414e998c7637bc2c0857b2ee637ec3a684832c2e2fac082977a9bdf16042bd84cf0c761d3494f84831d324de4248802f0066594c6f74e998bba4a7c26793870ea210cc2aa8105093e37bc45b803309213a5e40c881508b21b74c1d84308907120c2184e95986631b45c78c6b0c820a5cc378a309b731fbc0bf94b1297135d67ed87571b71355e0f59354978335d45e040f59aae03d26bacd751ed24152749c9651d265c240e28dde9d273a4c0e481c503563d52749d6ff036a5c02748c47f230517fe55f8a99152217fc5544dd19ba23982745c41708362dc2743ce611d072b746e54e7f84be26f412e436183260d8401b42fb888a0bea73ec4d70d8a0a1cb164e79836e395484242c38e460b0c37c496792ce0af40d78ed49aaf03f46ab4e71836a06dc77d42dd8e460b72735c43308620b14b09839092e31b744b8400f81ee003a734c2c72e71399e3d0880696272c4c3058b130c0e2cd2732c309249939865428abc9c5b378c8464d9396462c864128b20950b209455f4a7f94fe2a0c54088f315090b5606282d52bb9256e6c99088857b256c84642b9857a0ae471691409cbf5d442194e55835606c47ef4e5186fa4e2a6dfc8411b7d393e0ce8127236d391633a83bc9c83190438c4e35a08a07347ca4e1f9c3e39040d88e349c833c2c0dc90d89c3f44f486b81af1e4d38267048e1f1db206b48014e09a1ae3c2c0d98fea8d1b1a346924d519aa238247bc4e3fad3e4a0271ed0c1038a40ca70cc1691c31387e0d381a91e4d37be0f88e1f03e9378e6f18def215938ee0dc8ef49bc706c46f14b13963218245894601a2261802665cdb7204e069c7a9468d803e1824305868d199536be6d78e3b035e06ac76c4d959fd2069c7824b399b2a2ce2154c2a901d536ce6d98f609c773cac0d390069c6f5c148164d3f95722ad455888f31565101ea8684071a7d38d60d68f2a9c670fe42194e2f95160c945484e2d85ea448a713c0d7254538961928a8a9c47387458641298f1a1e2c0944dd5ab363752710c1172f9d387e0bf94b89c3b20945874e19873a003a705c303068935660278d589c1307147e44dfd908e26b46fe84311c070d5c1c84dfd908e26b41158430974f2e9c81a4dfb82fe352a4adc9671fc924ae4ad892b2ed63f626fccef9034e3f726f8caf908362c3a36dc1730db537be0d78efa9bdb37b4061471d8e3a542a6f6c37f1b7d37ae55e8a99078e2a8a6f3c3ad2df1378e0d68f009bbf3bc40d38fd4857b0af415c4ddd882610846214dafa1b236bc7f54ddb87120b6a10cc27d04313766012819c9ba32b746e7cdcf1ba23d040d88f529ba306b40d791749b9f3c5c87581b92205372e6e58dcf035206c48134dcfa2ea06ac80b4dcdab0a20fcb7c4dcba1d63fdc0db91029b8f1b8c9e44dc58dba5e7a6e0cdc71b82371476b81b91fe5371e6e381ad035206c47714dc7a1ce06ac0d78edc9b8b06dcb868f129b833c3cb868fee97d711640fb416d82da2faa6dccdb92121132626484b285830b049d74dbf830a4d4a46fcd2d11be42426dec0e3092136ee04c95e09b73259c8138db7835606bc7734db3834e06ac7694daf836a3c2a6d6c1b51e2d36966d28b6e85170a2cb624dab888636f26d3c55f264e5a7c7e94da596aa24945ad4cf58e5633d26d1c02d014255226d0d057229a0e8c8934d9f8dc65d126cecd9d064a2dba6cec32516aa2dac97e8b5a875331046578c0b173a10e41d44d9b9946322c63e88f3192d27764ee80369b3325cc6424d25a7ea5bd46924d97807a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4112553caad15ca2a9a630ccb518120f1c5ed4c319b663e52617ca59187230142548c9c97e32fc48474b49974a2d246244bf19fce069c78143178e860c5c3b34b7b96f642325e3cbc7038607047de4bc7a0de071c7ba4b7ba06a070c85b4b3b98020f1c5e84b399a7631944928c3096272dec630967b185d2bbe19c8434867734f44ce4337866a0cdc048433986720cec0484a9783ee0fe40f84a8587ba024253fcc3f08822e6a531c351069a2f1a468c2eb11a1080e016820294a30a5c1ba4a11b00e200a0fec67b03f90bfe17f830b0df11bf6b8486fd20f607047e249f3a34646d427980ea8d87285c3618d4893c3212c3d849dd9a5a27cc0e28d8e935f375c6fb81c91add1c7638e8dd69317047ca1645178a2e030a467c51d119d25c6b838f8e8a2f1e0c28b45098f9214221b0c18f06c1259e13e8e0a91770ebc45d400b81f2002a021c7130085193602c864c8b7f01342df43c58c4e0f124adc165294d099e3798a108447099c111463f83ce18fa10bc6b7042d06663878198800305ac00048f3851a4ae2238c64508e1237e01f982891bb1d0ca4c48a78e86523a38fc44f13151c766fb81cb1bd112066d484811c211bf60e281c91ee91a366d58c0e8b53502c33842c3abba0b0a2c2c1f72d9a047c01b4581957a208c56045718cea26ea2adceeb036a3f322a6cec9036a3d62290c52122f1146eb9a91130bf90b0e16191f88a2f1e243c68dec8a13208c52c44e989d2298c564862d15a113a656a8ad90c422b3a271ccfd09c6189c3118ce489c733b43168d02893f38846759574890306ac6f94331a18e423c0d78f02865f2ad43118ab2864f0cc41978090857b0af47f28e551fb10af615e8e790352423215ec2bd1fde395480942bd9cf242b2006c00d064d0ae6863908f03563f9a13bcde5036237ca119c3ff08cd088615e89671dea06d47ec4217846616a20f7c6fd0e062da20d2c02d042e40620b6d08d218e071481a4129820a4dca044c1af03dd004e927801281072944a2f4013802605b40d28089021218ec04181290ea24e1c2ee8481266e544ca368cd082530884044408389c6020c09441a5a7025dcc710416d802615fc2c18751011205b44b8881482531d34bbb4125823250b2044c1a5011217740098751270e39f4094812528da4e0466541a581121d4426989d28253022409282430025049604480130e9a5dccac68e210c76042c0f88beb0107026408c808328f103d66ec89ae8113004c04485dd270e1d4407a8e7d0c761534a899381024a4d0c5894125a66e544c9c3812481eb004c04493810afe16142ee93870b761d4431d812901ea4de4aea880327221b7440e90790b02237c56e8b3b11e504a626b849f0aa903d607a86dd002615fc371933d103a18ec04493810b0a160c2ee8185270e16ec2698129024a41e428441298ea2155404393870e3a19944f083890a2d03d631d801301124e042bf85850b0617749c385bb0ea213a49a384d30b0215540438075024a04644d7982f256a098473093872702049408c89af256a04a40d29079114e03d20d2cadd16720ae2094d3252679049656e855b1c45022609286dd103a1d34009857f0bba4e1c3a8812903be022473e871f266e1c8c7198e6101eb373c70f8d690d26354a044d7730e9a4e1c09286dd103a116409480130afe1b8c99e81df0992061490e86df0ae616142c185dd0b761d442698555093e373404493792baa1c8420780f5034a34fa07ac27701ea452a13bd37915b9069656e80f521ba06bc79740898dba20740f581df08b2145cbb9874d270e04640d2802d04c609dc71087510712022454b8571003e146c542457195ba440c8a591891f8e41f48c18d7d09722fc228dc01f11ba1a345778825035e36647a64129824a1b7440e8459002615fc2ee93870ea204a473e871f0e4618ec21985179cc2373c3ab8e1e8a132b746e78d3e8253004cbb98e210ea218ec6de4125802615fc2c18751270e17742c284e9268e200c284812908b2077c0928dd08253004c2bf85830ea25dcc710874d0c7604a40fb4509802615fcbb98e210e9a160c3a8863b025207c2274c4d72a161af2092c013270e13240924129820a160407584e90a3504962bf85851006160c3a88431086604e41c482db1b3e0a7c14d851b13ba01ec038c0750aa9004e31a812500261d346ad40138ea2004c038863b21f217742b89513270e39f499b8e8680e304940bf805700264e1c2dd87510ae2177473e84d30c76042c28985090a2e02449a3933d0a722064a5c802b00e24f04a2883b7051e48147418d3e80e304942ee8571103201c46dc87b30c7611642bd81288ae3004c3a884d3249e274a092c013024a14546b6448189ae4962092d24f0ea217749c38d6d1cfa13dc6ac801314fe354409284c90ae2144c24086c702124e1cb1b8e6915b912065d38d5d1a5a256c0d58e3d090236426b6ca7f249e088253fd24f09a6004c2ee8d51021635b409293870ea251b42aa8e7d14fd35b631a8d59a49e134c00985dd021604942dd87510aaa14246b68d592c6e33847114d6da70e54044794d5981320684b20819c91e72c045828b0911e62c0a6a8c013020e06241068125824a004c31d84e31ada3564bb9874d07c61ecc30c85390a2656342ca8dbb03e1049631d8d6d1ab2049400985150253544c7308751270e) (ReplayFast.packedGroup 6 0x207c67244d989b210bc41d44d9885e223c20d8d8309b2256452c8e6512ea32cc3b6c70b0836190c3b6958692eb4ee420d8c7712b3110451d488f990e221640f8c82885f183c2ee93b92d3e356c69d842f299a555a3b6c76d251120ee5d0860d903e2e7218cc3190c1a20ec9c38c93193e32c42cb8c849077310c6498cb70e9a4e1cbb98ae327721fac6588c85173e303463a8643052e090438084db107649ac933460d863218344428c370e9a4e1cbb98c8f08361bfc6448c8d18f22e4c60184e106a2561a442c885191e2094648460d86321834447874d2ee64e1c61e8bfd186a2e2474182411ad5223e44296988c1b0c6420d860d111e5dcc4ac8cb519021ee43ca8c0906a239ac64d4959aee61d3441293870dfe106c3f289750f8e25624bacc21182a165c615488f8632183444793870e9a32d43ca8cad19022e6c32193b9251231c2447c60d08364e1c44787c70e9a1bfc3f2882512b3320c5ce8caf052e10e49a2931e911f5dcc4128c0a8c1b1d3440c9773086e22144478c8118120d443068c9a911f004c37f8819086e4e1c20d89c5267e1a0c1e1888f12b23c742cb8927139e46b44158ccd0c061ffc3b694dd1729256660383510c1a3262447c41b18fe30042998b9086330c6464a831919260c645144597892e1ccc31084e1148239f218cc319197e165c18c8cb92afa1bfc67a87e5110a321c6598643092e328430486211cc6387cb27890e910b183c2ee93b923be34ec23dc20b13950d768b591670b3e418a117c22f2d4d0c664428cb70b2e22141ae84d08207094c18c810306410d766218cf506ba4bb474b8d99190a38d464f435d8fe232143168cb1092e0d74207841308f608245db8e8b17be1ecc4ba89d1260e5f64447896d047e23d4b4e82e712b231d24e8d3fb0cc64d3223dc47b21f606c40d6918721820b847a5435d996227441ae8c0c93a3125c316843d2fb225b44b4964f235a4982442c88521d90a961529266910b165c442882119021e942ee8c9b1cc6243c65692d530861f62442c82113a111ee25a91950966221423d49d18c1e360c9dc9195190218b46568c71092e27421aec7f13042183c2af85dd032a2934b4f8bc7072a354c1ae80770235165e2cb8c95192628a64108c8e8b2f28a465f85972af939966c186eb2e8e60843078d830abe06444ca825710b5165e4fe8c870b2e32843048e63105e25843d285dd112a1f643518caa945339945148e9989a232da514cc430b2e17743d2933f0fb21a8c3df8c9f1d2e32a405b8559121a0f5c5148bde9d2f321473e8c9e9ccb399474ac821187d3a0e61a8e631871165e74185969ccb43b4732841b0bba3a0c41093fb193630242ac86090c460d4421e821c9d2308d4c304e839b06157c3759747136939962cb8e8306a210f47328e879042326a741c597104230245ed8c9b1d060d3453f83f49d0717743d2968d232e4cfc0198477234a53da2cbc5dd0f4a60843078d83277206446ad8597242e374273ec6212df537be2ac86211bde5bea73cc7c70ab2182436a4e6b8ab2188436b96fa9cd302144e5459789e2157c30785971fa652fca84938e9ccb188c9f24e5588ea226a71ec33325d25fa4b4795fb23ee367a680c5590f72188424b92e11a02243c96a87cb1e39382e38d8e0a9c6b138452046d58f3a10843ff871912ae1b54b924e1f89c249940574e198f3a0892272c455131101764dc820108aa505ca86805d09c9382e24787af2d7d37f6b6f83c09bf713cc278805d006d26260cb95051311008e01186af226d37e630381a29bdf0d343cc86d78fd61b5a6f6c5592de5377e2418e669bb308fc9334dd18f4653426e7cdf921053736218892a9b9700d4388822f0df246c427a4dbf85465f1a6decfe9035242426ddc7f31b7d2b9e26f8ae6947736f4bec43579476454a115c43108660d5c115839092eb1e2c4ba4aa19b762a826ded1af149d36ee5708f1503523b925e3d33d0dde362a081c09f0206079c5e380ea9b734ee4a3c80c5013a0f3a6d4c78f1b5125d63c689752eb936de1a893e49b6703dc70c433d8dce0cf429b425184a2578a28cd1770f9a454a16ac51905aa032a28cc519058536be84381d1205136b695e933b292d36a64a8840c9837605c9524add95ba3294c158cb4949b1dfc3c6878b14991d861c383e885171d8414546b398360a64aa246b18d661ac40484d7d9afa423a6d3c58f099a4ef26cec6a52a61366e3ee87830779365e1a992269b2313bc017961c9b1f42e40e38f869afb08f481b8d75839640ba3eac7d50f21048609083b302c135b66a78f6283833efc83881c121e12f1e18283be81eb046407a46ab978e38d4bb744a18d5612849c64d5d8e5624da239c4732aad2d1608596752732522a3c4c78907752bee57d8b449ab7157c1ca497792ee1f826acc10b28f12d1660493cf16892bee604843d15f5354e3d994c895f7112457d447b899a131c23d4d518dca0c6a6a4c7a1281528a63f58a289a7f510ca228b509a7b0d4c1eb97b127f134ee3d2938e9a5b4e044b84a8587be2a1267ec0d7157e2dc420e8bde883310647458b5b0846310a20ccaa91516106455f4ced8d760f743f044c184e6130214dc29b006d334698e9340816f4c1c05b8c0c99971f046014c659f2e07348234aa7954e32d262fccb518be24946164ae5a012069c7964aad9bbe)) (q (ReplayFast.packedGroup 6 0x3a12037c66f0bba1e941fa806f0dae476c37986ef0dc61e9411546f38dde1bcc37187a50e9e5db236bc0e523b65fcc48e923901c611dc0f88e210b2501be2a0845b00dd197e22d80e52d9a07d432f81f687eb19bc3a781510dae21dc65f93072e8e2b6c99f83df17960fd46494877849e1ab433d422b8de61d3c29c80e52d8207c471094b12966238c45c808504565bc449546d7a3b6327a369c6d31a3919be29c866e8da7308c690466fa3b632fc6498b9f193e31d42208607117d0c66081924f06310fce6398ded19390c66081854110ee32e443b8c4510ee27f418c83f30205140654287dc87e71bfc8ed957d181e325465083510f8e156473c8be10a022e8429c8c772de6243c489882f0dae4b5496c88cb0f360fcc9e28b7319560a443698437116e3a44b3e86830cde32ca280d1db1942182437f82970e5e10e48f1850091cb4b74b7948778632040c4108e9523b630241a8843d19360fd464747938f6a3072337c23f0cdd1c163218a5086330c64876957c8cbf038c08f8a2a86330c64081406fa3b64cfc037854307b20f6c03d8a9e863308d418c8a4500dd14061ba842f8a7231da18cc821146601be3d285dd267e150c3ec83d9122a1ad403742358e8e5d1c99f89f50a8624520a8cd5f02a106563df87c31965040e18c92bd0632040c0ca8235197e10bc62144d9892e190c2ac92e110ee387c48780cd05224b546ec8320885f327c21780b7816e324a217cc9f08b6324c9768c850e6e1384b7d890f122623d496c985516e23a2c14a83f30eee1a7c1f6c54b18e908d6081823507da316c62a8c4f0c12398c487882f11d625844fe88950e0a31746318e470a9611f42808c4887db30e461b86090f7e1564311881f186a1cdc2708e632efa243c486882f086e23d447c896118821d0c2f3985516b610cc20c984f112a1e4c61d89f10a9619143888e47187a30ccbaf91a5092e616479d4235846a0fb426c8c9514b2182420d8c871cc620bc4b088cb112a2dcc2178caa89b30fb411a8c9508b6182420d8c8709c2398c310890f105e23d44b088cb112a136465e8b730f2a615436487fe89b31dcc21881eb2efe2da21f6c4d9046b106c1f686090cbe239463c82351805239620d86090c46068c4a78437087a243c41788f5119630045aa873709c2615232fc60908b6197c63c873709c2189c488890f105e23d4465985516c9197e304841b0e86188c40f894f121e20bc47a89611196225441d873709c261545b78b691362197a41dcc8316c631f4217c6af069d0fb60818c7b085e32241f6834d0f66203cbec8969235a25b496a8c052f7a17745b3846d069e610c64c43ed901e5f644b4882b235a106c3a1843114c60fb414886cf052a2f545b3983726fa4fdc6358603069a179c2ee8a4d2915203e21e8c04885f040c217834d0ee70f5c99f442f88b631ec218834d12763264321842f0edb152c635442f8e6e1d0c5108bd50cbe60dcb49895f20862d9a0cac1951886065418c8103197e10bc9768c930f7e321473e882f12de28145cf442fa5da34145dc87bf140a25a49438e96832b0c640818195085e25d462d8c55189e318c4fe87058f2a60642a58c4885eb499c17a93f0885f10bc382876d192917be3ba876f0eee1b5c2f7476d8c12106c64380af105e25844658895197a1ee43ca8def30322f84c0f8b728e0b10bc26cc103194110be20d842f0c121364313881f23e2293c5ce44d99076106c3df8623103e472c5d4442f82060d3640f8c9c832b0c640818195069a2e3462d8c55189e1cec304862109c2398c487882f11ea25844fe889518ba391c8d285b5232230f21a6c195186e06545c58103219e1efc61a8c390ab218242708e632efa243c96a8b891406285c0f58c3b0c821c1449e82ef24ce052c61e41eb8d5e27120cac103032a3254643841b194218243108e7d23e220bc4b088cb112a07ac4ed8b4f177a085c472910883d75e545b98cab069a27545f04195820607ac0ca8c791912189c665841b23962e4a0cac19509b210bc5ca44d98836182450b81a2885f18b43df841b239508d63138351087a4f0a0f5c1030f4a17749fd846d2212152c0f58c7919122e4c6348c8d09c21db20f5c1950c5a1efc20d81eb083608d42208b951702606211ac4db0c161c2c316841b23c61dccb268297172907ae8e58b8e832b106c3df8c7b28b22e42081c4d91886136465f84d91926136411a842f0206274498397d912d246b4983854b3042183c6c1855f275206545ab8e8b09522c4a0cac6ef0dee1b8c0ca87430fe20ccc88689ad128a07ac18d8213139e56ba081c54b3042183c0818d828f5330344548cb0846b136462184d9197e324c3d48c853042360c37186f7173e18b43df84db09ee28144ac896d081e104c745880f2dda2f7c11a8ca88f534ee463a414b93ca1a944c088e507b6052c10487a90319274660b8cfa807300e412788e508d9136626c842f188a25d640f8c4089b325d426c854b3042183c6c1842f020627446878925183d274660184a9192125d64e884d90a9660843078d83085e040c52c4945afd2095471e41038dee064422d8dfb0e86116c08182532d4e5fa41908945086659cc4ba49d1885e106c3078d830abe4ee4442862d1396182c40f9173146e273e4da84309397207c639497583ba370226cc4d9085e325440f8c909077) (q (ReplayFast.packedGroup 6 0x1bfcaf88b7919ae29dc05f414b81361b4c0a58c7917a619e42a58c688cf3189c2108e18829718242ac87bf0c46207c3798e632efa243c47a92d50dee02e45bf89df088e2f140a5867917b11bde731882f12c210dc2ac86090fd210842d3983727aa22541a4834b0a96283c6398b6118da2ffc10b883113011bce5e8862308421e749ed854b18cd1b4e04d8a290c121fa42ac87bf0d6e398cbbe882f086e2084876896117b62e6c51998370b4e111c638834918121b2e41882fc8d6f2084640469f8e1a491a33cc49705e9169e4b0879d26fa1b2c3bd45478e1a0e9e1d3984e854b125c15243a78ed2491a04dc42d01360e9c64f42fda67e0f642a3409b885a026c17e4527ae164ada04dc09b085a0e9c4108c7b069a322464d876d0c16136c3168a210e6e0d543d987f30bba4fec2368c05193222a45ca89b90546080422a96ad2d6e1d0c2078193091a257c44a8c970917372c2458e46891b125c47a92d50a4e5cb4933409b885a026c17ec3a71941026e2168821074e31ec1a68bd51912326c04d843708aa1144bec8b95180a25a4454882b193260dc17e8c6a8137152c316873717aa169c3f28c6b0e16136cc1b895f12ae23d48ce97d9091a30142238b9530aa10d404d8b6701623cfa246cc6b09b628844c893330cf210d4a86848c8cf323d4510985502962e5464c84972e620bcc293466d8c421fa439984d88bdf31e445f8b90817f1e942ee86192362123c05f45a7881e10844ef8bd50a03065c49c8986825f1cf437c812f0cf112363d28343281511ee3e08792863b1d2418e442d8322493c000406f85264a2a000c001188a000461b806f03220004ab9842d18662d6c0588e6f0c3630e4311860708f5120e6b09264818f208c62340018322493c037831f0002031c64a445b852a5c4c44992af23a247ba063c00100de06440639573085a32e45b98c770e0637b430384df0162495a000c06f063e01bc0c880c7000255cc216848308b510b6bff842d2385120e06386232ae6208c6388b6d0c36181c058847bacea3d4222dcc8f18d22d9439584138c0e0fce26f869f082e040a145c413173500060378191018e55cc0008cb519221cac2f2951318e60fcc5b784df0f7500060378191018e55cc2f281bf2c92116c30d925b2662575c2ee86b714b61b8c15a854327f6534c10494370a7a081caab8adb150a306cb0697f301c609943f08e2103ca0a2c50b90b3205e0a046c48efd216a427425d80fb0001116e2f286230d6e592430d925b2662575c2ee8a5b0dc64feca6982072aae5834bf980e303ca285c85c40c7818e476c18f8c9a882728745ce40c79cde031c64e88231941031ea89925b0e420ad437195d72662186c73785dd0d6e296c2a193fb29a614f41039557150a5834bf980e30fc20a2c0f29867213a203c53a8b49184a031c5dd419180de27a40c8806f063e30fc0378191186a104c23d951324b61c8462286271046116a15dc703064a0a4c15d447ba4b61b8c6c18c3888270c7c30d87ab0bba592435b93791cce534c360841288b7314c623848d16b9064603789e90321104e2c6847b0c790c669fd892f0b76169a117d5532fb1064603785010fda186c18f85ef08b606ec67c8d0b082614d418c8c5f16f232d436987b91a66190c24b87330322346c2708e7d0d3e243c4178cd725aa5ecc33694c31a55064630d8535063e5f846c18191045d104e18f845b1a1633e45fc86b7082632d43dc8def2722346a22dc31f0c361eac24185352a26496c3718d8319021cdc5b697df19362b4c638422f8dd61bdc22d822f2dae1bca35bc61b0f56377a2f7c06f0c361adc0dd84830a6a5ff418c925b0dc6360c643872d0bde1e5a18cc61b0f561fb4b2493790632399a3cbc72d1a3e343c5be84e10f7639f2379c45b2d4e37ea35bc06f0c361eac3f693910d6e14d4a8993312bae21ec4118319193a31cc5b784e31e6a156464843198bba0c6236bc82319211b4e8cb968d08ee33aa35bc06f0907186c3d584832bad08be22d822f1bf51ab64118c9c8cdf208c6414501aa261eac30d831f0a021ab49c8866f19711ab6207841722c62db2337ca7f0cde2ebc5d18df9176919be6408959191d1406a8985008bdf321c64a8ca10d5a138473e8535121e244c3cb8b728a03186c3d58501272219bc2f78cbd0d6e2eb45d98ba517761ee42ac86211bde3cd45c28535169d1ade422829718ee1c049988ca1195619041ba46ad992a32845f087b91bdd19be20788068bdf21142f7465f90462e722f7c8232ae64cc46538b6f18e62b4c64e45018c361eac3f6925b0bba4de46ef8e670dbe0c66a6986c10b220dfcb3841038ed217ba037c319188601bc3a68319020601bc9d591db0a72324c5cf8c9f18ea37b496e8cf289431d3cba3874f094221dc498437390ea0dca1fac353072109466928d3880df040c18c806e83ef07dc6a581f484971ecc280422b8d5a092caf141f9932e236205bc6ad04a101be8ed866f01ca1d3c03780b708b6054432f820b041214f431c863b03f21bdc18e8d852cf907e607291db2fe62474115923901c61ecc2c7957503f102de59c80b70da501be33785390bba1e941fa806f0416082431c822b0dc613ac51e86390a7a1e942ee8adb08ae1634aab86b72b6e1f82115d7f325be2472037c66f07ea1d3c07291db0a7a29ec0378057004e) (ReplayFast.packedGroup 6 0x324c22a89b90bca1fcc0978607006a10d402e8c74806b180c2a597e9069e0ccc974968f14960a0406f95fb09ea5c2c6cf8981006a11e43e285df0b1904be3df855908aa0a8c4dc87e90bca32142708737015e243c48688f530aa10d4ba8935900ba064c1a4812f19520b4c5ef412f8e2211c427a92b6817f008c649802301361794976842d0072115415187e90ab21efc0978607017e10d4ba893592a1a0d2464284e118ea17c44868bdf05a6382c1738d28825f1efc04d855900461794976842d0072115415187e903323214057890d086a5d445ef8e9926b20d24169812f18ea32dc173c783176e0d842448ca8825f2f7c057890f11ea24343df85590fd204ba15dccd51046336212bc497123106663df85590bca4bb410089b90fd21fcc64284e10e6e02bc487890d17be3a6447a8a3d025e31d40a2874911b6339c12a885a828b25cc291412f996e0b9c2498973232e0bdc606849d195100e6011809b085a00e465f82570332095c64997d10bca4bb42ac87bf025e051212bc5e525da095c6498b9f0c0e15643df8c8505765f4463a8cb716e20a4c74c84e10f7e1fa42ee93fb02961ea49a0933512da5e4c65442bb89c24e7c21b8cd084af17949768c930ab21efc64280af2efa243447c84370f7e052c18c8e98825f4e7c21b85c28073008c65f80231926008c04d8039025e066630383ec825f00e43df809b0ab2008c2f292ed085a04bc0a2cc85015e5df44878b9f25aa23d427087e9147a2dc40a581452d66279465497a12e222602097cc85173e02bc48792d511ea1efc2ac977d105e138438b829d2fa2179497687e90fe628f40a5899126665ae40c781450e7a488442d825719ce31d409786a1195220f41798524828b32c44b982f48073026c01197d10bca4bb401c80bf190a1384951833f196e15643f48145121e17c205fc5e525da321474c8cb70c0e15643f48bdf176e31d439180bf19525bec3df890d105e0b4c4b7834906965f6460684370d9500e604d80232fa21fa401c819909c202bc48782ada5460cfc65b8145886a22645cf8cfd16e20aec0a28e4d055906660118c848073026c01197d10bca4bb42168c8500723a620a5cb9f088e303201cc0af121e13843df85592efa1fa421b8a3d173e32dc2238c0d06b620c401c80d785fa31d201cc93311ea23ac34d87010a4a11f417582f30eb25e4c3418d431951008e04d842d0296035c0118c9506aa5adc0c996ad081e11549cf87b3137218242f28c871cc6243c41788eb12c222540cc874300722dcc386984f0cda1e546978d370e222284c06852680731d0c22a89b90bca0e9c5b48a6d0e1a00e43368d26874f1c4472392b70a965c2a0ccd57d2d5a103c304889508aa4e7c3048b73195632e493b8c770bba17ba011c42d2d5a103c304819918f2207c4888a29192220bc4b088950bba008c6454199885a0d54b5b81932d5a103c22a939f04020a8c4dc86090bca1fcc2ac87bf0c46207c4a7890f121a20bc475889911f2258444a848b09c21cdc2d38743091a0e9c5b78ca7195e06642a58c72874f1ecc4f88ca3145a1c443578e47074e4ada2d3c42d0c125ab4207894f105e258444a890f11d620848768ca50bba169c2f7c6192979169e2168455273e2db463880b12e7d122e50a8c830d6e31f43a1848a874f2634b8540d7885a052c22a809b01ae0e9c21a8c9526b20d2443886090fd215642f78e63105e2f844b085a727aa1f1c5ac45ef8ab218245f18b7518321c342a3c7c70da90e9e216809b0296035c64a8455137218242f287f3190e13843108e63121e20bc47a8961074e55f43a1854b30aa0d3c19992e92d1e1b2439980df2bf613d49be8bf51b3e00d4350950e874f398c4178961121e23d431084e10c120e9cc2a834f0d921ccc352937d17e90e9e731882f12c21824152cbe126fa1bfc65c40d7885a052c22a82a3013618241529751086a035c9ac83a7122220844178961112a17bc9ea89b116d2151c5b645ef88aa4d644ef8bd717b6151e2388360874f31e431186b700ba2f4470c8c66854b10b422a82a509c21cdc31383a717a628a42a5985518d223c44159836874f189c39b84e108aa1824731890f105e208447a896130aa43b45198bdb084260dc9be889518e21bec05f8ca4854b31e41558623103e1adc2a5883b17a2319c3cd842127b5052e04d842d02960a942a38c951742321c731882f12c218841d38b728a8f10b4643939f045a5bf422881df192a29640dd8cab1082151c4b18c768a8f398c41789610c12225448788eb0c425cfc57081ad0aee4402152c609054a31e4313854717262d942f783a789c218243f4870d309e0e9c3b5890f25c117be31384e10fd2257c4ab92af0bd21dd434f8b648a8f0a749cf842524c610dc488882f12de332c9a042a58c121fa42ac87bf0c46207c41085ef09c2398cbbe890f121a20bc21b88f912c24e7c1528b9d0a8e2dba152d2d5086e1efc3d983190cf22e6c5c389f1054a2e6233cc4470a8e2d522f7c6230ab218243f48b91110a1adc39c85ef16c6108c38682930cf2613c44a876918fa5314633986f265d19e639c87bf12ba255c47c919d102610dc2238319180117be9cf84370bdd052e04d814b0cf232545f08c870f3a1084c0c98248cf3026c0a58c9517c21824210879d190e398cc0c882f12c24f549be957d0df6)))) (q (q (ReplayFast.packedGroup 6 0x2e6c5c98b8f0e0602c4311855903df181c8ff41518fd20cfc05f801b03de137c0a88c8f195a2db43118559042b190c149870f047d07be3de8bff16c231a46378217141a09041498623240105461408b552662095205bc0b7172902fe3f48cb317c231dc5b98cb90c86107411540b797aa328464d8b67180a3264635841d088e2d4a021c4292bad00a618f804300e600a429c9675016e054405f818f831e2e8432f8b9a831f1fa419f81ef0e72063c6478b6d18e2188c2ac829309be02c4387848313fd063e4118b6f050231ca05fc219194102de0fb80b7173614245ce40b7867e0f8c52c9675016e02fc6308c8f16da31c431180b11e6d02fe52c80bf0a122dba05bcc9b0a123272014c7470c8e1fcc214829d0e4250e467091e90df2063c0c996ed005248fc27580b683df1fa45f08c7716e632e4aa5841d046902fe1f18281064a2ffc5e78c6918e60f1c3119138816f00dcaf1868104525ac2039c613032e5cd2021c7470fe61e84b2494fb00862a4c05f96752e8e0664039845106b620c405b8ada80e707bc5d08b4d16fe2e6c5c98b95170e2e5c3f387c10e0601ca0f7c33f042a1fa40f78cb917b62db46388ae7194907be397824d03de2d541408bfe83df07bc3f487c104aa0a045e78c6918da01ce1a5841d0ab219043cf807285030c943f480b11a9a3cb41158623083a2f4a12ac7c10fd22d445b28b6116d20d2c31185590c821e7c9ba89fe849b1fa45f08c7716e622746554215867e2f546508c9b16ce30146358c97069629ccbe587e70f82619c05886410f3e3c6444b93170aae085210bcc77088e2ffa0ccc613032e17ea011c0a90046035e4e3842c8153008c21680d7033202a42a08216847f49944ff4217842e3a620fcd26d02970cfc1fe824d2cad02a6011854103323a64216802301ae066405481f7067e4a8c12a814b085a008c06b8199015207dc12a81f9086e1ef49518c93147a32dc6068cb1173e2dc412082932402188c64f97590a0231d420784fc83f302a40fb92a3067e07e40a5c9891926052c64f8623228507e605481f7173e07dc951833f0e7210dc32388410e8e5d1c6498cb716e21efc381829303f2327c31188131cb625b44f1831883f32dc465b843706aa1fcc0cb84ed2eb215ac28089ab18ea59d42078f430df213f40fc8725047e5b8a12ac199197d08d60588d4d045702c426f875e81534e7c11696fd015210dc22a8197193e32fc00d87bd192608ac3119694845732dc6068ca919625a045cf419981ae008c21681990456150410b90ec845710b401180d703320bdc10bc45106aa20c4a4988c30fb60a0456d41998046066417e821684331ab464d421794b2066606b802303321504011842d042e008c10c821b90422e6a10cc739043220845148c090f7e188c223881312d24a1c99482e68433208412a419981ae008c2a0842d042e06643f28cb917422dcc37f872f08460a4c8ed8ca10c120864449889912be1ffc3b489350a7255ea10cd7c9085d0666216822d2dfa02a40cb8c95194232e45d085590332249c943821a83ef1154072926d03ee0ff2054d39f08aa02a210bc45501ca49b41fe939f03ef1afc13e834703ed06666078cb32d0232aa054c7472e8e5bf40c7819301521a04b4e8198815310943a3974706aa530487080a904560f7c56d412f9542204451c40d7825e008c06b85411d31035e097802301ae150465b40d7885a008c0978cbf043211441ad8831046a262446182cd1926327c5cf85590c46035c45f85eb121e085c3658c74842f4b546588643173e342439587510fce1c0426f89e3055a0bbc10b927d1951035e64f860701ad08662168023025e32fc39587e719262f7c60687bf06c232c41d3845524da0ff429c8989043208fc8fb8c75193e4d6426f86070ab2188c21a85e9121e243496a849d0f4a36d41a78ca8874f32c40a591db193e156431189ed12d24a1c4ff831886c32f7c60687bf0fce1d1c05f814b23b6327c2ac8623102625ac47c849d19521e8c351928e842f085c56d42cd88a20d6cbab818f132249b43a78871145610d427582cd24410d3e34194a2863314e463a412f804604bc17b82fd8a8243b217bc5412af90bd65ea8c05078e3272169c7bf08f504be011812f0a820b4c4108a2917b6188c210879d27b60b9e29c8c7085a720842a08255a3b6326a05fc7472e8e02fa097c0230a822f840978cb8832b612cc1b412f885a008c09781950c121bfc9be8c9512ae1564957821bade610ba0cac1950a8232e20cac6ff17622f846598c9519420654321819709da519c4c985fd0aae303c30187188333129c01b412f804615043a38be10332182411a812f1a1630b42ac87c7043657c47208d2a825f18243f286ff192a4df42ac895d025e086e3d186a3123e5b9413f8e6c8333476c650412f981e1f1c09740bf8402115407283fd0942095405f81f4828b10845f0412f97c2127465540bf832616142538d7681374a7c2164023885a4a7c011403988462d9a01acc9b104a3272011c023197e008c6498039085a026c0118035017e11549cf85e525da15641f68f3516e102fe64983552d6e064c22a939f0f66179497682a3137215643df8c8509c21cdc2f8890f121a23d447c8e99196e2edc0a28749251e1a8cb6b884104360d0a02ed33704a100d6011809b0bca4bb42168039017e) (ReplayFast.packedGroup 6 0x4fcc17b41938036164c0a981e31032076c0c7843102ae42bc0c990a882a7006c2c9814d00ae01cc0a9828f8ba625da0a9c01b00e6164caba843102a6205495e881903d224ac15e81090aba172430c852d0b61054e00d80730b26054caba843102ae0a3c0f4834b06cf2a840c98a3886970424b95968928f10a3e00d80730b2655d42188465029a015c49582bd05031864b748551067109563e785c480e7006c7fc801b0b2655d4140807303b60a3c21881e304aa5d5a147c0730416006c0df859302ae55d40ed81e103c62064281828108ca13442758489215214240fa8408850318e403941f5853a4e62097ccbb17be0f1c606407380363fe40398431253e11940398435003610c42b4812f2c2e0a742c981972d2e1c5c16d854b0a82123494f840f0b92266c14381f50afe29620faca5906960bd405c918d0502386465d419390222962097c01b1ff201cc218929f08ca04bc00d8073086210d4246829d0ad24a7c38b854103ea064c5f88dcf05b60d2c94e97d5050e266a0fac01b023a0d9c15c41938b1a07d422a8717029a015c2b4863528de154c2a5899b005a157423d828e825f006c0398431091a4a7c54b81f308ca115400d8569253e16142a08bf11b9e0d2c2a989f280e7006c7fc812f253e119400d812f0ad24a7c23c8193032e149c00d85c90b7215040394527891a006a23cc01b025e1284246892b0b1a07c42e486192cea51a42a0899b0e2e102c2fb8526825f006c7fc812e85df1aec4cd412f825e0bbc40c846485df006c17781e925650bbe097818f00361234851969908ca1d34927977310325e341b7824d05de0bd421b8297213637841f8875510de2322232d57d21da3a62097c5932aea11942ca859308ca07a400d92bd02ae2964aba8153025e183cb95446580364af42c981572aea05340c7892b1baa428c2c681f508ca16743f888a708f1167695e90af0a820d2a2cac54b1ab237022c9d2b3003516362a595fa8b0b4954afd4503831e50ec67e42f98a063684830839d22590bde17b82f911aa1f822bfc2ad10221dc22b5c55d098e16c2247c48f0f5e164a293c7830aba5f9491843198632422a291cd952121142e0d38f4e88f7142c12d428f8e2e0b44a37828f005e1d6c358955708f5142e2fb8262852315741484509942e2962281cda107360e6482744eb891613aa280c55d0b2913f6285970a89d713ac80d44f5a04a06cc7a844eba2a244f47dc8f3d09b309d446844cf874e4ed2253c1af03563b12252c10b1449128600d82bd091b55d4959448b9ce23f7a244d2e927324b9a059c0fd016501ce1f18aa1069601ca179c7b50f82302a039c0731db60bca0d4cfdd0352420a156c2ad201d0bce17990de890742bc1a590a288f701a42c9877d2bb911e6a7197f488e33c8c7fe81a721a510be6b48cb4880f39143ef43fdaa0a101c20484a52cb90fb62db805b12450e9e3c085b286df2e1cb4d8b9c86db2ca41a58369a14a3be40da8fdc86cf02dc1a5c34b05e90d860ab814d07c10d3e7168de31c7642121a5c24d0c4e2962192c7d112050c667f181a71dfd0bf661a8c83124a3002177c3e318c22f6c85182ef1fb90bde2ec85d701210bce51a8fec85df06a41b4908285cf0db47fd83672019069610981a482a305445b942e5a2a2437c0d5900a85a736f485842cd8aba5f942d842ada1c6069c79b4291aaea15fc2d9428198e60f1c5ff42558b924ac2126cb3b190508fe2af8590846b45bc2d09068845706049a9401b8046026c00d95d684535a3c5bf405d8d06017210cd51318e5085ea218d3f179907e6228898883df1cbc5284199922a252452e8090831f37745e6841b17bd052e2ce85a320c905163d186b51a86133c3ef40cb828a32fa064c4770969010e3a184d88037008c18f8023031e006c21681990086052c05687ab2a26032c10c81ef03f24ccc06481f70452181c95d41f9a6f2085c0fc8607045331c410ac82318e507e616993790fce08ac0fc8bdb191e5f7c1148c0883f33cd42ac86d68197008c216925b0df6544c43d93790332103c5a585dd08fa1b041ca8d49019607e410a8217047e181c11a8e69243908fe3f38bcf18d231b45ff87bf0ab219043cf8a71234d08d610f822b8fce2f3c6348c6d17fe1efc114c55914de02ba10fc0b11e01085e12a8b54842b1f9c63c8bd118ce2d8c63e8c010f7e1564303821f093a0dba0fccc7b16ce2f546358c970162136c476850283ef2dbc4118b6c83df19bc640418f8c36008a0a8cb55088e2d320a5cc87192a2dcc65086210ab2544c79a8c768197032417880ca815b02b4313862318f102fe840909f035e3bda05bd083214a06ac7ee40adafb631ea00dc023085a02b4011801b085901ce798951b21bd00a611083f91189006e18f8073008614e405b84512666032400d81f9067e063c0a8401b8052010c29c80b7266603241ad899108a201cc3f98d491062155c08d814b24da054400d8ba1169a2e6c5c98b8f0e0602c431181ee80371fa422880bf0036085c26f81f7191e32b45b686230429085e5b08c69141a188c8028f2d036a186c8a441f7837e281c3f484df05021c045b58b650c86188c4ff890f105e24f44b7829110265ae417282f315ca3eac0ee90da82a3328464d8b6718d6619c0588f2d10223ca205bc029008614e403981f72cea02dc0a88ba1169a)) (q (ReplayFast.packedGroup 6 0x8f66be8daf047a35d2226d5fb0b0a25c2208c411089a072c0e98f7a889b363c84744118822421c0e48f808823363c87841bbabf606ec4ee43ed94fa110c55443cd800657fc233438f94fa1124551433d8c6618c4563426d8f061f72128c449170d06ee0af956f02c105d62ca8ac0828731d44108c7080e701cc7fc406982ce01a207dc4d30ad502ee2cc88ce815b027427e40839b464d82034c1c30285019e310866a80bb1f0cb0740418f02115a010c4bb12f900662b6871e802b110c53c400380ce000c01080150c8a191c29640158dce016c37780550a6e1e2caf380210a06015c6e98d8d1d6a4bec7614003802a21ec00a80210dce1bbc3c586df0c8e192c07d85f9102a06ec02081750006385c70980691022152c2a087671c0e02ec04189532a2e38043e68d3519a6181468a400382ea010437380fb102a06ec377878b002a17e400186450dbe19243bf805d0a9615043b380bb010617247e985df1302099400c84ff015a09b202ec2510a721b9c40a81bb0042191c2e4833d21da017219ec6e7102a06ec377878b002a17e401084951d850946373881503761bbc26980030b920e3c27f825113a657ec19e42518042191432382511ac90e3e01082ba82eb1b9c07d881503761bbc3c580150bf2008432286470d7a15041c78e130b9205d21c7c0210c8e191435e80fb0a8202ecc3882650dce152c3eb8041102a06ec377878b002a17e400186490efe17247e9801909fe05d4136cd632a6637d200cc6e7102a06ec377878b002a17e4010801902eb4bb440f84e2803300640018eb10db639da020c6e701f620540dd80150006010436f86470c96383c75f8175003220443a885411d3602ec757805309720e3c76087670106254c7398e4304da05cc3e6923c871f000c00a80bb1d5e12e402987511c1e0064010804123761f5cc3884111cae39cc132828702e61a2cab49351037e3e8ca36859c82eb008432386450d7a00541288ec081f718f400ac61b0042005402d80570dce1e2caf38635071e205452a85eb14ad020e08884d30b8101a601086450c8e094470b401581060f3431a811100d218e43738815002a17bc2a897bf15be1b7c2a08ce90efe201430180210c1e138c2eb8e131d1a06b40548df5024a358a00ac61b01060f3431a802100d2168456f863902ea621c3738815000601042dc87510a8202ec67480150c1e138c7098ec31c56006426040838dce20540dd863500421e2c378878d0dbe1dfc03485fb0aa21d9c2a08509307233a414380fb100a153c16c838d2eba102c05680831d1903ee30d86f10dbe1b9c2fd876700421544c1c8287089a0b6c31c80fb0c6a150405d83ed08222124132850902ea33a43a88815037610d41b2858d0c1e02b475c87cf1ced113631a86df0bf6150405d83ed00421b9c3b3841110921544c1c8265011618e4284817519d2152c40a81bb00060104170946f2bf6183c015844d015a384caa38e5c8bf71b9c40a85fa80d318d40344251a1da094215dd0ed057517ee010861b08c917be01086df0efe201423245eb903e06ea2f4c1e10419176620d8c408baf00843238ab315722ad455e8d01156116e601084648b4f207c55e45a18512515a2cece571c860ba46c3426d8b3a09e41368e308b3b39ec1358e48889b06fc0ad844c8a9f1e340458287071a487200ac59d002a212207dc0191bfe03ec6a343ed87da000a0bac1750a9e38322cec053009a36022cacabb0b27208455f458d8006010441a88c107a2392c70d92c082ef14540859593093100862ee858d0c8a191c3bf87d90fba4c0c146818326d615042a9898119d202ec010838f143505d60bb81751c011636001847d0d71116e20b845a8b0b047c4e6457f82161454b0f427784ee375a2a6c577075514b65138a370d0e28b2293c2b111bd148e04886a704bd142637386df137e1d9a281c07b00f260e2275d4c11c06096a18bd523062d0aa62198e5f06aa5adc15444cba85e256a253c183092112862bb940a892316249a9448f95e62c341e38af4891b200494c44899bfa0eea241cb21163d11ee23c88c5038e07342ad86aa88f330c4253854c881300b4012802b053e269a1fec3fb0f9e45521fdc7cd0f96453a178c0ef05e203b21f6c4b9097e3ab21d3c55f27790db61b588de86cf00bc2484361810e022cab2435fa156422c0d68efe86970d0c24742f78d665452179c5b7074e16cc02d8a9b08ad01ce459821109f6132c010401b85e6006c2e6801b00e623a41f142f3803601cc17988b304220a341b042f3803601cc47083e2854f56d423784fa851f055c2b4835f11620fb2140ca692fe106963e585228213069412e40938ba216da039c01b00e6024c10481088127006c049807283530bcc52c41938aba16c20a9c1a921450426a8987ab26c64cc430d85c9027a2efc9c140938c365f8a039c01b00e6164c02b814d051e006c0a9929f0b2655d40ab805700e604240ed81e313125d5c153819301260fec140863906d90a067a1863b1251064e0a985930212078c4c481e103b6006c94f815707fa140c24141098036054c94f8593029a015c039810908ca154457741098036054c94f85932aea055c0398465032607a41b381090a9651e20c9c01b02a64a7c232859300ae55d40a6807309420a0449541538036164c0a6805700e6054c08681930ba6) (q (ReplayFast.packedGroup 6 0x52b2292c00324251426001968e89f7000c42044f98006523208dc00302350eae00183aa8943000c3ae449980065462246c0032811121600194b088df000ca57441b800620fa1f7c00328150f76001948a87b7000c8fe43d9800615d218ec003237d0bf60019242854b000c939429180064882128c0030df108a60018790831b000c3f982290036063405442298452050c30182a504a20c7423285fb00061fcc2f286030c56191c3a1857f05220bf4c368549089e21c446e84348523000c2ae87f309f20a442d88aa117e23954b47843485fb18ac63a84df0bda20bc4b782fc863b11942a985fb0006179497687f30b421674151882f12de0bf4a0e844f25024d0c44d875d25cd0bf6bfd8c0c84a308a40a186030f4a16a412885530aa211b436d8509161d094600182a5028608a42f285a925da1e94301868b04a2502c99f84a10fb2254435d83d907b61a0c26a8bed012205dc0828bf107f232dc649866f063a170a128c5e50b520942152c54108ca08a40a185a90bca14f42a186db0a82180c128c52d196d08a665f81438c32050a0cac24b08c9050e3018143015223a411481951042207c128897521da302c20d843d0a820d4417e86272785094600d81bf116608440ec82ef098108a60a180a9003623a40df819513fa29640ecc0030b321f2427d8ff9116608441ee83df09322b6c078846f054e547c1c28e811d12240470241958286000c00d80a90fe606361aa9408828717940a181a1031a076411485fb0bca06841148df1032908a6301862b27c625d4113d3fb031e06520ecc5e50342180c23381d51be22bfc57a8af90e160d44969843d07de1dac47241d58c5636ac85c418d8bca06844fe818d032a2c444fe822703771504232419580061e949fd8431267e1f646f283db02ee1244495418d8bca06842338b1114b2000c3d2871d082257ec082823d27b219c45f8808b0c4a01cc64a41438c060764152818d028617ec40f862b21da31ccc378c830bda1cdc48788eb11ea5cfc29293c7016203345ce8b6f089e4ba20a1c0030f4a4feca05933f0aae0f641ed89811042050c0ca8bda831b0a940ec8603031a17ec40f862b30de302c9f58c82831b0a940ec87f30c061e9436581d50aa61544236818d0bca2fdcc378b0316122c040578731148d063600185e50d961e9423687bd0f92180c31581bb0ad60b8494092a711364d0c417818d12de509c12885b9084208a467e4251800610d483c968f04a20702152c1d9090a0a942468b108a8f27944c0448d80061fcc24685490196089a246c7f30bca180c5928c95197a321c1138d01081e032c65986bb19d50a96001848503b21794301985127f62c9499f83d907b62604345856b105e2584152448594b207642a385530aa22c4400185470bca1b2c59287c90c0615ac242890f25024a9c9a188f5113606340658971091a41e495b81c117424f1c353418d950a1f840c689b68a8f1b2c3e486030dae179459286030bae15ac242890f11d623d465c8c7709be5cfc64385470e5a614a2a3d2a7192a303c369858d084a06b4b8341d98c0614f42a085430daa1b7c23281d58b52179441081430bae28a4604870b09be18ac2ac955b0a8e11240a091ff1e6a07644898bdb01562db40668873084a1afc0ea46d58a86150429e86030daa1b7e23286db922a4cfa36ac6d514b216a6001855d0fe61e947fc88b302fa16a236ac6d70daa296236bcc770e163254607854717c11b562a1853d150a4cfa369cc9516e615643128f348377180c31581ba8d9722cc10893d9054d12162f28603164a06ee0dd856b092a43148478f03105e161c9c081ad12c242f481b89dd112a12146c890c08d7f06b42dc46bb8aee25341708aa08d73125c55c46b7b0aa2a2a35acacb15451ace5818af515d60ee458446ad9906209464046a7888a30022e1c72b0b86112c5cf44a99cc22aea1d0caa509522b0a021cab5155e2acc5588aa315721c2c39b83a1115210dc0218a908d4705840af802b010a03a2350cb31104a2cca34dce231685126e270849a8b2f1a6c4128d9316662cb42cb8b3e8d3f388c585469b966232d45958b1f1a022cf2283c0b10a0d1a2e5888b0b10422c3a2ebcb110a5a2c2a284ccb1181a324c398850889c7138c2eb4687904a336a02ec77900b919e6a7280ae8cdf242c64944fd89fa2a043118a828cd7169c55f465f9e7221622d3c5a71581192e54689ed1599192665d8c0d124a310a113cc8718ee32f431482268c8f32ec3da8647307a20bc4b79427173d191e6778cc51756137c9f4942688472ba42118b0e8c8b2d942118c928c0b2c442fdcc4d161917be2258b9c86330c643e78dce8bd71c5c14c83331bb64fda2ebcd110c4a34822e0ccdf0c622c722dccd2d154116862ce882f12de2e7c22588bf284e1ed4686459d8bda253c26f8cc887f70fec1fe9170831b04ec0c6458d872e050495390468ad7309cc1e85ed09be33022a3c5590a8d068e22181a28a9f000c0c1937f0fa914de00187f310824d4a296c72b10422c3c6068c9f1926142622485c28a0735b4b8044ff89fa2b543128ad889fb18ac3188ad089c718acbf544d389a63e4c0e481c51ee5134e7e190fe834b069418c444d86a657ec4ee83af0e96365a169d5fb089a25c485582d3075e1f440a944c1883630fa24ac1bb17e1115e84281c52059) (ReplayFast.packedGroup 6 0x2c941e286230c562c6a16dc7b328a90a4638b829085a714248d492e8825b4a2c3ab812c859b33743438cd6846b028c128422d87422aaa113cac103ab2aec4118abc835b1c043878b6c834b509c14991a082ef1ed4a13413f885204fa0a5cb9b10e2302209fc85f0e420a74a1c96ed10fa021c14196768087186c021413987e61d4c22d40fb962e208c58a40bb926e00545bb842b17c9010e02192bd017612a402180fb01764a7c3a69773270e27143418a9115462aa4bda8ab88177010c07d80bb0c324a7c21688150dda1b7400d87b310324e1c92797730e9a1fbc2ae82cd091a4acc2d8858707020d241bd837f027e07a42638d13268e55c44e982db06be2b7420c83fd075102ee07d8043253e02ec21640fb80864af407d80390086180c254881926765e2421b93fb157e2aec37f85fe81f7010c95e80390952010c01c80fb270e29f40a58819305e1fbc05d813882974ad44ee924f265903ee07d81438c1e068207dc043257a00e4254803914fa010c40a881907f20b8401c80fb1b8a1b7492792b502522a44c1793870286023404297ed0496143c30896872e9e54bc3f0937112e2389c5e04143a59a2f047128aba8073183c01c410b86ba052c11a40fb822236b201cc1ad008600e407d92bd028605dc28a810b270e1fbc34d89dd197619bc0d288f3063105de0a193870fde5fb40bb933b03aa2cd45a18b1915e22bf45a08df115c61c0438241d5a65a10444ee8cbb08c619bc1d783b30632274c226874b09aa063c1694177a70e4ad4c17932d0d3611c44ee4143a70e0684c17869b02861864bf64143a59a06ec2698cbb0f96075426a86c681f700e40d680430fde4af430c97ed01f6271499f81a12f120f5c25381771b9903eec1788150dba4cec95e93870fde5fb43d289c5267e13545f6817726d654dc1aa822d2e7a0f6495185770cce0e0c7044039835a010c01c81430c3203ea085d33b265903ee95e81a10c06042c99680fb044e274c2638193270e165a113c1a10fde089cbc492b30a9219bc6e64227a70e180c2cb410b937a5e2207dd7ed0fde10444ee866f044e042c06289d3005603eca5c41438c32050a113cbf1006a18a43564143835a010c01c92bd256a4cb4c1793872fda050c23889dd25661a8424182270846398a238c15f02b203ec9b64143afda60bc96681431031108e48792d50d65089e2c68b2c828760bc9598142807306b40218819102a00e40d0921b27f610c430c92bd0fde5fb44e2933f092205dc49540398c3200e209cc88729e2057c09087e1141654ba01cc04326764e1cc17888b035a4cb440a86dd257a1fbcbf689c5267e04e40af84d52a6e2fb40bb936b06aa13ec11683d90aee27641c186bb1c1200e42118d5508e230245768241167900e64b880390c4a19120eac4d30a7a1f2c0ea41ada49e010a0a1c437006a089c0d08143035a608a0a1cc91161a18940a181411815089e1138495304516364128b2a892b089c0d6d827104a189460481ad0929089e65a8e231922156465a86ff0c061894613882f12c24df46398c0b17ba3cd40d696fd16dd02ee30c8138808702ec021860f193d06b60a082e1254e16347799071035a41e483441d5a6d21b1a05dc1d50176089c02185530c1e01cc1a645478aca15042a894eb0b6612bc0a785468177183c05d453d89a61f3cb8140bb8176010c1a68ca08a6f0f142e044958282050a05dc60f01750bbe318863318f10a9e99683150cf902ee1138043156a15042a587a508da0a9c05d85510aa61b6c0548bd518d630145828c7b306e20b49ee40bb95b2341c6788be7199e345c05480bb09b660dc399849711dd0a9e2a88553049504e603985430271089e0ea80430c1e3a1a0eccc950c5e321a0eac0430c1e32820ddc1052685050e24a9381206d010e0a18abf0286180c0dd85530aa215042a5804300e6169a021c7e90bca13a4560881f157a1e9423686db008506ee0a1817480e708447fc828d00e504e62ae87a51166084478d82a72aea04e429b93fb03aa0562096c643052e04b20a1c61902850656315818d8c4e2c8a0a1c143031a06ec00d80a911d2065432481d58f6606fc7298ff91166076426a82ef17da0a9c1c283870832274c16b4195803614f42a08543032906ee0c685e50286068432f855d197e075411392b30b62053c26381bb08ca154c4c089e5095e00bca3780e90de617ea0eac4670df20754313868b0a822c8a32fc143031a17940d08603197e1bdc97686f9044e17ec6218c93190a1efc32f46f9a60e119c85c46f7997e14f42a0854308ca1a2c36d846703a91bce31589af0cde2fc2378d0c50a9b1f3c853400380061532204c00308111bbe001949c894f000c25344a580061292248c003092108ae001822a8dcf000c9a942d580060b52331c0030cc51b7e0018dba8daf000caff438180060e0236ac00316891b4e0018d5285ff000c17f45178006145a161c00305851b2e00196028583000c16046bf800635e2353c0030fa51a1600188ba8cfb000c544467180062f22337c0031445099e00182668103000c040407f800601fa2a4c0030a91144600185108c8f000cb0a45ed80061a1215fc003057d175e00188908187000c0614137800604da2e1c0031b1516e600198508b43000cb97459d800619f22bfc003134d15d600192b68ad7000cbd5452d8006))))) (q (q (q (ReplayFast.packedGroup 6 0x25c2350d0b71fc2421a34dc187241e5b4c08095952fad197605d8bfa8c930eb405a463586b60fbc1de821300e918762c6985e84531d0c1aa87b30fe61c5c1488333272e01d411445f58e7a1aa4127867a8a9f1bb4372810507b508fe2ae87a51ff2153c32e40bd8c1e02f431e82df047d00960128648890700942414199804a06621fec02507f90a6e012829a8a8f00942a34319804a0c62021c02500850dee012837a8073009401c424b804a092a2c6c02519850d2e012834a8a470094291457f804a24c2286c0251b5112a601286b088f700945424337804a0cda19cc02506710c9e012832687d3009466643c5804a2fa2020c02500810d0e01289b4867700944d942c3804a26b215ac0251351054e012857e812300944ca4019804a006203dc025130101e6012892080ef009448d4075804a245a038c0251209016e01288fa80b300941a14057804a236201bc025006d01560488025906601c40128059130a006ca00842c804b009402b805b0d42015202dc0591031015e02c898500b6015cb66863b0b6e008a02cc07106760b0c02c898500ee01d402d805700f201ec00d87b3078a297c0a983f9056a155430e80a92cca119215ac98500361ecc02d8057056a0fa431a880509510fa64c282b500361ecc405850c878b01644c2807500f6065c21683c52d12159431a91b70aa90cee161807700ea5c9a161c2c3130a01dc03a805b00ae18ec31c85b709220832038c0251339015602c8a32804f08846e083f908f5009603893b9037e01dc03a8027004a015402b819f041a2772038c07100ee01d4b144071837e015402b89dd115a476c03d807100b301d41f4898500ee4af402c87f506760abc054820c89cf073481b44a98b6e02a21f4c2c3130a0fa40128027033e4af402c87f50a190fa62548603267a12a427391df07d112a641985f509524af402c87f5130a02a48ef858c8beb0b0c02a80570dfa17d46c143e9930a016430583e90951142e87f850b2045143641980a889534af45224495838a3e421f4c81f14910b0e02a805703e20b0a19dd2bd0d3601620c8c4590321054e03b8075004e009402a805700f201ec0cf8beb14bd016651e802700b200940a9819d0a19054e0a98615130a006c3d9978482a7261400d87b32f0a01d403b807900b201ec52f805500ae07c44c2805b00ae125202cc98500b253d400d4059a9ea0164c2488ac80b3016403b8075041a015402b833a80b301dc03a820d00aa015c02c92c907f212a202cc07700b2015c03c83e902a60d6c1de450d80ea01dc10682c380aa015c254415380f201dc1f48027130a04f403a820d0e261fb402a805711461ab44ee848f1b9e054c05b95930a1a0b0a356c7130fda22b420083f904a217d4404458d903e267a17fc2ff08d505a60b4858c8d4301dc03a807900f6268c41089a08d37291440f8a36840f4ed42c785b10f5e081a18ac63d074a0c52343c9cb18ed199e31986291a41197e841902b038a429a2eccabd0bb232ea324c7b312f208a21e3cbd318060f1c6484645915e2aba313c60f0c225a7c92793872f0212d43228c930c4e004c95e8cb68c4f189c31e4645a64a17f2313c2490862042a308c18f157e17fe0c78471082a2aa22e7c3ab0fb911c60c78a98843b15641a8843b08e21fe410e45c1813e25c21d0c9dd0cde0e822d3cdd11a79165e08f93ac878312641e0458d84d60e74196458795ae2a1c56c8629159d15de1bf82288a7f135459343158aba369a187c1f303e25634187831507b9102638b84088a7b0a3446a4537829e173a0ccc7a50a7e066228bc01b15310abe15782108a2b11ac451831a8a1f20cc2e983fc855f275c2a585e7267e0abc2ae87a50ba6153c7ce44cb89962afa269c18726cd132e20a8a98895327744ce44a79ae2112421d8c44892b006c31b85b7085a026ca1180a88923026c00042b3856606cca6f44838b920ff2238c7c71afd11862428e8e889b18a427093fc8847174c00943fd808618f21f9cf1b0d9504fe21491c3027d0f662658954878b015c86643af890a05821aec55d0f56175a14fc9e7147d08d6213801a843f47a4a068b688003000405440efa74208d407741f78f4a03ee2ae822881eb608405e860f018f03d411f40bb86ba1eac30d88070176109c00d88030dba1fb42ef85c9018e18ec9c8829f01f60fe440e82ee81f7145c11040c78f56200c39095132ce902ee30d87ab10061b8c99e861b0f56200c39095132cea0d742e4861b0f56200c3909513063e02ec06380fb18e2004c63b40fb885a068405880fb1936004c65040fb8c0e3c02063cb6d00262dca05dc61b0f56200c390831f0bba07dc1ae85c9085a186ca89831f0bba03ec65a872b0176087c06340fb86ba1724216831f10462c2c61f8c8f075e326a063c0fb18e220341e280c681772ccc62c80bb1a05031e0638c48843f0684303821e8273181c09c43c58e56208c49b8cc6875f470422197ee86bb0c7c2e4835d063e177411340018036299c0004331837206c4b7f429f866248744b2421b973e086c14f43a9830205ec267429f978620845d0429b853e0a6a1d0cfd91fce07247ab40eb83e207cc23080ea85df0bbc5fb43818fea18121bdc63500850bbe1778ca10c6232221afca291a150d760098aba8633177402142ef8c56189464a41d985de0762170cb250a6e) (ReplayFast.packedGroup 6 0x40d40b38163017e005c17882e306220c4c5bd82f721260ac40594017805a3c0407c851d008a096c1cb801682c72204182839701da051e28e8017802e14bc85f411384d609c413a909721261a5c84f40f39e02423407c800d1be619bc81a803b01e64d6c09e90a5010a061407390c3022609ac13a9097060a427a089c4ef004242fa079c00d02263c0484680f91be619bc81a8167009e00ec863816d0c7a06142c190bb0b92364400e90bf04ca12e42d1934881ab07b4337400181ae0002055c1910001021eae3886880d714c433e854f09f1011e3c385b2807f135c593400f8036003c9e8842c801f006c21680012c8a5bf406b82a8801b08840808f011fca003410681e1206a003c86185c9092100360b1822102f640d47f28f01001a045401f814710d6241c0c490c3030e0da40d990ad00d6011c043403f84420624861817b007e40d2023c08b04ea09ac1388279213e425c84990c90cb6011a035c06b04a9021e0b1822102f640d47f28f01001a04540a38867009e0624861818706d2022c01d8101065a0c94ad984bb219242ec85f86590a5e51da023c2c51ca25b14b8897850601003e09580ab037e006c59483650b3e0f62006c12b015608841cb820f001a040404390b7001e430c06a9035022a0e6c1d18369212e061c46b84b72a9e2ca43e4804681ab04ac055800d0442025608081e13149003e11081010312003c2f49034801f021c85b800f07360da2043c22103ca088a007c2210202062490781e5216e12441d185d111ae425a006c12b01560884006863b2185003609580ab0442003c0068087206a00fc09580ab0442003c0068087206a061c0d990ad072e250c8498f8501e6083c4aa886728421634864408783c6021a007c12b01560884006820f048a560481a8165001e213c43289550b321242007c12b01560034110816500360da41229581206a0e7484b8f85012a03cc107839701aa0b8c275800f04fa427a0b2c0ab02560da4110800d048a560481a839d212e3e1404a80f3041e0e5cb13820d0312430c0b2884f01aa0b8c130938708d505961ce909701e601341078397007a2194b3189550be60592122c0ab025609120b2c165219105be33a90c8801b3e140b780ab025642dc1078397036642b4110818704e6083400d83650706424c006909f2dce016c14487c90bc2206425b90c3000205c42cc82af0b8a0d1447e82e313c1003607982eb04de0ac4006427381560916087822082df02ac09590b71f0a0884087812b015608841b4839b206a05ec1cc909702de083c079804d072e00f4106801b06ca091484f8d8504fa12dc27582e32e961ec4216884f0b321744987883721860f242e2424581e6013426c827505d61ec442788bd106e0f4425b8699164e4322107c20f037e04ac0558223844204041cb9627041a483c0bd8369206a0e741cd9097216e0c4454a420f9f0a06fc10782452069083e09580ab096208820b2d0bf0b3248b2007c12b0156088431d90c3048a003c84b809501e60594107886710c2214406a960905c61474a60909304de50842df90c9097615c485f420f92aa00fe2cf90c6801f0254079812b015606cc8568221022a059401e804f04d20ba41398369030e09143d8800f109e21341cb8883106e4be44a190932b9a0ac41078223007e5124413847f0f3e137438342739b6609160e790c681ef041c6dc8124810f1a14043920e807f083c01f826900a203dc139868f114a21fc441888d04461a24122427384e603dc174868f0651105e0f3866e87d707843374375aaea162c2bc837f0932127c91c43278dde58c2103c55d040d0bb60df801b17dd0b761da80c285b3076c2cb4231a2ca41840e78fb6843f45640e78fb0842f42e40f7cf81039e40ba0d6c2310c0e06b426f81ef082e2d3410b954b2d0a11043ba87690ede1ddcbee4217846207bc20b8b6d169a0fac10b87b30832103c0d682d9043d07be1188103082607bc397872b0e5a2e849278b9083df08c40818413052a02c426f81ad0c0e2e6c17683f10a0a2322081c60709be040c0d68b6d03de2d3216cc2970e5e137c30387eb07d61904bc983751462232410b8557128e106c5aa42319c5e2aea060c32705321c8c16e82d9018208c402a46338c6618bc56a465d8cba0bec3a8817485f71c0421187a50fb24b6c22a83e880bb0bec0a0862f092e0172380c65d1cc11ae6bf68a9c8cbb1eac30d856d8ada28442c0456d8ea213dc52d810f0aaa135444f40378ada00da21fc43f09c218a4c0787750ed21dbc3bb96608a1b1ae4558423f8fda08fca0c43158c1e0474b4f831488ab18e4021442986660a64bcd423b90be08ea149c625303507fea898a670f561fb411581ff1f3602ec9bc8c1a842b085463b42818a720b820ffc31f03fe0a04a11801a850310a41498280885311645604293884e006c4f48ac083ff575ca11801b03fe080422a850d0cba07520ffc7010e5610a4207942300361f9c5488e2f15160a4c54c8ab52a264cc45578ab709be07fa380d4230df3006c55d465da67e4d6c32e42b98a9625946ac82b88def5c44b6944f589ea45ca360c5910d82163a379c63906f51b6e9c093c102c2057c44385910b1e00cc04693ba8d8f1d342ae85c9040e16cc4de93d88d7715743d286d711651ace01486b188f2074c4b24443961a110c62046ad836e)) (q (ReplayFast.packedGroup 6 0x3dc235854b020e08340c483ff0fe6191c04c920d08ca0114008834a838b0524a1d939f274a0264bd7878f06c6071400d929f2596152c0ba41c5a64e067a0a4c1490bba0712102d627047505260e282050fc20b5ca73829d07fa043c1bc81490809083e239858e840b0b5c6e381c507fa1354143858d0afe1bcc3ee8fff0f8a17e442f41ffad5a1144a6041e5a2a6415c0e78fae838b0a740e297992ae611920e2cdc5102906b637e833112e1068eb808d4f1eaa0714281419185760b320b9c68718e905be31d858e82cf087c82c4165894e2bd20b1c43d1551040e157802302064b2208dc5e70a96154c2a886f3023505263f1840a828f4cfc2ee86030bce152c2a985510237442423d87a50d82060c08d413d8c8a2afa09cc5510a962fb419b85e30fc1044e19c97c2820708d421640ff8c6e0c6207ec3112b7503e640f8a8e81e71a04b45867a81d71eac05887ed0dcd02260fd8089174d038e07180bb07f9038e05880e3074a03aa071c0b126f2006c27b80e281d702c4aea97e103fe15ea020c10f0c760102071cf9b0176306a058c0b101d61ecc40187132f52103c21387ad0a6a31c407180f91935038e61f8b6d0c0e116c20981ad267632e43988737195a3204a748c3f085a323c0d18b0a81631ecc40186e31b061fb429a87ad0f66200c36e86d501d61c4cbd4842726f203cc0718549047e4d8c1bf835d29f230bc35e8add042a02c43038f5281c703cc3d697a9084e03ac207842d01c62bfc6198c6b18d203f463b924f30de319c149872d0f7503f639587bf1199038e07597a9084e03cc9bc87b30f5a02ec07187ed0a6a200c36e86d501623c0407e8607187103f607597a9084e10b40798139160a322407e8d5d194103f63d98a1081e703ac3d988030e265ea420784270f5a14d45b08b5b16ce040c0798ae901fa2d946f6891325b25eb49918b55137a2dca07ec5350fda1b1c2a4823f1b4903ce07597a9084e14d43f6842d01e61d342a48da481c70684071842d2aae4e0a07cd69f0f5a1ecc9bc80bb2aae4e3a079c0eb2f52109c3d9842d0ba650641f48f9e81d71ecc401871315761ecc40186fb2f52103c21387ad0a6a4de40758aaf15162adc554856d052a493c560872b01e61dcc55140f38c82498446489e323b62ad2075c7b310061c4c0ea87ad0f662abc560924f0ad9024608c85730121036e9fd80ab14c10366076874107b501160c3804481af5b3c31340d583be620a060c34d193d000e2c48002805300a46e040bf81ae064205ac7f50bfd02ce0c483a88157061433140978ae61b7a049c6f50a9d021e0f391d680ff157429b406989f61afa02cc17d00fd01160c49270802f1e043c3878f0aba19c41dd400f85ce2992006c48b215900160e881d31ed9000600280450001001600095d1002e0b2c3488005055603fc0df801b273e003404a805900d21fbc2408e111c5239641c2826f1cea05cc00781570d860b8c05940698002001407f800f0002005c00d800500d2025cafd87b30a021574243802480d3006c1bf848d01fe003a02cc001001a005c00d8095000a03fc350837f001e3a7424640178002005c022cdf308dd005e0008017008a57ec29c958c808b0004afd95d1000a03fc04a8209003603042638093001d005e02c801b002e0004ae88005287643bc02282bc80b3006c00b80012ba20014a1d81fb057a42dc022c1f32ba203fcafd8e2102f2157402280c12b1a54943614045811e172c15a40178002001407f8017012a09dc2378157001d005e00280012ba2003423794652cde09dc34d8788801b000400280ff002d0016000809701fe37cc23781e503da001492780ea800b00140008df308de07940f695d100365bf4afd82a1061d00160008df308de07b481a81e5211a006c3d981bf2ba2025c00290a507560eb4b4e8058800b0e5c1b283c3000a427c16382cb016900160b380fd04ea021a000c069000a00040068df301aa40d40278045211a006c1a78385214a05cc1c4909304e20dfc78080f906ca06fc01d820510f222f441b83cb073a425c18880c3218616dc261816f01b1000600080aa80d30114846800d000a006c1a78385214a05cc1c4909304e20dfc78080f90f660d940df803b216e01a4043c3cb117a27e2034c39702e637cc1cd90351c4212640618599217e430c02980da808b00140068df307d607940808017a566003a002c00d289600346f9866f206a3c04846834f002e0d941c48385212642940438005007e02fc1588069216e0c44996403f860a4932002c087001a0d3c00b8385214a0e2484982711be619bc81a81050a5e431cb9a8005072e0e6c85b831101ce00b413184ab2cfe0bba002d035218e14bc85f85a3020a1474780908d01f2059c0228005218612f40c2803f2191021e006834f002e0e14852838921260d94780908d1be619bc81a8167212e0e74079852f218e05b485f85a3010e0522079d08d01f240d41ce908d265a0b8c42a816d11120dca022cf01211a03e40a39034802f3c0484680f9069e00346f9866f206a00ec079802f0056028c050935b027a429404681852186044c00b9097073a051c6f9866f206a059c178804f1be6008485f961d095e166416486731072094425f86572175005e006834f01e600ac9ad90a5022604f40c290c3010a022c051802d1e02423407c8df30cde) (q (ReplayFast.packedGroup 6 0x1d146418437173a081c65784e1052e04b206bc75108ca08b440a933b0e8a035c103827d253e5dcc65d8cb1173e5a64bdb8c0c84fb388c3a88465249e32ec642933b173e20543a28cb104fa5a64c178c0d0f6e24b447b93c684fb602c464890f089908b63a88465249e1d44232938719621d442328013045a608405e81970529035e0fe8137305e035a103c751006a327a0fed2b303fa081c379978b2f02047493481910aca076c1fe85d30686006c55341fd840e1bcc08e81fd03b6120a0fec5510aa649a437586e32d3e46e42b2945b0baa01ec0fe85f710a507f61e28d8503f907a6b44827c838b0404b1e860083230714a2d968909060714ba985d50c6e5e040f482b50ea206440588204856b038c26841e9838a5d4c2c041c5838a1d4430782b4838b1d44b44860f24d246e408e978b0dc61bac0f4881d056e19740e28ac50cc2164a15bc60f24d215941a1801a856b5a248dc811d2fda4b32150c2d92b860ff2103d6890fe217243078207256506f60de886d0a0d0a566c180d70abe0d0a146c5c90025031e0639820850f0d4421d855923c20a4c2ac82b684af3274620843f190508b665d8c85193e324c310849a8453006c6f54217842e139c7c34049a54e19bc08f92cd009200a2103c66f040e1b6a075c0bb0c3618f40c080ea8423131ca3e41ff8b561b4a0fac7b30aed07161168211154d06e62fa831680f301e42d8418ba16e3bf40dc90a88277006c21694f5108e02a2088c01307f9030e08880c308a904460c580c306aa0714088840b03be18f2088c1c529ea4af409d80c306aa1fcc376829d0222617c20086d503fe18741c681f5050e01ea0ffc34f0cd507160c580c306aa48dc088863d30be135430e838d050e15fa0c5c18b021e483c16f884281b31fcc8d481050aea03620c5c0c307f901de1aa87b3056a095c0e2818b01860d540ff840b00ee4b343f994f9051907163f9854883171fcc0ff84a106aa102c91b80770276030c451846b259a094415081c5031608a416d425786aa07fc205923701860b1a0ffc3550dda1b9403b807b04f255541aa82790dda1b941c682870ecd04461aa811100fb09e46df407786aa1ecc03b807c83eb10040428843030207d43358043069d01f6042808b011a04ec1aa87b30fe648dc205829500fa0aec0ff846b04ae15ac32488430c6a279c09284a12f325e8491541ff86aa1ecc2b481ff28a90aee1aa840b246e030c15d82c783be0ff215dc355011a021403e827f052a11ac91b407d86aa102c91b807d02f2210a14ac3550816022c09d80c30fe61d0cb56887105b608a414a82c702f20aea163c2950e86489c0be82bb85420c6c28885b68543027c27785b6852b1d0c94982c903761d9418d422990e20d5420592370606084c8fb97a1045208e2146c6e10b6d04ee14683df0276210a146c0c319da01ea13fc2570779062e13f827b0719030e1aa87f301860d54913839303160a1403d4279851227da12bc3d307aa0152116caa70cba08b2108c65d1589058e56081631545066635a8ac080b30164585827903320c7c2fd419980b22c2c0cc82af1605066613c87a504ae0164585846d16120a84582828d042215640cc8b0125c2243c96a8f1d0d0609ba0ccc2a1160a15643d2825700b22c2c2368b0904f20a3453e880d0a762bfc4ff882f12de27b414a8b0f0a8a3cd40cc8ae915ea53ec253429585422c1402c8b0b04f20a343d2825708da2c2453e855913fe20bc4b789ed12c2243c96a890d0fd260dc57981eb04de4fec583868315ea1e6c6da839f27a50a3640682af05dd09e65888059257a2c2a12bc2950b76016458582a1160a17242ee85df0bb62c0c586860504ae2bfc13c8621057509e602c8b0b0f722c3c1508b050ab24ca4487890d25aa23e42d2828d04f20aee2a08b00851b0164585855300aa12a42a086a9160e2c04c0e8b0884af01642a58b0a80b3016405d85dd1c4501663a882950d160164108c295161e0a841638b0480b30a8458280591606493c580862109c20a5458786ff0fd202bc48782573059016615d8b0d0f4a0a543a8868b0fba084440c87ef25660a3402c42c78c1229f215dc2951c390ad62ae85d6852b0a5453e82a98c36038a150c27105520a84585842301790aa613896cf0d3e0a8695e827084f3124c24b9769161109c613c868b0c2a09c414ad51315fd09e613c831f161d09e613c838084fb183c2e4969f2566081c2a393d884f3177408d933e84e7061c102427181c629f2137c11b0fc109ae3d987de84cb3724a20959706121c5c2ce426381a62e72130c26101a62e8440f8b9e84c3321c40f8c8484ab321c4428c84848b17bc65e40c1818232820f7c1ef03a2074c7b2423f83a607447ba423ba7720e9a11acf85039e40d2111d2bd270e6242083c1072279087e27a9015036a3cfa102c01b1539071636e8d50821345fc0e78fbc820f3c9c0da900281ef3d7c76881b51f7102660d0963d013e393a008c63b053a0044b7e840b0f0605243f9831d0de64ac2008c149038a077c0088107053a08340c488632bde02f4083820d031203dc42197af01325a1c1a5820480230a740a497af038a077c083820d0312338443180f72c4e56041ff8011077a21c43f983dd108657bc91f81091ba21cf423240118fe60a740a497af020e0f74af7924902925ebc0e281df19c2) (ReplayFast.packedGroup 6 0x2aa418f82e909b64af416182c914fa0fb401b8737308a6104548429589b61c2c3ff895f12ae4af447a919d2ac22b04bec8a910e6e18b421b90430d6d0a1e181881b02c109b66b580ae80bb017412542578ab2482210cc62f0ab2138410c85f080d301a41fe425387f2030c90e41e393ba0fe40d6418d8c760b7c6d3405d80de0c546048b9b195a017464040e3831a4d5420640d78e861c5c14c84a5085100de3f887430a120a6419982d309e213cc8d4831b08ce094c01b405d84821cd402e409b859601bc65a860f0c32180c9c381e302c2092c12b809b01ae038ca08924f09820a541438d0104d9038e037828b00de30241258cb50c0600d41bd83150e2a038cb1393b30c4a458212bc24b081e026c06b424b80de323a06bc06f051601bc65a8795006a0c54638870b01ad078e12b8069103106e60e78494831b0a8c9d0418b818206fc0c68629111d02b61628262814b1f742c687d880ef1ecc125949b0fb901b69598157029a16640df863d03fa076c0f181e110320c0c165801b0a82266c2a585510f6606e405280771d3a45f47de917f276a4e0c03688fd109602b47a2818b2c120dd429040ad97e651a4afc80ad064e0d9a03bc1e31032076c0ab86c300ee4e7c1aa82c7145e359cc2f40a5a3160c9440880a4864b45f43e787cb22ae0fa48c0432388ae42ba01bc7f1006e00920afc7e527bd02ee05d815e831b02ec0c64255817609520b9c0bb02e504f605d813c863f02ec265431d817611c218bc0bb0c2104be05d812e843702ec10d431581761a7a01cc0bb0071032e05d80ca861f02ec27140238176008a181c0bb0cd50c0605d868a82eb02ec0ba42fb81761652175c0bb19f9063e05d818e815302ec05442e981761062173c0bb1c650b5e05d9756859b02ecb0b401f8176007a05cc0bb01710b2e05d8464859302ec4fe42c781765d4215dc0bb25450ade05d8432856b02ec63a42a981762e7a153c0bb157d0a6e05d8c92852b02ec67b4293817632fa146c0bb19b90a2e05d8cb6850f02ec68c427d8176327a136c0bb1a61098e05d843484c302ec218419d8b82067212dc33d0c662b3a12bc5c90085064605d8191187d059605d8cba80d31fbc95e933b04ae157412d806902ca118c35d816084b7095c2e49387249e60bc7cd825b0ace02149b693ac84b73e6cac0856684af078c959422d92964d5411e41af9bae06bc6a2420f8cde083a113c8d31be506ae7ab81ab1ef5088e05d826104c50866c05890e842b0d6c22783ba818302ec060420f931611e2103c425018506f62e4831482cb27041024163890a5b520a8c5cd27f501ae03582a6823b129c346816481630a6c9cc4077aaea02c421b881902ae0b640b187b3025604740f081fb029a1724105938300e611f42668465018215fc2a581730c0e06e436196fd00ee103c0de815083730cdc0dc416383325d2c0b141138e7a0154354811283ab0cac455869c81771eac05d40eb8a2e016205dc61f0de64cc405d80eb041e16420d2cabb0337197455741958c6218ac64440198032066c2fc418d831a199c677819519fd063659a818d168d06466228821188505860378aba82bf4af440c93870fde1f847ff826d0fba282c3d98223008a5604106901f08b24bfc5598aa90862132c085413f826e07f2079d3550001035e304934f184d02f60af8161011600cc018825b01e501be03780bd0552035a071cf9b2c4e1b1206bc06f01ae493c17d40d780de02f43a882a9044d01be05e813f017a01bca898aae80df02f40379513042901be05e933100de02f43a880d701c6187c5e78b6118da1074349930b26760a2a071c7ab0179035eab980bc80df02f4037957316dd01be03780d7017a2af40718c9d043218a4303939311ce49da071cabd0c26038c30b8c7280df1d4403781a5017901be06b80bd0ea25b3c586874d2ee64e1c64e8b9d181632bc3f484e1157a006c215929f16de10bc6b9870300dd035e06b80bd0ea206440d2c059044e006c09fc6f30161035e06b8c9d272202f206bc0d70c56320c9278cbc81af035c0df80bd1906544c63984df249e32f43958443027e3244103882f12de27b4a748cae827f0a4c8e7984481af035c3f485e5037e02f43a88c83195e4e1c65e813f2a261cac5b782150e06137c0ea832329d210bc19f8b9d1922396c3df81a483ab08b465e40d7817a1d4406b982f197a544c10a82a903a9035e6418729017a035c95a951314b20854116cc0b23ce25a49438207a7262af206bcb9d0bca302c0df80bd0ea21114927846b027e10bc19f9142817b1d4423280d7104a02f40c8d24f190502f606b8825045a302c05e875108ca147412b88152676064494f8745173a081c7118caf01a618a41208483051a064ca1989bb1f4d095e05e875108ca095c94f805884af035c4128c910ea21194009851d045a302c05e81bf028218bc95a83fd173a50d40699274845b02f43a8982f08c902f606b86ff104a1d4423280bd137a5dcc9278b9d1c46095c096d7a7102902f606b882518821bfc3f2875108ca302c0968013192208b45ce874d1c4602f464191db040e0876312821c817b18bc10e80bd006908763e387e5043a1fdc143422da49e320c1169387195d08b6605824118820a5c21c87c70a3e176498f412d81ae209460586ff0fca1d442328815249e206499d81910e4e)))) (q (q (ReplayFast.packedGroup 6 0x64012804b0cfe0076015800b820a03a2004c02500a200640258053005a0e5c1db83b50762002c02780090b5a1324b57894a8013014c810915b0012014c00c802528da3d2c0d390c12c7a43ea004c053009605fc028800900c621741b5911d04f60072027c11705ba52a4759400b8096002caba8051009600b41d8915d00320094a368f4f007e451c1cb800b0012001c0319023009e21741b5911f2a2a0aaca6f82e3029e4312027c019004a51b4027403380be018403282b106d900b60288019004a00fca36804b000e018c02993d914a60b8c0199521228e3d3c016911f0562537c027c50b2c7a4312016c04b0032014c031800700a20094a36803f0016294c17180332a424f6481191471e9e0acc8b78ebb062609eca8a802d05565e4428594de80674614ae190c08017014400c8025007e51b402580530f66013c02b8a5305c6002c75984612309002e3d983650096001c0319521228e408c7a782b322de019c019835906fa0ddc9d6831f223e0ac40054067a54e431202bc7b3004a014400c804b00a60edc1da83b100ae00cc4a582590192132475d86d280af1ecc759918505fa07fcb6a404f8f664f649c083b500663acc0ff9184806716b475d8498804b012c02b80530032079c01290c52a424302012c04b00ae019c02f8065004a38842cc82ed00a2013c06f80570b76012c01281171c4200cc06782e303ce017c030806506ca01e446f909480f301e40258057004a3884028804f01be16ec08b8033060a0aacae8824680f3012c02b80251c420d9403c85af03ce37dc0fa407980a2013c06f80570b76012c01281171c4200cc06782e300be01840328053223a237c15882ab01c100ce8fb8213131e01e2012c04b004a079c7f340258096079c02990c10b76014402581ed009e015c03380dd03ce006404791a5245a42e46fb80cd004a0574046808b242212b440b847701aa00cc3d986a704d6199486590bd214e29ac84a403380be06fc004806102610096025804f01be017c0df81e700ce37dc00480610066048c01240cd819a012a012c0250263006c099408f80be06fc02581e700ce01440f081ed009e015c00c80dd1bee42e403285992b921d3418990c7011e035606a8a0113de10f4521408f809605340df800900be018404784c700a9023e047824f22620b545f88132819f0144025804f060a079c85040678096078402990fb00a2013c06e8067019b05f426388d680cf012c0f080570032014c87d952121fe0144027830521b60b8c0f681e700be019403190e300ce02340458315242248b433491050fa2075402b804b03c2019c045805321f6014404681ed03ce0c54908804f061a385400c84ad08ea19dc0bc830506260b8c3a8813107ba1c8c38d922b063d019e02581e100ae006402990fb2a4243fc028804f01ba14fc263910500aa093c13d80cf0966434487b85990c9e547202bc04b03ce014c860804b009e014412c81570421013e00c804b03ce0144033804f00ad019e02581ed03ce42e202bc0532181013e0f6804f00a603344e18a130402055cadf8a19102e015c52189890f7e019c50f4201938626ec4f78817088e290a0a7c1e726a90146028804b029e079c84c414f80a200640dd909881cb2fc405d40198a5e014c00c90c081c357447a540d586225bda00cc0190096079c17c401989da00643799268810f29f44cc844912fd006606a804b00320c6c0f380e51312549485c8695010e27ac22089fa810f1a5422384391411015e50089c30882290a00cc0d50096053c1da83b109da1fc4100805708de038412495f72826021c04292850086006218fc05f00c2019478a90db1212149c86840e18fe20ceca3380bb0f0219c45f8405789da08040f380e11312015c05d82130722006a0a7c05100a6053a06ac04b00a2014c0f680d506360edc0a740d5809613b40288053236a035431f8311029f14bc89a40d5809649a40f687f100a20ecc2d083b7029e1624800846f01aa3c9486a81a713050c6e953888728cd08063f88417079d054e15182010fe6054c3b1926c862b05340f942f9823e50aa174cc3d1896315c33c8c508593049c99342c7815202ea162c6e90dea4bd2160c3bf07f60be46054285850a1d8214ac2d3059509b60fd837a84af38dc8424109821241ba022c7a30f660ff402296271f360f849254241803604fc0544237856e13ec13142359032172403441a5885a02ee05d8ab2805b00b405182c1046d066e11a90c6812f0d543f987b327f61f6c1eb809702c61abc1a083bc81ff2b04181803705f502ee05d8175006e02ec18140f5887e1fec12b40bb81764af455d40bb854e02ec53e8aa90dfe03d4548924f265a2ac40cd862f087e034c55a93870ca214347e040f59032166400982a7017629f4554845d154603d410e8ab4817720642cc80ff1576004c92781a515620a543a68a91054e2aa422f8aa307fa4e1c05d81df15720f0ca80853304822ad43fe826c852b058407fd24f054e2aa43f597710a962ac45518aaf0e16136c3a6938715222ae414b873b0772190c1f240af9032174c0344037854e15040f582af1566152c0a38aa915622abc55b80370c821e6c07f829502364fb418f40378e160abc559854b028e2aa40f58ab70c821e6c14a840f05d20c7c38b8653006e2ad4057890f1c7221bcb548a90806f) (q (ReplayFast.packedGroup 6 0x672062c55b155902c635888c4813b01a40e581d31ecd003613086f3001a0c5c06a803700b20d3c15e82772aea11bc12b402f839e40b2015c17b0409003631c802b005e14e4afd800c810f4b6c037400d862e035401b800c805f00dc18b80d528da003613082df001900ae06a80ff025e00dc04e810f022e02c40bd806f011a023c0438191018a50dc017802b02262cdc0ad40b1822e269409780d504e600dc02c819b099e01bc046808f019a02c400f4117806e0b7a058c2e10de102763c387810456269409780d504e60c5c01b8193276a05bc2b085630306043cafc85130162027400f9557286e01bc09180cd029a045c17082d10a31064e02c84b10335064618b80d503070984006412f81aa09cc0978fff040a06041ca412f81aa03fe0c4820480a301442be86d681ab03fc06680bb015f01bc057812c80c7143c0374037803602ec2e4801b0176018c00d82a715820354410803681ab006c1814035848202ea00ec609044d00560c8803514b2060c17a91db049a1cdc097881f181601bc00e80bf03fa0f1c05c93dd12d220ac1818015306e25d40b982a301a9060e097803514b202e40c1803514b208a4247862b017204bc0c985391c3205ca0c9c03514b204bc40f8c0b0452123c22481a9049a4d044b4928731620c0a0c8c22900b1060e210830280675f9c01940458ea201120bec7510d71012e025803282a7054c019417983d600ca06bc0d7006505d61298032812f025c0194037806e00ca089c11300650586103803282b31d44a0f4147828e00ca081c103006504ee09d803282af1454019411b823600ca061c0c30065053e137803280e701cc01940d981b200ca0a6c3270065052e15c803282730a440194137855e00ca099c2d3006504c62f58032825b1d440ba4123881200ca08bc6ef006503d6291803281e7367401940eb8ea2259a074c751068d03964f8803281c3193401940df8b6a00ca06ed79d0065019e3a8806681ab149401940d38a1200ca03dc07b0065033e3a882ba819b4af401940c98d4a00ca05fc743006502f639f8032816b1c5c019409b8ea20cfa04cc3330065023e2a58032811b1504019408b866a00ca043c551006500768ed8229049a0dbc0fe848f010e2964235801c810f20640428462803b00743844085a57a011201ad2bd006901866488a59103e0a6a02ec60d0551014e1ad97c4809f114c1ad82d6808b00d440c84590066108c229938707fa0114052403580de00ce01987ef006a17941458819046a10dc02e87a50bba493c4e2933f00a61a0c027982f07ae173c1d685612d1602149f782e900c2105418e4085806608d4027982f051600d430480ba809f00cc11a8c8f009e30241458035043a00cc9278035009e320461f92b504322e6a02ec033046a013c0df828b006a092c04d8625010a30fc95a982f249e01745cd8c09190205843a2814101a6182407980bd1eed021601a804f0c4a0a2c0198819086e087460489bd249e2e6c640829701e9020eb4f823a80f3077404c407786a609fa039c541027101a60e881b880cf04fc294404b809607a2032c1830509018e034881880c347c41f886cf23e5017e2ee860f1ab62724b4f8d3b2772555c31e810f23b61334a66855480af06fc1d04033806632e2029c04f006a18943148ce2806700cc027803505f60a2c304862b101a064426093e0806700cc14582fb103e32d4406805300ae086c99f85dd0db209cc1fe4057809e00d417d828b0c12112c45f80330516207c65a85b91451014e01a828b009e0bec40f8cb50c1206fc029844b117e16a4514405380660a2c40f8cb50ee6014c019826310e22e0a029c033072e0d94131814a806720340ba8035051618240278c09089218ac368895700a64df43e0881f196a36dc40685dd03222f6c3f9835503ee28a42ac977d00663202029c62b0d921b3457b404f80b2013c0ba82cb015201cc1058482809f206494f8235017e02ea01fc41f01d500d6027828b007e00d2027c03f025a0b2a01fcc9b139200fc64d855f09f500fe01f812d193500fe01f839700a62bec64d87f1009e0a2c233830103221e9430791db0bba34ec1d791a506be0d4414587e50f8e0504836906b20de370c2cd87fd0fee4c5c46393c480a70694027cc9b009e00fa028c57d08c1013e1cb81fc807f00fc64d8c09026e5a240de404b91d207f201fcc9b191e00fc604804b04822aea025c55f08361be201fcc09025a0a2c1388cb923b6320401f835b0b8643b201fc55f0fe20a2c61f940f21da170c3698349016a08ba019c54300ed00b606981d704da3f12012c9bd06a6106c9fd83d7077a15cc14f401da86608b2007c00f07162a6200cc7b3125e4fec0ff83f2801711bc191892b2896103c237800b069e027c08c819f235217e42b9863c8017512c1bd400982aa0522003c02500324cb400c80250016001c028801d04b200242dd8019005e2cbc0c9401d80a2001c12c801900a60074017809f096a430200ec04b004a4e04003801928da03a4bc8808528265074072400780a20c4418982e3005a0064012803f28da012c003806300a64f64351801d22f63a7c8ac91431e8e40742d782b30066459488d86a723520bda00ec02500964f6402883110626006401f946d003a4eb40ac808b010a59b40748bf10106205c043401d804a006400e402d80a2) (ReplayFast.packedGroup 6 0x94c1080fb270e00e602c8195050200e2017c3530f66004c0178058809f13fcb9a825a805f608407d84ff010a02ea012c059033600741a987b30026002cc1080fb032a009401c924f02fa0332012c281004a01bc047401db042003402c801d005e002402788b305dd00be13182eb005e3dfa00ec00d06b6507402780510016589c08087852866039c10680a10312102c1318009077a03f4a7482ef1ffe0072028c00b00b201243c280512a220032028c00b00b201243c29234803b519c0e240139bee014400987f10fde002c02c80531a820c3c0ca8ca10de60072029c7ef0fe6119c006878700b25b4c1068101011235bc0e78db080a337dc00580591bd207440e98db1012a35ba009c7f10fde016455a8ac10c5637da005c0590016004c3f887ef011e018c29c82e11bed004e37989af2bf61fcc6f981af2fc602ea005c3fd00b2002c4ee8013001a015c095808500a200342ee800904c60af4181405180b2002c4ee84110ade0142009c17f0f66044c365400b8016014c337805907fa15cc00984fb00f5004e2ee800880170ff4029866f00b2120c05d800b056e003403c846f0ae6004c36984668027004c05e808d026202d4077405387fa1724029407b84c6024a029c09d001a11bc37991a9044201ec029806b0dba02dc205826302720306022812c81731bcc00488b5054a17742c78473072902de006807b00a601641ad812107ee0c8c05b830902920baa05bc10501da493c235405380f2014c206409d8de618f43d981630de611bc2ee8221013a01640b6806f011e04f204ed1a90bf9024e17583228113106c3d983cd076e0b1203dc2a3012501a604e80691ede0724820404983de085a01bc117038100260a680b7053a00dc044814d002a0f8c00480b900b2012403d80c12e2e3ec2060c1d303963e3203dc2d906e24eb2024c16703a607447b54009829a00dc1f18015009255d4060805900f6512c004865e80f7030402c814d009255d401b83e3002a5c0c0c0820500f503060a680b7803602da051c0a30a56594a024c04900f502de94f830280931bcc0a6801b00b210dc01b83e3002a02243f980d90196073c060802b009202da06cc14d003600dc1f180150fe611bc004836881973ecc7ae81b71efa0b347d740c1a0b63f3c0db902b059a415a044c0d9029a01ec00d8059006e1fcc00a83e3011208140c0817b201e41740658fb5039a03048ac9153036e06cc8af8f3704ce0b3c04282fe8197589c13280cb214d03660a6807b0036016401b87f3002a0f8c044820502f6004482e80c11f6a429c16680cb9052206414a40c1839a429c1669158817301bc06c4089829a00dc1f1801500f6006c02c87f321c602240e381c31f6a41742379575055902260a6807b006e00541f190a721c6006c02c915900120a84b3c407b810a0c0a01bc07b031e60bc0b78059031605340b7982f006e113c0c7807b01120fe46ab83030196016407180c104aa02e421082a902ca04bc3da896903ae4a1c0d8983c81c705bcc178037089e063c04483f91aae038c02c40cb80b2032c0c580e384aa088c7dd4089b05e0c0c3f9814d02de60bc01b844f031e01ec044805901c63e1c0a1c14304a9038e0b7805900f660bc0c7818a811301642378d2305e2062c5f8407bb05e01ec1814083886e00a4aba81e280ff1ab437e407b80f6053410280ff02de183c0c08f9b010501ee307806f011e18f401b844f031e05bc02c982f04aa088c0378437029a01eca848d59005101ee03f958d1f0a06ac0c2836100f501fe02c80292aea0bc40448f7a80bb0564008403999421824303828c80130fe43f9846f001100de02e82e302ee0a74a6d840f06b61034c17816f00b205343f9818f04aa038c3848183007201640ec8be105c609143cc8293006e55d41d28116806f0954037805900fe030430780370c76052a03fc2250c124aa430c817280730b8c02c8255044601bc03f92b30b92012c1028039041d060e171805904aa088c1ad80e300de060c7df804b0315060e02c825504460d6c07181831f225c541249510830701bc0fd829306f63ef4305808f02e50176c17816f0fe6060c14a805c831f01bc0464183b05e2e84c17816f0fe60a520bbd82f0605005e00b93bc82df053400d8451050d056e61496d30302210a0a6c42500de030a0a1c51d0445036605a80d8825f0aa40bb816482471774037411d92820b349d381190f660eac1fa41178caa3192089c7b303fe118206ac6f323b9031e1fc80c280f308f40f98058806f157c30793b91c7e369a006c0c701aa044c1398037001a080c07f80792c4e0814234846302f603349c38e7f1b3601ba03cc00d0226047403c80d501fe031c1d28273006e5c6c0d088d304c2063c7cd820502f6045cbd782c91399045e10f8059024604bc8db8116825f1e043c7856525c6493c94d972908cd048e091812f039e3f440da8eee825f3d7c0da8ed0824745b479e916920263ee46089066823b00dc0a1800c822f16cc2564109821208fc7e281cd20f50016118800520d207347dd40c7801a00dc0d091db006e00340d0860f04c20354089803701fe063c102817b001a09cc40c80592c7a08c408e963b018e0682089c261006e003446980d500b2063c089858508de25c2089c26101aa044c3798dc0822703540c78261006e003402c95750232))) (q (ReplayFast.packedGroup 6 0x623200bc021002e0002017c1e3000d00960108059004a00b44c5800703460fe403f402d8d663702012c0110042016404f95d1033e00a408f801c802f1bcc0178017089e0fe403780110042016401280c32db204a40414025805e005c2278829002258e41fc806f305e008402c82df011a031c0a18024802f01bc010800325021bcc0168f9b0c76043c16f808f241e005a016c02111a6004402c808d2db206ec058866f000d009617580f68023008401a802d0042007cb488871006e589c7cd80030022017442f815b185201c40158024806f008400f85dd00861e94010803311a600b402c969107de24fc9038dc1013e19bc0f1402d805a008401ac009003d00ce0108000805b035401680210002007c1fc8249084a09cca88402f8042007a016c1510b720032010d77311d202a200fc021000100764b281cb03a20312007c2a7001e00bc05d801d0012051c019801f101a00d4046802c806b1fcc009844f0265007600f880d0606000c55a800f028e023c01780bb151600cc00f800309fa00d43df8559155e4ca4486882f11f225844b793d515321ecc00e808d01ca0e3c325402d803e00cc02c8a91089600bc00184fd006a00043df9355117e00b45644033800600d40198ab4806b00bc5594033801e00bc05d8033006a2a2c0b08a990f3a0a74047801f0fca1efc2ac8623155e4ca49ed890d081e23e49318aa3093a057c55b8ab90f46039201ac02f0176007c00480f8806700cc007802f0176051c04780370556000c0df87f3006a2acc55a8aaf15464ca40bc8451105e2adc06d8961007e225201bc003003e003c1cb87c10066023c0a38035006e1c34017801f101a003c5598ab5155e2ac42ac93292efa24344178437033223e44b080bf27aa19b454c8ab90f66039201bc00f011900d6017832f003d00ce55e881f003d00be00f880d001e04dc181401f801e0334560401d826e025a007c0af018202ea002c01d003e0034017835b09a6007400f800d005e0d6c16c8363001e01640028031800650aa007c01f001a0074017835b080654341d2810d03ba065c104800f050616f4a408055028a0022007c2090a2e006c40c800d2a1a04340078357033204b405f815301160c8407a84e8805f0034a8683a5021a4d649d29775013640fc37b85bd019a006c0ed800f077e066200fc01d021a007c1aa807d246d007e00e8819005e076c01882c7051218eca268047003e0e1c459854905b5007e0178209021a00c431d81db003a206416385b70a7a016c26284a3008e5134144800311621ecc1c9803307ce0a3c1e080a709120c1c15f80e9003d00ce40c82f3058d00c6017801d1032000c45882c70b9200bc0ed801d246a08243d9810d289a16dc023922704f2235408c87df2c6a097c160402f82b6008600181a0803b04343f181df231e007442192271b2e5e1c119401d801a077c02c810d2b021f8c0aa81e5003a002400a88710ded00760ef9627021a1f8c00e80e900e61bda00ec1df00065a1c00684012da60624086918f2b021f8c0128159003a0c2c0104025819a02640a780f31b3611aa00ec1df00064a0408687e302aa560402c81e5001a5b4c0c4918f1f360114075801d203e0b842568fbb22d644bc8b7901520d2042c25d803d022a05a41ce80d11825008600688d300421b8c05c402191a614b400192812d0e094403a86f31b4d007e06e82388007008406680030c1e157c9dc98212d3e007c0c6402180be01ba001c00300ce012a001c00302220332001c0030042009409d801f0176139437980a30bf9008601080258002476c0dd80028043476c120801f0cba5404557400387fa048c01080cd004a01640018006804b008400f81f080071bcc31e80210de61bf44ee808f1ab2033401281ad000500964ee81bf019a1fc417383f9040611a401280d305a201d408e402593ba06fc10180bb01223a4a010c0210de60b0c31e803102fe0574bb981f90069008600095d307f9007e1208197001a04fc05d401d801a544410a82cd00b9004e05a829901ae0264099806b0066119c0708008801718243058c6a800f01a401b4003860604b40a3400180160004001863b2189000e00e8001001616ec003800301e2483c37986f1218e01bc0479821003d001e2dd801d0002002cb1384c3097e12ec86590bd2182196408782df031e51da001c02f0b7600740058001004a001cb138f9b0026016401c81810cde512c106803b206e012441a92f7107200842cc814121821534b8a83e700ca379c1b287b30006425484c92df28c258ba01cc02f0016000401280071fce00e497b85c711fe215c01d817b030e40dc853895b04ea04d41b28b5f214202b4857403b803a0004005962700b25b4c10690a1020209d413490a721320f9c1d683b1009100e6000800b153a16ec0c386f0805f0004009817102d63f9c3379036804b00f401d8fe704863c0a003c04d000e3e1a00ec00b1f361bcc31d82df00820e52000c001004a000400e802f11666084177402f8016589c009943501023fe200ec00100b20074030806f03fa02340c54025810a5e22000c00b1f36589c4bd8000803b01bc02c862f011a0952000c6f3003a014400596271f36016401281011af6146c000804f0b0e01dca7480fc8003002c080820d0a3635ec00080b30071009600e83530f66004c02c819b005e) (q (ReplayFast.packedGroup 4 0x119c0048001002e05d40c283fc8013000400b8011001a1fcc0048103011e051c09b8059254e006401386ab2ce6004c23540198002005c0818011026e4a9c02c87f308de0062004c00d00120094011800d005600a40008059005a027c00e8001023e000c0cf402d805a0162015c00d00125b64000402580220f8c00a826305d60b92006c01f001a008e3d993b7004500063798017011e000400b8103004600942e4806c804b2694005c00b04fa181c15a4021a566008a00dc4830045005e00b801b0c76043c90780868037048c1fe4019803a00a200bc01707fa01bc2e98022802f006c3d9863b014a01ba008c0110042005c01988d3003e0d6c01280190bda0e9405585c3125e0f5c3d3968707f2113c1de85a72a61006600180330022008400b88d30056098c1738018805700cc0109687005e004401296392c4e005c00f982f06b621c49a686f701fe09cc01582eb020e0ef412e8037006a037a01bc7a5080d00be01280170c6e4fec13992da804b005c18c8033002200840178025013e57449aa91db033e049c08c82371b8100be01080170066007c4698011089e21c400c8262804b008400b8033003e0d6c02c8037004a00bc2e18124804b0084019801f0006009201bc0330042234c33780210066007c00880592db200b201ac0cf1042) (ReplayFast.packedGroup 3 0x3c00b8001019a001a000c0090002005c00583f9000a030c00140058012000400581df0022005c066846b0fe6004a001c2eb0006003400b80010016077c0048059019a0014200801102ae0064b1383f905b2217c12f81e5002a0324b41400d8002005c046963c800b0024000800b03be004400b80cd08d60fe40ad800501320baa005c01100020b6400b86f3011e0234001963d001a01640058108803318ec00b80112c4e046c9d9400d8022000416c80208013005c06680010012004416c801f256602a2004c007002e0332003c6f300360004004811900620164006800900224f64003400d8022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36826 : (runProg 6 (evenMask 217) (s36826,get4 s36826 0) p36826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h96 h104 h106 h111 h112 h123
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36826 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3204,(R Z7104 u111 111),(R u1 Z5 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R Z4371 u32 32) u96 96),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1487,(R (R Z5432 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2347 u111 111),Z6306,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u68 Z166 68),Z3489,(R Z7295 u13 13),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),(R Z4742 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1734 u42 42),(R (R Z5604 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2665 u123 123),Z6540,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z365 68),Z3727,(R Z7483 u111 111),(R u68 Z365 68)⟩,⟨Z1158,(R (R Z4980 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1945 u40 40),Z5792,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2756 53),(R Z6775 u13 13),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7792,(R u68 Z583 68)⟩,⟨Z1322,Z5202,Z1322,Z1322⟩,⟨(R u106 Z2176 106),Z6074,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2933 121),(R Z6923 u13 13),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u64 Z3266 64),(R Z7155 u111 111),(R u65 Z22 65)⟩,⟨Z885,(R (R Z4440 u32 32) u96 96),Z885,Z885⟩,⟨Z1519,Z5485,Z1519,Z1519⟩,⟨Z2412,Z6366,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z213 65),Z3545,(R (R Z7340 u13 13) u111 111),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R Z4796 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1797,(R (R Z5631 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2693,Z6594,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z427 65),Z3782,Z7567,(R u65 Z427 65)⟩,⟨Z1181,Z5009,Z1181,Z1181⟩,⟨Z1995,Z5837,Z1995,Z1995⟩,⟨(R u117 Z2788 117),(R Z6803 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z648 u78 78),Z4116,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1355,(R (R Z5246 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨(R u121 Z2973 121),Z6952,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3373,Z7193,(R u4 (R u1 Z39 1) 4)⟩,⟨Z935,(R (R Z4466 u32 32) u96 96),Z935,Z935⟩,⟨Z1568,(R (R Z5518 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6430,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z270,Z3586,(R (R Z7380 u13 13) u111 111),Z270⟩,⟨Z1107,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨(R u4 Z1834 4),Z5654,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,Z6694,Z2715,Z2715⟩⟩,⟨⟨Z512,Z3823,Z7656,Z512⟩,⟨Z1231,Z5049,Z1231,Z1231⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5962,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u117 Z2835 117),Z6846,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z710,(R (R Z4202 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1393 u123 123),Z5304,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6194,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3012 57),(R Z7019 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3422,Z7248,(R u4 Z145 4)⟩,⟨Z968,Z4638,Z968,Z968⟩,⟨Z1599,Z5584,Z1599,Z1599⟩,⟨Z2608,Z6486,Z2608,Z2608⟩⟩,⟨⟨Z322,Z3647,Z7435,Z322⟩,⟨Z1128,(R Z4895 u78 78),Z1128,Z1128⟩,⟨(R u53 Z1885 53),Z5719,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),Z6740,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z545,Z3878,(R Z7730 u111 111),Z545⟩,⟨(R u121 Z1279 121),(R (R Z5115 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6017 u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2898,Z6897,Z2898,Z2898⟩⟩,⟨⟨Z736,Z4278,Z736,Z736⟩,⟨(R Z1441 u96 96),(R (R Z5351 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2285 112),(R Z6253 u13 13),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z7059 u13 13),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3208 u128 128),(R Z7115 u111 111),(R u1 Z9 1)⟩,⟨(R u112 Z791 112),Z4419,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1497,(R (R Z5439 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2358,Z6318,Z2358,Z2358⟩⟩,⟨⟨(R u68 Z170 68),Z3498,(R Z7299 u13 13),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R Z4752 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1744,(R (R Z5617 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2669,Z6552,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z372 68),Z3733,Z7492,(R u68 Z372 68)⟩,⟨Z1163,(R (R Z4986 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u104 Z1954 104),Z5809,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2760 53),Z6780,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4026 u78 78),Z7828,(R u68 Z590 68)⟩,⟨Z1331,(R (R Z5222 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u106 Z2181 106),(R Z6090 u111 111),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2941 121),Z6932,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3321,(R Z7173 u13 13),(R u65 Z26 65)⟩,⟨Z891,(R (R Z4450 u32 32) u96 96),Z891,Z891⟩,⟨Z1535,Z5496,Z1535,Z1535⟩,⟨Z2416,Z6388,Z2416,Z2416⟩⟩,⟨⟨Z225,Z3550,(R Z7353 u13 13),Z225⟩,⟨(R u117 Z1069 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1805,(R (R Z5641 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2699,(R Z6618 u111 111),Z2699,Z2699⟩⟩,⟨⟨Z436,Z3787,Z7579,Z436⟩,⟨Z1205,Z5023,Z1205,Z1205⟩,⟨(R u104 Z2004 104),Z5858,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2807 53),Z6820,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z664,Z4126,Z664,Z664⟩,⟨Z1367,Z5265,Z1367,Z1367⟩,⟨Z2215,Z6156,Z2215,Z2215⟩,⟨(R u121 Z2977 121),Z6978,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3380,Z7200,(R u68 (R u65 Z65 65) 68)⟩,⟨Z942,Z4504,Z942,Z942⟩,⟨Z1572,Z5531,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3594,(R Z7393 u13 13),(R Z279 u78 78)⟩,⟨Z1115,(R Z4851 u78 78),Z1115,Z1115⟩,⟨(R u68 Z1853 68),Z5678,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6716,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z518,Z3837,(R Z7682 u111 111),Z518⟩,⟨Z1235,Z5058,Z1235,Z1235⟩,⟨(R u104 Z2068 104),Z5974,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u117 Z2845 117),Z6854,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z714,Z4212,Z714,Z714⟩,⟨Z1403,Z5324,Z1403,Z1403⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6208,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3052,(R Z7034 u111 111),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,(R Z7254 u111 111),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),Z4682,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1603 u96 96),(R (R Z5589 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,Z6502,Z2613,Z2613⟩⟩,⟨⟨Z329,Z3674,(R Z7450 u111 111),Z329⟩,⟨Z1135,(R (R Z4908 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u117 Z1907 117),Z5724,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R Z6748 u13 13),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3882,Z7750,(R u4 Z554 4)⟩,⟨Z1300,(R (R Z5121 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z6034,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z6905,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z743,Z4310,Z743,Z743⟩,⟨(R Z1446 u96 96),Z5403,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2316,(R Z6260 u13 13),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7066 u13 13),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3221 64),Z7128,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z4426 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1505,Z5453,Z1505,Z1505⟩,⟨(R u112 Z2376 112),Z6336,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3505,(R Z7305 u13 13),(R u68 Z174 68)⟩,⟨Z1023,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1023,Z1023⟩,⟨Z1761,(R (R Z5622 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2674,Z6562,Z2674,Z2674⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3739,Z7510,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1172,(R (R Z4990 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u104 Z1962 104),Z5816,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2780 117),Z6784,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z638,(R Z4032 u78 78),Z638,Z638⟩,⟨Z1338,(R (R Z5236 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u106 Z2185 106),(R Z6106 u13 13),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6937,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R Z7180 u13 13),(R u65 Z31 65)⟩,⟨Z901,(R (R Z4455 u32 32) u96 96),Z901,Z901⟩,⟨(R (R Z1549 u78 78) u96 96),Z5508,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2420,Z6406,Z2420,Z2420⟩⟩,⟨⟨Z248,Z3568,(R Z7360 u13 13),Z248⟩,⟨Z1088,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨Z1815,(R (R Z5645 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2704,(R Z6642 u111 111),Z2704,Z2704⟩⟩,⟨⟨Z461,Z3799,Z7597,Z461⟩,⟨Z1211,Z5032,Z1211,Z1211⟩,⟨(R u104 Z2013 104),Z5864,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2817 53),Z6829,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z668,(R (R Z4140 u32 32) u96 96),Z668,Z668⟩,⟨Z1375,Z5282,Z1375,Z1375⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6172 u13 13),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 Z2981 121),Z6983,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3386,Z7220,(R u4 (R u1 Z91 1) 4)⟩,⟨Z952,Z4592,Z952,Z952⟩,⟨Z1591,Z5555,Z1591,Z1591⟩,⟨Z2581,Z6466,Z2581,Z2581⟩⟩,⟨⟨Z290,Z3613,(R Z7408 u111 111),Z290⟩,⟨Z1119,(R Z4868 u78 78),Z1119,Z1119⟩,⟨(R u68 Z1860 68),Z5696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6721,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z531,Z3861,Z7693,Z531⟩,⟨(R u57 Z1248 57),(R (R Z5075 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5986,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z2859,(R Z6878 u111 111),Z2859,Z2859⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨(R Z1420 u32 32),(R (R Z5341 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2273 112),(R Z6224 u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3072,Z7043,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3465,(R Z7262 u111 111),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z4697,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6514,Z2639,Z2639⟩⟩,⟨⟨Z334,Z3682,(R Z7458 u111 111),Z334⟩,⟨Z1141,Z4935,Z1141,Z1141⟩,⟨(R u117 Z1914 117),Z5731,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),Z6760,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3886,Z7761,(R u4 Z561 4)⟩,⟨Z1311,(R (R Z5125 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u106 Z2164 106),Z6042,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z6910,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4320 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1471 u13 13),Z5408,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R Z2321 u13 13),(R Z6278 u13 13),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7073,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3260 u111 111) u123 123) u128 128),Z7137,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z4435 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6350,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3531,(R (R Z7329 u13 13) u111 111),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,(R (R Z5627 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2683,Z6582,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),Z3763,(R Z7528 u111 111),(R u65 Z418 65)⟩,⟨Z1177,Z5000,Z1177,Z1177⟩,⟨Z1970,Z5833,Z1970,Z1970⟩,⟨(R u117 Z2784 117),Z6794,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z644,(R Z4047 u78 78),Z644,Z644⟩,⟨Z1346,(R (R Z5242 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z6944,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R Z7186 u13 13),Z35⟩,⟨Z913,(R (R Z4462 u32 32) u96 96),Z913,Z913⟩,⟨Z1564,(R (R Z5513 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6416,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩⟩,⟨⟨Z253,Z3581,(R (R Z7367 u13 13) u111 111),Z253⟩,⟨Z1098,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨(R u4 Z1822 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,(R Z6678 u111 111),Z2709,Z2709⟩⟩,⟨⟨(R u106 Z476 106),Z3805,(R Z7640 u111 111),(R u106 Z476 106)⟩,⟨Z1221,Z5042,Z1221,Z1221⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5869,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u53 Z2821 53),Z6839,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z672,Z4190,Z672,Z672⟩,⟨(R Z1389 u123 123),Z5290,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6184,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3002 57),Z6997,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3415,Z7239,(R u68 (R u65 Z117 65) 68)⟩,⟨Z961,Z4620,Z961,Z961⟩,⟨Z1595,Z5563,Z1595,Z1595⟩,⟨Z2600,Z6480,Z2600,Z2600⟩⟩,⟨⟨Z304,Z3639,Z7430,Z304⟩,⟨Z1124,(R Z4882 u78 78),Z1124,Z1124⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6736,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z540,Z3874,(R Z7702 u111 111),Z540⟩,⟨(R u121 Z1271 121),Z5101,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2882 u40 40),Z6886,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z731 u13 13),Z4251,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1429,(R (R Z5347 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2278,(R Z6238 u13 13),Z2278,Z2278⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7053 u13 13),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3471,(R Z7284 u111 111),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),Z4726,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1703 65),(R (R Z5599 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u123 123),(R Z6524 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z345 4),Z3719,Z7466,(R u4 Z345 4)⟩,⟨Z1154,(R (R Z4966 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1929,Z5749,Z1929,Z1929⟩,⟨(R u117 Z2752 117),(R Z6768 u13 13),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3984 u78 78),Z7778,(R u68 Z574 68)⟩,⟨Z1316,Z5189,Z1316,Z1316⟩,⟨(R u106 Z2171 106),Z6054,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2928 57),Z6915,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z757 u111 111),Z4364,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1476,Z5414,Z1476,Z1476⟩,⟨(R Z2342 u111 111),(R Z6286 u13 13),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u64 Z3171 64),Z7085,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3205 u128 128),Z7108,(R u1 Z6 1)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R Z4372 u32 32) u96 96),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1490,(R (R Z5434 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2348,Z6310,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z167 68),Z3491,(R Z7296 u13 13),(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),(R Z4743 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1735,(R (R Z5605 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2666,Z6542,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z366 68),Z3729,Z7484,(R u68 Z366 68)⟩,⟨Z1160,(R (R Z4982 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1947 u40 40),Z5793,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2757 53),(R (R Z6776 u13 13) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7813,(R u68 Z586 68)⟩,⟨Z1325,Z5204,Z1325,Z1325⟩,⟨(R u106 Z2177 106),Z6076,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2934 121),(R Z6924 u13 13),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u64 Z3269 64),(R Z7164 u111 111),(R u65 Z23 65)⟩,⟨Z887,(R (R Z4446 u32 32) u96 96),Z887,Z887⟩,⟨Z1520,Z5486,Z1520,Z1520⟩,⟨Z2413,Z6370,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z214 65),Z3546,(R Z7343 u13 13),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1799,(R (R Z5638 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2694,Z6602,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z428 65),Z3783,Z7574,(R u65 Z428 65)⟩,⟨Z1182,Z5010,Z1182,Z1182⟩,⟨(R Z1998 u40 40),Z5854,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2789 117),Z6808,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z649 u78 78),Z4118,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1358,Z5254,Z1358,Z1358⟩,⟨Z2207,Z6142,Z2207,Z2207⟩,⟨(R u121 Z2974 121),Z6957,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3375,Z7197,(R u68 (R u65 Z62 65) 68)⟩,⟨Z938,(R (R Z4467 u32 32) u96 96),Z938,Z938⟩,⟨Z1569,(R (R Z5519 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6434,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3589,(R Z7388 u13 13),(R Z275 u78 78)⟩,⟨Z1110,(R Z4846 u78 78),Z1110,Z1110⟩,⟨(R u4 Z1838 4),Z5655,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,(R Z6702 u111 111),Z2716,Z2716⟩⟩,⟨⟨Z514,Z3829,(R Z7657 u111 111),Z514⟩,⟨(R Z1232 u96 96),Z5052,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5966 u13 13),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u117 Z2836 117),Z6848,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z711,(R (R Z4203 u32 32) u96 96),Z711,Z711⟩,⟨Z1394,Z5309,Z1394,Z1394⟩,⟨(R Z2266 u42 42),Z6197,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3013 57),(R Z7028 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3424,Z7250,(R u4 Z146 4)⟩,⟨Z969,Z4674,Z969,Z969⟩,⟨(R Z1600 u96 96),Z5585,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2609,Z6493,Z2609,Z2609⟩⟩,⟨⟨Z323,Z3649,(R Z7441 u111 111),Z323⟩,⟨Z1129,(R Z4898 u78 78),Z1129,Z1129⟩,⟨(R u117 Z1900 117),Z5721,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z6744,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z546,Z3879,Z7737,Z546⟩,⟨(R u121 Z1280 121),(R (R Z5116 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6018 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u104 Z2901 104),(R Z6898 u111 111),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z737,Z4282,Z737,Z737⟩,⟨(R Z1442 u96 96),Z5372,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u112 Z2287 112),(R Z6254 u13 13),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,(R Z7063 u13 13),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3209,Z7118,(R u1 Z10 1)⟩,⟨(R u112 Z793 112),(R (R Z4422 u32 32) u96 96),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1498,(R (R Z5440 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2368,Z6322,Z2368,Z2368⟩⟩,⟨⟨(R u68 Z171 68),Z3500,(R Z7302 u13 13),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1746 106),(R (R Z5619 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2670,Z6554,Z2670,Z2670⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3735,Z7502,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1164,(R (R Z4987 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1957,Z5813,Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z6781,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4027 u78 78),(R Z7843 u111 111),(R u68 Z592 68)⟩,⟨Z1335,Z5224,Z1335,Z1335⟩,⟨(R u106 Z2182 106),(R Z6092 u111 111),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2942 121),Z6934,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,(R Z7177 u13 13),(R u65 Z28 65)⟩,⟨Z895,(R (R Z4451 u32 32) u96 96),Z895,Z895⟩,⟨Z1544,Z5500,Z1544,Z1544⟩,⟨Z2417,(R Z6390 u111 111),Z2417,Z2417⟩⟩,⟨⟨Z228,Z3551,(R Z7357 u13 13),Z228⟩,⟨Z1076,(R Z4814 u78 78),Z1076,Z1076⟩,⟨Z1808,(R (R Z5642 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2700,Z6622,Z2700,Z2700⟩⟩,⟨⟨Z440,Z3789,Z7586,Z440⟩,⟨(R Z1207 u32 32),Z5025,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u104 Z2007 104),Z5859,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2808 53),Z6825,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z665,Z4127,Z665,Z665⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨Z2219,(R Z6158 u111 111),Z2219,Z2219⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6979 u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z7205,Z88⟩,⟨Z947,Z4508,Z947,Z947⟩,⟨Z1573,Z5538,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6450,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3595,(R (R Z7395 u13 13) u111 111),(R Z280 u78 78)⟩,⟨Z1116,(R Z4853 u78 78),Z1116,Z1116⟩,⟨(R u68 Z1854 68),Z5682,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6717,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z525,Z3840,Z7683,Z525⟩,⟨(R u57 Z1239 57),Z5059,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5978,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u117 Z2846 117),(R Z6866 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z715,Z4218,Z715,Z715⟩,⟨(R Z1415 u32 32),Z5325,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2270 106),Z6214,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 Z3069 64),(R Z7037 u13 13),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,Z7258,(R u4 Z154 4)⟩,⟨(R u4 Z978 4),Z4683,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1604 u96 96),(R (R Z5590 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2623,Z6506,Z2623,Z2623⟩⟩,⟨⟨Z330,Z3675,Z7451,Z330⟩,⟨Z1137,(R (R Z4924 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u117 Z1909 117),Z5728,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z6749,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3883,(R Z7751 u111 111),(R u4 Z555 4)⟩,⟨Z1302,(R (R Z5122 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z6036,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z6906,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z745,Z4315,Z745,Z745⟩,⟨Z1447,Z5404,Z1447,Z1447⟩,⟨(R Z2318 u13 13),(R Z6262 u13 13),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7070,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3237,Z7133,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4427 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1506,Z5455,Z1506,Z1506⟩,⟨(R u112 Z2377 112),(R Z6338 u111 111),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z175,Z3527,(R Z7316 u13 13),Z175⟩,⟨(R u53 Z1027 53),(R Z4778 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,(R (R Z5623 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2677,Z6564,Z2677,Z2677⟩⟩,⟨⟨Z387,Z3741,Z7512,Z387⟩,⟨Z1174,Z4994,Z1174,Z1174⟩,⟨(R u104 Z1963 104),Z5823,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2781 117),Z6789,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z639,(R Z4035 u78 78),Z639,Z639⟩,⟨Z1339,(R (R Z5238 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u106 Z2186 106),Z6110,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2946,Z6941,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z7181 u13 13),(R u65 Z32 65)⟩,⟨Z903,(R (R Z4456 u32 32) u96 96),Z903,Z903⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5509 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2421,Z6410,Z2421,Z2421⟩⟩,⟨⟨Z249,Z3575,(R Z7363 u13 13),Z249⟩,⟨Z1090,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨Z1816,(R (R Z5646 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2705,(R Z6644 u111 111),Z2705,Z2705⟩⟩,⟨⟨(R Z462 u42 42),Z3800,Z7601,(R Z462 u42 42)⟩,⟨Z1212,Z5033,Z1212,Z1212⟩,⟨Z2016,Z5865,Z2016,Z2016⟩,⟨(R u53 Z2818 53),Z6830,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z669,Z4167,Z669,Z669⟩,⟨Z1379,Z5284,Z1379,Z1379⟩,⟨(R (R Z2238 u111 111) u123 123),Z6174,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6988,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3388,(R Z7224 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z954,Z4598,Z954,Z954⟩,⟨Z1592,Z5556,Z1592,Z1592⟩,⟨Z2582,Z6468,Z2582,Z2582⟩⟩,⟨⟨Z301,Z3620,Z7413,Z301⟩,⟨Z1120,(R Z4874 u78 78),Z1120,Z1120⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5699,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2729 53),Z6727,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z532,Z3866,(R Z7694 u111 111),Z532⟩,⟨(R u121 Z1265 121),Z5088,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5989,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u64 Z2868 64),Z6879,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z725,Z4238,Z725,Z725⟩,⟨Z1422,(R (R Z5343 u32 32) u96 96),Z1422,Z1422⟩,⟨(R u112 Z2274 112),Z6226,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3076,Z7044,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3467,Z7263,(R u68 Z159 68)⟩,⟨(R u4 Z986 4),Z4708,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1694 65),(R (R Z5595 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z6518,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z335 4),Z3683,Z7459,(R u4 Z335 4)⟩,⟨Z1143,(R (R Z4939 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u117 Z1917 117),Z5738,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),(R Z6761 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z3923 u32 32) u96 96),(R Z7763 u111 111),(R u4 Z563 4)⟩,⟨Z1313,(R (R Z5126 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u106 Z2166 106),Z6046,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),Z6912,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z754 u111 111),Z4340,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1472 u13 13),Z5409,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2328,(R Z6280 u13 13),Z2328,Z2328⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7078,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3261 u111 111) u128 128),Z7141,(R u1 Z18 1)⟩,⟨Z859,(R (R Z4436 u32 32) u96 96),Z859,Z859⟩,⟨Z1510,Z5476,Z1510,Z1510⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6354,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3534,(R Z7333 u13 13),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),(R Z4793 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,(R (R Z5628 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2690,Z6586,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z421 65),Z3775,(R Z7536 u111 111),(R u65 Z421 65)⟩,⟨Z1178,Z5003,Z1178,Z1178⟩,⟨Z1975,Z5834,Z1975,Z1975⟩,⟨(R u117 Z2785 117),Z6796,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z645,(R (R Z4070 u32 32) u96 96),Z645,Z645⟩,⟨Z1347,(R (R Z5243 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨(R u57 Z2951 57),Z6946,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3357,Z7190,(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R (R Z4463 u32 32) u96 96),Z914,Z914⟩,⟨Z1565,(R (R Z5515 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6418,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩⟩,⟨⟨Z254,Z3582,(R Z7373 u13 13),Z254⟩,⟨Z1100,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u4 Z1827 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2710,(R Z6680 u111 111),Z2710,Z2710⟩⟩,⟨⟨(R u106 Z482 106),Z3806,Z7641,(R u106 Z482 106)⟩,⟨Z1224,Z5044,Z1224,Z1224⟩,⟨(R u104 Z2059 104),Z5872,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2822 53),Z6841,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z677 u13 13),Z4195,(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R Z1390 u123 123),Z5291,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2242,Z6186,Z2242,Z2242⟩,⟨(R u57 Z3003 57),(R Z6998 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3417,Z7244,(R u68 (R u65 Z118 65) 68)⟩,⟨Z964,Z4626,Z964,Z964⟩,⟨Z1596,Z5565,Z1596,Z1596⟩,⟨Z2601,(R Z6481 u111 111),Z2601,Z2601⟩⟩,⟨⟨Z310,Z3641,(R Z7431 u111 111),Z310⟩,⟨Z1125,(R Z4890 u78 78),Z1125,Z1125⟩,⟨(R u53 Z1874 53),Z5706,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6737,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z541,Z3875,(R Z7715 u111 111),Z541⟩,⟨(R u121 Z1274 121),(R (R Z5102 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u104 Z2891 104),Z6889,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z732,Z4252,Z732,Z732⟩,⟨Z1430,(R (R Z5348 u32 32) u96 96),Z1430,Z1430⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6242 u13 13),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7056 u13 13),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3472,(R Z7287 u111 111),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1706,(R (R Z5600 u32 32) u96 96),Z1706,Z1706⟩,⟨(R Z2661 u123 123),Z6526,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z346 4),Z3721,(R Z7471 u111 111),(R u4 Z346 4)⟩,⟨Z1155,Z4975,Z1155,Z1155⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨Z2753,(R Z6769 u13 13),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z577 68),(R Z3986 u78 78),(R Z7779 u111 111),(R u68 Z577 68)⟩,⟨Z1317,Z5190,Z1317,Z1317⟩,⟨(R u106 Z2173 106),Z6058,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2929 57),(R Z6917 u13 13),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z758,Z4367,Z758,Z758⟩,⟨Z1478,Z5416,Z1478,Z1478⟩,⟨(R Z2344 u111 111),Z6294,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u64 Z3173 64),Z7086,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3206 u128 128),Z7109,(R u1 Z7 1)⟩,⟨(R (R Z783 u32 32) u48 48),Z4407,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1495,(R (R Z5435 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2356,Z6312,Z2356,Z2356⟩⟩,⟨⟨(R u68 Z168 68),Z3493,(R Z7297 u13 13),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R Z4746 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1736 u42 42),(R (R Z5606 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z6544,Z2667,Z2667⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3730,(R Z7486 u111 111),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1161,(R (R Z4983 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z1948 u40 40),Z5794,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2758 53),(R Z6777 u13 13),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7824 u111 111),(R u68 Z587 68)⟩,⟨Z1326,Z5207,Z1326,Z1326⟩,⟨(R u106 Z2178 106),Z6082,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2939 121),(R Z6928 u13 13),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u64 Z3275 64),(R Z7167 u111 111),(R u65 Z24 65)⟩,⟨Z888,(R (R Z4447 u32 32) u96 96),Z888,Z888⟩,⟨Z1531,Z5487,Z1531,Z1531⟩,⟨Z2414,Z6382,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z218 65),Z3547,(R Z7349 u13 13),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R Z4801 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1802,(R (R Z5639 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2697,Z6610,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z430 65),Z3784,Z7576,(R u65 Z430 65)⟩,⟨Z1186,Z5011,Z1186,Z1186⟩,⟨(R Z2001 u40 40),Z5855,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2805,(R Z6815 u111 111),Z2805,Z2805⟩⟩,⟨⟨(R Z650 u78 78),Z4120,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1363,Z5257,Z1363,Z1363⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6967,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3376,Z7198,(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,(R (R Z4468 u32 32) u96 96),Z940,Z940⟩,⟨Z1570,(R (R Z5520 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6438 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3591,(R (R Z7389 u13 13) u111 111),(R Z276 u78 78)⟩,⟨Z1113,(R Z4848 u78 78),Z1113,Z1113⟩,⟨(R u68 Z1848 68),Z5661,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,Z6713,Z2717,Z2717⟩⟩,⟨⟨Z515,Z3830,Z7658,Z515⟩,⟨(R Z1233 u96 96),Z5053,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u104 Z2066 104),(R Z5968 u13 13),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2843 117),Z6852,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z712,(R (R Z4204 u32 32) u96 96),Z712,Z712⟩,⟨Z1397,(R (R Z5314 u32 32) u96 96),Z1397,Z1397⟩,⟨(R Z2267 u48 48),Z6202,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3014 57),(R Z7031 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3425,Z7252,(R u4 Z147 4)⟩,⟨Z970,Z4676,Z970,Z970⟩,⟨(R Z1601 u96 96),Z5586,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2610,Z6494,Z2610,Z2610⟩⟩,⟨⟨Z327,Z3651,Z7444,Z327⟩,⟨Z1131,(R Z4900 u78 78),Z1131,Z1131⟩,⟨(R u117 Z1903 117),Z5722,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z6745 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3880,(R Z7738 u111 111),(R u4 Z548 4)⟩,⟨Z1288,(R (R Z5118 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6022,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2904 104),(R Z6901 u13 13),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z739,Z4290,Z739,Z739⟩,⟨(R Z1443 u96 96),Z5394,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2295,(R Z6256 u13 13),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7064 u13 13),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3211,Z7119,(R u1 Z11 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4423 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1499,(R (R Z5441 u32 32) u96 96),Z1499,Z1499⟩,⟨(R (R Z2374 u42 42) u48 48),Z6330,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3501,(R Z7303 u13 13),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R Z4763 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z1749 106),(R (R Z5620 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2671,(R Z6558 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z377 68),Z3737,Z7503,(R u68 Z377 68)⟩,⟨Z1167,(R (R Z4988 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1959,Z5814,Z1959,Z1959⟩,⟨(R u53 Z2762 53),Z6782,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z595,(R Z4028 u78 78),(R Z7846 u111 111),Z595⟩,⟨Z1336,Z5234,Z1336,Z1336⟩,⟨(R u106 Z2183 106),Z6094,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2943 121),Z6935,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,(R Z7178 u13 13),(R u65 Z29 65)⟩,⟨Z897,(R (R Z4452 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1547 u78 78) u96 96),Z5505,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2418,Z6394,Z2418,Z2418⟩⟩,⟨⟨Z237,Z3563,(R Z7358 u13 13),Z237⟩,⟨Z1082,(R Z4822 u78 78),Z1082,Z1082⟩,⟨Z1813,(R (R Z5643 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2701,Z6634,Z2701,Z2701⟩⟩,⟨⟨Z446,Z3791,Z7588,Z446⟩,⟨(R Z1208 u32 32),Z5026,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u104 Z2009 104),Z5860,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2809 53),(R Z6826 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z666,(R (R Z4138 u32 32) u96 96),Z666,Z666⟩,⟨Z1372,Z5267,Z1372,Z1372⟩,⟨Z2224,Z6162,Z2224,Z2224⟩,⟨(R u121 Z2979 121),Z6980,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3384,(R Z7212 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z948,Z4520,Z948,Z948⟩,⟨(R Z1578 u32 32),Z5540,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2560,Z6453,Z2560,Z2560⟩⟩,⟨⟨Z281,Z3596,Z7401,Z281⟩,⟨Z1117,(R Z4854 u78 78),Z1117,Z1117⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5684,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2724 53),Z6718,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z526,Z3854,Z7688,Z526⟩,⟨(R u57 Z1242 57),(R (R Z5060 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5981,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u117 Z2847 117),Z6867,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z722,Z4222,Z722,Z722⟩,⟨Z1418,(R (R Z5327 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u106 Z2271 106),Z6218,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 Z3070 64),Z7038,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3455,Z7260,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),Z4692,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),(R (R Z5592 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6508,Z2634,Z2634⟩⟩,⟨⟨Z332,Z3677,Z7453,Z332⟩,⟨Z1138,Z4933,Z1138,Z1138⟩,⟨(R u117 Z1911 117),Z5729,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),Z6751,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3884,Z7759,(R u4 Z557 4)⟩,⟨Z1305,(R (R Z5123 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u121 Z2128 121),(R Z6038 u13 13),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6907,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z748,(R (R Z4318 u32 32) u96 96),Z748,Z748⟩,⟨Z1469,Z5405,Z1469,Z1469⟩,⟨(R Z2319 u13 13),(R Z6266 u13 13),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7071,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z7134 u111 111),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4428 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1507,Z5461,Z1507,Z1507⟩,⟨(R u106 Z2380 106),(R Z6340 u111 111),(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3528,(R (R Z7317 u13 13) u111 111),(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R Z4779 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1773,(R (R Z5624 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2678,Z6570,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z389 1),Z3749,Z7513,(R u1 Z389 1)⟩,⟨Z1175,Z4998,Z1175,Z1175⟩,⟨(R u104 Z1965 104),Z5829,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2782 117),(R Z6790 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z640,(R Z4038 u78 78),Z640,Z640⟩,⟨Z1340,(R (R Z5239 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u106 Z2187 106),Z6114,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2947 57),Z6942,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R Z7184 u13 13),(R u65 Z33 65)⟩,⟨Z908,(R (R Z4458 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5510 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6412,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩⟩,⟨⟨Z250,Z3577,(R Z7365 u13 13),Z250⟩,⟨Z1093,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1817,(R (R Z5647 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2706,Z6646,Z2706,Z2706⟩⟩,⟨⟨(R Z464 u42 42),Z3801,(R Z7615 u111 111),(R Z464 u42 42)⟩,⟨Z1215,Z5034,Z1215,Z1215⟩,⟨Z2022,Z5866,Z2022,Z2022⟩,⟨(R u53 Z2819 53),Z6834,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z670,Z4178,Z670,Z670⟩,⟨Z1381,Z5288,Z1381,Z1381⟩,⟨(R Z2239 u123 123),Z6178,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3000 57),(R Z6989 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3412,(R Z7235 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,Z4612,Z956,Z956⟩,⟨Z1593,Z5558,Z1593,Z1593⟩,⟨Z2585,Z6474,Z2585,Z2585⟩⟩,⟨⟨Z302,Z3633,(R Z7420 u111 111),Z302⟩,⟨Z1122,(R Z4875 u78 78),Z1122,Z1122⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5703,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2731 53),(R Z6732 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z535,Z3868,Z7695,Z535⟩,⟨(R u121 Z1268 121),(R (R Z5089 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2079 104),Z5990,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u64 Z2874 64),Z6884,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R Z728 u13 13),Z4242,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1423,(R (R Z5344 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u112 Z2275 112),(R Z6234 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3093,Z7049,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3469,(R Z7269 u111 111),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),Z4719,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1698 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6520,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z339 4),Z3684,Z7461,(R u4 Z339 4)⟩,⟨Z1146,(R (R Z4953 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R u117 Z2750 117),(R Z6764 u13 13),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3959,Z7764,(R u4 Z564 4)⟩,⟨Z1314,Z5147,Z1314,Z1314⟩,⟨(R u106 Z2167 106),Z6050,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2926 57),Z6913,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z755 u111 111),Z4352,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1473 u13 13),Z5411,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2330,(R (R Z6282 u13 13) u111 111),Z2330,Z2330⟩,⟨Z3158,(R Z7079 u111 111),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3263 u111 111) u123 123),(R Z7142 u111 111),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4438 u32 32) u96 96),Z864,Z864⟩,⟨Z1517,Z5478,Z1517,Z1517⟩,⟨(R u112 Z2388 112),Z6358,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3538,(R Z7334 u13 13),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),(R Z4794 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,(R (R Z5629 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2691,Z6588,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z422 65),Z3778,(R Z7549 u111 111),(R u65 Z422 65)⟩,⟨Z1179,Z5004,Z1179,Z1179⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨(R u117 Z2786 117),Z6797,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4072 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1349,(R (R Z5244 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2194,Z6130,Z2194,Z2194⟩,⟨(R u57 Z2953 57),Z6949,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3359,Z7191,(R u4 (R u1 Z37 1) 4)⟩,⟨Z915,(R (R Z4464 u32 32) u96 96),Z915,Z915⟩,⟨Z1566,(R (R Z5516 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6422,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩⟩,⟨⟨Z257,Z3583,(R (R Z7374 u13 13) u111 111),Z257⟩,⟨Z1101,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨(R u4 Z1828 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2713,Z6682,Z2713,Z2713⟩⟩,⟨⟨(R Z487 u78 78),Z3808,Z7648,(R Z487 u78 78)⟩,⟨(R Z1229 u96 96),Z5047,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5954,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u117 Z2833 117),Z6844,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z678,Z4196,Z678,Z678⟩,⟨(R Z1391 u123 123),Z5302,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6188,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z3010 57),Z7005,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3418,(R Z7245 u111 111),(R u4 Z143 4)⟩,⟨Z966,Z4628,Z966,Z966⟩,⟨Z1597,Z5576,Z1597,Z1597⟩,⟨Z2605,(R Z6482 u111 111),Z2605,Z2605⟩⟩,⟨⟨Z315,Z3644,Z7432,Z315⟩,⟨Z1126,(R Z4891 u78 78),Z1126,Z1126⟩,⟨(R u53 Z1877 53),Z5707,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2737 117),Z6738,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z543,Z3876,(R Z7724 u111 111),Z543⟩,⟨(R u121 Z1276 121),Z5112,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6010,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u104 Z2895 104),Z6890,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z733,(R (R Z4262 u32 32) u96 96),Z733,Z733⟩,⟨Z1435,(R (R Z5349 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6246 u13 13),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7057 u13 13),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3473,Z7288,(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R (R Z5602 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2662,Z6534,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z351 4),Z3725,Z7472,(R u4 Z351 4)⟩,⟨Z1156,Z4977,Z1156,Z1156⟩,⟨Z1933,Z5751,Z1933,Z1933⟩,⟨(R u53 Z2754 53),(R Z6770 u13 13),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3988 u78 78),Z7787,(R u68 Z580 68)⟩,⟨Z1319,Z5191,Z1319,Z1319⟩,⟨(R u106 Z2174 106),Z6066,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2931 121),(R Z6921 u13 13),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z779 u32 32),Z4368,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1479,(R (R Z5418 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2345 u111 111),Z6298,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u64 Z3174 64),Z7097,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3207 u128 128),Z7114,(R u1 Z8 1)⟩,⟨(R (R Z784 u32 32) u48 48),Z4416,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1496,(R (R Z5438 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2357,Z6314,Z2357,Z2357⟩⟩,⟨⟨(R u68 Z169 68),Z3495,(R Z7298 u13 13),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R Z4750 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z1743 106),(R (R Z5607 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2668,Z6550,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z371 68),Z3732,Z7491,(R u68 Z371 68)⟩,⟨Z1162,(R (R Z4985 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1949,Z5795,Z1949,Z1949⟩,⟨(R u53 Z2759 53),Z6779,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4016 u78 78),(R Z7827 u111 111),(R u68 Z589 68)⟩,⟨Z1328,(R (R Z5209 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u106 Z2180 106),Z6086,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2940 121),(R (R Z6929 u13 13) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,Z7168,(R u65 Z25 65)⟩,⟨Z890,(R (R Z4448 u32 32) u96 96),Z890,Z890⟩,⟨Z1533,Z5494,Z1533,Z1533⟩,⟨Z2415,Z6386,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z219 65),Z3548,(R (R Z7350 u13 13) u111 111),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z4809 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1803,(R (R Z5640 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2698,Z6614,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z3786,Z7578,(R u65 Z431 65)⟩,⟨(R Z1203 u32 32),Z5021,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2003,Z5856,Z2003,Z2003⟩,⟨Z2806,Z6819,Z2806,Z2806⟩⟩,⟨⟨Z663,Z4122,Z663,Z663⟩,⟨Z1365,Z5263,Z1365,Z1365⟩,⟨Z2212,Z6154,Z2212,Z2212⟩,⟨(R u121 Z2976 121),(R Z6968 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3378,(R Z7199 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,Z4502,Z941,Z941⟩,⟨Z1571,Z5529,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6440 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3593,(R (R Z7392 u13 13) u111 111),Z277⟩,⟨Z1114,(R Z4850 u78 78),Z1114,Z1114⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5677,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2718,(R Z6715 u13 13),Z2718,Z2718⟩⟩,⟨⟨Z517,Z3833,(R Z7679 u111 111),Z517⟩,⟨(R Z1234 u96 96),Z5056,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5970,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u117 Z2844 117),(R Z6853 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z713,Z4206,Z713,Z713⟩,⟨Z1398,Z5319,Z1398,Z1398⟩,⟨(R (R Z2268 u42 42) u48 48),Z6206,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z3015 57),Z7032,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,Z7253,(R u4 Z152 4)⟩,⟨(R u4 Z973 4),Z4681,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1602 u96 96),(R (R Z5587 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2611,Z6498,Z2611,Z2611⟩⟩,⟨⟨Z328,Z3671,Z7449,Z328⟩,⟨Z1134,(R Z4901 u78 78),Z1134,Z1134⟩,⟨(R u117 Z1905 117),Z5723,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z6746,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3881,Z7749,(R u4 Z551 4)⟩,⟨Z1299,(R (R Z5119 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6030,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),Z6902,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z742,Z4302,Z742,Z742⟩,⟨(R Z1445 u96 96),Z5396,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2306,(R Z6258 u13 13),Z2306,Z2306⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7065 u13 13) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3219 64),(R Z7125 u111 111),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4424 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1500,(R (R Z5442 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6334,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3503,(R (R Z7304 u13 13) u111 111),(R u68 Z173 68)⟩,⟨Z1018,(R Z4765 u78 78),Z1018,Z1018⟩,⟨(R u106 Z1755 106),(R (R Z5621 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2672,(R Z6560 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3738,(R Z7509 u111 111),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1169,(R (R Z4989 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u104 Z1961 104),Z5815,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2763 53),Z6783,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z637,(R Z4031 u78 78),(R Z7849 u111 111),Z637⟩,⟨Z1337,(R (R Z5235 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u106 Z2184 106),Z6102,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2944 121),Z6936,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R Z7179 u13 13),(R u65 Z30 65)⟩,⟨Z899,(R (R Z4454 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1548 u96 96),Z5506,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2419,Z6402,Z2419,Z2419⟩⟩,⟨⟨Z243,Z3566,(R (R Z7359 u13 13) u111 111),Z243⟩,⟨Z1087,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1087,Z1087⟩,⟨Z1814,(R (R Z5644 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2703,Z6638,Z2703,Z2703⟩⟩,⟨⟨Z452,Z3792,(R Z7594 u111 111),Z452⟩,⟨Z1209,Z5028,Z1209,Z1209⟩,⟨(R u104 Z2010 104),Z5861,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2810 53),Z6827,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z667,(R (R Z4139 u32 32) u96 96),Z667,Z667⟩,⟨Z1373,Z5281,Z1373,Z1373⟩,⟨Z2230,(R Z6170 u13 13),Z2230,Z2230⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6982,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3385,Z7217,(R u4 (R u1 Z90 1) 4)⟩,⟨Z950,Z4539,Z950,Z950⟩,⟨Z1590,Z5541,Z1590,Z1590⟩,⟨Z2576,Z6462,Z2576,Z2576⟩⟩,⟨⟨Z289,Z3606,Z7402,Z289⟩,⟨Z1118,(R Z4858 u78 78),Z1118,Z1118⟩,⟨(R u68 Z1859 68),Z5686,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6719,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z529,Z3860,Z7692,Z529⟩,⟨(R u57 Z1245 57),Z5072,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2072 104),Z5982,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2848 117),(R Z6875 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z723,Z4224,Z723,Z723⟩,⟨(R Z1419 u32 32),(R (R Z5340 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2272 106),(R Z6222 u111 111),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u64 Z3071 64),Z7042,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3456,Z7261,(R u4 Z157 4)⟩,⟨(R u4 Z982 4),Z4695,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6513,Z2635,Z2635⟩⟩,⟨⟨Z333,Z3680,Z7457,Z333⟩,⟨Z1140,Z4934,Z1140,Z1140⟩,⟨(R u117 Z1913 117),Z5730,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z6754,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3885,(R Z7760 u111 111),(R u4 Z560 4)⟩,⟨Z1310,(R (R Z5124 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u106 Z2163 106),(R Z6040 u13 13),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2920 57),Z6908,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z752,(R (R Z4319 u32 32) u96 96),Z752,Z752⟩,⟨(R Z1470 u13 13),Z5407,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2320 u13 13),(R Z6274 u13 13),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7072,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3259 u123 123) u128 128),Z7135,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4434 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1508,Z5462,Z1508,Z1508⟩,⟨Z2382,Z6342,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z202 65),Z3530,(R Z7328 u13 13),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R Z4780 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1782,(R (R Z5626 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2680,Z6574,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),Z3756,Z7522,(R u65 Z415 65)⟩,⟨Z1176,Z4999,Z1176,Z1176⟩,⟨(R u104 Z1966 104),Z5831,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2783 117),Z6791,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z641,(R Z4039 u78 78),Z641,Z641⟩,⟨Z1341,(R (R Z5241 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u106 Z2188 106),Z6118,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2948 57),(R Z6943 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R (R Z7185 u13 13) u111 111),(R u65 Z34 65)⟩,⟨Z911,(R (R Z4460 u32 32) u96 96),Z911,Z911⟩,⟨Z1553,(R (R Z5512 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u112 Z2493 112),Z6414,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z251,Z3579,(R Z7366 u13 13),Z251⟩,⟨Z1095,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1095,Z1095⟩,⟨Z1818,(R (R Z5648 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2707,Z6674,Z2707,Z2707⟩⟩,⟨⟨(R Z466 u42 42),Z3803,Z7638,(R Z466 u42 42)⟩,⟨Z1218,Z5035,Z1218,Z1218⟩,⟨(R Z2029 u111 111),Z5867,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2820 53),(R Z6836 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z671,Z4183,Z671,Z671⟩,⟨Z1384,Z5289,Z1384,Z1384⟩,⟨(R (R Z2240 u111 111) u123 123),Z6182,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3001 57),Z6992,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3413,Z7238,(R u68 (R u65 Z116 65) 68)⟩,⟨Z958,Z4616,Z958,Z958⟩,⟨Z1594,Z5562,Z1594,Z1594⟩,⟨Z2598,Z6478,Z2598,Z2598⟩⟩,⟨⟨Z303,Z3637,Z7424,Z303⟩,⟨Z1123,(R Z4880 u78 78),Z1123,Z1123⟩,⟨(R u68 Z1864 68),Z5704,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6733,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z538,Z3873,Z7701,Z538⟩,⟨(R u121 Z1270 121),Z5100,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u64 Z2877 64),(R Z6885 u13 13),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z729 u13 13),Z4250,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1424,(R (R Z5346 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2276,(R Z6236 u13 13),Z2276,Z2276⟩,⟨Z3098,(R Z7050 u111 111),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3470,(R Z7275 u111 111),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),Z4720,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1700 65),(R (R Z5597 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z6522 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z340 4),Z3686,(R Z7465 u111 111),(R u4 Z340 4)⟩,⟨Z1151,Z4960,Z1151,Z1151⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R Z6767 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3982 u78 78),(R Z7766 u111 111),(R u4 Z566 4)⟩,⟨Z1315,Z5169,Z1315,Z1315⟩,⟨(R u106 Z2169 106),Z6052,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2927 57),(R Z6914 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z756 u111 111),Z4355,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1474,Z5412,Z1474,Z1474⟩,⟨Z2339,(R (R Z6284 u13 13) u111 111),Z2339,Z2339⟩,⟨(R u64 Z3170 64),Z7080,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3265 64),Z7143,(R u65 Z21 65)⟩,⟨Z882,(R (R Z4439 u32 32) u96 96),Z882,Z882⟩,⟨Z1518,Z5480,Z1518,Z1518⟩,⟨(R u106 Z2391 106),Z6362,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u65 Z212 65),Z3540,(R Z7339 u13 13),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R Z4795 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,(R (R Z5630 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2692,(R Z6592 u111 111),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z424 65),Z3780,(R Z7558 u111 111),(R u65 Z424 65)⟩,⟨Z1180,Z5008,Z1180,Z1180⟩,⟨Z1990,Z5836,Z1990,Z1990⟩,⟨(R u117 Z2787 117),Z6798,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z647 u78 78),Z4112,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1352,(R (R Z5245 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2196,Z6134,Z2196,Z2196⟩,⟨(R u57 Z2955 57),Z6950,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3372,Z7192,(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R (R Z4465 u32 32) u96 96),Z917,Z917⟩,⟨Z1567,(R (R Z5517 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2507,Z6424,Z2507,Z2507⟩⟩,⟨⟨Z264,Z3585,(R Z7379 u13 13),Z264⟩,⟨Z1103,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u4 Z1833 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2714,(R Z6690 u111 111),Z2714,Z2714⟩⟩,⟨⟨Z493,Z3809,(R Z7649 u111 111),Z493⟩,⟨(R Z1230 u96 96),Z5048,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u104 Z2062 104),Z5958,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2834 117),(R Z6845 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z705,Z4199,Z705,Z705⟩,⟨(R Z1392 u123 123),Z5303,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6190,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3011 57),(R Z7006 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,Z7246,(R u4 Z144 4)⟩,⟨Z967,Z4632,Z967,Z967⟩,⟨Z1598,Z5583,Z1598,Z1598⟩,⟨Z2607,(R Z6484 u111 111),Z2607,Z2607⟩⟩,⟨⟨Z321,Z3645,Z7434,Z321⟩,⟨Z1127,(R Z4894 u78 78),Z1127,Z1127⟩,⟨(R u53 Z1879 53),Z5717,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z6739,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z544,Z3877,(R Z7727 u111 111),Z544⟩,⟨(R u121 Z1277 121),Z5114,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6014,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u104 Z2897 104),Z6891,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z734,(R (R Z4264 u32 32) u96 96),Z734,Z734⟩,⟨Z1436,(R (R Z5350 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6250 u13 13),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3102 u123 123),(R Z7058 u13 13),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3488,(R Z7290 u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R Z4740 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1724,(R (R Z5603 u32 32) u96 96),Z1724,Z1724⟩,⟨(R Z2663 u123 123),Z6538,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R Z7480 u111 111),(R u68 Z361 68)⟩,⟨Z1157,(R (R Z4979 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1942,Z5752,Z1942,Z1942⟩,⟨(R u53 Z2755 53),(R Z6774 u13 13),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3991 u78 78),(R Z7791 u111 111),(R u68 Z581 68)⟩,⟨Z1320,(R (R Z5195 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u106 Z2175 106),Z6070,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2932 121),(R Z6922 u13 13),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4370 u32 32) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1485,(R (R Z5431 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2346,Z6302,Z2346,Z2346⟩,⟨Z3183,Z7098,Z3183,Z3183⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36826 ok36826)
