import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s25157 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 981902372551442437) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 9371927879724791709760) (lf 1646665) (lf 1646665)) (node (lf 15570862244) (lf 8560280138883256778800) (lf 15570862244) (lf 15570862244))) (node (node (lf 1646761) (lf 98965106622469) (lf 1646761) (lf 1646761)) (node (lf 106114751766673) (lf 918836589168787514) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523139599) (lf 114355853721632) (lf 44535523139599) (lf 44535523139599)) (lf 1941709)) (node (node (lf 14161207443) (lf 105562176487470) (lf 14161207443) (lf 14161207443)) (node (lf 1581241) (lf 9298086849239174463532) (lf 1581241) (lf 1581241)) (node (lf 102762974726246480931749908) (lf 7010510423617259749390) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1040507)) (node (node (lf 14832607373) (lf 954868679756480517) (lf 14832607373) (lf 14832607373)) (node (lf 12819325087) (lf 9298086853637220974644) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 846777889042399264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 1080983766396960858) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 9371981929517390020684) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 7674737351848366751806) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9887652990688889487364) (lf 102265185689658) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170899) (lf 954875281792467020) (lf 12148170899) (lf 12148170899)) (node (lf 8191291231262545068174) (lf 891816086956720188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194343)) (node (node (lf 1252047977019793414) (lf 837768490630152197) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 105016045559987) (lf 864793387331960878) (lf 105016045559987) (lf 105016045559987)) (node (lf 48934106488855) (lf 792714901499150356) (lf 48934106488855) (lf 48934106488855)) (lf 1139548160517701820)) (node (node (lf 855771350710796430) (lf 1144019866924613637) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575921) (lf 8486367067296275890234) (lf 4362575921) (lf 4362575921)) (node (lf 14832804045) (lf 990906273405468704) (lf 14832804045) (lf 14832804045)) (lf 3457327))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 103915728511147) (lf 1135039055815114757) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 9371909876321398472788) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 8560280156475442823248) (lf 893027) (lf 893027))) (node (node (lf 927820697673220230) (lf 131951999639664) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 1144031963700510806) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448465) (lf 7674512144379207122956) (lf 14027448465) (lf 14027448465)) (lf 132507057660081)) (node (node (lf 12416393367) (lf 1135006071070359604) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1144027563506122798) (lf 68723570860085) (lf 68723570860085)) (node (lf 999917878962077846) (lf 828744798566613014) (lf 999917878962077846) (lf 999917878962077846)) (lf 3260675)) (node (node (lf 801734203301724323) (lf 1135019265209892940) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13624713411) (lf 8486484160886587736122) (lf 13624713411) (lf 13624713411)) (node (lf 17114587355) (lf 8117423167627042734118) (lf 17114587355) (lf 17114587355)) (lf 3506491))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 26941189316623) (lf 1080958479173025836) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 9371981937213971415130) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958059)) (node (node (lf 14026940559) (lf 954857688062918700) (lf 14026940559) (lf 14026940559)) (node (lf 12819259543) (lf 7896017206044386557996) (lf 12819259543) (lf 12819259543)) (node (lf 14295916691) (lf 7674701295563557027852) (lf 14295916691) (lf 14295916691)) (lf 2056371)) (node (node (lf 14698111115) (lf 1035930177937129530) (lf 14698111115) (lf 14698111115)) (node (lf 12685058221) (lf 7896044232040197341236) (lf 12685058221) (lf 12685058221)) (node (lf 1777877) (lf 8191210137324945391642) (lf 1777877) (lf 1777877)) (lf 3195157)) (node (node (lf 1368103) (lf 1135020364721520718) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 7896134310629814681664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967087313) (lf 7305766433879904206896) (lf 14967087313) (lf 14967087313)) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 1080981567239487574) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 9372026958916594040896) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 8191210153817619808312) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812045835) (lf 116557292929029) (lf 1812045835) (lf 1812045835)) (node (lf 132504104607889) (lf 1135009371282964538) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232104501263) (lf 846766896543399972) (lf 52232104501263) (lf 52232104501263)) (lf 15906480301)) (node (node (lf 10182836929063844724740) (lf 117656804573230) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 8855401020266358947884) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785989) (lf 8560081961807954444302) (lf 121510330785989) (lf 121510330785989)) (lf 2089211)) (node (node (lf 120958896783500) (lf 963875882433953856) (lf 120958896783500) (lf 120958896783500)) (node (lf 1144019871287689374) (lf 9371900851529957670964) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810525) (lf 999900278654697504) (lf 1810525) (lf 1810525)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 1144034160575987717) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 9298113889528636407886) (lf 15638143177) (lf 15638143177)) (node (lf 1908967) (lf 8117540274411494113342) (lf 1908967) (lf 1908967))) (node (node (lf 13758472331) (lf 112160790339660) (lf 13758472331) (lf 13758472331)) (node (lf 12550824099) (lf 1135019266887614540) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092016033906830) (lf 990895278759051324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055)) (node (node (lf 7895918115861830975622) (lf 864790093561856052) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 1144016568389681198) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151126) (lf 7674638249566820237332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204511707358)) (node (node (lf 999903581552427150) (lf 927853678659469317) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362543137) (lf 8486421110491804434490) (lf 4362543137) (lf 4362543137)) (node (lf 1810637) (lf 999920069864292384) (lf 1810637) (lf 1810637)) (lf 3506485))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 1144046255673950320) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 9298194957620464107604) (lf 44535388921869) (lf 44535388921869)) (lf 909387)) (node (node (lf 1140973581) (lf 139648580960261) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 1080990365010231398) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 990868890009731084) (lf 132505178579089) (lf 132505178579089)) (lf 1085498367919390896)) (node (node (lf 14564139161) (lf 1144013270459334708) (lf 14564139161) (lf 14564139161)) (node (lf 68723839311917) (lf 1135024762163740718) (lf 68723839311917) (lf 68723839311917)) (node (lf 48934106603545) (lf 7674638250666331865110) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 10773096719422698307588) (lf 1144026464598868044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161633475) (lf 8855473085556978401338) (lf 14161633475) (lf 14161633475)) (node (lf 17114587343) (lf 8191345251910836518950) (lf 17114587343) (lf 17114587343)) (lf 3178821))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 105563719991342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301381) (lf 9298240003512342544486) (lf 121510062301381) (lf 121510062301381)) (lf 1941613)) (node (node (lf 936845489248256140) (lf 1035922479140667397) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 104465954128022) (lf 7896044227642150830124) (lf 104465954128022) (lf 104465954128022)) (node (lf 14698569923) (lf 7674737324360576057356) (lf 14698569923) (lf 14698569923)) (lf 8389566517)) (node (node (lf 120407194820747) (lf 1135009369000722437) (lf 120407194820747) (lf 120407194820747)) (node (lf 9298023808194401697964) (lf 9371783757939645825076) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1777817) (lf 8560226083593100328986) (lf 1777817) (lf 1777817)) (lf 3211543)) (node (node (lf 10847144904496058220550) (lf 1144027564110495822) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 9371873836529263165504) (lf 56630687948871) (lf 56630687948871)) (node (lf 14899970256) (lf 8560145030894435418160) (lf 14899970256) (lf 14899970256)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 1135024762902249558) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 9298113888429124780108) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 8191291218610912624696) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2885804043) (lf 138547525812229) (lf 2885804043) (lf 2885804043)) (node (lf 1080969475564863632) (lf 954868684722700352) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609573945547) (lf 855780692867924016) (lf 122609573945547) (lf 122609573945547)) (lf 7584211023)) (node (node (lf 14295408787) (lf 131948911902725) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 119311307415701) (lf 7305793436785970806798) (lf 119311307415701) (lf 119311307415701)) (lf 8389566557)) (node (node (lf 122606218076311) (lf 1035933476472012864) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592313) (lf 9298140896832749518900) (lf 4362592313) (lf 4362592313)) (node (lf 68725718556749) (lf 936853181466918944) (lf 68725718556749) (lf 68725718556749)) (lf 3309863))) (node (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1080990363332509798) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 8855419053356566134862) (lf 6107553867) (lf 6107553867)) (node (lf 15638257865) (lf 7674737355146901635140) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758734477) (lf 116558836432901) (lf 13758734477) (lf 13758734477)) (node (lf 31339638464533) (lf 1135020366399242318) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 1130525565012131902) (lf 62127843418185) (lf 62127843418185)) (lf 7584194609)) (node (node (lf 3825410071) (lf 963869285364187188) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 981890277923356718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441748119) (lf 8560117993903508357140) (lf 119311441748119) (lf 119311441748119)) (lf 8523849841)) (node (node (lf 158333969637392) (lf 963882476215304197) (lf 158333969637392) (lf 158333969637392)) (node (lf 106115557171377) (lf 8486430117691059191866) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980353229) (lf 8117396144929766834212) (lf 16980353229) (lf 16980353229)) (lf 3227961))) (node (node (node (lf 139269) (lf 3473779) (lf 139269) (lf 139269)) (node (lf 6936768500368374268044) (lf 1144052852273938439) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 9372081013107238862932) (lf 44535388872717) (lf 44535388872717)) (lf 614443)) (node (node (lf 2214731789) (lf 94567060062252) (lf 2214731789) (lf 2214731789)) (node (lf 828761849185206420) (lf 1144046257351671920) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728595) (lf 7231916387398939181068) (lf 1728595) (lf 1728595)) (lf 958547)) (node (node (lf 1270046982567772170) (lf 927843783054671877) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103916399665325) (lf 1144034160575987758) (lf 103916399665325) (lf 103916399665325)) (node (lf 1549287205854838808) (lf 8191210135125922136086) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3293449)) (node (node (lf 11342749859) (lf 963883579015348302) (lf 11342749859) (lf 11342749859)) (node (lf 11953868501719538221060) (lf 9372026955618059157562) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140202699612375) (lf 7674674293757002055728) (lf 140202699612375) (lf 140202699612375)) (lf 3293509))) (node (node (node (lf 1187973) (lf 3408255) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 139648580960302) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 138001326563388) (lf 130305886822541) (lf 130305886822541)) (lf 8389501005)) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 9371783753541599313964) (lf 1515577) (lf 1515577)) (node (lf 51133264076869) (lf 7674512145478718750734) (lf 51133264076869) (lf 51133264076869)) (lf 7986798679)) (node (node (lf 12684845205) (lf 1144016568860000314) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956079) (lf 8043645206227906461748) (lf 69823350956079) (lf 69823350956079)) (node (lf 51133398212635) (lf 828759092217905184) (lf 51133398212635) (lf 51133398212635)) (lf 3326231)) (node (node (lf 1035920284480454790) (lf 1080980467727859796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768159698950) (lf 9298113881832055013440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811075) (lf 8560172052492199690288) (lf 811075) (lf 811075)) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 1035947767908483077) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 9371909871923351961676) (lf 14027399367) (lf 14027399367)) (node (lf 127558852591782) (lf 8117459208518689669180) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 11476885643) (lf 10604306478) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 1080969474289303616) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491847) (lf 846777891659677752) (lf 131406606491847) (lf 131406606491847)) (lf 7449927727)) (node (node (lf 7822230218758660702340) (lf 138547525812270) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665754) (lf 9372026947921477763116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990910679573102740) (lf 7674737325460087685134) (lf 990910679573102740) (lf 990910679573102740)) (lf 139105000063196)) (node (node (lf 105014031999119) (lf 1135012667535654917) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222010417) (lf 9298239976024551850036) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810651) (lf 990899676335603744) (lf 1810651) (lf 1810651)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3441003) (lf 1220741) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 1135033558995271782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 9372026966613175435342) (lf 13758980235) (lf 13758980235)) (node (lf 1908937) (lf 8191291225207982391364) (lf 1908937) (lf 1908937))) (node (node (lf 9961593089371192508422) (lf 126454441230341) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025196665124454420) (lf 1135023664934125652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178595533) (lf 639588115048153100) (lf 132505178595533) (lf 132505178595533)) (lf 7583965233)) (node (node (lf 5972893717) (lf 1080962874132037637) (lf 5972893717) (lf 5972893717)) (node (lf 35738222026805) (lf 1135019264605519918) (lf 35738222026805) (lf 35738222026805)) (node (lf 118211661586583) (lf 8560226080294565445652) (lf 118211661586583) (lf 118211661586583)) (lf 211114689265728)) (node (node (lf 11208532131) (lf 1035940073541779532) (lf 11208532131) (lf 11208532131)) (node (lf 106115624272048) (lf 8855392020763685584954) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364451407) (lf 8117504231320823922724) (lf 69825364451407) (lf 69825364451407)) (lf 3359035))) (node (node (node (lf 204817) (lf 3449251) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 837764099294576684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 9298194958719975735382) (lf 59928551661581) (lf 59928551661581)) (lf 1941707)) (node (node (lf 5436088337) (lf 864785695381127212) (lf 5436088337) (lf 5436088337)) (node (lf 12416606359) (lf 1144008871808188460) (lf 12416606359) (lf 12416606359)) (node (lf 6107586579) (lf 8191147079233580695564) (lf 6107586579) (lf 6107586579)) (lf 811091)) (node (node (lf 14698143899) (lf 963872583899070522) (lf 14698143899) (lf 14698143899)) (node (lf 106115557138605) (lf 1144046255204073518) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777879) (lf 6789194537325686030362) (lf 1777879) (lf 1777879)) (lf 3162383)) (node (node (lf 99517413531813) (lf 1080977167783411717) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 8043699256020504772672) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699579551) (lf 7231970450385677025328) (lf 140202699579551) (lf 140202699579551)) (lf 3342663))) (node (node (node (lf 1253521) (lf 3539327) (lf 1253521) (lf 1253521)) (node (lf 62126769446959) (lf 1080962877219536948) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 846759199962005526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980517101)) (node (node (lf 12013707411) (lf 1144008872412823596) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937216536) (lf 8855355984270085161004) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 102762974726248130400632900) (lf 936826793187606542) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1769656)) (node (node (lf 14832607387) (lf 918839886160166976) (lf 14832607387) (lf 14832607387)) (node (lf 140200686117051) (lf 9371810779537410097204) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584816600607743361050) (lf 936845484885409824) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244321)) (node (node (lf 3825541159) (lf 1135023663390621780) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 9298122889031309770816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15637979301) (lf 8117504237917893689392) (lf 15637979301) (lf 15637979301)) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 3825606697) (lf 981902375571374166) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 9298194946625347829824) (lf 4899528773) (lf 4899528773)) (node (lf 15839297700) (lf 8560289146082511536176) (lf 15839297700) (lf 15839297700))) (node (node (lf 7379454317793767374980) (lf 105562176487429) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132504104607917) (lf 927843788423544890) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232238784583) (lf 120952923586592) (lf 52232238784583) (lf 52232238784583)) (lf 1941677)) (node (node (lf 12013756563) (lf 112159246352430) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 8855392013067104190508) (lf 1515689) (lf 1515689)) (node (lf 102762974726248130400518164) (lf 8117315068041846112270) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1007707)) (node (node (lf 103364428988556) (lf 954868683044978752) (lf 103364428988556) (lf 103364428988556)) (node (lf 17114325179) (lf 9371873829932193398836) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 855785088431357984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 1135026961187028997) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 9298239989218691383372) (lf 15638012101) (lf 15638012101)) (node (lf 1621353597059530792) (lf 8117459209618201296958) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9887797105876965343236) (lf 105563719991301) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1532083) (lf 963882481047224396) (lf 1532083) (lf 1532083)) (node (lf 8781587041621250719886) (lf 1130512370738184252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114734831)) (node (node (lf 10671562903) (lf 837768495797583924) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559979) (lf 1035930175722176558) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641372183) (lf 828743699054985236) (lf 52232641372183) (lf 52232641372183)) (lf 2089087)) (node (node (lf 999886538786652302) (lf 1144019867394883648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575905) (lf 8855301948771138011194) (lf 4362575905) (lf 4362575905)) (node (lf 16980353237) (lf 999913472794427424) (lf 16980353237) (lf 16980353237)) (lf 3375413))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1135039056419192944) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 8855419056655101018196) (lf 14698504331) (lf 14698504331)) (node (lf 1007725) (lf 8560289163674697580624) (lf 1007725) (lf 1007725))) (node (node (lf 927828394321764486) (lf 138549069316101) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 99517816152213) (lf 1080983767940464730) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 6493929530858903093260) (lf 14027432137) (lf 14027432137)) (lf 132506789224625)) (node (node (lf 14563877015) (lf 1135006071204577332) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 1080980466318344238) (lf 68723570860077) (lf 68723570860077)) (node (lf 999917328870719638) (lf 990874387567869974) (lf 999917328870719638) (lf 999917328870719638)) (lf 3416479)) (node (node (lf 1351717) (lf 1135019265344110668) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 8855419042361449857082) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 8191210143922015158310) (lf 14967070879) (lf 14967070879)) (lf 3522875))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 34637904994319) (lf 1135001674701570092) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 9298239996915272777818) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056395)) (node (node (lf 11879456909) (lf 963864887317676076) (lf 11879456909) (lf 11879456909)) (node (lf 12013854871) (lf 9297969755648862617644) (lf 12013854871) (lf 12013854871)) (node (lf 14698602707) (lf 8191210129628363997196) (lf 14698602707) (lf 14698602707)) (lf 1728691)) (node (node (lf 14698373275) (lf 1080966172666970117) (lf 14698373275) (lf 14698373275)) (node (lf 139100905971885) (lf 8486340042399976734772) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564368585) (lf 7305793443383040573466) (lf 14564368585) (lf 14564368585)) (lf 3277077)) (node (node (lf 56628003282983) (lf 1135020364855738446) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 8043708263219759530048) (lf 1630279) (lf 1630279)) (node (lf 14967054545) (lf 7674701315354766327856) (lf 14967054545) (lf 14967054545)) (lf 3408207)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 1080981567373705302) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 9372081002112122585152) (lf 5436416069) (lf 5436416069)) (node (lf 108203214755541699262988326) (lf 7305793459875714990136) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2885787659) (lf 119855827861509) (lf 2885787659) (lf 2885787659)) (node (lf 864788446778294416) (lf 1144016570537721914) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644900102929465414) (lf 846767996055027750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1957999)) (node (node (lf 10182981044251920580612) (lf 119855827861550) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622745) (lf 9298122878036193493036) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 7305766415188206534670) (lf 117112149942421) (lf 117112149942421)) (lf 2056411)) (node (node (lf 120958896734348) (lf 981890277923356677) (lf 120958896734348) (lf 120958896734348)) (node (lf 1581121) (lf 9298122882434240004148) (lf 1581121) (lf 1581121)) (node (lf 51133398294605) (lf 936852081955274784) (lf 51133398294605) (lf 51133398294605)) (lf 3211559))) (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1144034161046044762) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 9371900865823608832078) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 8191327250706466537534) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 113260301500421) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 1144026466142371916) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 999902478013808700) (lf 1712209) (lf 1712209)) (lf 17114718415)) (node (node (lf 1253401) (lf 918833285130780677) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 918839882200645678) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038389123694614) (lf 8117360107336654782484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204511707326)) (node (node (lf 1297071879269580816) (lf 927853682484691020) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362477601) (lf 8855355991966666555450) (lf 4362477601) (lf 4362477601)) (node (lf 2072797) (lf 7010555471708161441828) (lf 2072797) (lf 2072797)) (lf 3522869))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 1144046255808168048) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 9371981933915436531796) (lf 42336231399437) (lf 42336231399437)) (lf 909355)) (node (node (lf 2214731791) (lf 139648581017726) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 1135033560538775654) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 7674584201973245181964) (lf 16174948553) (lf 16174948553)) (lf 1085498367650955440)) (node (node (lf 1269787) (lf 864793387331960837) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 1144031961552699438) (lf 68723570810925) (lf 68723570810925)) (node (lf 1549287205854937160) (lf 8117360108436166410262) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3211529)) (node (node (lf 10773132748219717271556) (lf 954876376337989637) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 9298194943326812946490) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 6936804530807277813808) (lf 14966972575) (lf 14966972575)) (lf 3195205))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 113260301500462) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 9372026979807314968678) (lf 114912724033677) (lf 114912724033677)) (lf 8389533805)) (node (node (lf 1204243) (lf 1080958476085460997) (lf 1204243) (lf 1204243)) (node (lf 101167016493206) (lf 8486340038001930223660) (lf 101167016493206) (lf 101167016493206)) (node (lf 14698569875) (lf 8117459182130410602508) (lf 14698569875) (lf 14698569875)) (lf 7852433461)) (node (node (lf 120409073901723) (lf 1135009369605242938) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 7600923348458071916596) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 792723697592205344) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 10847144907794593103878) (lf 981901273039798277) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 7896161332227578953792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14899937488) (lf 7305793455477668479024) (lf 14899937488) (lf 14899937488)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1144031961552699397) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9371900864724097204300) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 8117423179721670639676) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9597722763) (lf 139647037456389) (lf 9597722763) (lf 9597722763)) (node (lf 1080969475564830864) (lf 963875883977457728) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 122609573945543) (lf 936845486160740400) (lf 122609573945543) (lf 122609573945543)) (lf 7584210991)) (node (node (lf 12147957909) (lf 131950321729582) (lf 12147957909) (lf 12147957909)) (node (lf 34638576115739) (lf 9371927868729675431980) (lf 34638576115739) (lf 34638576115739)) (node (lf 990910679573217476) (lf 7674728318260832927758) (lf 990910679573217476) (lf 990910679573217476)) (lf 8389501021)) (node (node (lf 105014032031887) (lf 1080969471201902597) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356162593) (lf 9371927873127721943092) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 999903577189629984) (lf 14832853205) (lf 14832853205)) (lf 3326247))) (node (node (node (lf 303109) (lf 3342697) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 1080990363466727526) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 9298140911126400680014) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 8117459212916736180292) (lf 15638257833) (lf 15638257833))) (node (node (lf 7527046280383705464964) (lf 117658348077061) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 1144027565653999694) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396576851988690042896) (lf 990906273875329104) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7584161873)) (node (node (lf 5972893719) (lf 981883680853491717) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 1080969471201902638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610110881943) (lf 8191210134026410508308) (lf 122610110881943) (lf 122610110881943)) (lf 8523849793)) (node (node (lf 1297071879269580816) (lf 981896874993221637) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 869299194305118384) (lf 9298086856935755857978) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826911) (lf 7674701308757696561188) (lf 1826911) (lf 1826911)) (lf 3277113))) (node (node (node (lf 204805) (lf 3506547) (lf 204805) (lf 204805)) (node (lf 8707709976289488486564) (lf 1144052852877934716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625501773) (lf 8855419057754612645974) (lf 59929625501773) (lf 59929625501773)) (lf 109412288176133264657432618)) (node (node (lf 3288473613) (lf 810742499986800684) (lf 3288473613) (lf 3288473613)) (node (lf 846776247694688404) (lf 1144052854421438588) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5839167571) (lf 7305703363693911605260) (lf 5839167571) (lf 5839167571)) (lf 1007735)) (node (node (lf 10671579283) (lf 927843786880041018) (lf 10671579283) (lf 10671579283)) (node (lf 12685107381) (lf 1080990361923141678) (lf 12685107381) (lf 12685107381)) (node (lf 1549287205720621080) (lf 8117504223624242528278) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3326217)) (node (node (lf 99517413499043) (lf 981897974504865797) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 9372080998813587701818) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245034143) (lf 8117396151526836600880) (lf 122610245034143) (lf 122610245034143)) (lf 3342661))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 35737416622125) (lf 837768497341087796) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 846753702403866636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389500973)) (node (node (lf 3422740499) (lf 1135001673158066220) (lf 3422740499) (lf 3422740499)) (node (lf 11511056563710483300376) (lf 8855301941074556616748) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 51133264076821) (lf 7305586271203111387150) (lf 51133264076821) (lf 51133264076821)) (lf 15638143161)) (node (node (lf 14832328853) (lf 1144016568994218042) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705583) (lf 8486367063997741006900) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 846773490995822624) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162395)) (node (node (lf 1384489) (lf 1080980467862077524) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 9371900858127027437632) (lf 118211393167559) (lf 118211393167559)) (node (lf 811043) (lf 7674737344151785357360) (lf 811043) (lf 811043)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 1035947770123173978) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 8855419052257054507084) (lf 14564270279) (lf 14564270279)) (node (lf 130857387475110) (lf 8117504244514963456060) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 13624369291) (lf 98966650126341) (lf 13624369291) (lf 13624369291)) (node (lf 1482931) (lf 1135012669817847872) (lf 1482931) (lf 1482931)) (node (lf 122609439662223) (lf 990893079735795768) (lf 122609439662223) (lf 122609439662223)) (lf 8523735119)) (node (node (lf 1237015) (lf 139646432821253) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 9372080991117006307372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1761367) (lf 8117459183229922230286) (lf 1761367) (lf 1761367)) (lf 139105000063164)) (node (node (lf 122606218043535) (lf 1135012668140126272) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222010401) (lf 9372026952319524274228) (lf 35738222010401) (lf 35738222010401)) (node (lf 139103053766869) (lf 936857579513495584) (lf 139103053766869) (lf 139103053766869)) (lf 3506477))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 1144040757645852677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 9372081009808703979598) (lf 13893198019) (lf 13893198019)) (node (lf 1908905) (lf 8117504250012521594950) (lf 1908905) (lf 1908905))) (node (node (lf 113810124972175) (lf 126454441500774) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025198314593222676) (lf 1144030864188883028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448521) (lf 7674485122781442850828) (lf 14027448521) (lf 14027448521)) (lf 111225344864161882050265136)) (node (node (lf 3825475609) (lf 1080962875541815348) (lf 3825475609) (lf 3825475609)) (node (lf 35738222026797) (lf 1144026463994478638) (lf 35738222026797) (lf 35738222026797)) (node (lf 999917878962176198) (lf 8117540251321749930004) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162371)) (node (node (lf 11476967587) (lf 1080976068271767557) (lf 11476967587) (lf 11476967587)) (node (lf 106115490054320) (lf 9298113878533520130106) (lf 106115490054320) (lf 106115490054320)) (node (lf 69825364418639) (lf 8117360117232259432486) (lf 69825364418639) (lf 69825364418639)) (lf 3391803))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 864785697058848812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59929625468941) (lf 9298239994716249522262) (lf 59929625468941) (lf 59929625468941)) (lf 1941675)) (node (node (lf 5436219409) (lf 864785695515344940) (lf 5436219409) (lf 5436219409)) (node (lf 12819308711) (lf 6862999537914772619308) (lf 12819308711) (lf 12819308711)) (node (lf 14430150867) (lf 8560081960708442816524) (lf 14430150867) (lf 14430150867)) (lf 811059)) (node (node (lf 12550627475) (lf 981886979388424197) (lf 12550627475) (lf 12550627475)) (node (lf 12953559221) (lf 1144052852273938478) (lf 12953559221) (lf 12953559221)) (node (lf 14564384969) (lf 7674638252865355120666) (lf 14564384969) (lf 14564384969)) (lf 3211535)) (node (node (lf 11611218085) (lf 1080977169192976462) (lf 11611218085) (lf 11611218085)) (node (lf 13758963909) (lf 8855355995265201438784) (lf 13758963909) (lf 13758963909)) (node (lf 140202699514015) (lf 7674692308155511570480) (lf 140202699514015) (lf 140202699514015)) (lf 3375437))) (node (node (node (lf 1384593) (lf 3309953) (lf 1384593) (lf 1384593)) (node (lf 62126769446957) (lf 1135006072748081204) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 846761398985261082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933)) (node (node (lf 14161191059) (lf 98965106622510) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 9298077842039919706156) (lf 12953526453) (lf 12953526453)) (node (lf 102762089264516544363790356) (lf 990869989521358862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 15571026104)) (node (node (lf 12684796045) (lf 927847081589604357) (lf 12684796045) (lf 12684796045)) (node (lf 12953575583) (lf 9298077846437966217268) (lf 12953575583) (lf 12953575583)) (node (lf 104576584825607806998102042) (lf 990888681219162144) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277089)) (node (node (lf 7046766631) (lf 1144030862041055237) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 9371909865326282195008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15839592644) (lf 8191291214212866113584) (lf 15839592644) (lf 15839592644)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 1035945571099918422) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 9371981922920320254016) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 7674692312553558081592) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 112159246352389) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 1035930179480633402) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523106831) (lf 127550328954912) (lf 44535523106831) (lf 44535523106831)) (lf 16980484301)) (node (node (lf 14161240211) (lf 113258757996590) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 9298113870836938735660) (lf 1515673) (lf 1515673)) (node (lf 119311307530437) (lf 7674638246268285353998) (lf 119311307530437) (lf 119311307530437)) (lf 1007675)) (node (node (lf 120956615032972) (lf 954868683179196480) (lf 120956615032972) (lf 120956615032972)) (node (lf 140200551866527) (lf 8855392017465150701620) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224362949183415074970) (lf 936849882931986464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260709))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1135026961791287386) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 9372026965513663807564) (lf 14564335817) (lf 14564335817)) (node (lf 1621357445551554600) (lf 8191246185913173721150) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9887797121270329483268) (lf 105563720572992) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466531) (lf 981896879556739148) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297806) (lf 936852083230507068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194319)) (node (node (lf 14429659287) (lf 864790088797028357) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 1080966172666970158) (lf 105016045559963) (lf 105016045559963)) (node (lf 65426780905495) (lf 6789194534027151147028) (lf 65426780905495) (lf 65426780905495)) (lf 115457101795695841518534718)) (node (node (lf 999903581552459926) (lf 1144019866924613639) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953509409) (lf 9298023806540972556346) (lf 35737953509409) (lf 35737953509409)) (node (lf 1810645) (lf 1044949469739221024) (lf 1810645) (lf 1810645)) (lf 3424565))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1135039056553410672) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 9298140914424935563348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 893003)) (node (node (lf 927828394254614662) (lf 138549069389948) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103916265447589) (lf 1135026963469008986) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 792710503452639244) (lf 16174948557) (lf 16174948557)) (lf 1085498367919587536)) (node (node (lf 12416393365) (lf 1144013269854748677) (lf 12416393365) (lf 12416393365)) (node (lf 35738221977645) (lf 1135023662652096558) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777753) (lf 7305658333195195957270) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 29140078370853) (lf 1144026463994478597) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 9298140900131284402234) (lf 13624729795) (lf 13624729795)) (node (lf 17114587351) (lf 8117459196424061763622) (lf 17114587351) (lf 17114587351)) (lf 3350935))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 25841409253391) (lf 1144008873956327468) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 9372026973210245202010) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1663147)) (node (node (lf 14026940557) (lf 981879282806915077) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 9371756731943835041836) (lf 12819161239) (lf 12819161239)) (node (lf 14430134467) (lf 7305793435686459179020) (lf 14430134467) (lf 14430134467)) (lf 16778936498)) (node (node (lf 120407194820755) (lf 1080966174076698682) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091061) (lf 8855274923874838855732) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 8191237158922709663770) (lf 14564368537) (lf 14564368537)) (lf 3326229)) (node (node (lf 10846892702916925472774) (lf 1144027563506122757) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 47834058006599) (lf 8855365002464456196160) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832836817) (lf 8117423173124600873008) (lf 14832836817) (lf 14832836817)) (lf 3440975)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 1135024762163740677) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 9371873843126332932172) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 8117459206319666413624) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5033271307) (lf 126452897726469) (lf 5033271307) (lf 5033271307)) (node (lf 1080969475564863656) (lf 918839887703670848) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 100949364644900102929465358) (lf 1130506871703568422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584211047)) (node (node (lf 83418980840614172431630340) (lf 126452763508782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526441) (lf 9371909854331165917228) (lf 12953526441) (lf 12953526441)) (node (lf 121510599237829) (lf 8117423154432903200782) (lf 121510599237829) (lf 121510599237829)) (lf 2056379)) (node (node (lf 87421577519247) (lf 981890280943468608) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356228145) (lf 9371909858729212428340) (lf 35738356228145) (lf 35738356228145)) (node (lf 68725718605909) (lf 990895278289027104) (lf 68725718605909) (lf 68725718605909)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1144034161180262490) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 8855401038958056620110) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 8191345265104976052286) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611021453) (lf 113260301951054) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 954876381304094798) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 1044938474623098940) (lf 62127843434573) (lf 62127843434573)) (lf 1974385)) (node (node (lf 1677910037) (lf 927840484519739397) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 927847081589604398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110882003) (lf 8560081965106489327636) (lf 122610110882003) (lf 122610110882003)) (lf 140204511576254)) (node (node (lf 158331889188880) (lf 954875276826345477) (lf 158331889188880) (lf 158331889188880)) (node (lf 106115691421873) (lf 9298077849736501100602) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832804045) (lf 7674638258362913259556) (lf 14832804045) (lf 14832804045)) (lf 3178809))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 1144052852273938437) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688525) (lf 9298239993616737894484) (lf 51132458688525) (lf 51132458688525)) (lf 811083)) (node (node (lf 3288473615) (lf 139648581034110) (lf 3288473615) (lf 3288473615)) (node (lf 846777897163571364) (lf 1144040759793533030) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16174948497) (lf 7674593209172499939340) (lf 16174948497) (lf 16174948497)) (lf 1085497268139327664)) (node (node (lf 50031738707987) (lf 864793392096739386) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557187757) (lf 1080983764853276718) (lf 106115557187757) (lf 106115557187757)) (node (lf 12691760790363645214744) (lf 7305766419586253045782) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227913)) (node (node (lf 95119098552483) (lf 954876379760590926) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926090784102505085681668) (lf 9371981919621785370682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 7010591507102250238000) (lf 17114587295) (lf 17114587295)) (lf 3227973))) (node (node (node (lf 1384583) (lf 3359103) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 131951999451182) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 9372081023002843512934) (lf 121510062301325) (lf 121510062301325)) (lf 7584194637)) (node (node (lf 1543675923) (lf 1080958477495304236) (lf 1543675923) (lf 1543675923)) (node (lf 104465954029718) (lf 8855274919476792344620) (lf 104465954029718) (lf 104465954029718)) (node (lf 8043744303020015894674) (lf 8117504218126684389388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523800679)) (node (node (lf 8043618172539877081226) (lf 1135009369739460666) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 7822284277342989189172) (lf 35738356244527) (lf 35738356244527)) (node (lf 52233044189259) (lf 990882084149297184) (lf 52233044189259) (lf 52233044189259)) (lf 3277079)) (node (node (lf 11342766243) (lf 1035944469373550597) (lf 11342766243) (lf 11342766243)) (node (lf 98531217785703672605851654) (lf 8043735284817523802176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14765719760) (lf 7674728336952530599984) (lf 14765719760) (lf 14765719760)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 1144031962022789206) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 8855401037858544992332) (lf 7047159881) (lf 7047159881)) (node (lf 130857454854342) (lf 8191210156016643063868) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 10403029131) (lf 94568603549701) (lf 10403029131) (lf 10403029131)) (node (lf 8855301943827363070096) (lf 981890282486972480) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 114912858267791) (lf 936845487771353136) (lf 114912858267791) (lf 114912858267791)) (lf 8523735143)) (node (node (lf 14295441557) (lf 138546786975749) (lf 14295441557) (lf 14295441557)) (node (lf 32439015923739) (lf 9371981911925203976236) (lf 32439015923739) (lf 32439015923739)) (node (lf 990910679573217428) (lf 8117450176030667472910) (lf 990910679573217428) (lf 990910679573217428)) (lf 8389369917)) (node (node (lf 122606218076303) (lf 1080969472611582016) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592305) (lf 9298194940028278063156) (lf 4362592305) (lf 4362592305)) (node (lf 14832853197) (lf 891820483057057824) (lf 14832853197) (lf 14832853197)) (lf 3375405))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 1135033558256893957) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 9371927887421373104206) (lf 13758980291) (lf 13758980291)) (node (lf 1974505) (lf 8191246189211708604484) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 117658348478550) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 981901277603250260) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226540187664) (lf 999920070199853148) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7584161841)) (node (node (lf 2214797333) (lf 981883683873701940) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 1135012667535654958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441649815) (lf 8117450179329202356244) (lf 119311441649815) (lf 119311441649815)) (lf 8523751489)) (node (node (lf 2617548835) (lf 981896878013235276) (lf 2617548835) (lf 2617548835)) (node (lf 106115624304824) (lf 9371873833230728282170) (lf 106115624304824) (lf 106115624304824)) (node (lf 52232909938767) (lf 8191210142822503530532) (lf 52232909938767) (lf 52232909938767)) (lf 3309881))) (node (node (node (lf 335877) (lf 3539315) (lf 335877) (lf 335877)) (node (lf 8707655931444491223180) (lf 94568603566124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 9298140915524447191126) (lf 51132727140365) (lf 51132727140365)) (lf 1958125)) (node (node (lf 5435957261) (lf 837764097751072812) (lf 5435957261) (lf 5435957261)) (node (lf 846777897163456660) (lf 864785690750468140) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107603027) (lf 7674638245168773726220) (lf 6107603027) (lf 6107603027)) (lf 974947)) (node (node (lf 10671579275) (lf 954865384644313146) (lf 10671579275) (lf 10671579275)) (node (lf 12685107373) (lf 1135033558256893998) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 8191345243114743496726) (lf 14564384981) (lf 14564384981)) (lf 3195149)) (node (node (lf 11611185315) (lf 981897977524863054) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 7822338327135587500096) (lf 13758931139) (lf 13758931139)) (node (lf 140202699612319) (lf 8191183127821809025072) (lf 140202699612319) (lf 140202699612319)) (lf 3162439))) (node (node (node (lf 1384581) (lf 3473791) (lf 1384581) (lf 1384581)) (node (lf 62125695688749) (lf 864790095105359924) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 846754801915494414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315497005)) (node (node (lf 10134659219) (lf 1144008871808172037) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937314840) (lf 9298023798844391161900) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48933972254741) (lf 792711602964267022) (lf 48933972254741) (lf 48933972254741)) (lf 1900760)) (node (node (lf 12684845197) (lf 918839882200645637) (lf 12684845197) (lf 12684845197)) (node (lf 12953575611) (lf 8855301945472603127860) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608357357961242) (lf 855780690384781344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178785)) (node (node (lf 2751782949) (lf 1135023662652096517) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 8043744292016778559552) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709701) (lf 8117459201921619902512) (lf 15906709701) (lf 15906709701)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1080983764853276677) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9298140910026889052236) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 8560226102284798001212) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 98966650789940) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 1144019869072605248) (lf 12550840499) (lf 12550840499)) (node (lf 131405532684431) (lf 855787289937690684) (lf 131405532684431) (lf 131405532684431)) (lf 8523735087)) (node (node (lf 1252013892092182534) (lf 139646903238702) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 94905178115550791936065562) (lf 1135006070465789998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232775721031) (lf 675621310113693716) (lf 52232775721031) (lf 52232775721031)) (lf 139104999932092)) (node (node (lf 122608365592727) (lf 1135012667535654919) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362575929) (lf 9372080995515052818484) (lf 4362575929) (lf 4362575929)) (node (lf 14832853197) (lf 990900775847247904) (lf 14832853197) (lf 14832853197)) (lf 3522861))) (node (node (node (lf 1613957) (lf 3506539) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 1144040758115811430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698537163) (lf 8855401042256591503444) (lf 14698537163) (lf 14698537163)) (node (lf 16175145161) (lf 8117540278809540624454) (lf 16175145161) (lf 16175145161))) (node (node (lf 711647915559436422) (lf 131951999451141) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 1080981568917209174) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178595529) (lf 8117206980551277395980) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074449)) (node (node (lf 5972959257) (lf 1080962875676033076) (lf 5972959257) (lf 5972959257)) (node (lf 68723839311931) (lf 1080977167783411758) (lf 68723839311931) (lf 68723839311931)) (node (lf 999917878962176150) (lf 7231817313704694988822) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195139)) (node (node (lf 12013838499) (lf 1080976069681348684) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 8486466146488078221370) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 7305766428382346068006) (lf 14967070935) (lf 14967070935)) (lf 3440955))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 918828892587393068) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 9372026971011221946454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056431)) (node (node (lf 9731956877) (lf 918828887084204037) (lf 9731956877) (lf 9731956877)) (node (lf 12819308695) (lf 7084360466799689891884) (lf 12819308695) (lf 12819308695)) (node (lf 14698586323) (lf 7674674273965792755724) (lf 14698586323) (lf 14698586323)) (lf 679987)) (node (node (lf 14698111123) (lf 981886982408585274) (lf 14698111123) (lf 14698111123)) (node (lf 12953559213) (lf 7084387492795500675124) (lf 12953559213) (lf 12953559213)) (node (lf 14564384921) (lf 8117360110635189665818) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 12148121765) (lf 1080977169327194190) (lf 12148121765) (lf 12148121765)) (node (lf 14295834821) (lf 9298077853035035983936) (lf 14295834821) (lf 14295834821)) (node (lf 9371950412022486253726) (lf 8117414165925346115632) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3440973))) (node (node (node (lf 1646737) (lf 10604306437) (lf 1646737) (lf 1646737)) (node (lf 106114751766697) (lf 1144013272002838580) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898083468) (lf 990876587061379098) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177901)) (node (node (lf 10403111059) (lf 102263641554990) (lf 10403111059) (lf 10403111059)) (node (lf 1515701) (lf 9371864818334892130348) (lf 1515701) (lf 1515701)) (node (lf 102762974726248130400632852) (lf 999877188910317582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 15571026104)) (node (node (lf 14832279693) (lf 927847085280706624) (lf 14832279693) (lf 14832279693)) (node (lf 17114341567) (lf 9371864822732938641460) (lf 17114341567) (lf 17114341567)) (node (lf 122610245066907) (lf 999895880608120864) (lf 122610245066907) (lf 122610245066907)) (lf 3293473)) (node (node (lf 3288670245) (lf 1144030862511161428) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 8855419045659984740416) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15839592612) (lf 8560226095687728234544) (lf 15839592612) (lf 15839592612)) (lf 3539285))))) (node (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 1080981565829988357) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 9298239982621621616704) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 8117414170323392626744) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1006739467) (lf 113258757996549) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607913) (lf 1080966175754420282) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232238784527) (lf 792723701014855716) (lf 52232238784527) (lf 52232238784527)) (lf 16980484269)) (node (node (lf 1220629) (lf 117656670355502) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 9371900847131911159852) (lf 12953526453) (lf 12953526453)) (node (lf 119311307530389) (lf 8117360104038119899150) (lf 119311307530389) (lf 119311307530389)) (lf 2072827)) (node (node (lf 120958896783508) (lf 963875879145439237) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114325151) (lf 9298113875234985246772) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956382669815962) (lf 990893079265738784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1135026961925505114) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 9372081008709192351820) (lf 15638077641) (lf 15638077641)) (node (lf 16175145191) (lf 8191291221909447508030) (lf 16175145191) (lf 16175145191))) (node (node (lf 11610988683) (lf 112160790323276) (lf 11610988683) (lf 11610988683)) (node (lf 1466515) (lf 1080976071359070284) (lf 1466515) (lf 1466515)) (node (lf 8781650092566125265038) (lf 972880880249536572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439)) (node (node (lf 14429708439) (lf 864790093427638324) (lf 14429708439) (lf 14429708439)) (node (lf 103916399648923) (lf 1135009369000722478) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038939215151174) (lf 7010555462912068419604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140203773386943)) (node (node (lf 999903581552459918) (lf 1144019867529101376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362543153) (lf 9371810782835944980538) (lf 4362543153) (lf 4362543153)) (node (lf 16980353229) (lf 990910671452045344) (lf 16980353229) (lf 16980353229)) (lf 3473717))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 1144046255204073477) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 9371927890719907987540) (lf 1679437) (lf 1679437)) (lf 892971)) (node (node (lf 1187857) (lf 138549069406332) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1144034162723766362) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432081) (lf 936825693675978764) (lf 14027432081) (lf 14027432081)) (lf 1085498367919587504)) (node (node (lf 14563877013) (lf 1144013270325116980) (lf 14563877013) (lf 14563877013)) (node (lf 68723839311925) (lf 1080981565829988398) (lf 68723839311925) (lf 68723839311925)) (node (lf 48934106603593) (lf 6789194535126662774806) (lf 48934106603593) (lf 48934106603593)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 1144026464464650316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 14967038111) (lf 8117504232420335550502) (lf 14967038111) (lf 14967038111)) (lf 3547567))) (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 102265185058862) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 9372081016405773746266) (lf 112713566560397) (lf 112713566560397)) (lf 1126030764565676202)) (node (node (lf 14027202705) (lf 981879285827190828) (lf 14027202705) (lf 14027202705)) (node (lf 104465954128038) (lf 7084387488397454164012) (lf 104465954128038) (lf 104465954128038)) (node (lf 14430134419) (lf 8117450174931155845132) (lf 14430134419) (lf 14430134419)) (lf 8389566549)) (node (node (lf 102815008776331) (lf 1080966174210916410) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091053) (lf 9297996781644673400884) (lf 16980091053) (lf 16980091053)) (node (lf 1777865) (lf 8117504225823265783834) (lf 1777865) (lf 1777865)) (lf 3162391)) (node (node (lf 88859811084653856798556166) (lf 1144027563976278094) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990211) (lf 9298086860234290741312) (lf 47834057990211) (lf 47834057990211)) (node (lf 14899970264) (lf 8191210149419573297200) (lf 14899970264) (lf 14899970264)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1135024762768031830) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 8855392030659290234956) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 8117504242315940200504) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812062219) (lf 131950455947269) (lf 1812062219) (lf 1812062219)) (node (lf 1080961228892078224) (lf 927847086958428224) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644899552838074382) (lf 846773493613166640) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523751535)) (node (node (lf 12147925139) (lf 126452897726510) (lf 12147925139) (lf 12147925139)) (node (lf 12953526425) (lf 8855419034664868462636) (lf 12953526425) (lf 12953526425)) (node (lf 121510599237781) (lf 8191210130727875624974) (lf 121510599237781) (lf 121510599237781)) (lf 2072701)) (node (node (lf 105014032031895) (lf 1035933474257108997) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356228129) (lf 8855419039062914973748) (lf 35738356228129) (lf 35738356228129)) (node (lf 68725718605901) (lf 891817184522125344) (lf 68725718605901) (lf 68725718605901)) (lf 3260711))) (node (node (node (lf 106501) (lf 3228009) (lf 106501) (lf 106501)) (node (lf 837764100167843978) (lf 1080990361923141637) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107537483) (lf 9298122896727891165262) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404841) (lf 8560289153779092930622) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758505101) (lf 113260301967438) (lf 13758505101) (lf 13758505101)) (node (lf 29140480991253) (lf 1080977170870698062) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843434569) (lf 1130531062436134972) (lf 62127843434569) (lf 62127843434569)) (lf 7584194641)) (node (node (lf 2214797335) (lf 954862082686615557) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 963875879145439278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441748167) (lf 7674674278363839266836) (lf 119311441748167) (lf 119311441748167)) (lf 1148555359906676926)) (node (node (lf 158333969637400) (lf 954875280248963148) (lf 158333969637400) (lf 158333969637400)) (node (lf 106115691389105) (lf 9371864826031473524794) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980353237) (lf 8117360116132747804708) (lf 16980353237) (lf 16980353237)) (lf 3211577))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1144052852743716988) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 9372026969911710318676) (lf 51132727140421) (lf 51132727140421)) (lf 811051)) (node (node (lf 5435957263) (lf 94566925844524) (lf 5435957263) (lf 5435957263)) (node (lf 846777897163571348) (lf 1135039058096914544) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8855378520966094717072) (lf 6936768482219049484300) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 958563)) (node (node (lf 50031738707979) (lf 918836587625283642) (lf 50031738707979) (lf 50031738707979)) (node (lf 12953559227) (lf 1135026961187029038) (lf 12953559227) (lf 12953559227)) (node (lf 1549287205854937112) (lf 8117423158830949711894) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3260681)) (node (node (lf 99517145063587) (lf 963883575726948357) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953832472922519257092) (lf 9298239979323086733370) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 122610245099727) (lf 7231952435987167510576) (lf 122610245099727) (lf 122610245099727)) (lf 3260741))) (node (node (node (lf 1646727) (lf 3383707) (lf 1646727) (lf 1646727)) (node (lf 91277957943849737030778894) (lf 138549069316142) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 9372081028500401651824) (lf 121509793800333) (lf 121509793800333)) (lf 7584194605)) (node (node (lf 1812111379) (lf 1135001672419213317) (lf 1812111379) (lf 1812111379)) (node (lf 104465551376534) (lf 9297996777246626889772) (lf 104465551376534) (lf 104465551376534)) (node (lf 1744981) (lf 8560226075896518934540) (lf 1744981) (lf 1744981)) (lf 8523800663)) (node (node (lf 10403094669) (lf 1144016568389681157) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956091) (lf 7896071253637961613364) (lf 69823350956091) (lf 69823350956091)) (node (lf 52233044189211) (lf 792724797103849504) (lf 52233044189211) (lf 52233044189211)) (lf 3293463)) (node (node (lf 15503532199) (lf 1080980466318344197) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 8855392024062220468288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 8117450194722365145136) (lf 843875) (lf 843875)) (lf 3260753)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 1144031962157006934) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 9298122895628379537484) (lf 13490512069) (lf 13490512069)) (node (lf 130857454854310) (lf 8117450201319434911804) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 10403045515) (lf 94568604278828) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1035933478015516736) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 990888681689284656) (lf 113813078204559) (lf 113813078204559)) (lf 7449927759)) (node (node (lf 14295670933) (lf 138547391594542) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124558541550665770) (lf 9298239971626505338924) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990909030104334484) (lf 8191237152325639897102) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852565098911132447113276)) (node (node (lf 122608365592731) (lf 1080969472745799744) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592289) (lf 9371981916323250487348) (lf 4362592289) (lf 4362592289)) (node (lf 16980353243) (lf 936856480001851424) (lf 16980353243) (lf 16980353243)) (lf 3440941))) (node (node (node (lf 1155205) (lf 3391851) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 1135033558861054054) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 9298239990318203011150) (lf 14698520779) (lf 14698520779)) (node (lf 16175145161) (lf 8117504248913009967172) (lf 16175145161) (lf 16175145161))) (node (node (lf 9961448974183116652550) (lf 119857371734106) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1080980469405581396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 1130525567025397852) (lf 14027448525) (lf 14027448525)) (lf 62129454063665)) (node (node (lf 3825410069) (lf 1035926877187244037) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1144019866924613678) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 8117459186528457113620) (lf 122609976631447) (lf 122609976631447)) (lf 8389533761)) (node (node (lf 2886000675) (lf 1035940071326973957) (lf 2886000675) (lf 2886000675)) (node (lf 106115624304816) (lf 8486457139288823463994) (lf 106115624304816) (lf 106115624304816)) (node (lf 69825364451415) (lf 7674737337554715590692) (lf 69825364451415) (lf 69825364451415)) (lf 3326265))) (node (node (node (lf 598021) (lf 3252619) (lf 598021) (lf 598021)) (node (lf 8707709976289488486540) (lf 810742501530304556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 9371927891819419615318) (lf 51132458639373) (lf 51132458639373)) (lf 2056429)) (node (node (lf 3288604689) (lf 864785690750451717) (lf 3288604689) (lf 3288604689)) (node (lf 12819308723) (lf 1135001672419229740) (lf 12819308723) (lf 12819308723)) (node (lf 6107619411) (lf 8117360102938608271372) (lf 6107619411) (lf 6107619411)) (lf 974931)) (node (node (lf 12550660251) (lf 963872580610506757) (lf 12550660251) (lf 12550660251)) (node (lf 16980091067) (lf 1135039055815114798) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 792718200034033690) (lf 14564384981) (lf 14564384981)) (lf 3244301)) (node (node (lf 12148056227) (lf 1035941173053407310) (lf 12148056227) (lf 12148056227)) (node (lf 14295802051) (lf 7896125303430559924288) (lf 14295802051) (lf 14295802051)) (node (lf 122609976598687) (lf 7010609521500759752752) (lf 122609976598687) (lf 122609976598687)) (lf 3293511))) (node (node (node (lf 1646725) (lf 3506559) (lf 1646725) (lf 1646725)) (node (lf 62125695688745) (lf 927840489888661556) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707800064226900869260) (lf 846758100450377748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974509)) (node (node (lf 10403094675) (lf 1144008872278605868) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423310975000) (lf 9371810775139363586092) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 51132995510293) (lf 855761998686978062) (lf 51132995510293) (lf 51132995510293)) (lf 1900728)) (node (node (lf 14832328845) (lf 918839886025949248) (lf 14832328845) (lf 14832328845)) (node (lf 106115691405471) (lf 9298023803242437673012) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584825608357357895706) (lf 882802288551657504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211553)) (node (node (lf 3288670247) (lf 1135023663256404052) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 8855401031261475225664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906709669) (lf 8560181059691454447664) (lf 15906709669) (lf 15906709669)) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 1080983766262743130) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 9371927886321861476428) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243881) (lf 8191237178713918963774) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217707533) (lf 98966650806324) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170915) (lf 927853684028194892) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297862) (lf 882808887701962812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449731119)) (node (node (lf 10256777027746147745798) (lf 139647037456430) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 1144013269854748718) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232775720983) (lf 6789077440436839301140) (lf 52232775720983) (lf 52232775720983)) (lf 1139548160517701820)) (node (node (lf 122608365592719) (lf 1135012668274344000) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221944865) (lf 7527136375461634375738) (lf 35738221944865) (lf 35738221944865)) (node (lf 16980353243) (lf 999907975236206624) (lf 16980353243) (lf 16980353243)) (lf 3408175))) (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 1144040758250029158) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 9298122900026426048596) (lf 13893197963) (lf 13893197963)) (node (lf 16175145129) (lf 8191345269503022563398) (lf 16175145129) (lf 16175145129))) (node (node (lf 7600770206283894702214) (lf 131951999623280) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740181) (lf 1135024764445753430) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948559) (lf 6493920523659648335884) (lf 16174948559) (lf 16174948559)) (lf 132507057856721)) (node (node (lf 10268893333) (lf 1135006070465789957) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1135020364117164078) (lf 33539064504365) (lf 33539064504365)) (node (lf 972895731106496662) (lf 792716001010778134) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227907)) (node (node (lf 11476983971) (lf 1135019264605519877) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 9298122885732774887482) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 7674701309857208188966) (lf 14967070927) (lf 14967070927)) (lf 3473723))) (node (node (node (lf 335897) (lf 3375485) (lf 335897) (lf 335897)) (node (lf 34637904994343) (lf 981879287370694700) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 9372081014206750490710) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1958091)) (node (node (lf 11879456911) (lf 954857684640038917) (lf 11879456911) (lf 11879456911)) (node (lf 12416508055) (lf 7822230229749414133804) (lf 12416508055) (lf 12416508055)) (node (lf 14295916739) (lf 8117414146134136815628) (lf 14295916739) (lf 14295916739)) (lf 111830139851395718072385586)) (node (node (lf 12550627467) (lf 1035930177802911802) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 7822257255745224917044) (lf 16980123837) (lf 16980123837)) (node (lf 14564368585) (lf 8560081968405024210970) (lf 14564368585) (lf 14564368585)) (lf 3293455)) (node (node (lf 6641602578041397330052) (lf 1135020364117164037) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295867589) (lf 9371864829330008408128) (lf 14295867589) (lf 14295867589)) (node (lf 14967087321) (lf 8560136023695180660784) (lf 14967087321) (lf 14967087321)) (lf 3457357))) (node (node (node (lf 1384601) (lf 94567060045829) (lf 1384601) (lf 1384601)) (node (lf 132503030833321) (lf 864793393640243258) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695823) (lf 103360737280032) (lf 1695823) (lf 1695823)) (lf 2072813)) (node (node (lf 12013723795) (lf 105562042269742) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 8855364991469339918380) (lf 12953526425) (lf 12953526425)) (node (lf 102762974708232082422267924) (lf 7674584203072756809742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1024123)) (node (node (lf 14832607381) (lf 927847085414924352) (lf 14832607381) (lf 14832607381)) (node (lf 140200686117023) (lf 8855364995867386429492) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956933029675210) (lf 1044931877552914464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326241)) (node (node (lf 3825541157) (lf 1144030862645379156) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 9298140903429819285568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129757942939812) (lf 8191345257408394657840) (lf 129757942939812) (lf 129757942939812)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p25157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dee28486e49ef30c0c0414f7798060fa45fc4d918c7e0c0c37b4d8f9a1e389c2428e2499ef363c67b84851b213dd6025804d05dd3dce2b186f49ee30c1409182e89edf1a9431e84bd0d893db618083b89ed700e401e8f669ed31e9c3ccc8490f313d9e2b085189ecb10c47264f638bbe06123b9c6a5097e129a0a8c77302a1394e1118e529ec318b47a14f5f8d4a12fc3644f5d8c5a1a843634f5b87063d227acc4d70b6e15d23f3c8490fcd14be29786e49eaf00e401d830706b60b52134c27304d13d562d285189ea700e401d8f5185360bf41684f179e2e01927a7c0651e2e02927a6c30106ea0b9a7a5c4c50d893d26351872a9e8f0c041bd82e69e8b0c041bd83b8918b17344624f438d42185a7a0c6a5097e1b12134c21f04d13cfe18086f6904f209c42c87e49e7b18d42fd4f3b8aae14ea79cc5cb0bd502e602080b88fe31a54303474d90ae1d34032477f8fe206b43e2877e9e6f29a41b98a7e9e6b05040414f338b8e3cc62ac85ea9e5f20243b3c85b0ecd3cb62b480829e5720a440c484d90c6213436f4f29942e3c9e39989889e4b1ccc4bf48d386820d0c4694add96ba2b9c1a08adc96bb0d0c1a58b5c9e4706b4657ccaf0ed53c8606b81b29e3f00d427a8f190216202c3b0c85d0ec13c7651f873313213c6e572834115e13c6620685529e2f19743a54e9581da047a3aace950ea93c462b48f149e1f3c3c1b9836f16693c3e5ad836d1815213e42c884f0dbd203642b880c9d731dd43acc85b0eb13a064068caf90ae1de2619cc331e223152619c5b70b7630ca651c0650e9a215c3bc81ac991b1bc42938eb90c0d23562c58c268fd71fac32ec85d0ea9181619f88f287633c5c32e870d07623c3c31a86c70d8a17ec37b85fd042e039c01e80831d02007402786171946323446a894d132218141a1834111b6077449448d58cba185c02787090e1a23543028733147d23561a48347067a23540ee8922991b197430b804f0e1a28e44b6899f191a1812651c217060e0a0c0ef4c8d86760ce447981dd128518166578c8d0c0a328a78bc65d0c7a1b1421286f49e1f18d437a81490ded1d3e032874f101d0ec632e870d0c6a3c3c36386f70bfa0ec412383689e2b13340414f138292020a40dc6ef0b6e135c2ba881b10421f0443b831b0c961c92788c5b9185d3c3e31a86f71e1b0b142fe4f0b85120a1c041472184420d0c18d45af8e0e16bc3904f0986363bfc2bd4f0785de0b9c07e814102513c161e383bf0a253c0e0ab8e5186aa3942780c2ab055210d277fc7c30f8e207277ec7090d4e1caa754c70b1d513a9e3838ea6900721644014efb8292085c77cc0e701053bde3e387c2905321244144eaf8ca63abc3df4ef59cce217a75dc5ef1d753bce1f486069de319e438d44b98972128a766c423010539263868e490666392c15482ab1d991dce42d87729ddf1dec776c74f00c939263868665045608b47244eeb8ef21ec642b87b09dd30d3c76e47b5903e1ed2773c4d70a513b6e2aa8eda9dcb19ec3624ee385060eda41dc83b0ca53b8635187289d971c3437182a905563b2c2c3486189d200b23a1c74310c13b7e1518ec29dbb055c26f4edb89b614f276cc6890162095a409c86f10253b5e2d7871c9d5b1c341518eac89bf1c341518381065d0a4626f84e100590a36148807b051910fe09382ee887710fc21d802c8c1b17bc3064835841e08242fe47478e8e20d43294ed58ca6217c43788349da7082c14547458e8a206a768c0b104b13b3e43188149d9b110c765c441005910d621c84350059399673288149d933afc4394e5d90ce1f7e42487de8b4f169c72e4ec789aa162c2b94ec58d063a12761c12705d13b0637185429d671c0410f8eb29d7f21644134ebd844609a241bc8370ca53aee1f4860c9d7320a442488049d6f096475ac0e305253ace1b882731d431c9475082689d63194c40c8eaf909220ea756c38106593aae26985269d53166c38c4ea78b461c62752c57308c2204c43787da9c071ae43598e029d47204c437885e8f4321243d0426f8e02088c1b9826f0e4a3a863d0884910e93a7e06280c3004201e40944e9d81ea04621c6c38d05e51d3e420874e9d370efc1fc4e99809a183c0f84e978ec23a5642e87769d27138c2c040f981f603e43724e91853a0cb2747c29b05d13a3629686e49d170414282857d09d93a2601c81450105184e30986669d0f06e416781de9b2f013c1e2843307ed36566ca84050806365a6cacd9b08163652742c70d044e199a741c14908523a06026820d010539fe027841d0105369635a86b91b491e0e42e87828fab216c3ea4e7d8986020a73dc5cd0bcd39e6383867f0e3539de38385ab06be1c7273ac30d061e020a739c427010539c637387010dde134c3dcce6f0e2e217c3a387b910960c5c32786de9cdf190432386df062e213c42c87bc9cc70ddc7314e6d8b2615842f34e6b89ba164c72cc70b0b7e3962734c16502d200b2733c86f0f7139963a188709c8f391c2c34e638e1a089c1a683309cc3049c29e4e5f822e061a72ec6850e3d396e21086f48b9f1c2c27185cf1cb310f42bf4e5787be180a72ac8710f77218c3dd4e5385320c5a728c2270661393e3298871106f218c41b4e4d8e0613542c6857290db21bc4364e4b8b0a1b8c1994e498b0a391e27484eb0059391603c807f0529) (q (ReplayFast.packedGroup 6 0xfd430a502f8ca20c7a816c37506020d3c1da502b86822142814c29b059d3fbe1a68feea04f0c041da5025854a07c2811c2fd0df1408614d82fd059940561c182a3202a1caa80fc3010df115d626a8574a03b158437a501b83ba0b4a803c353200d1d0e3a18716a03310c434f848ea01b156480650178c9a15ca804c6e90ce6402280ac661066a05e419650138d3a2d5a808c6710e2d403e3388ea2a01b0c1c37c500b83ba17f2804c34b0e2d401e14e832e9d171a7c7454eef9dde06aa802c34114f1400e3328256a003135c26a8c3c9fff045c28a4ffd853a0b3a7dfc3551f7d3fee0ee8ff98d06180a7fbc22105320c727fac68706ce1c7a7f9c33b04420c6a7f8c4d309f13fbe113832c9fdb0a743724feb816211ea7f4c22b045a0a427a7c4371e9d3f9e25b85950bd13f962cc85e69fc718a47ce4fe18c521bd27efc3c307c13f7635387289fb71a2405884789fb31bac4274fd78dea18542a283e30a4d39260b18e489fab06f40ef4fd382c60d3c7244fd18ff621a27e7c3bf07ed3f363ef87f89f97159c31886f49f9319fc38c4e5b8c72396a7e3c68107b617ea41fc745107d3f1633f85fa9f87025c05e4fc1898217aa7dfc22706653ef61a983329f77149c40188169f3f07ec3a645a38b463e7a7dccea30aed3ede04b80c49f6b19542fd451387be16b42894fb383ba0b327d8c8711d9e20ba751cea30e2d3ebe33987169f5b16a42f64857840e07e442b4fab8e7a1d6a7d4c4db0aaa144a7d3c6850e313e9604b80be9f470d7c38f45a786be169a7d0c299063d3e7e1af871c9f3b1a041ef85fa9f3719fc7534f9981c2030a7a4c4311e9239327cbc7e710313e5634285b10e313e4626b858f1eb710bc2b94f598c3a0f8c3034f4f8b2a15fa7a6c65f0e513d2640c87e709193c4633f8f098b561c62783c4d51de710c42b94ed1850209f40414ec78b7a138c2bf4eb384460c7a752c6ab0e513a863558f949d3f1f9440185269d2b037c0614e8b843e20ca250c65f09410fee1df83fa905f10bc4174e87805e3d3a737c7051e11394e3808ea09c971c0c7524e478b52179a3dcc6ff0f7132362f78c8c96bb132c788487b9eea3c1a40dc705103521be3858e4690c700ec74346438c8639ba42ec6f11de5216e34e8eb2871b080c1c6426f8d3a09ba42cc70d1c95215e2f78f9090ab0d245ae48538e123d6a428c7051ca521260218e948fe317bc3f8484785463d32420c7011eb11c8638287209077012c74f48398d123b42417c7031d8d14b62968e8a8c1717bc305431b8e0a0c6a084c0310211181e2f78606839300cc0e441cb8066072a0e3c033038d0f3e01a83ce879b00d41e643d1806a0f42050c02f0141028e01780a2814b00bc052411f8086047a090c04302410476021811c821b00c408640b7808202da0f3c04503cd07a602281e883cb01140f241eb808a07aa085c03102150fb602383ec87df011c1f743eb808e0faa1f8c04707e118262f786088feb218c3fa482390de20e2410c86f10451ffe43787fe801f210400747cf90821f3a3c7c8410f1d1e1642087848fdf21043f7473f90ae1cfa3e6c857105d1f1e42b87cc8f1b215c3c6476b90ae1daa3d5c7c70f551e763e3879c900f208440347fb90421fea3f0c8210fc120ce424883a8fef212442347a590b21e923e9c8590fed1f163e287d290631f1441947d98f8a1f6240fc81f10611e4640f87908f0f207c3c3484b903e21ea39ec85d0e791f2e42e87ca8e77216c39d478990b61e2236fc8550dbd20fe42986de907b214436f483990961b7a329c83f0ca51d4e41e86528ea320e432940658ea601923a5c75100c91d263a580648e831d24032400f8e82003a39fc73f001d1cf639e800e8f871f0c3e388790e4920564388863102a15ea18bc705062d0c7e382831e86331c1418c431d8e0a0c7238bc6ff0e2d1c9638087248aef1c0c2bb457b8e0615ea2b9c7030ae515d638185748af31c0c2bc47078e123d221d8c707076139463868e509e071c347814ef18e0e3bc2770c7091dc13a661058e989daf1c1c76b4e9d80723a7274dc04f1d35169e38385a69d271c2c7494e918e1a3a420f8c04d03e10fee02783fa87ff013c1ff43f9809e0fe21fbc04f07ed0ff602783fc8e5b1c24396472b8e121caa394c7090e511cbe384872e8b071c2c2c145818e16160219ac70d0669161e38585868aff1c2c2bf45858e16161238ec7070e39030602480c0818b01240624129809604a2061c049018502f602480bc817f012405f40b3806e02ca08cc0390231077e01d81de87c300f41f0432d8e1a0cb2197c70d065d0cc6386833086671c34199471f8e0e1c7a38dc7070e351c6638387189f1f1bfc7c74f858dfe3e1279ec6771e791cee39d800e9f2b1c242e487289e3f3c7c7ca8b3504ea2bd27cac27904f62b5a78fcc0716ae09cc58b43c787f60f1c37244e789ca139c0164dcb82723c7a0cec2e7033a0baa6b9cdcb1b020e9c6b94dcb87520eac6e54f938316061c04a80b29f231a543044f8f8e061c145e24f8d956216ec55f4f8b8c6a1bd27c4c32b0ccd3e1e1518381087d3e16381870118cd14f629e804f0a813e0e1d48d7a8acb159437c4d89874e0eac6c44e618b8e39827bcc3051ef1396e72d85fa8a7b150429e83c707f13e062f68f2d8ace3cb27bfc14302821be27bec5690bd5) (ReplayFast.packedGroup 6 0x1bb442b4849825a21223f8c6ed0fe114b61e1852ca15b037487145db870e176a7e7c4171f9d0ec632b83b09d37105c74d454d870642b2150c2a10a990cce21a8f0102b60cca863c6371f8d043e0ee8839218e08a4112802d0542043c16945778b7215da8b6ceff063945ae7328724a1670a6c17d90b2a2d318d479f516782de03a2789c2171e25153e10881de8a9744e41f040618a9601842a751658822036c3a04fc38a161b920c6c18d1f85458e0c68fa4836b06d40e451618c220fe20cac1951f4941f62ac854095bb1314266907d07c104e6077813915b9457e06f8fc2a2bb13dc74b515b875206ca8acc6550cc2094a8abc0e10181450607291409ce70864739409981360264333515588d2062a8a9c0e704321b0c1475151906a07c22a6c29f00591176338842f0b1e11721e6c40b09e2113c2a683cc9fdb1c347f646518ca2192c3f3882909161acc303514f8b621c7a7f8c5911fe11b4e33c8ea68ca71b543698652a29b0e04803514b8bde1a343a34fef85460dd47f751498d0211e28a3c4e30ba215fa8a2c30105d1450e2ea872c817b03b405e43bd88160ef424188cc9b2f12841fd91311b2e1aa425243c187c244c41e0849ea28311ac059513f903e188a89ec4552277021c89d4e578d02395a89dc0c9014544e634085fca25b120c8965137806a102c7764f178836020a407ceed101e154212dc08901aa3c5c897425184a2196c12d5073820a41ca89ac4a707dd1f3e27b91168a9b1f3c2a650cda19a06b2899c7750365422684481aaa2630efc20b83e0a25f035422880a2a22f04d488b512d880a0faa895c12f1e46047a894c21b0105449e26e8584817b04b483580bca24b19642545123810e032405c51218c6a19dc363511fa11e04a288ec1ab1dd60be288dc2e10dc9446620d83f6a22f03b474b5115831a2352466c52307d50b5e16b86e49197233446580828e9b011c3a64e8d853a3a32889c0130036020a883c0110032020a15ec2bd0dc906460c89106a223115c051460d909a2094306510f88de14341f042bf82320afc372510d89823cb2885c3bf07f60fdc884c6a90c2d441e29988d4a19708248655105890a02e2881c07b010202cc01283e0a203064c7e148d5828640f2343c33906da21421b1c3630d0d127646a8c66892f125c24e8666a1ff064481e50fd8a42047a87dc4f31d0306b4740854ca1f3050c2998128a1ef04bc0788f23023943d629b8101025143ce0fa81b5039543c610d82130bf941b609680ed20d920fe06b8eee81e703c4079883f0af13a5e0d68e970215126e20b849b1f9d39ce0738e72a1df07c401180c0a1db00d42068eeca1d70d9c38d42f582760bd2874c45101aa0292873c12d017b03b408e409381ba024c05e50e5807600dc12c50e381260302870c0ef1b95437e41987bf06393cbe08f8f2f0a994376068808901421d540d65089a1121dd286dce670f454366097811ea1af09fc10d86c6a1ab07c4175415d82c2057401645db8d56176c397474f8e9e1532869c74b0f6a0e32868c6830bf51f3e3e7880ea19f14e437250cd8eee1d840844e9d827e3a72865c1b903bd432630182150bf5431e34083d50c0543163448258a187039c1db50c1886e16542c14ecb8dc63b2a437c665045608b443750bf829642f626b857aa01f3e442c7900e8d9b3c2c365c6cd0caa1b2a7a5c67b1e9521762f7885ca1771acc24550b986f21caa85bc5c10e5942d61bc872c9d97161c2218eca8a77138c29d50358e1a40d282fc2250452417a859c1dd06b20b32749c5bd1d2542c60f882e6a15f16f47a750ad85460cb2855c6270d421b1241ec833107942a62ac86f88a7b1bd431486390df23a9439682dd0a79429e2e08728a14b18a437d50a390ea42863f3848aa13f0fa4646509d8e12426e14d86e4a133088418b509787be3cf2747c2fd1d1d42561ef8516a0171a0c8055093870e04a283ad07507c1071e15881c6a1231bcc16f8616a11f0404846c0ff0dc911f632a865f08ed11d623e865908e91dfe06c877f0965422e34185fca1131d9c08e46bf8cb6199423c46bd8d7e1af4333508785920462253c7d90ee1128625084a6a08301fc8205085823a00340f250838526085c10c86fca103195432f84788e9b10243a6507f81020a4a760c29b05cd10fe0938ec1087d1a1e343871e8a0b1414372507d803e020a83dc3e1003e18ec7965079905220f282bc0dd20ad41de1df83e10aaa3f3a83ac4b707ed41ce08186e4a0e3038424a80c0a0df03bc085506d909241ae3b48761021541a600380a2a0cf072c832c1e90f031e243c05063836a07a2830c62907f54176043905c8eb719743ad505f854200b282ec0b90eb6197405140bf8126037405f4ecd807a3b3282dcb7715ea0cfc5d2505996ce0cec5714345868a0ce45775057812602ca82ac5a91fb5414e27686e4a0a303c408e504f819a032c6bc504d811e02e2825c0d9019e33d256ec4f302152b6e26b84d3188d0fee20b83fa90ab2b7442a833d068e2b6a824c73317f9411e08487610ed1411634e8724a0231b9c808433186f20d3c1984faf8dce3eba81bc2a3070640dc81c433186621984395504385320ce418c504180f20a4a81fc42f08c540f607e8128a0770bf4814503987061caa81bc661066940d615186e49ca71a74729503385460dd419650318d52))) (q (ReplayFast.packedGroup 6 0x49ce2cc927297eb16ec5fa52778d3616e439252758d3616ec39252738b7e17a2936c69d24e5092e2ca926c847f08fc1258666a4e71a6c59f527181ee46b2937c4c50d9549b626285e8a4d719dc8d3526984463bd2933c21f04ea08e292dc01b24b5499633e86c69deb0c5c77a8716a4ab1a8492a52638f4a0ada92dc06b0231435e03c828e829f19d4862414d809601240d0400f829a053c00750178426456486b41af86be496a007c00f035d06c6432885f109e204c80b41af8ef601660d780590361495633b9254a4c3088c929525f8e0a08848ddc42d2375497614c82b8a1b7436c15c518b8956462a761c37b1d851c7e1b2871ea4b719e438f525985360bec1735257869e153292ac6270d8d494e34f842d0e8d1c861a187211f5d494617f83b8a3f310c48fc4ee386ba3b8a927c66104ad110637191e10882161a8c1d181230615fa926c1610886161a925c67d04ad488e1a79222a4930d6c923c2fb0769434e10190d2a48b3a740c150ef834e43bc1d95243830e062c04a816ca1df082c87751798bde45e2920c37d0e0d48fe0b18fbea3c30a948f0523d82c645ea91dc0cb035948e633284410886439401645d3887a174a91bc6790e31174e2e985828e433bd43904f4d9e9a160a91ac5ef0d2e3b528d3d1cd234d48ce3dd9209106d451e2bf81790b0d17468a3865f0ba1463e09f918ea063189c8184f078b723c1a918cecf202d3b761ab8edca44f1c143dd92269ccb3994779522f8352069404b80c0a29b055c8a6507f80fa41fa8a1c3872285453e2d98fdc86a70d4c2a646858d0a453a2e8c5d10e5148b61c3872aa4570e1c3835229815e0a2a913d209109917562ea91b29d0b0d841138e851072074c199504781da04b48234529823614a2912c6a70c29473601e803b0c05469e8d391cca447055c1975221886e11e290fc1450231487670b845119bd486e2f78697086220ca90cc157200d485e2c8858d183d48561c0816aa42705642cc85c323da069c0d28e9d215a0612908c10703093ece1b08fb2a41f0a84372520d8dce1bfc905c4d310c1482632786db062d481e08d81e105dd48162da8f64a40700dc01c81848aeb16342ba51a38b1a468a7dec29d1f79480620984b2a3ff02c414651fd8b6a3c1a8fdc42d106547e634f88328f1f0134027861a8edb07943c7876ca3ef04d486e51bd89aa46f23f5c7eb096547d60dc81f0a3e70d4c8ba4e938b32058c7494465806a00bc2324eb99d7206b28f8c6810bf5411e823811ca19b03bc09a90cca3df00c401a85008fdb1fb43e383cea36b0a8c1c191b490c317bc43051ed887a16fc2c151eb8ff61ea27e6cfcd0a010c6e1b68223063547a62e181a28b0305642e18580a3cf17bc34b88328a7716f429d503f8b1640fa211c3611ff6402c0ee901b1f6643c42118251015a3a228f2c5c7024e06928f1c02b07aa46628f0c2a7005947662e191b382b243028c6d16d23652186378884e83b316a405891d903b105a62d4918c82cb17348e98f4f02d20594430517f853e45fa8eec4d50d26088c382866d2366431436a86db23b9185e3538616a3bf03dc08c51dd8e0a205c40e884f1dee193c18f51db88420f828d9c58b236547661b08113236d46f62188578a18b162c21791bc83b31a243309081218a43940ec8e7ca2ff08948bf51cf8786473a437c86f02d9475e01d803704a147560b680f70315474e2e090c0a39b180c8e685fca3a30f0c8e651cf9ff6402c8e6c42307c1472e25b843308f14726014816ca38f41cc0b651c595120cec53151c381c60a2a8e0c42d08c546fe07180b2a37b3ac48d951bb8cea20ca8dccacf04f229ba8dbc5a90162062a6accd591baa15bc6e951b5866a1984397446788ce11c433351b389aa10bc2bc51b18c52185a8d7c18b01c63e4a8d3c1d70059105e2fe8601082e0efc34083e095b3469c56c8b18a35b051c08c51ab841a07c28d4c1430251469e13d827316b1469604d809508f1468e26a8578a343012c02481a8852b039c14a43c9879213b256cc27915b1467e2da8c5ca33b4664040842303be17f28cdc66f04753b2e23a8479007a10d2437c02509d905ae0b585c310de3b2c19a51998c0643240ef51979f6a18528cac2a307020cd28c9c67d0d91464605d84a0a31f03d4094518d816206228c5c2710d9546262e191878b3205768c0815d230b16042c184eb2307110c016518189d211042bf517f83a607028bec15722f70a747df4e7d898e39f2252c6a50b7e1292129c22704a545e6111869921bf1c1486f454da07219842a65177896e10cc82a51758b323922857c4e3215d3ee6217858f1f7121ae380869d04460dcc41987bf10320c7c36e85788f3b1e744354f1589963c52306c299067e426226cc5ef0c1903ce26c80f2a0f7108483d4add807a2b728aec13522b943ee09e90fa857f051415f4e97826a3a5a83ac41920e90f1e02783c69c9710bc725410f86c2043a7f8c6e71fe13a363868e8ca25703c48955173825e06b283bc41f20ed218e1048862a20b033c882510b882e442a87ec13321f945c609790dca1df037c87750d78cfa435a8b7c13502154176064905c838f07fc0e34fc18b963f027f3c5bf1fcd458620e9160a29f0d948a7510f8842443a843c145210d3b0617e8ec090bb1a5c42e50e38cee42aa827c0cf209d412e06d904a90af) (q (ReplayFast.packedGroup 6 0x1b5436d87b89efb0a6481583410dd2498a154c2a904560cd228bd153076d0f5e1eb85169d771a5c75d4577886215da7b9c20f05d93dbe1bb8f029d671a741b887248f871b7436b83730f863aca7afc69707d217bc3a888371d7e1f8c85d885c886f110c21b91a694ab09ec52a4bc185362f0277dc2fb24b205641ad90ee9dcb0df439644238d06108a769c6a31dc9046e08d8ee69d8f0d0c57b4ec38e0a4982239c43708e53a165e48ac69c5f16647634e2b81be3b4a713c37d1df9389619b832e9c130dcc7044e1f86f6491a70ac13b03663bac17944a5887a1292704c2231ca5379e92987da9b97087c41b452ba40e14aa6e1c22323f136d67b2858d1d45363e2628fac8b3b172c25044738b3a11ca6b0c4ab1aa316642f44d33a0fe343e07384ce99c7166472c4cb18b9632be25b85a90bd12f361bf8bb08b0f10f42c341d98d1207625e5c35b07752f261bd924883b307647424bc185f63b0a5dec5b722d621025dbc385176317343964ba98b9a125a5d0c6910d262d025b1c35b07652c8e2b086f895d70c041be86f90bbe1cb2542c6a3214d2586436927492bf0a0c407c6350d951e36351876b8cee18d48908f8b1cb61b1477d86f6813302648e3474d87be11d48648e7c8d9b131423a45d9884e44a2123ca85048e3c2433f8247848e2f2a125c4dd0b2615fa123c247179a17341258bc90e6e2e841bf872c892f0e1c396424b848e48ac5e64247848e2ef44af89610dde125c5db84d304962f042c687330e622e845e485d91752131433d86cd176247f4732874506d621a47718aeb249240245b146cd8b963dbc7af8f7d1e1517661238bbd04962f042db8497176e1bbc3998ba10dce403c19b8b230d3a3ec41b590268497125c4af89610b861ccc3988ba11792092c2ec895f12c217942b385690c6a1b32125c5c3049646042f385670d830f8479e467982460bfc17445ff8ac217b225ec4dd0b01125e2b08733203e2e82123c4bd092e2f2c1238bcd0b8e257c4b08733174215642ecc6f50df217ac31f830f1e2912f625e85638cf23c2215dc1070575154e2ab8f8a837f06fc17544bd848e2f345e487351cee2e8224bc247179a2f243988bca848f17642ac853c84031dac3c690848353021c05b412b87560e5c1d183a90716379c7048e15092e04ac06380e301ce037c6718e271a1e069c04381711a6604d40d687750eee1d6432e80b9014244bc23f8d8f0462387c74d90e3051904ae8d08217097a389c06c81a91c5604f420881ad0ef220341008d33048e05040954247806204f40d68779101a32bc2a98d5109ea0b7c70f8dc31d9a01147cf8e2e840305c416381a51d3a13bc2a941a9a342085c6588149035234cc16380f91d12158c08c41a98292389c06c91a1042e00c409a81ad0eea1de43ac85ff03521b04214841b1c5e38943a6820103f636d46e182c5048e432a360d107018106a68d08d0f03521b046c7841b0a6a020c00b83f68d8302e4043880f051517fe3bd87ef0eea1d640a48e27042e11fc2ff8d0f094202e420d8087010600dc67145ff88fe085c87e8e1f0526102c35684b4897b085c14991a1042e1b043618fa91c5612f40a28141025634ca25ed1a10bfe12f420f8e1f1ac234cc0b882c7034a3dcc74e4d61827a372c27a90e101da3c646b08d51101a458c3bc923b1a1d17fe2ff80829f531b0c36084251e2617fe01e803b0bfd125e9568496901f09346714497872e0e8c70a83a91c120e2c1d58de7042e125c4078ce3049a470a407cd3301a23ea40bc8e2d101e3544657c135035a32bc87350fd884200f402480df1e25203e0688135006232c416c82df10f6370c28d90fd1c5613cc030880b0cba1d848b780072222203c70f50fd8a621b927d4c0d11a6632c46b090f71aa20b6416f8dc31f521b94847853102513ea609a8031196238ac8708e1f223e203e28d803d1c5601140258cb10dea433c7398e250bf2389c2028db503ea203a24bccb102e20b1c6b0817f02f6338c06890f71aa20b648c78e9d1f863ea2095c1a91aa203b40958079196248bc820828b0cfa0934120849719c638940688f2321f94ab61cb83a91c1205240a08d5100f20eac6f38217074638541c5828b0462093467191711ac205e42f352ab82c647b23a7c4d70b6a3bca000cf2f00021d3a82fc5b5201d029e1b081171ff6029c80d83d720bd4aa62178832a54f16cc2f352a586820cf45bc501784fe405a8f1c68123c5129625f84a48b0316642c052758dde49d2911c37724454a8e2e39278814f1a0c1b081171ff6077412c901b07ae029c15046418b2e1c6432a90a6836313542c681b10e2e1904322884f102e3932327c817103a213c77b864f06394a862e08f4ea53f0cfc58d529d896e17a294dc3651cf106be2d581aea53319fc8e652979dee0c727d1c5ab1f454a5625585ea990312b4640529382b2068a948c5c51dc140be3dd8ecf205d02ee05d80e8a51f1a94251528d8cda2bea72fc5a51cbd3cbe0998f2ea05f40bc2bd51fb8ce247ea945c65f08f54a26382869d044620ca931d2630f794a1e38282210cde20ca942c4bf0b9617a27d8cfb10e49399693b85b91cc94a0e2af85eca503438c56552798b4a49e293dd27b16ed49fe2d284db0aaa3ffa324cef710f21f043a284d70b6e1c94324857aa4fb16242f6527b86c22bd293cc5550bcd) (ReplayFast.packedGroup 6 0x271c2ca8a2a80cf004c750889d256e292448e92c111ee09d40a7897104464a645278341053219ac349807300e2019c01c803b007a01d403b886710be1fdc733831d0296232c2e5825113fa180430e86bb0956157c2f5425180263a8448e814f12e2088c43387a1256e292496088f704ea1a4c44e807700ea01cc0389299149e217c733902b1196172c1a08299063a052c1b581a7016a09ac0f091e5142a21949068a3d0d5246c20a7c94100264adc7508a49029e004c48e827104ea094447b414f80263a8401b803d029e271c25b84330d0211da0a7c941069e004c7509299149e4adc52489410cd61bfc48e8693113a00dc01e814f04a223dc1a5821f191e3764667844b08ae1d1c42f9008829f4adc0388075029d250600992b71d42292494c92b3149d094601b803b04a124ee35585c90e5d249e1588d6a913b4adc49d92991282004c4a38737124e2f3444e496b89ae15e2224d2990026293c2c692c9145500567188d131a2e120c6884013a532005400987352575004e00a801325324aea009c0150026245c73b88fe8027005494c899b00e21ab403a8013029f4b041474013802a053c4e08015007200dc0098011007a3d5c2d491d71282480c0c5847511e20d3c25b896b13c20dcc7ec8a0f0ab242bc2f385c702d9053e00a868f0e0200e401b803b1eae250495789f723ae23c410f827508924b240c18a250296053c64792cb190d112613a821f002a3d5c4a0866d0d1e1c0401d803d066e0d3c4b583730c1a1efc3cc87f723361804314861d146e1aec2f784491065475e1ae91d6a59700e401b8235056632fa819c4551bd90056398801484a30d3412849f1844e465200ac015256e4abc4f84ccd8d4233326e5c34f2065259637385b91b69005695b8dcb1eae24ec965885f1cce244c9668965002a00ec01e8075108e07c43148600a59b0dcc81552cb8dce3d4c49d8dcb137a164433890090e2e23b41a08fef12c94b2601c80370b32062a963c58d0dce19c4751882e937b47344de52c5824e0bb2961c3070ded0abe157884ea58300ec01e8ff8a57f0d3c1db52bd8ac2407a95dc03d1e7a290a95cc5b7201d4ade01d803d0cee180a7dcc6711f714ad6228913aa5671cdc4d152b18d1209523adc3e91d5506a604380c90eb606a2957c5a51ed5473634091cc8b2b00dc01e8594a55b013402586e305dd44fe45a85bb115d449645785b9116d1fae89d84850fd510660708419092a133a844c12f2111157e2d2855f0bd2061490191249c733a7428386e49c6b0df48774e319c6238e42428e349c6312242438e30a26b44d4424476d80ba016c89f411d8eda0472776c4051dd9440606f9100a53f086c766526381e23cba930c21b1d11491e3c8875ea45f0d0c38b450189a614023adc75b01414846242905ca40f481c9078ab90b1e2ad2907c58b0b222b12903caa9154a1634550483f874a20fa8fec25506d147e622a80a4a38703240d4513381b206b27c3c75922653c6e78d8bd3253e2e7256ccad91f0e3022743c2331d0d0a5610b8294a2cf0a348b351a7984a1cdc6134e619cc2314278dcf1b06960d0c5b4518590ba30d28b5c20f03e1458e58d8bd30676302a892c0e501053f1601981ff1ddd0ade14c8341056d3e9e613873717bd3e1e59b827515ed3b7e6208c2b0b6a311a430c8610f7939fe1c190ee9cc32fcc39b8c4e8d8f196c33086c69adb034409a81aa82cf08b40b391948baf35b46bd8233199108367c383811dbe08342eb82a31ee23982734c1572329398609385c720fa156473084e50dea39fc7e091608baf055c2eb4dcb8e661cc44ca4dc78d0618a42fe45d78702049c03880110bae03040d049558aae1bd231ec63d0c7e020a320cdcb1b8e013c00f804900de15842ac8f951cd225544ac894f07c2254c320859712ba20bc40c88291f8a1874314885d048d165e2cb8fc88c8316ec2da89730c822572734c4a10bca1c6432a91249b9715648b5895d1cd216246e54e698092013c6e38fa722c6254c8b5895d12b216d44b6804d230a0fa41238fdd1ec239a44b951859b8e013c2d48e3ea2d73e9c8ec88a0a2c712dc2504fa792da3e9c4b38dc70e621cdc4b9894d0e5a0dfc4504fa7803e01bc2b086c089731a940278049086612e26e3cdc712ba170c4504e698e62259a6e3cdc70bbe372a3c7c6a70f1d372e2b089550b1a162c4b68fa7129d371e6e38dcb12a5371e2ef85e30b6601342a288a10b9a171c2e1897312b2257437784d71de6399440b88030a4e39a42428dc704ce23f2734c36b009a01240258cfb072e253418082ec9b97172c45044918d4a196424886c499bb46047349184999b18b430a42db8ce6372a086cccd19c20b6c66e400d821a00340e545d38b32174a897c9dd13b600b2894c59923d9448655e85bb155d34de28e8d368b2b165425b84749f573eac05c445b8e662e8a226c45b089a20ca4c1c983130a020a2ebc5d703493c5e0278f169e573cac75d46498dde1922888c217051d19e61bd8678a1fb0b9c0c782eaa1df171439650e38b82461a817c09d2421192e19b8168863f16dc26b8649205e0c7c438864b0e49438614c86e91de942ee30e885c9d771bc475d44438e16110c90750858dda1c92275c57d0e5110de27484eb09ba196421b4fd98c1a3eb672a92749f5313547ec46538ca649da7cfc6d90d9e)))) (q (q (ReplayFast.packedGroup 6 0x16c45ae8247147624dc14c803300621c7419b867f07be27b426a86eb23de47ac15c467f805e00d40188ce702f634d22d7cb5d048e28ec49b8299111a28d40178035085e23a423187dd0fa61e945de867f0b5e1bac75389ec8b5f223451a8033006247bc15c89ed066e16ba5dec02f006a10bc47484630fba1e945ae8247147624dc14c888d146a00cc01886d109aa0ae44f683371dad23a64468a350cd219d487588e89477223451a836514752e861ab8e7896bb223451a83571477223473c8a34945f13548f7498f89ae1bbc732423d85723da411e46dd8fa61e948f786dd057122e619e803300621ba4343829921b522364468a2f0e6e1cc44c78a3b179a22e256ec02f006a4702527c6350d89292614180370c6a076c36589071346290e18786fc911b22343c68a3b0e6645a44c74a3d8cee18d47a04a378dce163426a91ef0ff21f7c01780350ce240fa518c02f0066499a515c6f107d21a5c2da843109ae3a7c245463d9c7611446754011802218f2512c01121c5110e0088442943f004478b4a1580223372507c0111c911d36008874c8f1b00443c6476b80221daa504c01123e5076600881d8814f004405349fd802247824fbc01123051106008844093cf00448c349e1802248520b2c01102c905ae008816a93b700448d749c7802239f20aec01102b927060089188937b00448ba49a380223c52199c0110665043e008810e85430044150499b80223c4a4cac011221925f60088fd292ef0044739497180223fa24a3c01120f5139e00884e6928300447c9491d80223b4248bc0111f01244e0088f78921b0044796490780222d7247fc0111e0123de0088f0a8877004421d4435802210d2148c011052123c60088e82805b004401640838022020a476c0111ce9236646c88ed1bf211446f748ed88ae40ca46cccd719aa113c66848cf9d763b2493a41f18d4e07c2462c011084a3be245fc46b03b6440a0d8c6ff0361138602384e0915b1c0c7d448a781e2422200ac299002922760689172912f0d0487042db8dfe0b6a18fc6ef063d21663778bbc907f1c0c6e148278dce36d2060c4ad01810ade37482b6900319cc91747c38d3a1f0a084c12d02111d0e3478ba08c0f1664955443f89b610fa2ecc703218903ce38180f28b2b1bfc8fd455f8cb248e22a5c4cb15b914fe1df90748a07080c41f410981da042227dc611078d138606c8eec8947128c8e28a9a8947128c19e834914b1128e53f834314b511f61cb83911b0102ae00883df09c20a4421a80ab08f51166008816702ae40d415482908897058c42c4367830a01a400c83670165112632a8659094510fe027804b0aae14fa219c04f0092368c67e84851b3d0fe62e48a8f0b8a2a4c1f486f10d2e170454a84d7086216cc1fc861d0c0e323412f88250a8a12ac767927d0e9d0fe62e48a8f0b8a2a4c1f486f10b822a542d9901d0dea2a442a285df1d563f244008a9b1d9e48121a6c13d03590c762e3843e8237151408d42b580221762159c13705620bca135c511210e1084379854b07860afa131c4db1e75097e303882709150946176902505d108d60088e730d863912086c13b22b503062168691091501de13182611b8101d66838d0304be3432039c66f043e09d411b40718266047a033c5030da213ea01ec0111cfa3f6a01dc01101063c4c10c86f6807300440738e731e261bda01bc6770c6a17f200bc01100963cd2009c6e70b1a3a8c8d140119ea64adc00889bd0026004400b91cd12ed005e00892990e6e47344e04013802e00440098bcd114d005e01b8017002500563748014806f0df40094017806e00f4396872b0caa197c23e85e108f500561a092688023019c95b801113b64a644f080150e6e25f200ac01100ce004c5e688ac802301c403b92b700ce111c2678013253200dc00b803b00ea004448b8913095a4b0414788cf0e6e23fc71a8e2707ee241c48683e919d236dc1198df280234adc00992992582004447688f10e6e23645e68896802300e403892b700ea4b04147807700ce111c26780130022030444e8017007a087c7ee83f9002a01cc11a810d04d637ec2448df2846b00dc01d8cbb19fe08cc68240738cea10b444e92b7253212b42278a4314621bfc374834b246a1c5a01cd2c10072004c44e92b7253212b452188ed0dd20d2c2e285c11412417c50f40398b6601c495b807525820a3c34f807700ce111c267889d007600f4039810d04a2087c1358c951b5a324c8dd88671bda08d401d807100ee4adc0338447099e36b444e80391a520ad4009929908b2115c38b88c484d7004c95b803b04c609d41398233117e26541bf8db284a3004c2e68896821b00e401b803b1982332c66a82b104c60984086407380e24adc03a92c1051e1a7c216807700ce111c26780110182227494c8039006e00ec01e8d13197633fc67880731a0a123422c823305660ad43f1874311e101ce01b803d1a26115c65d401380264adc524806713ce01cc43387f72532293c335891d0d2600ec01e91cd138e12b496088f70c0209d40a7c61d0d7501ce9578013113a4a6452792b714921cdc4d189fd00e625c40a788f7044e0d3434190e4829f4a640098a4f20120d3c224407380264a64527866b0dd20d0438b8591239a271a033c89d2532004c7508a4f258223dc03390090b123dac4fe85910b1a) (q (ReplayFast.packedGroup 6 0x28f4523445f9d423b844ec444385723b84503893912c6136c7f642b99426154c52341e5883e076607284ce800b107c2674003800605940b5800509ba16044518e6d0b8213742c087331191014e3f380c0800b262c2b087371f162872001c16502d6165c2ba84430c12165c0b581650aea110c0018005066e0d2419e80530c161ccc39789bd247a21fa029c6e71116256c49988e503b226cc33880530e6628a2029c03500623a844e98fed15ba13447e640058dce00d4018800510ca1f4c03391ef0a021514268873300a6408c49940538b32338c275845f1d3614ec4d8854b139d00163738faf0e2e1cdc3998671000a19148ec889b112a21f40874005911624cc472810f1365000e373805300ae0154019803500620d1c39b84e305721e9c3d488290ff6019c8f785010aa21b5c40888090f22207c3ea8625000a000c3cd87dd09fe2802001c00300aa22e40f244e38dce0d1c36e88650e2e19c4399873720120a5c14c878d09c61e6a36ec03300621b7227fc7370e6613fa3eec3470dce181c0b18e93139e152c4d891d30e66284a3cdc95b12ae16642ac853b215e44c422f478d868e1b9c37f85ef006a00c437884d30a021fcc3e9882310ca0a5c80487170e6e1ccc33884e312b6258c542896e89c7138c50e88531451138e3228163247e474c47a4443910626044c586e708862494271894b0c0e26f44bd83370a961e32271c6e7006a00c41a085af0f521e943fd886500ce1c5c2a2866b1f16264a221c599110628244a5879b130e138c2de8e2f2302110a3cdc6e70dfe17bc01a80310de2134c28087f30fa6208c43282971002235c3cbc2fd1f6515d62ba8981131616443c6c97523b2228a2bac57511161cdc3998a1d0f1a28a22bac7970e661cdc2ba47978e6647644648a850e6e22f2397c96f150a1cdc4b1467f8e66224a2bac6450b2215d2322c9c5150a26ea305c881137a2482304c9eb0e6e1ccc2bac9ef150a27ea2a5c67115ba397438b43eb91121ccc3c689fa800b001402b86090c161a5c1f544ff943a4a4451444eba15e4a845094385870a1a8c2e6872e88cb1b9c2c68a2f1fa23eba22fc0350cfe385a1e3c6ab1cb213ac8f641659e220592189ce5b1fbd05960b585971332224418985450ac215644fa8a0d0de205945208a3d0f1a277c52683e90b763aac40388771d66245211cc4cd050a1b2a0b2c5610ab215144cc846511de1564506856113ea15142cb845f0fba059411c89de82cb165c2ac8a0d0de215844fa854511220fa41e389bf0d1213fc4db87f90fe620a43ff885d1d5618742dd85b50bfa29344618a2303aa059227fc9f511221bac087893e88bf134c01a80310fa63afc27f86eb08be24fc4ef90bb201511964fa8a0d0b2e1bc44cc823913be0fa423287970f36200c3f08eab078e16d44df88c323b2288a232c66f14622452189c16b062508e6750823888bf3a845268735147a2902189c99906261bd21e3c02f006a10b433684ad08bd0c4e31a8a4104722ea446142398e6a29320b5ce7702d624dc2cb8e7702d6224450c8a0d203e15142b0856713ea134c79f861d0c761bcc486830d13be265411c836b0772037c48a8373118625a42ce870d05460f1a11cc5450ac227d4269830d0472277a186c69507d216ec6464239912224342b089f50a8a1a54376899504721fc41f1830d2322230a186c5cb118508e601a8031104a3afc3fa887300ce1c942c485b30bd105ae2cb816b04720c345e68f3f0626407a186cf3f061a08e2125c65f04950c3618688c88627187434686ff0bde00d401885450ac2156437989fb14261b9c26984ff0de21fe43f987991052399c4118609052e078448d866b146223d48598fef05ce25144b7836b20550c362cb868d1d4238d477288ab203e16cc30e85450ac222cc45883e909a63232131c0f9235908e62cb85ef04722f3413186351179098e80e8bcd0dea1bdc2b4830d117a3cf433b86a30a961b1211cc6ff005e00cc01a8893148e18d45248a3d0aea23d44f2891b138a19cc10f842d24a61e543ed82392316117a0b5c82b062616cc0b58a3d04c63cfc31d8731111e287418086f9132a3542131c82b062605ac50c8a3d0b6e28ea0b5c5b30b2e1a543768465135219c40b589d30b6e28dc23189cf13961f7413189551d7e3d620b5c465135205ac2d98fe482d7221c2d985970dda1bfc2f780350a8a15842ac89cb139e1b9c2698ff111561fcc0b5882312a20a64496837b1df511964438644862720ac18984648c8b15d439889d88aeb18d493790c711ee15a452144658e6245a44ec4313947a2d7418987310dce26ec51b8591143a16fc21e84650fa627b47178a0688cb19c43ee8d6108c90c4e3738a3d0b2e1a5437686ff0bde1cc47f38a1d09aa23a42c687f30fa6204c436882310ca39342ba8725052e19140a5831306d61c5c712896296bb28f480f85610e6227ba51dc731140d28d625f8f3890571cc42cb8a350b760fa43768f3f0c3a18d442e882b100e0c0437c8b230a8a3aac4f74a3594321cc48b48a069433156480f416b86ee05aa231c02f006a10bc2c7846293db00d401885910a0126de01a80310a8a156427f84d3141924de5268bcd118523a62c68a2e911b0c1c5e545af806600c41a0925c8b2f16bc50c888d0b2e28d22d7c5af0b1222347e48a348b5f223451a85af136e) (ReplayFast.packedGroup 6 0x1acc700492f9bf21ad4720492181be00ea319c91313fa1bdc31782ea80ef18cc041407580ee01d44908de4925b0e5c1d48dcc91133694444478d8f1a32fa495c6e305d502f627b80bc83771a042fe91f10376119a003c131000d063e0c788d4924f3d4414d81d721a9249669590471a9508be21091db1fbe17f4372888f1fda3f520dfc22f054a06fa21cc439229124861338dba92370cf45af404180860102447d18111bd07c60dc81f08c2f050c30b439b843219fa03bc07700e90e661cd83988c2f1c2488f46138cb2400a1fec655249d00b6148802c825b223c09643d788360ff21e2c7090c2e48941e28612805b0f5c0164915a226441c0b6491194b20d0453143f7826a04ec1fb48f5826a04ec69743b386ba24741d9424d830a09340c348f39a42249c6b848ef9b4633e42448d9a91d719ac337928c91d32cfc5a48b5514562d3a472c13b22390e7e011839e9147228c4724041808e0102096c12d1a3a04c469148a381ae228a472c8a301b6034c6634445888a237e01291c891bb46fc3fd8ff8873f009c0b640bd9a7e02f4690439b873638141cf8dd091b709e452a43999af236141cc8d8a91af03642098eee8d6f00d406c86b69193010c464488b81ae222a43ec87d1115223e09a888e90fb036c43e48b39166102c2098df08d6f102c77743f79a4a1adc698439b87360e946ed43c5878a0fda466c15f0059232602380451a89230e3c181ca832701341058082826f025c0c9816c825b04dc09a812d1a8122f620583d08cff012433f48b9a20e02ca459cdfd081e37b2458cd050d663422455ccdb0d6633523c6ccc319b2334c291878c9147228c06880d919a9228e66280d51af1226e44d88a301aa033c65c48a3998e032467c489b81a203640658cba912b1ab4146488f827604bc68f488ba09e412c68248899af21acc6bf48879a5a1acc6944809883e2022441c8830e621cdc4d3488585fa2c8a441ca530e6a267a440ca6904ea296a404c0e5101121fe335866f11e5198e32b866308f12046408890104ea236a1d0c3a11ae521f60668cf8905708cc0524041808233ca411cf870171204613d827911a120268839140900f1ae467747ff8d7234e212dc40b04b51ff616186e48ff709248df47f98ff2374c0fe8db08ff307fc1018dae8feb04ec7e2400784c2001a3f9c3a9075634923f8c45508a2345231ec4ab0fe218f471947f188aa113c67247ed8dca3dec8e84551844615421f2c3e509150f4e1e9802c8fc31a5c84f47dd8dee18e431d80828fb7135c7dd874e8f57038c8884245880a23320ddc2450376077a006c137056200323d4c13d1d0112ce20587ed09651e9e070804902920ad23cdc0e70d86109c267478d81da4362397c07f21ad06f63019199004e06f482946518ca23d7a36ec5b7105d1b466d98ce10466378a364c59b1d521964893467f81be020a322c04b009a0bb2317c04d041e020a312c4c10976020a254c6590caa012402784a88c17182c35c86b51ad1182e6ad86b31abd182635a8dfa8b5f0bf437b458587061cb22bac42f0af50c5e14c8339062d154e85088188aa31a4c3a3454b8b7e279a29dc21504360b42224c4490d9111661c084588a0310341e844ff89fe2fb42c78bd489ff16342c88bd884030b140ef40fba24e161407d8118823b11ac1f040b785360b32004c031026a035c3a0400783ee08043ae80b7000e002408e44eb81923ae48e144e386e64112232c6290ded118e666862d07c61bd42a2852687d70c041bd83b486a31a54842432f8b1a10c400991bd0c8e45b215cc2b9229e16cc24b87290caa3c2456542b9857216cc24b42b9a29e16cc7708ac90e5a0df439b8a9683df08248fa416b83de18bc7a1416586a245ec113829d20361a0c0ee816f04b1019e38192a88007165c2f7816b02ca1bfc0018067057225d41f589810dce163426a88e90fe61f4c409886d10ca118c4c386f1240a208c4bd82971d4245dc4d088d70d2a16dc420846510021c940a5833712960dac19744638ab20fe44c987311342171472343f98ab23e2a1f5c0670572165c2b089750b520fac39889a11c8e39ec1fc42b980ce163c2178a37057226043ed85611026118c19b84e3124a0d041a5894b11ae089c75688a289c716940188fff24fe045c26889870a3234ec2b983fb1a6d118e15c87df10ce1f6c4098a37130216942b0842f0b1e19c438b86d1254e15ca15cc67108c5019e2cb87370572019c1a4834709c600dc31a84eb11ba402c49544eb8b5213149378f4b21020844124922889c7223c4dd88eb021e24e2033c2b907d6138c2d4806709d6363c01789ef0dce16342328a2f11d61ff408780b10f5624e466f85af06aa258a275cf8b111d019e2a2855900ce131401b863509d63b4c33f4067806a00c44f78a070b1a119403388eb0fe645dc409920513b113ae2b385690b5213149378f4b04224204057808289c726b44dd888508ca00dc31a8f8b11ba08e40ed890c87d715841f58f8b13750fae2d2856107be3e7434090972192146431c888f022a020c057874c857317bc39b8a3705720d241a383eb088624bc46f845f8c6a402a221c5611f150fae4f7888f1272029c47542b98ce2118c3ef88670fb6204c51b842f0b1e1c5c36886e90e6615cc2d9845f0e9e0fac15c84431dc23b0c48843eb87d627ba22fc45f13ca))) (q (q (ReplayFast.packedGroup 6 0x1ca433086550e5a1c2437b82930c2e0b0c00180991102096a04cc8a30e5a0dac1aa825b0d62264c005ca9b14fe29d400a8a68800704b445180411fba000c2b485670e52195475283d70016026431788c9015206b43bd88db121a07cc10a8399226e13841d48e0a8017198432a823104aa08540f8800a85871fb42fc832123f90a4e020849684b735e46e883a9114d04de2448d04814b1cdc13c88e881433f7c16b400b919204b405481ad0eea1ddc3ea87670cba04dc86e80a121d202940058d631a7a35942568244826f1ae43c640a992721ae46b78d71198a096c6bb409981d203140119198810b15a42b38292808302a409b816f008202a409b817301ee051c2b081190b8217342f18475087214b47f6816c808302a409b816f015213fc2e48365015204dc07b81470ac2046438486ad0b82178c020830722ce1ada020c13701521584384871d032e178c44d85c106ca1c9c07b8147023205c4194817303221bdc16182cd0dc60a7404c816d11be17d40429119008218f49038e0f1b7238ec6d08e371c360e7420187f48c7b17040cb836b0296481c4a587eb071601643ba87590fba18f488287f119791f763ee8a5c8fd7481c251921d12e91f76903893f15021c8455442c3832e03dc16186e5079215f42fb8f8886cb02a438e81370ac21c240cb85c10e4e03dc0a3811902ca0d9238ec137015203dc0a3856102320644747432982e605c438e40998dca0ca404c402da116075401644ff8b9a17247db43658d06026209bc0a90e1217042e68137012a471c09b80a902ea1532193c6b30d72377a191ca7514b60c8c1a58a9a826f177c2f185cd0b8202a43848327026e10e48e341378b9a02a42e0832711be04dc37985610e12476c1b290730afa0b5a1b2cfb50e550c9e09b85df0316178c2e680a90b923edc44d86f30ac2177c2e087090d5a0c941938efd0e560f5c32a90810e321b942968355069e0a344448807125e0d943ee839707561fac6f14365851a260427f8f1f11b104de09b80a90e4e06441b286f68fbb0eac45941378bbe062c395837d01521cac192870920e61ab4437828d0b9a02a42e085e302da1cac09b80190ad203a43ee486f8e121bdc05485cd0ac21cac19290730b82237c2f185df02da10e48ed8ff90bee02622bec57d10dd221e1ae872e86cb3bf47b98250837f0eb40c540a986ca17042e685e30bbe02a42b087090d5a23cc443821904c622c407181be91e715843848f95110e1bcc1318bcb116202bc46d863b1219236e4528737118d22c607c847503120b0437283c309d9221e2b0870908cd1ade2b080f9057e098c2768309003e2432233c6810bfa03e484386f6858f06241638262837f02c414740a981523d8c1b280af01620df40df4399825a1ae447986b711b6328a0dfc6ad0e56195418083b9051e08640dec2110bf9054634091e3037902a62b485cd0e1202a487c90f5211902a61b28f630d5a02c414685df0b6617042e485cd0bc63d8c1b280af016202fc38488b10e4e02fc1cc8187066e02bc05880a91f2a22040a886f3037e119c4438dd1114e0ea44ab48878de61584357894506461cdc4638ab9121a255410a88f286472a444438a94837f0c8c0df48b18ad2159c7ca888102a21bcc31782ec910f2a6c4138a8e82a30e64458860b1112221c077808f219a04d415681ad11161dd4188815091e723cc4a3495b94f6295c1a18a72928f34fc8238d2083631b9c0d848a79ab635e44538d4892731ae46ab488b9116061a46ec0af0311222e0c280b106d121f632a928a8733222c43e43658ac20d941cc8e770b8217342f185df0ace15a40c3818911ba24e44ad806d1155237637983bb1156038c00c894711b9256e73b893901c62434961925a87331ab42e085c906ca177c0c485b30ac217342f18e79030e463c04e80bf0732208e2b48567130d0e6649c86f3240e256c44588231bf2359c6a983990d6244ac5488a95151a134c72548238d72352c6ae8ddd1a0e04bc1d1808f104612b454647eb8d661ae46f88df70fd634224c9c3ab12ad262e1d1839d1ae1261e0718eb500da00ea149c03b00da0a4a4b7c6f3125d22ae071803a900f22ac35a880692b7256c6d04939a40e24ba3ffc8870d6a1ffa1b2c9390d5a05fc1b2896f06b60d84146497595521cdc546496f92721c240a389378ac225d2499c93720fd0d962f189390b9a463c2d987090ac217042e4893306ca05ec0a380f902320b2c903896e92f713fc5f88bdd0b162ffa4b7cced1bf236846a98d671b7208cc8b849338ace1c241b2870902f625a4499833712f60d84475896e930313fc5ee497b828e1c244bac0f9023125be49f8a9f1552209c5524969828e476c7ef802912c71b941608118858f0b1c37b49338d722362497c933125d0d961b2826292b71ae46bd49398bbe3f2449c4957911235e437983a71b09255635983a912a213dc44386f31a4925466f886f31b9d24e62b485670bbe24e4126818501c646fc00c803a9297226c6648cfb1b3a36646ca87eb88a21faa49cc5df0bc617242e085cd0ac224e487c8709211d24e60c280bf1272481c6d08d671aa6222c87b4939927e24e435c8945a096352c6bd90f71ab924e69078939154924fe55684ad154124e6907858d1551236e2028dea9103236c44049338d7224ca49bc35d051d096e0fc825a9267) (ReplayFast.packedGroup 6 0x364a1ccc049009e12821bfc73315710a1613f828501050d96543837314d90cce6c48dd5075235f2197c299065d0ca61848082864b18a4868432386460dbc1b98b3286472e8c1b88b24864319c400a43079caa138a16bcbcf06e62d5a16ac04912410b1e347868d15990b06202913485671dd43bb87670cba41a408f429381e2436212fd24d0881096606a91f884af034c41542558e06486a122c1ff056508260fa9062823b107c08e41b583ea06d2100c2130401010631d804083e308240f840018266000201cc425007108be34b825e83bb199419941db8ece21220ebc1ed05d506fe31d86f6831f10841e0417b99f6417466441619c06182472141518826188a09bc3f711e904b68658fd505cd028605080d901ae37ea050cd7d01b6368a020c1db2115000e0208ea5000502660e18072810b215482d4005834610940df4003800602140be80410e5a1ab404c808510460ebc394865501c61bdc09685e908d60012042c0410e5a02643568003010a0df4394817f0cc219541468259051a1c2428781dd04c5021604c80410e52198439686ad010a0eb41d785e90dee09148a9887d0bf220e2042c6ad00820264394865f0caa063c23c84c701090266001809902fa1c24001809902f6051c050815d126d0286384800300821ca404c817b0526197c7ee854502de0b5c050858309561adc052815081330a4c04c800300821ca4384850f231e19547ee81370de603e41318599213a0a6c27682eb0056454209bc7090b5e098a04cc0030526463c02087290cbe3f740a387090a8a026407b81710ac204640ae80a1026e12ac212887d098e09ac05286f70c5e0544495857e82bb0c1c1dd41378006026407b814700823f74149856102321ca432a81710a8a1ab405084ab084a133c03d8069026e1bcc05281610c06075c0ae815082c3476c8e88fed111d04de39486610caa1c240b88257045e17ea04cc0030526463c02087290cbe19540a387090b0615840c4809908f2109426386b708ce18bc13182c105d50266020872900061c242b081890caa0264214896904c60b2c301409980061c242b082c68007000c0a180410e120264396412d81c6086414782490c0502a61d6828c8007010439680a90d5a000c1be882281531ab405480411d4a000c07284250ad2133c2f284ab0e5a04b42a2837d1f2a3a947ee82d504aa3a947ee88db02c204dc0a841618e52197c0b042d5a182054412a81378e6e2afc5658a2b158902a6020872d06fa01047528003215a1ca432a8fdd07ae04b404e85e903021c6c12a85890b5202a447782d5075637cc09b8dfa85ab29a454b8a9315362a342f783e90dfe19ac2168df31a32118412e8de684ab2a3c39b8ab0817b02f46d44151951e2a5454b8a2b152504b612a804100061ab4396837f23fe01040018ea5215a068c396837f04aa1c24190842508da11ac07285610ad23e5409686f3016217540ba80a502a20ab416a8215121a260c408898d133e1634492412d84aa000c020832108d604b2190c00300823a9485681a302ee028212ac00304aa176c85642558642010400182d700821ab4752856704a90c86020800302ee068a052c3a101490b5e07285e885871cdc4c64255899e17a2122c4251a1d06fe07084ce814301042f44003800640ec020872d0e52000c050824504aa0bf40df8f50848b000c02087290caa09143798f0c848b158400180410dee10a439486551fba42744938fdf2191002e241824480070104396800300160b5c1d682c285af000c35680410e52002c146865f20aa039c04242c38b52062a005c00b00823b920dfc5f90ded002e0208729037e000c12a9155001506fe0208729000606fc12ac65f0caa21f42f28476837f010439486610caa000c00584690e321cb432f8185064a0da412a81c30ad20dac14985f903b61bdc01e82f10c82231c44c8f7d113d028638481430133423c849400b8082000c39485a92101000e020872d06fa01043968003001644043568ea5037e179439486550cc20a4c2c485611fba0f5c1b58709051a05e42d5859904b2028416185fb0de60262161c0410b09096e2178012814317e405041bf80821cb40058ea50d5a06fc0c7d07f1a1e17a2005c0410e5a0df4005412d9f6a1ca205ecd9d091233ea005c04100061ca432a800b017a05e438d40bd8016096c02080030ac21ca433086551d4a05e412b849711d61bcc4408599014a0c8c5498a8f0b6a2a52052c98b1ae5002e149800300821cb40c583250e521c2412d90730cbe063c32a871906d2198412a8fdd042a075437990d50dc6451c0b680191d4a0dac1eb8561121a031c2f484ab0bf218742a29207017a1ac4052800a817b04b405e81ad0eea1d9c161897b07521fcc4a887cf1a8d0b0e6958df51bfe352c2918848817b35ec6bb80bd1a41096e020872d0ac21ca432a87090bf6028621080a10ded05860b0857f09d218ca001c56100823f7475283d70e5a1c2435681850306159c2d585990bca000c1d68497051a0d5412d86f30142434212dce950b120dac04cc099015223bc12d873707522afc56285b51c21096e54d866b001502a6256897481332a7c5358a7715062ac4336801480070104396837d030a17942d5818300061bcc44488070c160264118903706d1026686e81350ffd000e0c285e5114616ac02085890306)) (q (ReplayFast.packedGroup 6 0x16a436c85890b5616a42d2853d02ce225c80f83230fe21cd402941d383a60b321fac6db0df1014e336842f174a2cd4787881517f2171c093854107c6106460183f5128e2f9c40c85b900a510662f7886b029610642f54323a03e225c0b385ab0b4a16a45e98c51184e302c5ad82790d26408c5ce86870f82399c3a2832312b620ba44bc53d0e1a16942d484df9cd20a8c8a6865b044e11761158313a3320c4c37243238cda053e421814e82cf16640b3845d18ca196422e81670b3214f46328323178616a460d858906f62d343388373002a49245c743238b320c8c32c445d82ce166480f873112590c8e2d282aa82cf16942d485ab0b12059c22e84df0646407c36c43238ce2407c3f886e70e66408c5d18b7505320d04599832324d11a361a092b889bf2f446278c250dce19c480f8c09067a1c5c42f8e6709bd106620c81a289bf30245ac868720462e6a22ec7310b5216ac80f8fa70b56059c80f85890b4a166429e88cd08ba3e14373842f0cd61cdc2f58ba7166e408c11192a516f2225c38b801306d6217c0a5914b034e301407090a51f96244a22ec5b3258e1cdc5d390232549083619b902682cf14f42d285a90b5616240ab8e691dd2453410684df0cb6089c115833702ce117439986d90f9e1a3495c445d989e309480892c710ce16cc3ef85eb095611741e5919882cf1cc429e8ee90b52055c26f833702ce0e042d585a512ae069c2f5915708fe1cdc4b849578b66172c3358e61258e209c60648cd8e6e2fca3d5c737166d193e3988bae85571c340ab834f24460ddc73183b5076e1b8c15587ab057e060a29ec5990b5614f4562853d12ea166456185990e6e2bac54a453d92ea23342d58a6f1d422ac480a8a890b122bac811853d153629ec55f864f0d0d23364ba88cd0a7a255c2d285a90b5640547508ab720461b9c5538abd155e10e482f4981867a0d1c5b249578b4a16a42d5901512ae14f62e2853c92af260437390231d4210e439b895693031cdc54848cd95d625d21fec35d07f9056e0ad88cc92eb16ac80f892092e32fa426084bb12261be24b4c73517a9053e0a786f492b716cc94a4957951e2a4c82f8a8c92ab1bc4117495181c23e9236bc5b90ce21b5a4a5c2231f41251e5f88f0717cd25163988c42927f1cdc5bc49398e6a2ffa496c737180124a6347869518d12486494892d0e62248249bcabf0b6e2b12499c29b05d524be374905e8ca31bc4328492d959e2a64495c73315a124a65698ad10e6e2a72493cbf30fe31fc4492c7330e622fba490c73515350dfe548837f1575244648886d98db21ccc3988bda9223469c5ef48ff8e6e2f52248c4910941097e371825e8e9b16843a648f7875624b2222c081088904c609888f689f7107427d403d8b5200f23a6c6810e99111603e89328137026c22247db8b6a1f6a47bc1f905ed00360ff800c91eb039c212899a91731ccc452485581c622e21a2c5bb0b6e2752042c08510aa0d1482c48f3929a24a41a0899e91df0bec05b46178c2e0ba207fc129004e03fc8584327864e387435a8dda91d71ccc62246bf88d644c2308c61122d518c635f847911fe0cd2000c0430001157611981c88ab715742ad80828bf718a42fd40778c6201da060cf970181229e30e918518c1218637584d310c11d6e378875a8a571b8c26883e90de2200c75f852a913f19bc44f43d787ae229a474c677149d1fee14c87fa91bf18e47e343dd8c720f7486848d989ae13545f548c9919216e42db8c2c919330c42dd8c529167232445945f589ae17d2464c5b90b6e2f82459cbf517c522c62f7869900cd22b63148fd6914f3c141ff489f843e3d7a328c3e90ca11b665ee873518451b5e10f84310e06227c36b86d91c9e49da44fc4310e063bcc73288190daa3a2a3e7c7330f9d226e10f8594911f19cc745486f898a19ec23c482b8d3a1fca411c69d06e23ec240ac68f0fe509d63378275043e08ea408d0231d1e151429447fb84424a5a3fac73517d917668ee86cf0bb115e636785788fe71bbc2db8fb08fe32fc439a8c4c821b1dd408647ed933e1cd4522435996b62d5c39a8b3482bb0d6448e815c8fd7119412347dd921a1bd23e7c73117ed1b6e7e089128c13099c80c45798db21b5436d86090af11e3680f83011e8a0dec2b485670c8a23da393c733173d1c763998bd68e37399c1b692091d851ade39b8ba68d631cd45d2468d8dce1ba45b646598e624122055c6890155193e77f874e8a5714ac75d463f88623ac43a7463d8dd23ee2319c87310e248c44564617a3560bba309c3810afb0a8c7ba857c845f0fa411746098e0a193a301c4d320f117d62188814860f0dcc1838850819b0e9c7c14007819a001a2eac6590cbe1b12248c491251d15f681a82a312e20cd2082c1050af915fe10981de89d3221421cc4e908720cf41a38a728aeb296c54d834b14e91386270895a8a1f0a9417441d78dc6075a27fc7fb0492008c2a741cd839a0702274ca7515360d0453f44e192220cfc1a58a88892f135c2ba4477825e06aa1e9c6890c263b6423d8229044a0f4a046c36515a1022e046808b1065073e0e782cc88d3350c6ce85211b4d119e14c8339244d110608c894088732a2419c8a7a862b0c54427432986160ca2184c63f06121bf2209c1c3006d0fde218881524ed0f06351919287431144908412b8256) (ReplayFast.packedGroup 6 0x24cc248836b09421ccc132895f07f206f40278ccd0896165430185ef0dae16242f485ed0b6615142b0848e8daf1a6c3ad850511c61b5c501475b8d3649d443a88711d9e1d3c4da889b11cd180e4dc8a05131e286a2cac04f199a06f41fc844b1aa226f42cc85b30b8617b42a288bb091f1a6c2f7835110ea21cc401848f043e1654301875b135d123e471875b11c1112e34d8903121e242446885ef0b7649d443a88711052165492f8ecf10ba087447e8f910c3a0d3c48585d50b32112a132c3f9037a1a6c0278ccd132225e44c485ef119e10b42dd927507d221d43f38595091e099448044a18c6a128480e882b13fd18164a18605060d27364b689a9118d24ce369804f199a12441b585631472294c1fc8a1124ea21d4414885d0c3a16bc80e823889430134025893289230dac25084910b3e27a4369c6a311d1167e0278ccd13ae007c037835110e23b3c2cf89e3037a0fe44d589d11f2227544de86c08b3f1b4c91b859f13991246024804f0c6a12422ffc5a50bfd273e2e483989397172c46544a1809e01242d984a1138b16cc77089e907f2274489f85b7131627522d8c9c3144e20bc4fc459f8b62167c4d5882f13a926fe4c18a389373286c2c789b8937b16642ff49bb85463dd24dbc3010c8926ce0ac814c936334046de84851b7d26b6516895d06e6242a4d4c37702ae05324c9c3e91471262e024804b2525261e2d9830692670bf44994983809e0134350861a8c0b234c302894292eb0624938818a92e30394059495ba39e3fea150c2a10dc9073e01182a10652073a4abcbcf17320cfc58b49478dd6482a493c5c11e99248e4a1833911e519a63348bd30672302a48dc669173923de3998668912f250c19e892289b321ac21c43d5844613621e9c5a106ba02c48db811502220f4c42684c307a9223e64b806690fb155c001425b8ce2096a437d0d10afd129e8c78e9d0a62426a149c4a7052520e60979050892722cc60085b517f511d6213862e812f025c83843d989263f3a1eac5a5250624720eec3d908e9056e1aa8227107207541aa81dd1d8a02c42d4887d03120f540ad486b90de21ac5ba486f9e222ddc3988ba916f121ae11c8f1116ee21ac5bc873108862dd2435c5cd097a2dc42d28fdd1cf649e42f48b730a8a2dbc00184ab14562dd49428b6a909b16b448e83d287eb19cc1fa48458b224042415c4ef047300dc31a8f3d037a0ec47c591db0786364400f890d04723f523d5cee10d463e2c2f188e88f3b1a1c5a8467b8e663042124c5590bcd06f631a926f098a17542d4886f037a01b400e8037049216bc0ef41bda4de13142ea85a910de038c2f6867b037a24323a3c0030df11c7642286ba8e1f156400146a99efe447a085c0ed09ee042a34cc6ff111d190e1518fbe89b31bc426c460986f60c041ae83b486af0d5c77845058a0a30643048c150c86180c73b8c168c871cd45eb46098c06158c60b450597522a8a1e1cf3d0dca3e2c1e1850523b5180e5518ba918321c743c68ba918321cc460a45d382b2174a26cc3e90bde1c1426b8431109a136441e87e30c12190a14fc5ef0de2180c42e41d3853e074a29dd24723850e9e47b83a707220e546b843a791ee360c1d38d7489bf1a443a3435986b2137c3d58b5889bf1cc422ec733166504ce09980ed109213cc83541a59d8e2e9a0aec3b522020eea046c58910d6014c2ef8561011a05742d48599034a1c3426f4321a29a39a47df865b08b9069638785591752158419087370e623e9c4938ba717f63004373853b20be06945f4453b974e0cdc3348343204216bc57b85f91ff5069659b8693085e088c373866b0dfe1c5c009886710be052c033914b1f3e30141b586a908ca42440d2432186421ccc5ac8c65189e30945e8836d0dce19c419e82231f3e005438b8b9b10ce0bf4033869908ca31aa190cb3317462fdc5ed8bef17fa30241b9882a82bb023443580530bbe1c3c0ae858512410576046886b00a6177c2ac85690b5205742c4891b0e5a000c1b58a7914da2a1c1908aa683e32af456185b5155d05760f8817f231e4084747815d0e120e220f8c5af05fa0a6c7a8853b02ba1c241c48e8f08ca03fa0aec2fd0536225c88f838905d607c4394408d90d6014c2b485670bbe02341bd8f45204e0b540bc81a6811b21ac02985df1dca15842ac85a90b3240b40468abb10d6014c2ef85590ac23b942d48599205a023454586e70b1221ac02985610ace15a42ef8ee5060216a42cc902d0ab202345688aab1582057453e834105324044432920d128d0576538835b02ba408453281c306861e74400408d8e62023455b8ac3157a29b44158aa6928f1194566479d8f3a01ca48dc70f124121ae2d48f8b0ac2159c4358569050a23361d88f3d006e18d47ef82110b5e3f543724897a23e3a3a3edc3e90fb521ae7c585e5101d1b6e1a3891a8cd34a945d3834716d1106692281a487eb0d2441343f387963cf2191c3f90bb9014e29e8ba900a5059e11185b51ebd014e2cc85ab02ce014c6338c63203e24e2029c89702ce14f42d285a90b5616240298c6f184631345e7901f180e0dbc1918c5b0b8e049c2a08b572262308c1918c5b09aa0fcc61b8f071cca206436a86ed107e31a433485fa87e7171c093854107e60fd2191d0130fe50b362db86dd0dde1d1443b84e316ad014e191901f0b56))))) (q (q (q (ReplayFast.packedGroup 6 0x9943b981b705870b0c4c641b78aee06da132c331007e013c025826520fa059e324816686630d7c00e401fa3420dac00f8319807e26348218ff3126a239c1b182c38e66289a00fc03f003a013c00d801f0096179c1af907d029a059c2db8cb70ac213b484d41b79e4a278a0b3cf27142105360a6831910360a64498404d82de492a01fc04d007d024630e829e809b1eac048804d02cd05364798897029a0ce44b641679752236c460414d91e60d1c44b40bd8b32249a048c7ab00da2f347508709003a01a400d806f099e16a404880bd21720de485a834f0cc2178c1db83b5065a0a3c37191b70a260afa05ec06b00d201b403789150b82179c38788c0812301bc00e8ea100d2133c3c782c3179a01348e983311f1e231c45788bb116e226446088b5114219ac2188166809b158c00e806900de3a847ca84ce807f3c440a6801d00d6006c52980910b6602f426284b7149619ac441803f142e16f480684811292046419b834b236e23e201fc01d017a13145258a530e6e12dc4f48091029a27fc035806900da01bc0d78a3f007e163451685c3119500fe1f486f1003a178c2f085b3112612ac0358069009e013401f8049009601b403784691c7a346c6e285470a92032c77788cb03f6170c1178431145906be027804d01e718a430c40bd803a02440a6806b00d2007c036806f07c2232c2e5806900de3cf42674091809e012c048907d142d02462208a5300d601a4036806f087e05344ff81af14961b9c00e806b00d20124025806d00de024425b89c91196068c15591a1029625cc1b591dd123d02462c681af149619ac37386ff112600742558069009e013401f8049009601bc4f484cf0d2210c42da8f650b523d2440c80bd1b92355471f8cb5106604bc06581ad0a4a0f9c04881b70eee03cc39e41af803a10cc0d78a2c886701ac034806d00de10ca220ca53003a01ac034804f009601b4037888320fa292c50b81af087f28b4219c98b11950d7e034806f246e1c647ca832f8952133a0a6c01d087e285c0a68a2d1f36294c0d78a4b257a220a0d7c4d70956013c25f84c5199a27a44e48a3f0b6a10c42c783e90d2e154c2b9414d80de01ac0368069097a232a060ca1b07d2275200ec1af018200740a68f11110505360a68f11148905364cb8733149500760d7835f003a0dec460401d86be06bc0f18a450bfe49244f9893d1182013c00d8019003a007c02489a90b3a05344d98967225e052c5108341065d0d7e060844b03c60e644d48f330bfe11042c485a90b320d7c0a6817907d50d7e7c2804f00920e642ce836b0e860d7c48f8a53142e27a44b98a2d1392088c3358c810c7d0d7e398835f186610cc4f1444183c617fc1cc8f33009e01242ce89a90bd211042d985c3066e0d6c1ae887f089212062408a52889703041c580590efa212c2ff81e307323ccc02780490b3a26a41c58441066e0d6c1ae887f089646844d985b308921ce4240c9ff13d2209c516444b86f60e62224c7311422278c4b689190dde16ec302444183c60fac1ccc06b00d201b4037835711950d7e2d987310d1e231c4e18a1113f2170c3778fb1144d0d5e39888c683c701ac034801b06be16ac94d85a70b463fd422040c1835e078c4e780c1070e22ba060c1e301820e1c46040c183c60b0c1ab8003070e1e3c45d83e90bd617b42d985c10b1216a445b874f018222a21abc38711690b0e027804b0b8a41f2132ca210586289a0f1cbb1113243bc1ab82650f1e013c02481e31182228445a88bb0e0a088c39683e90b66342c71084810d5e3d7a1abc38313750996132836b137509961b5826517622262132c26506d60db41ab89b711490d5e1b58bb084cb0dac39685cd1141078e4e788ae835f112c0d7826503c6121c383804f009216541cc86a5251e112433284b90b3e0d5c44c83711b9622922cfc06900da26a4781828a897301240278595251e10f44d684b912e623f43208371203e253225cc049009e16543528449073216cc1ab837306de240444c82832492053447d88d3029618f2243c1e3035e121c25c859593d224141b8837312fe22bc4d48952897312e44e4890306e20dcc4bc88a91352253a243c44b0e0d078e225870703c50d5e035806900da01bc4e541e3835e078c1ab4265835e09921abc9e9138a167a132c56313c6078e35288e8835f112c13281af03c6158c48c41e38ac626fc0f1831d87f228420f1c3570b2a01a40278049009601b437883e91a1638841308487118e3784915828b14a63c0c747896d1286248c18341af889609941ab859508fe013c01f804900960e2c0d788911232490452989830c8a0bec51c86ed03c63b8c67b831d142249d41f488751a9a3884414812f11ae217218ed2ad009e0134025831d0a8616f47ba9125054618144b64595809e013402489b086af0d5c0d7891909224904529449186e627321abc5950e0e180c1ab890106e6229476e894c86af180c1b883570921180e035806900da01bc48f89a706da25cc76e88ca8b2b24644cf837114a648ac46344919202247c1b788fc84cb112c1fc87070dfe01ac034804f00da01bc2488f29199a3c742f7869704ca232c0de89c9029a19c40ac8157145a25cc2c7863f0446247a132c4910e662294132814d02ae2534250c373120112464af801d00da49240ef8036891f0fe4794444b8da6) (q (ReplayFast.packedGroup 6 0x1de00c8076889300642ad444180321f72194c01906510a1600c828484bf006412f443f80323b2a016c019005910ee00c88aa876700641d9443780321daa21ac0190c4910ce00c854a8847006494f40ab803202aa01ec01900790f9e00c845887c30064462403b803200ea01cc019007108d600c8234856b006415a439980324982008c01900210d9e00c8a2486c7006421b435f803228521abc019141d0d1600c874c8673006450440a78032029a198c01924d50c8e00c855e863b00644fb42c38032279a148c01913c1099600c89c6845f006421141e3803227020dbc0191345043e00c810e835f00644cd4197803226520b3c01912f9053600c89768183006476640838032139a037c019123901b600c891680d70064489406980322432027c019120d012e00c843a8093006421a403f80320a4200fc0191d11007600c8082803723b400cc0190036007402784bf007e1cc446040198032013c2e5806a8037007402784b7007e006c3778167003e0064024804b1232270c34e84910e4a21c476780690b96262c0d18a270296125a034c167118d013e0b3803f009e2464936816700da01bc00e8069099e006c4f1803f0032124493a88711d9e231c0b389e30036007c00c8049009647645138431029a42f2036c01b02ce278c01f8019092249d443a87e7003e007425584c5138610b40db848a809f00740cb801d00da131400d801f007e12ac0278ccd035e0dac06089051206243c34d9275085a0fa485140c1809e333400e84c5007e006c377801f00321a74392887510e21f9c76781e301821e3445440c18036007c00e84ab085a3e4424583e90182262c45d41e38036007c45789ab13163e444ea41af936e0062036c06d003a065e2f1901f003101b6037801d00d2133c03689dd0b52006c25585e70a8a06bc5198a2b1442262c460406d8e6200fa00dc01b00da22d20b3c1e3003101b600c81e30036284448480190092012c036814d82960dec0d0406d803600644d48959044600fc1b9806d0b86280c2e589d10862007c3e18e6f066e0d0470f893080db0064035c37b2341007e00c801b007e00742d9801f0b6e099425f84a914163e8c3988a10803f16cc00c803f003a007c2dd806b13aa12fc2548a211f461cc4513406b8b66006c00c803f003a262c11784bf095223047d18356803f16cc00d8a03131622d200dc04f009641f42e38019007e1c8c0f1839907f2230200cc01b007e007400c8733003e16ac161835e803f0c740a64019803600fc3918019029a123c4cf40198b56006200dc01d00d600fc00d85bb032e007c024804b02ce01b439985c303420dac93a88711d9e0b0c0a684c50b610b0e00e85e100333e5400c416780d600fc00d85bb0d361bbc0cb801f0092012c4c288a509a6170c0d0898d06d63ec473289790b1a3e544cf406b803e012402581a300da229200dc03f003a059c00d897f0e66278c2d5835e8037059c00f803f003a12fc00d85ab0585006e00e84b7097e059c0cb801f00d6006c198832302320d9c0c34331803a12fc01f814d8fda053439889968587012402581a311721fb20b3c2c3007e00742f08331097e12dc2e580190fda1ccc0b34019832e007c00e806b0036006494d8ff5023225c40c24331803a178401f897f0e663f244f142c3803e16648f688af0092012c8f4422f807e16cc4c5913e836f013c1fc8ccd058628420cbc443032d05360a6803e832f3e6c01f814d1f3606da00fc01f007e1c8c00e81970672267c117898d0b1e0cc2117c197045e262c452433192f213144418996845f065c19c899f003e16cc11781b7836e265a117c03f003a12ac02784bf098a0fe4666897f12f226244c88591085a1bbc1178985065f187480e41b7807e1c8c4414197803e16240db8331032d0c8e00e806900de1a14197871e84cb16dc2dc89d0832f06dc027804b032e099483e8a10832f065c0ab8322832f06dc0cb898b064709944634197807e052c00e8197068a0c8a0dbc14b007e16cc03685cb02b2055c2e38339036e0c8e1b1836f0e66289c19189e286c71ccc4b64339803e16247e443238bea49d218cc6551e110b0e4c989e284cb1ccc01f41b78e6628420cbc4bf029b1cd43998a4480db053401f401f807e007c0db806d0b86053639a87331182158c463406d836e007c00e85e1029600fc03688b70b96055c2e389d512ba280c1b78fad063101b60db803f00d601a4036806f029a24543998ba1118d05360db801d003e178c2f0814b007e172c0cb81570b8e05344388ecf108215dc4e8414d807e013c025814d12a62564234839724e9053601f804f00960dbc3998e291a9e388c39a85211416158c0a641b7803e052c01f88a50b9605640ab85c712fe26344a689890d36128442c4167807e1c8c00e8883132e12fc191414d94220fe4522401f807e007c452814d06e222620a6c01f007e1c8c0a688b702c616641c4804f0092012c7168d4f1c4634342918489116a173c457414d803e052c027804b029a41f445a414d807e007437784d710b2399434788af097e230200fc14b007e0074027804b234205640ab836b003e19044ae854112b21bbc26b88591cca1a3c4a984bf12cd007e8d0815702b2052c00f85ab06d600fc00e804f00960b0c2f2854102ce408c0a6401fa3420dac00f83310f821d1401f804f0092) (ReplayFast.packedGroup 6 0x11c63b80f5012a07d40fd81f7191232b4647908709de0f443e887c90f221f540f5826718ea0e6c20e8ca107de147428d8cab033604a2023c0dd194e103404982dd193a0024645812f0be617bc27a80470fa21f143c8876503d207ac0fb8267191e31d406f818d0275024e0048c8b01ba329c2f985ef193207e40f4878b0f96035463b8093193e04e62068046812732640048c8b03f217cc2f781e90f161e0c06a8c77024a322406e8ca70f2620c404981358bf232b2092c5f30562072a06ac0dd194e32642f985ef0012322c0fc81e90f2620c40498cad0f121dd4638813f012a327c05b8e9d0a16446c64e8c7f025e0e3c79081b3191e031c10c80c0816f17e405b40958be617bc0048c8b03d21e2c3e58789008a0374653812f0be200d4206874107a213c4654817d00fb31fc006c0d118e5002606e8ca718e217c42f782df05c6326400484ef001a04fc7e18c9f081a0f443e887c90f96207c3ea8777012632b437284db223e13ec65083ef0a3a32ac0cd8c7f18ea032c1a6400d80120b9464e82df19320b8c06e8ca718ee00343d7882d00fa327c0498cad0bf2091464440938bde081c20a862280fb037400483cb1ea9003663b84ef1932329c63885f10ec21e0c3e5800d191206e4372803f00fa140464f407d98ee329c2848ca9027231ec04a818a80130b9464e82df19320374653812f0bde00246568207082a188c41887b7051e0be2023c5f109ea0f42004c2e318e21b941718c71001208fc0498c8f00fa0b9464e82df19320374653812f008e101c06a8ca501b604d464f85f9016e322474e803318ee0ac486940d581ba329c2038047025e31fc06b8135193e47442fc844708d632247438c728013024c647807d05ca327416f8c9901ba329c09785f10bde146c29c8ca1008e101c1f787d70faa1ed41c682ad1d3a31dc0048c7e812706640938125029a32941798539194204f406780d501250bce1718c710dc90916122828f871e31fa0ccc2e318e2066409e823f89f632820ccc199194a06ae06c8c7e8333031c23a8c7f02460344065809398e6024c63a413d81ba329c203804700fa0b7c64c812f0be604d464f85f9016e322474e803318ee1d2415888c2826b03746538407008e04bc2f8803521da01943d987c507a213d417b8c77055a3a7203ec20f05be32641718c7100b6018c0d581ff040604046448c8f037217e474c8c9f033213ec09e8ca110c604fc09a807d0c6e0a3a0ccc0dd194e04bc63885f10bde146c29b8127219e04946558ca1029a0fbc65287d5079a120c3f48ca9096a1ab429e413d847e0c8c1e441358be205341cd801d194a31d4071848518e6114425940dd81ba04d464582df1932081c0ff8cad191206e42fc85f70bf6454209ac0dd03f207ec077c13d193103762f985ef05e6322c0f487890eea31fc06e8c75025e48ea06ec3a118fe17cc2f782f3191607a43c487750f16011409a8c77006204bc2f8911518f603bc39e808918e603741f88199193a44cc652842500d611f402c43f1a22a31fc63b8031025e46a40148187221e327c2f28ca501b2102c3a043a18be617bc1798c8b03d21e4c3ec81350be2146c29981270a6a32ac650912d07e2329423f848918ea02fc4a8818285e731fc0a182f305be32641728c9d071e2392179c0d901ae3294647820b07c106ae63881f919160b8c372413d8de632b209dd06f18f504d609a813b18fd04d609a8c99028631c40f9820303f2081c0ff8c8f191632b464483e105c604f42fc84290ffa329464f801d0cfe14c40718c7509f631cc1d08ca0827704d464c812f18e217cc2f885ef02763a7427785070a22446c64f8c9d071e04f464581e90f161e243e5877507a201740d5413d85c638e209dc135193204bc2f985ef055a04ec3c481e919160b9464e838f05e61ec43bc8058827704d405b82ad1932050c09787ad0eea0bcc1d28c8f04220f848998ca4826b31c416e82d905be3b0471c412f98e217cc2f7805f18fe04d409e813b025e31dc6538c9918f20b6416f8e3919164194164c5f3055a0b240e58c888a931a3c3488c3a8a8f18a479f45418eaa44ca292cca3027a04bc773406d80d2014c03645138cd2246a276c6b717a5137e381843109bd139e25586ba88e72e6c49f8b9c87b716a4132847324420f6c057801c83db07b459484ed164e39dc590856309cd13b60f68b2909da144c590878d14cd144e0f68733165113b63988b2489cf1cd459241ed83da48ac53341ed83da2c845e68a6683db2c943878737164e014c7e441cd83da073225cd1d50311128679b8a9c86330a2418c8c13094225a218cc3190512000c35680530bce17345504319897230442e283190e5112e614488ff0943128455044a9811a17b2250c4a11752304a250c2890e6239dc608428985122f54607878d15410a2660782890d4648b4550428998263c4433d42878d9617b4144828700d1125e24b84a9188d125e25c8c45128a12e42508c4709ce125c5f644e78942311c47584b98972158c62144b98952311c73b87f489532ea455a44a1a4562ad224bcc45156a1e344a2449187023c0a090c12f1e460482247c62d2039121e19f83068903164c2f342a181f2487a00cc0190541073e00c81ce87a700641e9415b8032056a234c0191099014e00c8052811b00640464459803223d2225c0190c61))) (q (q (ReplayFast.packedGroup 6 0x31e40978c710a5a177c654845522661ddc3bc818b0cba1ec428880f7235a096413582ad019e08c464c815d0262323c7158c8a819f31c43bb865d04ae1ff464440b9994a31fc047800d193e02540238ca702de31dc0048c7901da036409791331d2e1dd43bb877b09de1d9c3c187ef21b2146c0678ca100b73f3c898847f088e1dfc9008063195a17e4379805a812b023c652800918f231d405c8c7701da02540438c73001231e40768c7f18ea329406c800d193e011c6538421025e31c48998e970eea1ddc27787d50ece1d8486c81090a360ab406a80df1941035620280d481bf3f3c1fd913120c2365c24c910908e220d40dd40b998fe3294097816f02e631cc65485412279023e652800918f231ec07880b918ea023c04a40b998fe002463c8c7b194a03640068c9f01be022463980b90b1244ac28d80cf1942126c2f440cf994a31fc09791330eea1f542f885ef080a033c1f640b9801231e4652800d193e011c6538ca90a1a11bc0be913118ee328405c85230bbe32aa06fc00918f203c402185f30be21cf43bb8c7f194a04bc89940dd801241b463c40cf88fe42b205cc5f10bde0b02023c04718fd0256067800d193e002463c8043025e17cc2f8873d00ca1da423f8485023e328428d8fce80cb17cc2f88faa808f3294208800918f203640238c7700ca32ac28f809480cb003464f800918f2019463980950a42328405c84ef09e644c42378ca88173002488b8c78812b002463c80ed1e5e43ec42484ef1952024c3b84065801231e40768031008604bc2f985f1035a1dd43b3873b1092021c0328c748127003464f800918f21f6401a8ca10b5244c2032c00d193e002463c851b0a42126c6504047994a03640048c79008e32ac28f8120808f0364208800d193e002463c806509de1ea428d85211942126c7e78c7508fe011c3ac87750699011e8269123008d019606c8411001a327c0048c79025e06b43ba87d5006a328489884470efe11fc7e7851b22560acc023c09518f500d62f885ef0a420fba006c035194e17c4023840d07a213c4654813918ee002463c817318f631fc0be800d21ed00d601a8c7e80b732640928c88806b016c652800918f200d463b80ed008e17c42f28ca909ee457402e83d080b700d463b8c7f01b217c4023840b079e114463988bd09ee32a40048c7902ee43dc63d4035808e00d42f8805b195a103c1e78c7f0126326405c800918f2010c09785ef08b2323c10280d700ca20c406dc6b50c41024e63f85f1008e016c656840f079e051c01a85ef040e037c6478093194a109407383e1032608446458c890412188c418879280b7051c01a805b01b632940a68c8f01ba326463f80df801231e4021812f0a05037606d8ca50be2011c02d83cf028e0ad42f280e51952115c63940db8be2011c02d8093079d02e6652809388a2113c639817d1951016e031805d0816100c6528ca118fe001e214800718ea1e9c0708c9901821e240864007828e05346478429001231e402d83990c5e32640038c8a80b717cc2f780e518e6016c64582610a76079a02dc0e518e6021c06d847f01721bcc3ac810d1931011e3e887c90f221d64023840100c61034205840f0806329c6528cad1942016c647809318ee030407080e518ea31cc8e1912304c211fc64580dba2c200ac30840938ece024a060c5f30bde051c31781e91915024e00490e718f1016e023840f195a102c652840d194e1f143b2800918f204bc0a6814718ee042c2f28ca8808f31fc3e48767001231e402d8c77008e030406d4047806a1f140498ca7001231e4021812f00ca011c6478203040a03ba023c00918f2010c09787c5006a01940f98093194e016c63b814718fe1f243b387d50be217bc1f08ca5008e31d406f8a1f19420ef41f68cab08fe065406dc83918f5011e0498ca700b631dc0a387c70eae1f243ea803501aa328402380e3256a31ca06ac5f10bde036a02dcc7f0126329c3e5877700b6035206dc48507d9016e63f87c50eca1f443c3800918f204bc02d80d701a203646478c73194a1164084810b19320ab4654812508da13fc64440d5801245cc63c409398fe1f143b2800918f2024c63b80ed09ea45ba060c0d1012b05bc63940938f96202c0978f190f9200d40048c79008617cc2f884f1195205cc63d80f10e7602240be8c72808f1f143e8800918f2010c09785ef0836287c0f98065019e036c63a8c8f07361db46564045991608246444017826a3222004c12f0012322c049814105ba32740238c9f002e07cc0fd81f7195a323c06080df01c631fc63a8c7304ce13aa00bc09518ee00c40238c9f01260024645804501ba329c09785f30bde07a43c880d5042603d46478017194a10440d5874a802f107c073801681eb024c06a82130be617bc0048c8b03d21e243ba809518ee00c40238c9f05ba327402280dd194e04bc8b28ca5083e005c63f80e5072635b463940d58be617bc0048c8b03d21e2c3c18047193e024c0a080dd194e32240da823101aa104420a8ca5195a053410d8c8f101208cc63940d58be617bc0048c8b03d2024c04a879310621e4463b8031008e327c0a08045025e1d2c06384230c4632b204ac047193e024c16c8009191631c42f985ef01ea3f0c74e9087055a32240fa9066808f024c16e8c9d0282002464580dd194e17cc2f885ef081a) (ReplayFast.packedGroup 6 0x477c2f68567050a030205cc567076206f437986cb099a02e44a040cf81f610ec0c240cb9d2a457c8f640c99536164454640c186d2276a03ecf8b018206f427780370c6a15a42b385e3101e0a1403e40c18b12179c2f48d91009d02e61948262816f15a42b382850782178c770409b837a15842b485670bca203c14288cc80fb08442d7807c812f17b404485ea812b065c2f440938b8e001a047c5e500a5011e2e68a6f008e16cc2e685c90b8a023c2e08089012a132c26680930bde2b2c33b862702d649541e280b90515024e04a8047099612ac2d985cd0b9217140478a89157e2a6c049869f0e0e0dac3518aa9085e1c0c2e087090112025c33e80b70f360a1405c8667078a026c565824d07d2044c08a848b14f62ae43f28299128d02e61148241048612e205bc0470b6617342e485c51552023c351870706d6024c54d8abf012e19f454482230d3e499430e80b71eba2b2a04ac5c50b9a2afc54d8093008e1c1c1b586a30b6617240478aa9012a02e48c9809794c609cc04b40b98b9a011c04a85b30b9217140478a8904462afc54d80930d3e1c1c1b586a3155209c404b867d0d8a187405b90ab159502de26b842f0e0621744aa88251d9e20dc2298572812f2a24111869f085e1c0c8e28a630cea1c6c3ca823b24661e7c3f18ebd03c2010c22a848b07c60fa430d8aca812b17bc94040938b9a172455840478b9a172455885cd14de17342e485c5155216cc0478abf0b82022434f8a9b15122b3c8dc82230cda000c2568047240e010c6598d33192d011e56784ad0cda2a2434f80470e36053a047caa9085e40dc81c83830546052c43d86a703c2023c40c857b09a240d2047cab1157e20a475d8aca8113177c7c58052810f1a8421b40838b82481a03ec1df00561b02038c7050aa1019634083da80c300ac0e7405d837a0f0a02dc7f11cc1015e326857880ab08940e64051854e009c07e8616808f0e2c274404589aa18ca021c7030c7d00d65bd8bad060e2ce2019ca8b06822b4a018c14d07c21bf2017c5670c721bf2012c0b108d1007e2e28eda802f11242a1826309ca073c041400d91662fa2005c47f092500263568052800f014c2f340018002329c0048c79003e001c63b80ed00e21d9c3ba8771025e04cc8368c7f195213bc0d6805d012500060038c77001631fc00b8c7301a20004650800918f204bc2f181ad19561dd429181da800300bc0068c9f077e005c639800b0002446428d9077088e0092017c01700f900960048c79025e0acc0284001801231e40038c7701da0004005804308fe125463a80c9010e019200bc025001a327c00b84ef001611ac0038c77001231e42f18c7f1956148c88b8ca1019641dc24a8c74804b005c277800701ba31da00bc00718ee002463c80170fb21dc4424800b001a327c35f8ca1001200bc63c4017801a327c00586bf194204740128017195a10240048c790be217bc1f7802f8a46011200bc00b001a327c8a0823101ca001c63b800918f217e464480170f0a1d8c08482b11932052415a4017800e31dc2f981b5038e322c4788c98800f003464f800b083e17cc01781470a22005c0038c7308d60394023811d003a32240149103235a08c480581c90f020302003c00d193e00bc28881470016107c0048c79025e00c40038c8f01ce05341f08193042200cc6568c8b19121e2c3c884090f061dbc65090f30a7e0ab428d811901d6047a003c03100ba003464f802f0a22002463c8007195a10246509131088e00d432e877700a3227463f40358016028c89d808918ea025c63d4007802e00bc0a3800d193e002c20f85f3006a1d7c003801d018208543c58c890f06157201ac03100ba005c0068c9f005e1444000800b083e002463c80430be617c43c887870182038463f8c75010e00d43ba80070eba1cfc07591ad059232641d28476800f00bc018805d002e001c00540358016003464f841f002e00bc3c880c101c231d404387870a2200040048c79008617cc2f8873b01d646b416480b68063005c0178001001a327c005841f001231e4021812f00621d643c48033191e034c3a5881f006a32b4060800781c231fc63a80072246328424480458bc632aa01ac0170bde036a019c02f028e003464f800b083e17bc07383e1032608440224031802e00040048c79008604bc3a080d118fd005e0068c9f005e051c00581f307c2323c10281fd002d00be653802f006231ca017c02f003e002c0068c9f001231e435f816f194231fc63d8407052600d2018cc7f003e002463c80d1024100be00f812f09de00bc6398c7f01a206b43bc880d00c100be277801f001231e40b78c7b005e31fa00fc51b003d00be895805d24c5007e005800d193e002402d8c788003002c0068c9f001231e40188033005e015402b805118ee32246398047194e007c27780010a36016e28f852119560f64650401f801a327c005803118ee00cc644802f18e6011c07285ef0b2e107c45f801f2149011e072841f028e144445f801c8017003464f812f0bde329463f800b0066015464491330ef21f340a881348017329463f80d9008e329c0068c9f001231e409785f1012a32ac0478c7701da3a5c0d684ef0eea1ddc3bd87d50ece1e0c3f7800b21b2328428d805a811f025404781730bd1025605c8c73012a023c6528c7f001a327c0238ca70012)) (q (ReplayFast.packedGroup 6 0x47404785a90b560304096808d1e62159c0948ad3025e317c6138a4d14a2302c0678333014a16d40bf81811876228c05d806d03e618ec44481370752328c2588dd0819f302c56986f302c222242da83a318760c9c0bc817f0302033c05d823106520da2097c2ab02ae302c1c08f0324320aa40d383a720ae106410086f30c023f7c81a412d8b5604b40468c6e825b04a404785ab0b5216240468c4d09aa308c06085451e62316c36e86ef0b6e205c6be88030a4e0f8c1668bcf025a1fcc732868b125230dc0c78629232d04b61b58397257e301a094c5990b5602340928f45158904960928129125a319a094c73112710496632865918c5048627687310d6104762d58599002e047208fc01f0e6e2b1208ecea1021a3f740478589011a030479885450006316c6348c63186e046637887da8227088421887010c1a48cc77b88710ca5004e217858d09aa1b9c00987170296219c43287df0fa6118481784fc821b177c029410b8a32062c23581e48207084409640fd843e088c57340f78dc60a94081831c81eb02c495840ef967a2d4c064c43107d216d42a990bc81730d8c2c1409f81ee0afa043c33f00024a1a039c33502ea0cb2026c559012500ee31a85ae802f0224770401180220c2c0898ffc8023004418481b680230a7400882cf05a6052410981b68023051c01c829d00223efc113804c80234534386829d022e129c07c86e50022109401d8fbd02be05cc0b180731d1a14bc272801709920cc2039c3c90d7a02e437b403b845a0cac2f284c512e20622008c147084a3a44266803b00221b1a00fc015003e01cc54c401f802a1584356809f1242007c00a8b2305e203243d1809f1536021c54a85890b1e1c543888a8d110a29d472b83df03860aec28c401f810e2a5400f8a931d422a3c2da8431002a407404f8a9b0cd61c0c3a788190ca218a454b401f802a027c3568921003e1be2064c09f15361ab40438a95019216242c78a8d002a2084490901d1d4218742f38a8f0b8a2a4c42e8fe3152d03264098015013e1ab40438a9512421be47508a8f0e9e2a4c00fd0ef05ba007a04fcf9b0029021e00a8087013e2a6443e85c10901027e5428087810e248400a84dd0b36158476b851502e21b22043c01500e7158400a805d81062c8a00ac05d010e29fc5488f1115361b9c07780c9002a296c03988010f560fe451e885f153a12845498961151d005600a8a950e1603bc4ad909a80e72a64534805d010e29fc1568015152a2a447888a9b0dce03bc0648a8d14b6128c14688811002219c3cc827500e6027404f81c30b320bf46e987f91c2a175a043c05d002a0ce454a405d9e2203f400a8a950b821ca43518a990e1e3f9200ac0ef151a3c4454d8a91002a021c4228337021603bc02e80f50029042e2a68438810f29a400a80ef151a10bc5488f11153619c442f8813234620bc0a585b3010e1aac3538a8f152e17bc76191b514fd021e043801481eb256c84e408781de2a34548885f102620bc2d9872880bb296c02e821f14d1017600a805d1e2229a404383530ae9021e2b580ef151a3c4454d86711522021c42285b310ce22c407a405d94b615ac0778a8d1e222a6c3388a910dce032453f84a31002021c43382b9116229a200ac0ef151a10bc7888a9b0ce21bfc54880c9153a29a434e805d14fe1284111801514b6128c7d78f9f1da900560778a911e22032454d805d14fe29a454686710942005453a845f12410176788805d02ca03f611c892080bb03f43868f110aea0a7402e81099e22248207eca69153a03bc5468f11153619c454886e72572096c42289651526052c4338a8f0c86296c10f88b1152e40c449040fb8bde1a543768315106503be5488f9515361b9c07d8a9d01fa2a3c08485b3011217040778a95079616347b2874510d2042c53f880114b6043454c866b104e043c21c410d81621b32085c10b037a2a62085c0fd151e3e5454d8a91021216cc07d8a9d0b822a543358827066e1532084c0fb153a3e545488a9b0dfe3f7454b872d0b0a29a4770836b14fe2a64335870f204629d414c902b002a1ef42c68947152a42bc54940fd81f63a8454e40fb9f2a06f4391892081eb3f7454b40f181061bf2077ca910dce17042e485c5152a2a3c549858d11b2481440c881710521f4c27c85450dea1874314885d152d037607780dd17c903be0778c370e6a30ea077c7370e6630e2076cbd108b62f3a075caf316321ccc58b40df8b1a163c18c40dd97ce1cc45f440db8b22163c24b40d9828a477a06ac08d0b522aa455f8ad3158a2ae440a8ace81a724dc56940cf9112182c3ff91f7100d030602985ec810f2a5454d92c71519020e067809680fb110c043807d0b1248dc0de80c10106162491b807d0182034c9428ab881a7162491b807d018230a431a8589246e0fe403e80c1187e16ec0de8319085a1c0406a80d318921bc42f786cb050e1bf45f885690ace0a145a28b051d6619d4745887481ab034c2c4923707f201f40608c3f189206f418c84ab097e30a421680d518a216ec4aa861d0ded0356060807d0b1248dc9158ab881073144770922b0105034e17e8238819f1334265806a818301f40de83190b1e125c2c480cf0c6a16bc2ea86cb01821bda067c6350996133403586f681830c1406086f50ace033a060c2870b5e1b2c91b81bd02c6) (ReplayFast.packedGroup 6 0x24ec0b6805300ea12ac8d2807880eb052c34580c5155d014e05f872d0b823bf4877893b073e052c0298707021a1cac34580e70006030c06084ab019201d48d580ef874e0ee400f40c981de2d1a062cac901922af2061c54515922abc08c8abc817f24ec8778efd00061cac39687070b820434029903701ce1a2c38480bf158629b403a81e115922af45578f2b0e9d02fe2d9871315862a1c37f8a6d15922abc55e82230bde10c407a875114f214ac84d407982722b0a029c7070e5a043477e90ef12761c2405f883b1f6e031406180530046008403c86170dc6158408f41398b1e2a9a08fc18512c60622073c7070006011c49d8efd21de1cac396868b0b6617040738a8714da04fc5618ac9155e2af407a8e8f14f103d61a086e905320f52073c72d021a17040238efd21de039c87f813b2081039e877872d021a1c248c7824d0e5e447a023c70700e5000e39586550d5a1cb408690ef000617b40c7804701ce4444841830f1cb601ba023c6ad0e5a043487780030e56197c32a90b7027203d437a85f91fd61ab4396810d21de000c2f686f5084e1cac85b893b03b20ff402340f58e5a1cac33090b722b203d41ae8047803e047c39b8046831f43bc3a3413ba31e014481e9243110e4942029c053027504e65d8893b21de3bf439685b3031e04e4143418f8e6e3db400f413984b20a74112817704d61c0c218889e820b401c150818480e701cc353903880e739fc0398ea1176e04e4001818f02b60b6c08284a9050209f43cd8440831f39fc0018073176e063c16dc737003d063e1a78072827339fc0398ea1176e04e455e8a6d15922b0c557818f0a8a0b6c0ee834f86f20d3c08284a9076a430c88842db86aa15320eec01f086217bc536869f0b6a298416d83f5104a2adc85d901c831f10c41f486f10bde135c2da81190a4e163c4028aa70d32056c53040739cfe2edc92b829d07062edc750828704d61a7c09c82591dfa1cac39682250caa198432f8089054640dc0238073029611e425580c88093012423d411583ba2eac08a8baf031e45a439341dd831e193c08acba9150100961ae80b1236e04540888025098607721bbc34f06ee3dbc28b42b79d0a09ce092827300762e4a139c125039e09cc58982ad056e056c60f867118020d1c37483f900fa20ac62b8717092e219c2b0848f017620a445380f085e30fa470642b7978e0ef409281c318021e740e782ad0f7a1e9415b82f110562c8c24b43bd839e300439b803718c909ce60083bd10ce1e641188272877b073c39b83bd18c909ce0928b13180209cc5a843bd839e19cc1a386e900fa1c5a139c1cf0ce60d1c139821f074b104c11b43a181c606121c9c3f900990d7e2e1835e824b3c4409241219e22048208fcf11023d034e78880d281bb3c4406e40eb9e2203aa1c7cf1112210e367888f8c86ff3c4424e40d59e220352023cf11008d0da6788854880673c4401940359e2200d21b1cf1108e50d66788851286a73c4426c434d9e22255a19ccf1106b10cd6788893686633c44494432d9e220dfa02dcf1100b50cae7888fa6864f3c4436c43239e223c3a18ecf1109c10216788808485af3c4416b43159e2225ea185cf1111150c2678884a285f33c448b142f79e223c6a179cf1124d90b8e788927a85b33c4478f42d39e223e12167cf111eed0b367888c3285933c444cc42c19e222bd215fcf1117b90aee788899c85733c445a742b59e222d52159cf1116690ac67888b1c853b3c4455f42939e222d22147cf1117650a2e7888c2e850f3c4455842759e222e02135cf1114dd099e7888bbe84c33c445b342599e222b1212bcf11178909167888c5484873c445cc42419e22314211fcf11157108ce7888b44845b3c4460142299e222a22112cf111595086e7888ba484273c445f342119e222cfa104cf1116b5081e7888c58840b3c4462f42039e222fe2100cf1117a507f67888c6c83f73c4462d41f99e2230da0fbcf1116ad07d67888c0a83d73c4461d41e99e22309a0f3cf1118dd07967888c0683bf3c4458d41db9e222f3a0e7cf1118cd07367888c6283973c445ff41c99e2231a20e3cf1106d106ee7888b9c83733c4453d41b79e222e2a0dacf11172106ce7888ae2835b3c445ca41ab9e222dda0d2cf111845066e7888b3883333c4455441959e2230720c9cf1116f5063e7888bac831b3c4457d418b9e222b5a0c0cf11162105fe7888b0a82fb3c4458041779e22298a0bacf1115dd05ce7888b1682df3c44626416b9e222fc20b0cf11187d057e7888b8682bb3c4458241519e222eea0a7cf111851051e788803314f903b6788812101d9050616e918f205101561528054827f3c44567413d8bce0f842f4410586f24afa04fc1890316041404f413b9f3217b209cc163017904de78881a522c504d60af8fbe82673c4456941318e0a1a4421692330e3904be5308a8714f20a6484c412d8286447a094c299244d0476435801e82271a6c0894081810201ec26740cf8c6a026c07840bb897e17fa050c089017617947c580a08177025c04d80a1811e04742d285a90b560304094812d011a3cc405d8735019e016c4888bf91332267436e86ef0b6e206440b8dfb1afa02840b08829100612c437985251baa119442b8c02819f0c040478f310b5616641dc836b1e8a035205dc11d011a16ac5698f450b4a)))) (q (q (ReplayFast.packedGroup 6 0x14c1c082a3232a0aa4113828d05b23244760857d05ce0bbc121816f0afe3a7426986eb1b560abc693410d8e46014c025410183c204fc0fd85bb0dde014c0f281f710b605cc08089f103b504060fd85bb0dde014c0f2885b02e61a6c39288750f423af4138805303ca1a6c0fd85bb0dde1c9443887bb0d0e090c14d822e819b05a40d24053827e07ec03781e70dde014c0f081f706f6040477481db05ae138c704887104e21eec066814b1296043412140cd83f60dec03781e70dde04040fb805303c23ba40ed826f016a382413880cd034103562e180d480a7014c0f3806f86fa000a029c1fb00a6040409f405380de0d6c029406f824607ec377870103ee090c42381db09c60a641838873128e0cdc1a6816f027e0f74037412383f61bbc0fb81c9027e0dec92c82431dd2076c1838337069a01bc315861922164342037c37b02460bfc03783b682470dec17681230765041677e81c88173056405c41018b6e16ec0e685d303f103fe4468087249103c6179872481ab05640d340d38286064409e4087810e40341d683af11de034c029408786f6021a069c46503dd021e0088375075a034c000837d075e0dac13880190dfe023406a80870e6229845438a79025e19cc11086e905321efc3de8ef71dea1e6443c823b08ca2b2434a86ed06a21134419884f0b6615b455384d11e9e2b0a043c6ff0002299453e8a8b15a219cc37482990442183477a87bf0f321fdc11d8237013a070c23282c7089a021c555842b22721a0430e84e708f1035613e828100d2407a069c37d028e0c7414180190e62401454340cf85c238e2041c36114f101d603a838b000600a203ac0d5072a0e441cb80d3019e01f46c38d7b0106085c2b385610ad206bc33f80e3034201d40c240d381aa034c1c5839507220e5c728900705521c3430982a3232a0a3432d919d062635c4050806b015e041206ac03702ae034e1c5800301da0db419c40cd85be0ee2051c465037e094485480fe8117022c05140cb8cd619bc1ae81de814b05fc574834115c1027e133817f067e06da042d12115a1017619181ed04020dc410d404b83ce07941b881f68053004408440138ce2004a008c04b005200448b4863501e215a42b382850b5e071a014c02901aa00a400881bd00fa0fe41d89169003e15842b4809b0ace0a141848d8d072e0ea47098e070712085c7708855013d00a68b4801f014a020c01485670d96133403540118022012c04280cc8023032c0de83b122d2007c07885610136021436584cd009e004402e80a505422502042c09b01960d5c3d58561037a0fe48b4801f065a034c00b808481a704cc0cc829d04d6096406986ef1045032e0de83f922d2007c02587ab020204cc0cc829d0e021bbc31a80f10ac215a404d8567065a0a140bb826b0cea0dc434e821f0fe6096406584a502720e34216927510b621d40f091e71ec20892080c7ab00960cdc04280d581e203363618096810b06f48b4801f0e662aac33882710ac215a42b3832d050a21140428a7110ce087c3cc83a4809745a400f863500fa03c4365809b0ace1334035802080531bcc0414021819a361c1d58dd280333cfc80f8559053a158411f84d301ce04cc377801906d6151430e86290c7618d4112833100d20c3409c819724e6096419a80d51f6206640578681239500668168229203e039c0998301076a0cdc2ac829d0dde0064370829b054a0a9c37b812d03720bb4107826b04a21844183860f0b660e340258197093d006680f83010ab20b9c17491a9020200a40138021027606e400c865708ca454209dc0e70266407c18083b50ab20ba446a91a9020204ec14e86ef066e0c1c135413b8b66034c2c3838c81cf1eac09f870f0dea1eac09f870f01ce12ac06040e78c3a1eac750813901ce170412c843100a20a742d9813a82cb4a2443a84e28283032495e810882772554314822482730a1c09c8ab30e622abc3999169003d04e6143800306fa007c39b87ab155d047e39992bd003d043617d8b6281eb3b8409f80171dc2014455e8fdd15923a945578a6d0e5a0dac37a861d10ba209403987bb150e408c4288a7881cf3b8409f870f000d02e62e180b90b01021604280b70886039a042c0b7010a06f4073cba901cd02163998737016e005c07a80e700a22c0c5848af9010a176c373905f15fd03d691583f9160e2bf4586884510ca1f4c31a80f10a8a0fcc7f840e787161cdc07540c98b8a155400340bb90a601ca05bc73314ca1eac39b8a60810b450c39b8b0f2456297a02ec27f202e029200bc05d068e0d2405d8073002e02dc0428561007620ac56f40b780ba02ec0398017016e02160418084817701741a3834907161c5439b8733073a03240b2836307f220ac5c68b890b4a158424780bb01062e5c1eb82f117050326572803b1631031626380af087d021638a83a3073a361a02ec05d010a0d2419e873315e10216042805d80ba030e14d8796810b0d2419e87370f562bb202ec05d0e6e260202ec38b11ee0e2c042882b016e017436d40bf8b96001a03ac2fd1d39014e14d83011d823d1c0a082ea80a315642e28006806f06f41d88f3d006e18d47c58421203a1bdc11c8fdf0579011e113868300823adc12940039762000c383813f0e5a17043838003008e2b0c77e80bf00a21c1c396810d0b821cac32a800321de) (q (ReplayFast.packedGroup 6 0x37c7678092804b2f3458c8005179a313c032804b0b4a3dbc012835d17a23094338858f16b21a7c11180f5008602da07ac005189e012c0008341014e2e6a079c0f300de2b42079c723000a2adc23f80650ad605042ee80d38ac2001a049c35d00ca00140128169217e30f2042c0f301ea2214079810b01a603cc08580f50ac2021453685a5012639ec62e40d396b22edc536408581e60414085810d022e1a5c042901d1752034a042c04b010a019208bc0f3020a043411881c70002012c08580650862045c042c3630dd2417c0424117809619cc11886ff00060dac5d48a87025e0884757410d8096005c599410b820a03cc22e804a816f02dc62e4105a57a0412083c3772039041607980f5800a2d0a079c065000a01440798c3d156e16d407a8bcd189e1bbc0028bcd189e03fc1558b85090e2ee207ac04b000a2fbc3998ba9189d03ce028804b257a03d407987cf00a24af407a80f308fe01942b58ba9019a012c33984310dde1ccc082816507ce2e8a082c5a500ca012c36780bb17b6403c19b80bd0bfe158408b810a81e711fc032856b1752033462e80f307ce2f42079cc090096005c10f869f0ce6019421886ff06da48cc3cf87e30bfe09a425581e109160f8c1f480f318d503d611892bd00a2012c0328abd203a0774069c62915910146002805102822ada028c005016e2864028805a817b005c1a5811c816f15540494087800a2adc032804b107e19c405d8aa6810b001462780bb184901960328085000a4af424b408580ca049400183871585019604284bd010a019401485c10496429a042c065010a00146279143000a2ada042c005124a012a032c065000a4af455b4065897a0432017c087077500ae03586f8802b15642de800680270eec04383b4800b00bc02580150056001400985cb000e02342b485e9086a00c618181be802701945f28c090096134c37785bb00262ff42c6920500623994076881706d6200c408810716e9004e5f28c090b761bbc02585990b8605648ec82910b062f6c5d1842b0b2219c465a816506710016017804b0e6600540158013000a020e1b580748027012c00b85d30b9609cc0038545010617a425584b700263092041c08d00950016025808d005630e400a804b002e020c1398431000a02142d98e4d07ea209c40e8b190c8e3bdc0ad810f17a20c5c5cd4085802a00ac025801704e6001400385e90a8a1094263804d009609cc2c68c3918ba0464635806b08c900160258c2504b64b1c0a585b3019a001c2f481270009020e61c804b23b20a446128bd10b2219c44228f9f10be3b0c5ac4065809a2fda018c4d5009616347838e650e8a0dac4348f0324322bcc8048b7480572ea400ac109002a014455e401589de0054018810900562b0c0398a8700060dac02580170dce146c750813914da07c43a7905f07ea207455380b71dee043c8158a78805701cc543800306d6012c00b86e70b320d9c05e83c70b821744015814b02723f7455e872115920ffc26980b70de20fa43dc8e190532020a018c4ef002a012c0188073125500c6025858d1586164455390af157a13bc00a86ff150e00c453c873305322b4400191d3214e0dac0a586a7208621845644031809616345618591154e42bc38584ef002a04241b392a10b821aa407a82fd0ad2075c032402f809600bc2c4858d0b2200c45618aa702ce2a1c85780ff1fce01bc0258a7906822af456880850dde0c1c536403189de0aac025858d0b1213bc0868bc306f62f34632830107d63d14924804d0df21bdc19b8b8f18a615a410c8b4d0dde261c09e402f820a13bc025808d01fe0c041bd8f450062407c0df8465005e1b842b4843b04a2098c0698184821b03fc1bd921280633d141bd830101fe013433c82e7228a082c74e8031027a01b487f83a0820f0a641a081b0820b40b454380ff14f20a64025834114322af40378ad106ca39c2080c6290bfa105c32a86148157395c0ea80ab212902ee05d83df0b423d9a066c8c9233e30e205dc8df0ac21be47ce8399028a02bc1a24053844219cc0838e5703861ba414c823d013a0d140a28564809704fc026804b00a63a840f340538202073405d81db019a052c02981e503f60dbc18f8649052e0a647f982430f2e05ca080c0cd02b204fa05dc13f02ae0332025c0cd0296014c0fd81f90176079c37785bb0202073426b804b07ed04060808163019902ee05d810183f203340a5805303ca07ec0ed813f020207342da8431217a205c40e87451dee21dc08681e7020a090c34381f6820b0e1c0fd909d0a560412086c6ef0d360dbc392410182b2033606681e700060e1c09f40cd820207ec06685b7039a174c09f40cd820244a4080810d03f61bbc380805303ca073426b8123027e172c1c081f703b61a74759822310e23b3c3dd86870486033409585730b124a740d286dd02de397c053833702e619d4919412b885e15c40d291770b520a3416c8dfe819b014c0f281fb063642f47f98337085e03340b941238202043402981e5027e172c095410183ee07e402981e50246076c34d81fb0b761bbc086872510e21eec3438243020204b48bf813f06c2078c0b48e5f039a06947d8816e825b014c0f2869b03f616ec377872510e21eec3438243053604fc14682fd033a0cca091c69b03f616ec377810d0e4a21cc080813f0e02) (ReplayFast.packedGroup 6 0xb62e38032800300641008209044600d40018027039e01840a5815302aa00045e481bb005a4af4120402d85320dec01381cf006a08348c640018296080410482230cda0c8c00088850bb20902000c14b0402088c217866d03760d6414c90df231a015c8bc8001048216240fe8171038e18a401640618032000c01381cf040a135c1048201006a01840fa832304f201bc2f786cf0daa07f403c81bb06b2119c000879f038e18a475e832503c2442c30c407985fa1192037c2790446009c0e7842f0e0a19b441b80670f3e1efc40c826d0d0e02d40dd88850536090441785b3034e068c16e8fb3003d01861048223004e073c21787050cda2f240dd8299257a0c04120846503fa17bc4a38750801f17cc2f88c7d001e320a01ac03500c200640f4406180c21cdc01b4061800600d45d48bdf014e000c01a8ba917be3ba408a80270dfe19ac07f8a1916fa14141a086e905324af418c85470096308438b894710c900d601b8731006901561808042806b000c01a80550a0a009c0ca85b700c20454377819b09c621cc43888030f7601e415f868703260d84810873509ae01bc04281ee80f3182401ac0550a0a009c0ca85b700c20454377818d006a0afc0cd84871792064a01ac18d004e06540cd8061022a0cec02a85050b6e1bbc271885b006a21cc0f0880300df0a6c17e82eb0236408a030c70d0546000c1c0914d1cd212440ab82a90cb60f9c1894055943202a405f404f82f217a2021c35d002500a602180b6804f170c002402580f208d437e401b800a170c0014005800a16641244005800a006c16180231aa2455c9498002800b3544012801b0e1616641af85e70046455c00291b302b203542c182dd05ca1bdc33281c1042a009c02780290596074c00f4027830a061c1278970804b166416180272352179a00dc5bf24e601840039273096e130425d8ce30dc610cc2cc91290c0e39ac2b4819703a2006c02a8025065205c41684055a3be0154037401ba4e6130467181972252174c21e8e2f11aa12ec219801b03ad01ce277850501b6162c1224017802e0d041a9406f838e2502006c00b001901262d680b10d1202ac72b83df0222075402440338ab2001a014c1a3019e069a00fc0ff0032007c0018029110a016c1c987350406134c377836b0702408c14d82fd017a225403281210a8a03f405080b9019a16dc2718e5310e60784401852905d500a600c888500b6007c1b5800303be07d4337827b0702408c2d7829b05fa082444a812105f2187410f802923b2174c19580c9095a04c2014c021014209cc0258029041e43f40ce8d5906660ea42b78d56805315a413280690bd202bc0cf80e880430284010401f8e621cdc00c82ad00060dec17e8083112a2c8c0468bf3003e35ec6e980591dd60bd200fc7310b22163419591d904e500665d48003803e01bc00140118c524072001c00300321cc400f801101fe29f2008c01900061cc400f92bd15760044563858d0dce40b454583010cd600cc14c871708ca219437c855900e5004600c80030e62007c8168a8b060203fc53e801314e20d74008902b06d603bc04380a2802300640018731003e0c04008902d151603fc53e8299257a1ef42328072803f00a400f407380321bfc5668ac1128e2aea014c0190e6e000a00cc0290032007a014c0e7071600a200ac6ad00e5004635680148007004400140478d5a011a01bc037000502063568080819b1ab409240078d5a001a03ec07d0005032635680dc81831ab4060406d8d5a01b205fc3f9000502f63568338816f1ab4155405b8d5a016a047c6ad011d02a63568326814f45a4001409b8d5a02a2049c6ad0889021e356872e810b118c00140838d5a2b6203cc6ad0529019635682d8809f013c0014061897e000a028c1570d5a01cc816810880770194030805100f201f41fc81bd22d20a445978b2b011a00ec59886ef250a21ac26b8b2d0dd2399482f836b017a3c0c56a407980ca01441c29169166d0196028838500c2005c39983f9037a2d2c59d8291011a00ec5a89285163e24bc5a0406180a201848b482b280c30144030838504110186030829300a201f40de819b05220ae426b85b71eb61d1443b8065146a026c94240658dde020c078406187f201467748073067101362dc83f68097485c1bf402580f60182002c0f704bd000e02580510e66000c0268025000a0f9c62740518006009400280511dd22fba028c00307ce0092001c051009a000c032856b009601e407f8085010e30e40668c2d16fe1bbc1a083071679021e07f8025009a0194002804b0b9632bc0038561189e30f45c282890dd21a32042c005257a2ee203cc04d000a016c0128561017e013400180dc809b2ea4012c00302723a845688005156e047c0254003804a0134084804b009a001455b80650ad6000c05d8078800701340028ab701922af40398a8700060dac0258025003e005c0328f9f0e9e20640438a6c809b0094002804d1752016a026c0bb010a009406985b30b9a17fc25592a300ca10c402580eb071e19c42c7804d0d361f3c26b86ef1f22392c732881906d61f9c781848d01da0dcc0d4404d80ca012c6048c5d002e417c37480a706c50096042802501e5010e08385fe804b4af403280250b7210c4002804b16060aac5dc8b4306e6013461e90010dde49d473288710b12))) (q (q (ReplayFast.packedGroup 6 0x6462b404780323182020c019186900fe00c8240807b0064104403b80320812019c019040100c600c81fc805700640f540258032073a011c0190375008600c8b82803f0064572401d80322c3200bc0191629005600c8c2a80230064620400f8032312a006c0ff0009002604f80a506960d0c5b04005800600242488009001e2ea400287350022003434181bb0dd608040008299016245dc2d481eb002a075401584c7018a198c0a980f9061500360028735001e0024006810f0001005601382d30726422c6e382050c3a0a7c0fe4009802a2ea400780050e6a077c1c980270182001c004827b0cde08141698273004a16cc2e581eb0862005c00e801f040208847af8fe103f9007e15183811ee100765d48027000a1cd4008800f04ca00040258d7b072e0e046f240178e6a001c2e581eb0b66009c1698393040a077c33780c100f601fc0408017040208847af81fd00ee1bd200acba9002213bc00780050e6a077c2b4802704f600540908157001a005c0258031003a007c0c288950141007e31d807b0166440c011860110de153c010401d975200540908027000a1cd4008800f0ad2005c025803103be09ec2b38069003e0072018c00d0e1a00442778262803f03940718021014225ba00ec1570306061404480a10cfe026c0d3401782ae16a4340801704ca01b42f480af11ba112c0cf809b01d1005e87881be802b00440028735001e159c2b484ef062200042d48015038e25d405780310039005600780050e6a0c440008ba903be0cec13d8567003e01d444a83a71bae1bcc19482c51bd2131c05786b30da100465d480050e6a00440078015062202ec000401587ce0482008cba900b5003e39b8004801b45f402b400b807607b2002c01b003203340058005002200645d34005806600542b5800f000a19ac00b800d00222fa40ad8af7007a2de41a5882701762fca01ec00f002a00440ad801717d210c42b5800d000a22145f9858d1eca1d1401e400b80320014398800f007e0c44005810f06b1002e002801717d219ac005805b001e012401f400b8ad6002a01fc017000a0c442b5866b00222bdc09b8be9007e2fcc005c82700060e4c005403f801e16a400288850ac22de41ef80530a31005e0078cb10005003e00c80050e6200d400d827300822fcc00780050b1e2bdc4428b792012219c2d280050b1e2bdc3358b37112a020c349821f111d003e020801b006a0014335803f002209cc4d089a517e62e9c2c7842f110a005c5bc86e90e2e217c409804717f625ac0a585a5001e01c459b4047802201045f992a3000500fe002873106aa01045f982a3206a04d402381d5007d00f60028731007a02f2020c0350036033421780050e62164437384ef0cd61bfc0268ba700822bdc09b88010442219c42f914b0f32301408080990179010606180050e62013400d80cd006a0d649638041000616cc1c98007011a0254006404d85461c34277800300a20c8201ec693000a19ac37f889515ee020c10f80a1192e1d4a008c731000b001400d81ca800b000c0198203003207d4002803d02d615842ff80070956172c109832f08622554008822c807b00f42b5801903ea00cc101800509de013410d815700ae46540328895043a196c330822b014201742e585e91bfe12dc18a405d858219bc0198203003207d4380821308623d7c116862923323f3c30a4057803e4862026c03d058200cc10184d7003207d400286ef0d1e0134392887310e2200c3dd860d0356007c408404d8622006402e403d8066080c26b801903ea0014377868f0922086c01e866d006a45dc024810f042605ac0d5805d00c100f6248821b046200640fa8033040600143778057007a01340b585610bfe017c80e86f91086109c182886d00d6053427180ad01c233140d48cf4809b018c026821280c700cc101801903ea45dc01a806f10290136248821b046200cc10184d7003207d400286ef0d1e01747d8804d00c200d40a582e302d1018637587251f62013443880350296192c094405f803207d434785ff09560cbc35d403d807a031c015c0410d0601a472d802a807b0064030806f03e6015c019820309ae00640fa80050dde1a3c392887510e61fdc401805f0d76187430f822d203a11940b586f51fae05247d8865f007a00d202fc01903ea00cc10186ef0d1e001439288731006018c02f81f309ae12ac04b85ff00da15140b580ad0a4e3ec401a877f0b52420445682ce80c300cc101801903ea0014377868f05920aec03084ab0bfe05ac03787251f6221cc01a880322ee1494257821280df0dac781805c80c3018415940578d72015c06b82b304ee0186248801903ea00cc10180050dde1a3c16482bb04360174271887510e61f9c401852500c2084c2e59177000e00d42b0881502d5018621883e480af1ae401982030ad600640fa800500c2084c02b82b280c3172c8bb80071b46158404783151b51015e019820309ae00640fa86ef00ae052c0ab805d0099015e35a86b9046200640fa803304060014377805702b605a410d8337060e0b8a02bc0330406135c2b5801903ea00d402b881910ea3bcc93a83150c26017202bc4310066080c4aa822d003207d434787e7091a09740338629190900ce0168002800b16cc2db8005039500be8138301005d000600c80010d260822000c0030002) (ReplayFast.packedGroup 5 0x217c43387990602004c046822100060dec0038f4500b609c40498087020608ec04e80210072320c26f8067006a05ec1cd91388073000c003805b00521634373866b001a002c0048005205a017438b88670602023437f838b00b203443bb865d11ca326c033808a80430884335800d00160024002902d00ba00a42c686e70e2e219c3cc885f00063d141388237000e0c0404681ff038a326c26f80208053000c37f8009000a009c031804b0dd22864003804900824af424b8005205a0024026806300960a6418084651e7e0244023400b80aa0012004c003000a28640138731000e0b340028a190012009c12286ef01fe06d400580550572121c0c0400b8e62002c00dc00300520012005c0090036095a004c003008613bc003856b000a286405b8731059a002401c828f086201540054039807200243778731000a03fc02184d5008a3c1c732881706e60ac400287010532251c2a382b4808b00e400486ef0ad6001c0028a190e620b3407f804304ea0a6402284e3042100e600486ef0e62010c2778005016e03fc26a80070e02162c01a8065007219342188571051e09d40be86eb05320cfc3fd86de80730014021858b006a019400486ef0ad6001c50c8731059a13bc05b80ff00720a3c13a817d090e084201cc0050086162c01a8065001215ac0038a190e620b3427780b701fe1c0401c86eb04c206cc3378221009e3d7c0d64039800a010c2c5803500ca0024377856b000e286439882cd09de02dc07f84d50d1e01a493b887510e20dec813833700161eec0949209007101a62778005016e01a4005c1750cde001438083010016087c7af87ea80d30dcc0c587010cde08847af82b5009f151c00240098e62010c2778005016e286407f80070ad60a2c13381b7009e01cc032800902fe19bc08983730525013e0218005143203fc39881b70dd6001c145843109de02dc26a8f0700aa207477b8817103206dc1338701000a00240bf866f1fee03ec1808465040d010e3988005205a010c95e8150808700141808043009e001c034814f00d60a2a034c06900da08cc0ae83730cde0cfc089406da57a0012035c00506020dec0938557258a1bec28790a522d501a60278069000a4af40af4069800a22145e08160809f00141bd86ef0b6e03fc81392bd066e08cc183815e80734a1c0d94007800a0dec02a90270b963d140038093010e0b540d38039009d0196058835d00ca16241e991b703120364009406581fe001403e40198032032a031c019056d018600c836880bf006476f405d80320bda02dc0190e85015e00c8ada80a70064578405180322ed2026c019178d012e00c8b928093)) (q (ReplayFast.packedGroup 3 0xc0038009003600046588007001200140278030800b001c004802d0076006c019803d04460014382800101fe02ec011803f0532002c00c802e80171bc42f78007001200ac03086eb09a620f421880270049001e002830108ca0024005806d001e0014180800b005215ac0048f3f203e18748548545000600440038057002a017c3f0400b800a00a42c686e7001a002c3358009205a0c0402e871710ca004c029801f053211948548017241a0072009c0290b1a1b9c335800d00160024002902d00ba1c5c4338301002607b410f8465048e000c12a800700a1004e014858d0dce19ac006800b00120014816805d0e2e) (ReplayFast.packedGroup 0 0x6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25157 : (runProg 6 (evenMask 217) (s25157,get4 s25157 0) p25157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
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
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h87 h91 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25157 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),Z4589,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5631,Z1818,Z1818⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7683,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z173 68),Z3910,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1222,(R Z4967 u15 15),Z1222,Z1222⟩,⟨Z1981,(R Z6325 u80 80),Z1981,Z1981⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u65 Z428 65),(R Z4204 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 (R u91 Z1427 91) 124),Z5146,(R u124 (R u91 Z1427 91) 124),(R u124 (R u91 Z1427 91) 124)⟩,⟨Z2161,Z6962,Z2161,Z2161⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z698 78),Z4429,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1591 91),Z5371,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2344,(R Z7434 u80 80),Z2344,Z2344⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z4636,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5701,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2689 u50 50),Z7776,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4068 u15 15),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1271 121),(R Z4992 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2025,Z6541,Z2025,Z2025⟩,(R u117 Z2833 117)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4257,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1474,(R Z5222 u87 87),Z1474,Z1474⟩,⟨Z2198,(R Z7070 u80 80),Z2198,Z2198⟩,(R Z3209 u122 122)⟩,⟨⟨(R Z752 u80 80),Z4465,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u64 Z1621 64),Z5516,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u112 Z2385 112),(R Z7475 u80 80),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1104,Z4713,Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z5760,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z7838,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4108 u15 15),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1320,(R Z5028 u15 15),Z1320,Z1320⟩,⟨(R u112 Z2065 112),Z6742,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2901⟩,⟨⟨(R u68 Z580 68),Z4306,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z5267 u87 87),Z1507,Z1507⟩,⟨(R Z2240 u123 123),(R Z7191 u80 80),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3323⟩,⟨⟨(R Z859 u113 113),Z4506,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1692 65),Z5561,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2430 112),Z7601,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1135,(R Z4917 u15 15),Z1135,Z1135⟩,⟨Z1948,Z5831,Z1948,Z1948⟩,(R u117 Z2745 117)⟩,⟨⟨(R u68 Z367 68),Z4152,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),Z5079,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2119 121),Z6850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z634 78),Z4404,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1543 78),Z5331,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z7367,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3413⟩,⟨⟨Z917,Z4546,Z917,Z917⟩,⟨Z1760,Z5599,Z1760,Z1760⟩,⟨(R u112 Z2482 112),Z7653,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4606,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5649,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,Z7702,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z180 1),Z3934,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1228,(R Z4977 u15 15),Z1228,Z1228⟩,⟨Z1995,Z6361,Z1995,Z1995⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z461 u14 14),(R Z4220 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1435 124),Z5161,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2167,Z6980,Z2167,Z2167⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4436,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1603 u87 87),Z5381,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2348,(R Z7441 u80 80),Z2348,Z2348⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z4645,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z5715,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 (R u114 Z2694 114) 124),Z7787,(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4076 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1279 121),(R Z5000 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2029,Z6553,Z2029,Z2029⟩,(R u117 Z2844 117)⟩,⟨⟨Z541,Z4264,Z541,Z541⟩,⟨Z1485,(R Z5234 u87 87),Z1485,Z1485⟩,⟨Z2212,Z7112,Z2212,Z2212⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z756 u80 80),Z4469,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u64 Z1625 64),Z5527,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7483 u80 80),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1928,Z5781,Z1928,Z1928⟩,(R u53 Z2728 53)⟩,⟨⟨(R u4 Z335 4),(R Z4117 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R Z5047 u15 15),Z1328,Z1328⟩,⟨Z2072,(R Z6789 u80 80),Z2072,Z2072⟩,(R Z2909 u128 128)⟩,⟨⟨(R u68 Z592 68),Z4312,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1515,(R Z5283 u87 87),Z1515,Z1515⟩,⟨Z2246,Z7232,Z2246,Z2246⟩,Z3351⟩,⟨⟨(R Z887 u50 50),Z4512,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1703 65),Z5577,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2435 112),Z7627,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R (R Z4924 u15 15) u87 87),Z1151,Z1151⟩,⟨Z1961,Z5864,Z1961,Z1961⟩,Z2753⟩,⟨⟨(R Z384 u80 80),Z4169,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5106,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u121 Z2126 121),Z6863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z640,Z4413,Z640,Z640⟩,⟨Z1548,Z5339,Z1548,Z1548⟩,⟨(R u124 (R u112 Z2287 112) 124),Z7386,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3424⟩,⟨⟨(R Z941 u27 27),Z4552,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,Z5607,Z1782,Z1782⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z7658,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z4616,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5670,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z7720,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z187 1),Z3966,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1232 u87 87),(R Z4981 u15 15),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2005,Z6457,Z2005,Z2005⟩,(R u53 Z2809 53)⟩,⟨⟨(R u78 Z473 78),(R Z4237 u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1447,Z5170,Z1447,Z1447⟩,⟨Z2177,Z7009,Z2177,Z2177⟩,(R u64 Z3170 64)⟩,⟨⟨Z744,Z4452,Z744,Z744⟩,⟨(R u64 Z1613 64),Z5395,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2365,(R Z7455 u80 80),Z2365,Z2365⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z4694,Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z5728,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2700 124),Z7797,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4081 u15 15),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1302,(R Z5010 u15 15),Z1302,Z1302⟩,⟨Z2042,Z6592,Z2042,Z2042⟩,(R u64 Z2874 64)⟩,⟨⟨(R u4 Z554 4),Z4280,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R Z5239 u87 87),Z1497,Z1497⟩,⟨Z2219,Z7126,Z2219,Z2219⟩,(R u64 Z3266 64)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z4477,(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1643,Z5537,Z1643,Z1643⟩,⟨(R u78 Z2394 78),Z7518,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3839,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1123,Z4731,Z1123,Z1123⟩,⟨Z1937,Z5788,Z1937,Z1937⟩,(R u53 Z2735 53)⟩,⟨⟨(R u4 Z345 4),(R Z4124 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1338 u122 122),(R Z5053 u15 15),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2083,Z6821,Z2083,Z2083⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4377,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1531,(R Z5291 u87 87),Z1531,Z1531⟩,⟨(R (R Z2267 u48 48) u60 60),Z7262,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3357⟩,⟨⟨(R u114 Z894 114),Z4520,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R Z1736 u50 50),Z5583,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2439,Z7637,Z2439,Z2439⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R (R Z4936 u15 15) u87 87),Z1182,Z1182⟩,⟨Z1969,Z5914,Z1969,Z1969⟩,(R u53 Z2761 53)⟩,⟨⟨(R u1 Z398 1),Z4182,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z5114,Z1394,Z1394⟩,⟨Z2147,Z6895,Z2147,Z2147⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z684 78),Z4418,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1562,Z5344,Z1562,Z1562⟩,⟨Z2304,(R Z7423 u80 80),Z2304,Z2304⟩,Z3430⟩,⟨⟨(R Z966 u87 87),Z4574,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1791,Z5615,Z1791,Z1791⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7665,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z4629,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z5679,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7750,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4056 u15 15) u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R Z4987 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2020,Z6493,Z2020,Z2020⟩,(R u53 Z2819 53)⟩,⟨⟨Z490,(R Z4248 u87 87),Z490,Z490⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨(R Z2188 u122 122),Z7016,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z748,Z4461,Z748,Z748⟩,⟨Z1617,Z5413,Z1617,Z1617⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7464 u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨(R u117 Z1907 117),Z5749,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u114 Z2706 114) 124),Z7805,(R u124 (R u114 Z2706 114) 124),(R u124 (R u114 Z2706 114) 124)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4101 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1313,(R Z5019 u15 15),Z1313,Z1313⟩,⟨Z2059,(R Z6716 u80 80),Z2059,Z2059⟩,(R u64 Z2879 64)⟩,⟨⟨(R u4 Z561 4),Z4297,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1501,(R Z5256 u87 87),Z1501,Z1501⟩,⟨Z2230,Z7161,Z2230,Z2230⟩,(R u64 (R (R Z3287 u48 48) u60 60) 64)⟩,⟨⟨(R u65 Z840 65),Z4496,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5547,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2415,Z7553,Z2415,Z2415⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,(R Z4907 u15 15),Z1127,Z1127⟩,⟨Z1943,Z5809,Z1943,Z1943⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z352 4),Z4138,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1370 91),(R Z5072 u87 87),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2102 57),Z6826,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z629 78),Z4388,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1537,(R Z5309 u87 87),Z1537,Z1537⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7332,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3382⟩,⟨⟨Z901,Z4537,Z901,Z901⟩,⟨Z1749,Z5590,Z1749,Z1749⟩,⟨Z2446,Z7644,Z2446,Z2446⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1191,(R Z4948 u15 15),Z1191,Z1191⟩,⟨Z1974,Z6193,Z1974,Z1974⟩,(R u117 Z2781 117)⟩,⟨⟨(R u65 Z421 65),Z4188,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1419 u27 27) u60 60),Z5134,(R (R Z1419 u27 27) u60 60),(R (R Z1419 u27 27) u60 60)⟩,⟨Z2157,(R Z6940 u80 80),Z2157,Z2157⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z688 78),Z4424,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1583,Z5351,Z1583,Z1583⟩,⟨Z2320,(R Z7428 u80 80),Z2320,Z2320⟩,Z3471⟩,⟨⟨(R u4 Z978 4),Z4584,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5623,Z1814,Z1814⟩,⟨(R u114 Z2602 114),Z7674,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z987 4),Z4592,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5645,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7685,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u68 Z174 68),Z3922,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1223,(R Z4968 u15 15),Z1223,Z1223⟩,⟨Z1982,(R Z6333 u80 80),Z1982,Z1982⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u65 Z430 65),(R Z4208 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5153,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2162,Z6967,Z2162,Z2162⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4430,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u91 Z1592 91),Z5372,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2345,(R Z7435 u80 80),Z2345,Z2345⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4641,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5703,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2690 u50 50) u60 60),Z7778,(R (R Z2690 u50 50) u60 60),(R (R Z2690 u50 50) u60 60)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4069 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4993 u15 15),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2026,Z6544,Z2026,Z2026⟩,(R u117 Z2834 117)⟩,⟨⟨(R u91 Z525 91),Z4260,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1475,(R Z5230 u87 87),Z1475,Z1475⟩,⟨Z2207,(R Z7071 u80 80),Z2207,Z2207⟩,Z3211⟩,⟨⟨(R Z753 u80 80),Z4466,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u64 Z1622 64),Z5517,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u112 Z2386 112),(R Z7476 u80 80),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,Z4714,Z1105,Z1105⟩,⟨(R u117 Z1917 117),Z5764,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2723 53),Z7840,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4113 u15 15),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1322,(R Z5032 u15 15),Z1322,Z1322⟩,⟨(R u112 Z2067 112),Z6752,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2904⟩,⟨⟨(R u68 Z581 68),Z4308,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,(R Z5273 u87 87),Z1509,Z1509⟩,⟨(R Z2241 u123 123),(R Z7198 u80 80),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3331⟩,⟨⟨Z864,Z4508,Z864,Z864⟩,⟨(R u65 Z1694 65),Z5562,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2431 112),Z7602,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1137,(R Z4919 u15 15),Z1137,Z1137⟩,⟨Z1949,Z5833,Z1949,Z1949⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z372 68),Z4156,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1381 91),Z5086,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2121 121),Z6853,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z635 78),Z4405,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1544,Z5335,Z1544,Z1544⟩,⟨(R u124 Z2282 124),Z7370,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3417⟩,⟨⟨Z924,Z4548,Z924,Z924⟩,⟨Z1765,Z5600,Z1765,Z1765⟩,⟨(R u112 Z2485 112),Z7654,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4608,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5652,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2637,Z7705,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z181 1),Z3942,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1229 u87 87),(R Z4978 u15 15),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1998,Z6409,Z1998,Z1998⟩,Z2806⟩,⟨⟨(R Z462 u14 14),(R Z4224 u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1436 124),Z5163,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2171,Z7002,Z2171,Z2171⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4437,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1606,Z5388,Z1606,Z1606⟩,⟨Z2353,(R Z7447 u80 80),Z2353,Z2353⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z4646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨(R u114 Z2695 114),Z7788,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z264,(R Z4077 u15 15),Z264,Z264⟩,⟨(R u121 Z1280 121),(R Z5001 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6557,Z2030,Z2030⟩,(R u117 Z2846 117)⟩,⟨⟨Z546,Z4265,Z546,Z546⟩,⟨Z1487,(R Z5235 u87 87),Z1487,Z1487⟩,⟨Z2215,Z7114,Z2215,Z2215⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z4472,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u64 Z1626 64),Z5528,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7503,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,Z4720,Z1115,Z1115⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,(R u53 Z2729 53)⟩,⟨⟨(R u4 Z339 4),(R Z4118 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,(R Z5049 u15 15),Z1331,Z1331⟩,⟨(R u112 Z2073 112),Z6800,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2910 u128 128)⟩,⟨⟨Z599,Z4369,Z599,Z599⟩,⟨Z1518,(R Z5284 u87 87),Z1518,Z1518⟩,⟨(R (R Z2263 u48 48) u60 60),Z7234,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3352⟩,⟨⟨(R Z888 u50 50),Z4513,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z7633,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1152,(R (R Z4926 u15 15) u87 87),Z1152,Z1152⟩,⟨Z1963,Z5865,Z1963,Z1963⟩,(R u53 Z2755 53)⟩,⟨⟨Z387,Z4173,Z387,Z387⟩,⟨(R (R u91 Z1391 91) u123 123),Z5110,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u121 Z2128 121),Z6865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2956 57)⟩,⟨⟨Z641,Z4414,Z641,Z641⟩,⟨Z1553,Z5341,Z1553,Z1553⟩,⟨Z2295,(R Z7399 u80 80),Z2295,Z2295⟩,Z3425⟩,⟨⟨(R Z943 u27 27),Z4557,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1787,Z5608,Z1787,Z1787⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7660,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z4617,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5671,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z7737,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z202 65),Z3970,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1233 u87 87),(R Z4982 u15 15),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2008,Z6469,Z2008,Z2008⟩,(R u53 Z2810 53)⟩,⟨⟨(R u78 Z478 78),(R Z4238 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1459,Z5171,Z1459,Z1459⟩,⟨(R Z2183 u122 122),Z7010,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u64 Z3172 64)⟩,⟨⟨Z745,Z4453,Z745,Z745⟩,⟨Z1614,Z5396,Z1614,Z1614⟩,⟨(R u112 Z2375 112),(R Z7458 u80 80),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,Z4696,Z1088,Z1088⟩,⟨(R u117 Z1900 117),Z5730,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2701 124),Z7799,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z277,(R Z4085 u15 15),Z277,Z277⟩,⟨Z1305,(R Z5011 u15 15),Z1305,Z1305⟩,⟨(R Z2052 u48 48),Z6657,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u4 Z555 4),Z4281,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z5243 u87 87),Z1498,Z1498⟩,⟨Z2222,Z7142,Z2222,Z2222⟩,(R u64 Z3268 64)⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4481,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1653 u80 80),Z5540,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2401,Z7533,Z2401,Z2401⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3840,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1124,Z4732,Z1124,Z1124⟩,⟨Z1938,Z5792,Z1938,Z1938⟩,(R u53 Z2736 53)⟩,⟨⟨(R u4 Z346 4),Z4128,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u122 122),(R Z5056 u15 15),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2086 57),Z6822,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u78 Z626 78),Z4380,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u78 Z1532 78),(R Z5303 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2268 u48 48) u60 60),Z7279,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3359⟩,⟨⟨Z895,Z4521,Z895,Z895⟩,⟨Z1743,Z5586,Z1743,Z1743⟩,⟨Z2442,Z7639,Z2442,Z2442⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1184,(R Z4938 u15 15),Z1184,Z1184⟩,⟨Z1971,Z5989,Z1971,Z1971⟩,(R u53 Z2762 53)⟩,⟨⟨(R u1 Z401 1),Z4184,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1415 u27 27),Z5123,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2149,Z6910,Z2149,Z2149⟩,(R u124 Z3098 124)⟩,⟨⟨(R u78 Z685 78),Z4420,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1568,Z5347,Z1568,Z1568⟩,⟨Z2316,(R Z7424 u80 80),Z2316,Z2316⟩,Z3441⟩,⟨⟨Z970,Z4576,Z970,Z970⟩,⟨Z1796,Z5616,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7667,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z4632,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z5683,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7755,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4057 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4989 u15 15),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2021,Z6517,Z2021,Z2021⟩,(R u53 Z2820 53)⟩,⟨⟨Z493,(R Z4249 u87 87),Z493,Z493⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨Z2189,Z7018,Z2189,Z2189⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z749,Z4462,Z749,Z749⟩,⟨Z1618,Z5414,Z1618,Z1618⟩,⟨Z2380,(R Z7468 u80 80),Z2380,Z2380⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,Z4705,Z1100,Z1100⟩,⟨(R u117 Z1909 117),Z5752,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 (R u114 Z2707 114) 124),Z7819,(R u124 (R u114 Z2707 114) 124),(R u124 (R u114 Z2707 114) 124)⟩⟩,⟨⟨Z316,(R Z4104 u15 15),Z316,Z316⟩,⟨Z1314,(R Z5020 u15 15),Z1314,Z1314⟩,⟨(R u112 Z2061 112),Z6725,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2882⟩,⟨⟨(R u4 Z563 4),Z4298,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1502,(R Z5257 u87 87),Z1502,Z1502⟩,⟨(R Z2236 u123 123),Z7163,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3317⟩,⟨⟨(R u65 Z843 65),Z4497,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5549,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2418,Z7574,Z2418,Z2418⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,(R Z4908 u15 15),Z1128,Z1128⟩,⟨Z1944,Z5812,Z1944,Z1944⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z353 4),Z4140,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1372 91),Z5074,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2112 121),Z6827,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z631 78),Z4389,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1538 78),(R Z5312 u87 87),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u124 Z2276 124),Z7337,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3384⟩,⟨⟨(R u114 Z903 114),Z4538,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u114 Z1750 114),Z5594,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2447,Z7646,Z2447,Z2447⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3891,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1197,(R Z4950 u15 15),Z1197,Z1197⟩,⟨Z1975,Z6253,Z1975,Z1975⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z422 65),(R Z4192 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1421 91),Z5136,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2158,(R Z6942 u80 80),Z2158,Z2158⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u78 Z695 78),Z4425,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1585 91),Z5361,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2321,(R Z7430 u80 80),Z2321,Z2321⟩,Z3472⟩,⟨⟨(R u4 Z980 4),Z4585,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7675,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),Z4604,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5646,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z7691,Z2623,Z2623⟩⟩,⟨⟨Z175,Z3926,Z175,Z175⟩,⟨Z1224,(R Z4974 u15 15),Z1224,Z1224⟩,⟨Z1984,(R Z6341 u80 80),Z1984,Z1984⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z431 65),(R Z4212 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5155,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2164,Z6976,Z2164,Z2164⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4432,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1595,Z5378,Z1595,Z1595⟩,⟨Z2346,(R Z7438 u80 80),Z2346,Z2346⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z4642,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z5704,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2692 u50 50) u60 60),Z7779,(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4072 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4994 u15 15),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2027,Z6545,Z2027,Z2027⟩,(R u117 Z2835 117)⟩,⟨⟨(R u91 Z529 91),Z4261,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1476,(R Z5231 u87 87),Z1476,Z1476⟩,⟨Z2209,Z7107,Z2209,Z2209⟩,Z3237⟩,⟨⟨(R Z754 u80 80),Z4467,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1623,Z5519,Z1623,Z1623⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z7477 u80 80),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,Z4716,Z1108,Z1108⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,(R u53 Z2724 53)⟩,⟨⟨(R Z333 u87 87),(R Z4114 u15 15),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1325,(R Z5034 u15 15),Z1325,Z1325⟩,⟨(R u112 Z2070 112),(R Z6781 u80 80),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u68 Z586 68),Z4309,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1511,(R Z5275 u87 87),Z1511,Z1511⟩,⟨Z2242,Z7220,Z2242,Z2242⟩,Z3337⟩,⟨⟨Z875,Z4509,Z875,Z875⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2433 112),Z7614,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1141,(R Z4920 u15 15),Z1141,Z1141⟩,⟨Z1950,Z5834,Z1950,Z1950⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z373 68),Z4157,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1384 91),Z5087,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2123 121),Z6856,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z638,Z4406,Z638,Z638⟩,⟨(R u78 Z1545 78),Z5336,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u124 Z2284 124),Z7374,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3420⟩,⟨⟨(R Z938 u27 27),Z4549,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1770,Z5604,Z1770,Z1770⟩,⟨(R u112 Z2491 112),Z7656,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4613,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5662,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z7714,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z182 1),Z3954,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1230 u87 87),(R Z4979 u15 15),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2001,Z6412,Z2001,Z2001⟩,(R u53 Z2807 53)⟩,⟨⟨Z464,(R Z4234 u87 87),Z464,Z464⟩,⟨(R u124 Z1438 124),Z5164,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2173,Z7005,Z2173,Z2173⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z742,Z4440,Z742,Z742⟩,⟨Z1611,Z5389,Z1611,Z1611⟩,⟨Z2354,(R Z7449 u80 80),Z2354,Z2354⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z4648,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z5721,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2697 124),Z7791,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4078 u15 15),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1288,(R Z5002 u15 15),Z1288,Z1288⟩,⟨Z2033,Z6561,Z2033,Z2033⟩,Z2859⟩,⟨⟨(R u4 Z548 4),Z4269,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R Z5236 u87 87),Z1495,Z1495⟩,⟨Z2216,Z7116,Z2216,Z2216⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4473,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1634,Z5530,Z1634,Z1634⟩,⟨(R u78 Z2392 78),Z7506,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,Z4729,Z1116,Z1116⟩,⟨Z1933,Z5784,Z1933,Z1933⟩,(R u53 Z2731 53)⟩,⟨⟨(R u4 Z340 4),(R Z4120 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1336 u122 122),(R Z5050 u15 15),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 Z2076 112),Z6812,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2911 u128 128)⟩,⟨⟨Z618,Z4372,Z618,Z618⟩,⟨Z1528,(R Z5288 u87 87),Z1528,Z1528⟩,⟨(R Z2264 u48 48),Z7258,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3353⟩,⟨⟨Z891,Z4516,Z891,Z891⟩,⟨Z1734,Z5580,Z1734,Z1734⟩,⟨(R u112 Z2437 112),Z7634,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1153,(R (R Z4933 u15 15) u87 87),Z1153,Z1153⟩,⟨Z1965,Z5868,Z1965,Z1965⟩,(R u53 Z2756 53)⟩,⟨⟨(R u1 Z389 1),Z4174,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5111,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2131,Z6870,Z2131,Z2131⟩,(R u57 Z3010 57)⟩,⟨⟨Z651,Z4416,Z651,Z651⟩,⟨Z1555,Z5342,Z1555,Z1555⟩,⟨Z2297,(R Z7407 u80 80),Z2297,Z2297⟩,Z3427⟩,⟨⟨(R u91 Z945 91),Z4569,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1788,Z5609,Z1788,Z1788⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7661,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),Z4618,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5676,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7738,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4049 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1234,(R Z4983 u15 15),Z1234,Z1234⟩,⟨Z2010,Z6471,Z2010,Z2010⟩,(R u53 Z2817 53)⟩,⟨⟨(R u78 Z479 78),(R Z4245 u87 87),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨(R Z2185 u122 122),Z7012,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u64 Z3174 64)⟩,⟨⟨Z746,Z4454,Z746,Z746⟩,⟨(R u64 Z1615 64),Z5410,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 Z2376 112),(R Z7461 u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z4701,Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z5731,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 (R u114 Z2703 114) 124),Z7800,(R u124 (R u114 Z2703 114) 124),(R u124 (R u114 Z2703 114) 124)⟩⟩,⟨⟨Z281,(R Z4088 u15 15),Z281,Z281⟩,⟨Z1308,(R Z5013 u15 15),Z1308,Z1308⟩,⟨(R Z2055 u48 48),Z6689,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u4 Z557 4),Z4284,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5245 u87 87),Z1499,Z1499⟩,⟨Z2224,Z7148,Z2224,Z2224⟩,(R u64 Z3273 64)⟩,⟨⟨(R u1 Z814 1),Z4484,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5541,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2412,Z7536,Z2412,Z2412⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3841,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1125,(R (R Z4904 u15 15) u87 87),Z1125,Z1125⟩,⟨Z1939,Z5794,Z1939,Z1939⟩,(R u117 Z2737 117)⟩,⟨⟨(R u4 Z347 4),Z4136,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u122 122),(R Z5060 u87 87),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u57 Z2089 57),Z6823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u78 Z627 78),Z4384,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1534 78),(R Z5305 u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2269 112),Z7287,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3373⟩,⟨⟨(R u114 Z897 114),Z4524,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1744 114),Z5588,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2443,Z7640,Z2443,Z2443⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1186,(R Z4939 u15 15),Z1186,Z1186⟩,⟨Z1972,Z6061,Z1972,Z1972⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z415 65),Z4185,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1417 u27 27) u60 60),Z5125,(R (R Z1417 u27 27) u60 60),(R (R Z1417 u27 27) u60 60)⟩,⟨Z2151,(R Z6934 u80 80),Z2151,Z2151⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z686 78),Z4421,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1580 91),Z5348,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2318,(R Z7425 u80 80),Z2318,Z2318⟩,Z3469⟩,⟨⟨(R u4 Z973 4),Z4581,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5617,Z1808,Z1808⟩,⟨(R u114 Z2598 114),Z7669,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z4633,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5685,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,Z7757,Z2666,Z2666⟩⟩,⟨⟨Z228,(R Z4058 u15 15),Z228,Z228⟩,⟨(R u121 Z1268 121),(R Z4990 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2022,Z6533,Z2022,Z2022⟩,(R u53 Z2821 53)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4250 u87 87),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1472,(R Z5206 u87 87),Z1472,Z1472⟩,⟨Z2194,(R Z7038 u80 80),Z2194,Z2194⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z750,Z4463,Z750,Z750⟩,⟨(R u64 Z1619 64),Z5417,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u78 Z2383 78),(R Z7470 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,Z4706,Z1101,Z1101⟩,⟨(R u117 Z1911 117),Z5757,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 Z2709 124),Z7823,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4105 u15 15),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1316,(R Z5025 u15 15),Z1316,Z1316⟩,⟨Z2062,Z6727,Z2062,Z2062⟩,Z2891⟩,⟨⟨(R u4 Z564 4),Z4300,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1504,(R Z5264 u87 87),Z1504,Z1504⟩,⟨(R Z2238 u123 123),Z7180,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3319⟩,⟨⟨(R u65 Z845 65),Z4498,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5554,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2428 112),Z7598,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,(R Z4909 u15 15),Z1132,Z1132⟩,⟨Z1945,Z5813,Z1945,Z1945⟩,(R u117 Z2743 117)⟩,⟨⟨(R u68 Z361 68),Z4141,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1373 91),Z5075,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2115 121),Z6833,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z632 78),Z4392,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1540 78),Z5327,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u124 Z2278 124),Z7339,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3385⟩,⟨⟨(R u114 Z908 114),Z4540,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1752 114),Z5596,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2453,Z7648,Z2453,Z2453⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3898 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1219,(R Z4951 u15 15),Z1219,Z1219⟩,⟨Z1976,Z6277,Z1976,Z1976⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z424 65),(R Z4200 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5137,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2159,(R Z6943 u80 80),Z2159,Z2159⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u78 Z696 78),Z4426,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1586 91),Z5362,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2334,(R Z7431 u80 80),Z2334,Z2334⟩,Z3473⟩,⟨⟨(R u4 Z982 4),Z4586,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z5628,Z1816,Z1816⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7676,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4605,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5648,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,Z7693,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z176 1),Z3930,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1226,(R Z4975 u15 15),Z1226,Z1226⟩,⟨Z1986,Z6353,Z1986,Z1986⟩,(R u117 Z2788 117)⟩,⟨⟨Z440,(R Z4218 u87 87),Z440,Z440⟩,⟨(R u124 Z1433 124),Z5156,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2166,Z6978,Z2166,Z2166⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4433,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u91 Z1598 91),Z5380,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2347,(R Z7440 u80 80),Z2347,Z2347⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z4644,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z5707,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 Z2693 114),Z7784,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4074 u15 15),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4998 u15 15),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2028,Z6549,Z2028,Z2028⟩,(R u117 Z2843 117)⟩,⟨⟨(R u91 Z538 91),Z4262,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1479,(R Z5233 u87 87),Z1479,Z1479⟩,⟨Z2210,Z7109,Z2210,Z2210⟩,Z3257⟩,⟨⟨(R Z755 u80 80),Z4468,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u64 Z1624 64),Z5520,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2388 112),(R Z7479 u80 80),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,Z4717,Z1113,Z1113⟩,⟨Z1924,Z5767,Z1924,Z1924⟩,(R u53 Z2725 53)⟩,⟨⟨Z334,(R Z4116 u15 15),Z334,Z334⟩,⟨Z1326,(R Z5035 u15 15),Z1326,Z1326⟩,⟨(R u112 Z2071 112),(R Z6787 u80 80),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u68 Z587 68),Z4310,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1513,(R Z5281 u87 87),Z1513,Z1513⟩,⟨Z2244,Z7227,Z2244,Z2244⟩,Z3341⟩,⟨⟨Z885,Z4510,Z885,Z885⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2434 112),Z7619,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1146,(R (R Z4923 u15 15) u87 87),Z1146,Z1146⟩,⟨Z1957,Z5837,Z1957,Z1957⟩,(R u117 (R Z2752 u113 113) 117)⟩,⟨⟨(R u68 Z379 68),Z4160,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5102,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u121 Z2125 121),Z6859,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z639,Z4408,Z639,Z639⟩,⟨(R u78 Z1546 78),Z5338,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z7384,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3422⟩,⟨⟨Z940,Z4550,Z940,Z940⟩,⟨Z1776,Z5606,Z1776,Z1776⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7657,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z4614,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5668,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,Z7719,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z186 1),Z3958,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1231 u87 87),(R Z4980 u15 15),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2003,Z6453,Z2003,Z2003⟩,(R u53 Z2808 53)⟩,⟨⟨(R u78 Z472 78),(R Z4236 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1439 124),Z5168,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2175,Z7006,Z2175,Z2175⟩,Z3158⟩,⟨⟨Z743,Z4449,Z743,Z743⟩,⟨Z1612,Z5393,Z1612,Z1612⟩,⟨Z2356,(R Z7454 u80 80),Z2356,Z2356⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3795,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u87 87),Z4693,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1879 53),Z5723,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2699,Z7794,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z269 78),(R Z4080 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1296,(R Z5008 u15 15),Z1296,Z1296⟩,⟨Z2036,Z6564,Z2036,Z2036⟩,(R u64 Z2873 64)⟩,⟨⟨(R u4 Z551 4),Z4273,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,(R Z5238 u87 87),Z1496,Z1496⟩,⟨Z2217,Z7122,Z2217,Z2217⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),Z4476,(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1637,Z5531,Z1637,Z1637⟩,⟨(R u78 Z2393 78),Z7508,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,Z4730,Z1119,Z1119⟩,⟨Z1935,Z5785,Z1935,Z1935⟩,(R u53 Z2732 53)⟩,⟨⟨(R u4 Z341 4),(R Z4122 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1337 u122 122),(R Z5052 u15 15),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2079,Z6819,Z2079,Z2079⟩,(R u57 Z2916 57)⟩,⟨⟨Z619,Z4376,Z619,Z619⟩,⟨(R u78 Z1529 78),(R Z5290 u87 87),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R Z2265 u48 48) u60 60),Z7261,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3355⟩,⟨⟨Z892,Z4517,Z892,Z892⟩,⟨(R Z1735 u50 50),Z5582,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2438,Z7635,Z2438,Z2438⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1155,(R (R Z4935 u15 15) u87 87),Z1155,Z1155⟩,⟨Z1968,Z5871,Z1968,Z1968⟩,(R u53 Z2757 53)⟩,⟨⟨(R u1 Z392 1),Z4181,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5113,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2136,Z6872,Z2136,Z2136⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z683 78),Z4417,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1557,Z5343,Z1557,Z1557⟩,⟨Z2299,(R Z7411 u80 80),Z2299,Z2299⟩,Z3428⟩,⟨⟨(R u91 Z952 91),Z4573,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1789,Z5613,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7663,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),Z4620,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5678,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7744,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4050 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R Z4986 u15 15),Z1235,Z1235⟩,⟨Z2016,Z6477,Z2016,Z2016⟩,(R u53 Z2818 53)⟩,⟨⟨(R u78 Z485 78),(R Z4246 u87 87),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1469,Z5188,Z1469,Z1469⟩,⟨(R Z2187 u122 122),Z7013,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3183⟩,⟨⟨Z747,Z4456,Z747,Z747⟩,⟨(R u64 Z1616 64),Z5411,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 Z2377 112),(R Z7462 u80 80),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,Z4702,Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z5748,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u114 Z2704 114),Z7804,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4092 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1310,(R Z5017 u15 15),Z1310,Z1310⟩,⟨(R u112 Z2058 112),Z6692,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2878⟩,⟨⟨(R u4 Z560 4),Z4293,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R Z5246 u87 87),Z1500,Z1500⟩,⟨Z2228,Z7154,Z2228,Z2228⟩,(R u64 Z3279 64)⟩,⟨⟨(R u1 Z823 1),Z4493,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5546,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2413,Z7546,Z2413,Z2413⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3854,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1126,(R Z4905 u15 15),Z1126,Z1126⟩,⟨Z1942,Z5795,Z1942,Z1942⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z351 4),Z4137,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1368 91),(R Z5071 u87 87),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2095 57),Z6825,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z628 78),Z4385,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1536 78),(R Z5308 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u124 Z2271 124),(R Z7295 u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3375⟩,⟨⟨(R u114 Z899 114),Z4536,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1746 114),Z5589,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2445,Z7643,Z2445,Z2445⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1189,(R Z4941 u15 15),Z1189,Z1189⟩,⟨Z1973,Z6129,Z1973,Z1973⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u65 Z418 65),Z4186,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5126,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2154,(R Z6937 u80 80),Z2154,Z2154⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z687 78),Z4422,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1582,Z5350,Z1582,Z1582⟩,⟨Z2319,(R Z7426 u80 80),Z2319,Z2319⟩,Z3470⟩,⟨⟨(R u4 Z976 4),Z4582,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5621,Z1813,Z1813⟩,⟨(R u114 Z2599 114),Z7671,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z4634,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z5686,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,Z7773,Z2673,Z2673⟩⟩,⟨⟨Z244,(R Z4060 u15 15),Z244,Z244⟩,⟨(R u121 Z1270 121),(R Z4991 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2024,Z6537,Z2024,Z2024⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z515 u15 15),(R Z4252 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1473,(R Z5207 u87 87),Z1473,Z1473⟩,⟨Z2196,Z7042,Z2196,Z2196⟩,(R Z3208 u128 128)⟩,⟨⟨Z751,Z4464,Z751,Z751⟩,⟨Z1620,Z5509,Z1620,Z1620⟩,⟨(R u78 Z2384 78),(R Z7471 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3809,Z88,Z88⟩,⟨Z1103,Z4708,Z1103,Z1103⟩,⟨(R u117 Z1913 117),Z5759,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2710 124),Z7827,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z329,(R Z4106 u15 15),Z329,Z329⟩,⟨Z1317,(R Z5027 u15 15),Z1317,Z1317⟩,⟨(R u112 Z2064 112),Z6736,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2897⟩,⟨⟨(R u68 Z574 68),Z4305,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5266 u87 87),Z1505,Z1505⟩,⟨(R Z2239 u123 123),(R Z7190 u80 80),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3321⟩,⟨⟨(R u65 Z849 65),Z4505,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2429 112),Z7599,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1134,(R Z4913 u15 15),Z1134,Z1134⟩,⟨Z1947,Z5816,Z1947,Z1947⟩,(R u117 Z2744 117)⟩,⟨⟨(R u68 Z366 68),Z4149,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1375 91),Z5078,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2117 121),Z6844,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z633 78),Z4402,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1542 78),Z5330,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u112 Z2279 112),Z7341,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3388⟩,⟨⟨Z911,Z4545,Z911,Z911⟩,⟨(R u114 Z1755 114),Z5597,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u112 Z2481 112),Z7650,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3902,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1221,(R Z4966 u15 15),Z1221,Z1221⟩,⟨Z1977,(R Z6309 u80 80),Z1977,Z1977⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u65 Z427 65),(R Z4202 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1426 91),Z5144,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2160,Z6953,Z2160,Z2160⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z697 78),Z4428,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1589,Z5369,Z1589,Z1589⟩,⟨Z2342,(R Z7432 u80 80),Z2342,Z2342⟩,Z3475⟩,⟨⟨(R u4 Z984 4),Z4588,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z5630,Z1817,Z1817⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7682,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25157 ok25157)
