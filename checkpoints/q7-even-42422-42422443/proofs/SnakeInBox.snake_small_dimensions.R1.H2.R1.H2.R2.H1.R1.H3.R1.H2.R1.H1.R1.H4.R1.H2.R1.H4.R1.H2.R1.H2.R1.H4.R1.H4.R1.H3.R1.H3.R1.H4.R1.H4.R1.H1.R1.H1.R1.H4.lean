import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s25191 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 119858981978166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182403) (lf 1022425978204897318) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 1044936275599786040) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646761) (lf 963872583764852794) (lf 1646761) (lf 1646761)) (node (lf 103915728511147) (lf 14362280022) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920480632667160590) (lf 7231862344203410636812) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8389566549)) (node (node (lf 14161240211) (lf 7822194193255813709854) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 8855473099850629562452) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430036119) (lf 8559982885914686996500) (lf 14430036119) (lf 14430036119)) (lf 211114555015280)) (node (node (lf 102815008776331) (lf 819749698234925100) (lf 102815008776331) (lf 102815008776331)) (node (lf 1531963) (lf 1044959917650018318) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798886) (lf 1044919782924877850) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473717))) (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 113262180548666) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 124806918504504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194319)) (node (node (lf 7453250302387237781643) (lf 983045) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 138553901154406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974477) (lf 6789077437138304417806) (lf 1974477) (lf 1974477)) (lf 8523800679)) (node (node (lf 47832447049751) (lf 102265185058846) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 1135026961187274842) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569883) (lf 828743701471100948) (lf 14698569883) (lf 14698569883)) (lf 3195149)) (node (node (lf 34636831121435) (lf 139649520484396) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029098) (lf 1022418280549646358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205353373736) (lf 96763197653024) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195197))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 954865383637680186) (lf 12416524455) (lf 12416524455)) (node (lf 1908937) (lf 124807321157694) (lf 1908937) (lf 1908937)) (lf 1085498367919587504)) (node (node (lf 9961593089371192508422) (lf 1144026464464650316) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 981896877006602316) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14295916739) (lf 738668406630514702) (lf 14295916739) (lf 14295916739)) (lf 8121032761)) (node (node (lf 7896026205551422750854) (lf 138549069316126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 1144052852273938552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1695903) (lf 828744798566613014) (lf 1695903) (lf 1695903)) (lf 3277079)) (node (node (lf 12819095695) (lf 1144008871808794668) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 137999044804634) (lf 16980091061) (lf 16980091061)) (node (lf 1007727) (lf 107758314094624) (lf 1007727) (lf 1007727)) (lf 3490125))) (node (node (node (lf 598041) (lf 837756401035460638) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 125358150811726) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 639588118806249484) (lf 1679437) (lf 1679437)) (lf 2023651)) (node (node (lf 1187981) (lf 119855828107354) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 8486484171881704013902) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 7231952417295469838350) (lf 117112149942421) (lf 117112149942421)) (lf 114852565098911132447113276)) (node (node (lf 1269787) (lf 963857189729648670) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 124803965747212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 846759199492243478) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 29140078338083) (lf 9371864822732938641460) (lf 29140078338083) (lf 29140078338083)) (node (lf 1144019321196298398) (lf 127550328954912) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056363) (lf 90166128214052) (lf 2056363) (lf 2056363)) (lf 3539287)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 12214796342) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1022418282294476848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676909) (lf 1044938474623041596) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812045835) (lf 13825531982) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 828739303156154380) (lf 1695943) (lf 1695943)) (lf 7852433461)) (node (node (lf 46732801155093) (lf 6715425577628246376478) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 9298239993616737894484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882133) (lf 81370034733076) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 12684845205) (lf 8855274919476792344620) (lf 12684845205) (lf 12684845205)) (node (lf 34638576115739) (lf 1022418280415428628) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108608413863) (lf 846761398515499034) (lf 128108608413863) (lf 128108608413863)) (lf 3522871))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 125356808634426) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 855787289937690684) (lf 1646665) (lf 1646665)) (lf 1958119)) (node (node (lf 81000834017446539126980612) (lf 16912449541) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243175) (lf 139654083887216) (lf 12819243175) (lf 12819243175)) (node (lf 1974417) (lf 7305586271203111387150) (lf 1974417) (lf 1974417)) (lf 7986798647)) (node (node (lf 84023517546408279848181766) (lf 7896044219945569435678) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 9298240002412830916708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605909) (lf 8560181044298291658772) (lf 68725718605909) (lf 68725718605909)) (lf 3326221)) (node (node (lf 17044242358287) (lf 927836089292013612) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 1022425977131155478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789388489) (lf 882806686598234144) (lf 132506789388489) (lf 132506789388489)) (lf 3195205))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 113263388508236) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 124807723810884) (lf 6107553867) (lf 6107553867)) (lf 974947)) (node (node (lf 7600770206283894702214) (lf 963886877550231636) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 9298185946023162839116) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 855761998686978062) (lf 14430134419) (lf 14430134419)) (lf 1024123)) (node (node (lf 3825410071) (lf 8412634118803669221406) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091751) (lf 1022399588180606988) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144034166482518174) (lf 891795194289324054) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3178785)) (node (node (lf 158331889238040) (lf 7822257255745224917044) (lf 158331889238040) (lf 158331889238040)) (node (lf 34638576148511) (lf 124806381305888) (lf 34638576148511) (lf 34638576148511)) (node (lf 811051) (lf 6174736416) (lf 811051) (lf 811051)) (lf 3457359))) (node (node (node (lf 1253511) (lf 11543814188) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 139651802185806) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285601153036) (lf 8559955859918876213260) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2056403)) (node (node (lf 1812111379) (lf 1080989263955099748) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 9371972923417646891086) (lf 12282405043) (lf 12282405043)) (node (lf 134154714497172) (lf 7231979438893234110478) (lf 134154714497172) (lf 134154714497172)) (lf 139105000063164)) (node (node (lf 50031738707979) (lf 1026907584512950302) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279119897) (lf 1022401787338113038) (lf 66524279119897) (lf 66524279119897)) (node (lf 130307766132933) (lf 8560145016600784257046) (lf 130307766132933) (lf 130307766132933)) (lf 3260711)) (node (node (lf 88255274378863047984037892) (lf 8855401024664405458996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 1022418281489170468) (lf 14161584323) (lf 14161584323)) (node (lf 7584194661) (lf 828759094633889840) (lf 7584194661) (lf 7584194661)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 9371864823832450269238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1022424879364341808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211047)) (node (node (lf 10403029131) (lf 14630821978) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 139652607492186) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 5534689832924518449166) (lf 13893198023) (lf 13893198023)) (lf 16443547861)) (node (node (lf 10182981059645284720644) (lf 8855247890182446678046) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 1026938370838528086) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900403601361141784) (lf 8560036929110215540756) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3383707)) (node (node (lf 10335977612) (lf 113261241024556) (lf 10335977612) (lf 10335977612)) (node (lf 94905178124558541550600218) (lf 124804502585364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870067985174806694) (lf 846766893925957664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881))) (node (node (node (lf 172037) (lf 3506547) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 138550948364346) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 103360737509436) (lf 5973286981) (lf 5973286981)) (lf 7584210993)) (node (node (lf 13758472331) (lf 17046683653) (lf 13758472331) (lf 13758472331)) (node (lf 16040583345) (lf 8486430127586663841868) (lf 16040583345) (lf 16040583345)) (node (lf 6107603027) (lf 6493947546356924235790) (lf 6107603027) (lf 6107603027)) (lf 17114783927)) (node (node (lf 118209782161559) (lf 113260301500446) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930791) (lf 9372081021903331885156) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794263) (lf 6789095455934860443670) (lf 1794263) (lf 1794263)) (lf 3178773)) (node (node (lf 87421577519247) (lf 8855401020266358947884) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 1044959918186889238) (lf 68723570860077) (lf 68723570860077)) (node (lf 8855486620552901755048) (lf 891816085010481184) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439))) (node (node (node (lf 139271) (lf 3383707) (lf 139271) (lf 139271)) (node (lf 8560118009301034123428) (lf 125358016593996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 124807858061382) (lf 14698520779) (lf 14698520779)) (lf 679987)) (node (node (lf 3288473615) (lf 1144030862511161428) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914660876304) (lf 9371981929517390020684) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 78071499849742) (lf 1744981) (lf 1744981)) (lf 2072827)) (node (node (lf 5972893717) (lf 7822347315643144585246) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841239) (lf 1022408384273760268) (lf 105015642841239) (lf 105015642841239)) (node (lf 811075) (lf 6936714444521079078934) (lf 811075) (lf 811075)) (lf 3293473)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 124807186710560) (lf 12819325111) (lf 12819325111)) (node (lf 1941731) (lf 6789194542823244169252) (lf 1941731) (lf 1941731)) (lf 3424597))) (node (node (node (lf 1253509) (lf 12080701492) (lf 1253509) (lf 1253509)) (node (lf 33538393350181) (lf 126458065109076) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 828739301008474124) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 5570224147) (lf 1144039658604183652) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 9298122900026426048596) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 891790797719519246) (lf 1761367) (lf 1761367)) (lf 17114783935)) (node (node (lf 12550660251) (lf 6715425585324827770924) (lf 12550660251) (lf 12550660251)) (node (lf 11511308765289616048152) (lf 1022413881966198798) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074085041039229092) (lf 792718200034033690) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440941)) (node (node (lf 95119098552483) (lf 9371972909123995729972) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 1022424878559035428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389501029) (lf 8560136028093227171896) (lf 8389501029) (lf 8389501029)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 12282306727) (lf 1135007169977974838) (lf 12282306727) (lf 12282306727)) (node (lf 127007486173379) (lf 1044959919931719728) (lf 127007486173379) (lf 127007486173379)) (lf 7449927759)) (node (node (lf 11476787339) (lf 15435874309) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 138553766936676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695945) (lf 8559955861018387841038) (lf 1695945) (lf 1695945)) (lf 8523817079)) (node (node (lf 14295441557) (lf 7896026205547059920926) (lf 14295441557) (lf 14295441557)) (node (lf 103916265447573) (lf 1144031961552978006) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388745191374874) (lf 8560081965106489327636) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3260681)) (node (node (lf 12617678988) (lf 125355869110316) (lf 12617678988) (lf 12617678988)) (node (lf 105016045559963) (lf 124804636344342) (lf 105016045559963) (lf 105016045559963)) (node (lf 66528037642343) (lf 1044926379994693664) (lf 66528037642343) (lf 66528037642343)) (lf 3440955))) (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 7822347331036307374138) (lf 7046832169) (lf 7046832169)) (node (lf 1646791) (lf 1044938474623098940) (lf 1646791) (lf 1646791)) (lf 16175177961)) (node (node (lf 1171471) (lf 963882479503720524) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 8486457149184428113996) (lf 16040386703) (lf 16040386703)) (node (lf 6107586627) (lf 7231817309306648477710) (lf 6107586627) (lf 6107586627)) (lf 66528440295513)) (node (node (lf 6715326495144419672198) (lf 125354929586206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1144040757646000230) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761487) (lf 7305604289999667413014) (lf 1761487) (lf 1761487)) (lf 3326229)) (node (node (lf 12819095707) (lf 1035922480349102124) (lf 12819095707) (lf 12819095707)) (node (lf 12685107381) (lf 846761398985261082) (lf 12685107381) (lf 12685107381)) (node (lf 893027) (lf 104459510726688) (lf 893027) (lf 893027)) (lf 3342663))) (node (node (node (lf 204817) (lf 3506559) (lf 204817) (lf 204817)) (node (lf 3959775243) (lf 139651667968076) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 127558583386200) (lf 13893197963) (lf 13893197963)) (lf 2007267)) (node (node (lf 9731956877) (lf 117655797940229) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 1144026463994839116) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 792711605917188110) (lf 51132995510293) (lf 51132995510293)) (lf 2072701)) (node (node (lf 10268893333) (lf 8412670147600688250910) (lf 10268893333) (lf 10268893333)) (node (lf 135801968320663) (lf 1022421578413490188) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859779) (lf 7010591492808599076886) (lf 1859779) (lf 1859779)) (lf 3178789)) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 124807857881120) (lf 17114325179) (lf 17114325179)) (node (lf 1958091) (lf 828752497564123172) (lf 1958091) (lf 1958091)) (lf 3408215))) (node (node (node (lf 1384593) (lf 837769595174993974) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 139652204838996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 1044912086343483404) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121131109)) (node (node (lf 10403111059) (lf 1144052852743716988) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9298140914424935563348) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713690646) (lf 6493929535256949604372) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8523849841)) (node (node (lf 12550627467) (lf 810742498980167724) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857240) (lf 1022424877082640398) (lf 101717040857240) (lf 101717040857240)) (node (lf 61029942616103) (lf 882790193923620890) (lf 61029942616103) (lf 61029942616103)) (lf 3309873)) (node (node (lf 125905692598437) (lf 112162400469046) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 1044959919126413348) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389500973) (lf 882806688208945208) (lf 8389500973) (lf 8389500973)) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 125356540198966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 124805710544934) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 8560172059089269456956) (lf 16175177901) (lf 16175177901))) (node (node (lf 7379454317793767374980) (lf 13690830853) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 138552827412566) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 6789194529629104635916) (lf 13893198023) (lf 13893198023)) (lf 8389566517)) (node (node (lf 7748434236364146507923) (lf 7895981169550786134046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1035944470581657684) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650839) (lf 792714901499150356) (lf 16577650839) (lf 16577650839)) (lf 3162371)) (node (node (lf 120409073901723) (lf 9371765739143089799212) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638710399019) (lf 124804502126612) (lf 34638710399019) (lf 34638710399019)) (node (lf 108203214782563297027211302) (lf 792718202986954778) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359031))) (node (node (node (lf 1335435) (lf 3539307) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 116560715481146) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 101161714286648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974511)) (node (node (lf 1155085) (lf 1089656) (lf 1155085) (lf 1155085)) (node (lf 11879669927) (lf 139653412798566) (lf 11879669927) (lf 11879669927)) (node (lf 1679505) (lf 6936651389728249266190) (lf 1679505) (lf 1679505)) (lf 8523800663)) (node (node (lf 84022336846697872777953286) (lf 7527109338470707314718) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 9372081016405773746266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698504347) (lf 8560117993903508357140) (lf 14698504347) (lf 14698504347)) (lf 3244301)) (node (node (lf 18144022421519) (lf 918828890037256236) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 846759199962005526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132506789404901) (lf 1044931877552914464) (lf 132506789404901) (lf 132506789404901)) (lf 3350935))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 9298122885732774887482) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 138001460723774) (lf 1663051) (lf 1663051)) (lf 958547)) (node (node (lf 9731956875) (lf 1144026463994478599) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176731369614) (lf 9298140910026889052236) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14295916691) (lf 792711602964267022) (lf 14295916691) (lf 14295916691)) (lf 8120901689)) (node (node (lf 1253401) (lf 139648580960286) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 138001326563388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2089119) (lf 846759197344530454) (lf 2089119) (lf 2089119)) (lf 3326231)) (node (node (lf 855771350710796430) (lf 9372080991117006307372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091053) (lf 1044959918455324698) (lf 16980091053) (lf 16980091053)) (node (lf 909387) (lf 108857557303328) (lf 909387) (lf 909387)) (lf 3359055))) (node (node (node (lf 598057) (lf 10604306462) (lf 598057) (lf 598057)) (node (lf 1400995) (lf 131955220676686) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 639588119074684940) (lf 51132458688581) (lf 51132458688581)) (lf 2023635)) (node (node (lf 1450129) (lf 1135026961925505114) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 981897976518230094) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 828740402936217614) (lf 134704470204565) (lf 134704470204565)) (lf 139105000128748)) (node (node (lf 50029859659787) (lf 981871588239163422) (lf 50029859659787) (lf 50029859659787)) (node (lf 1515577) (lf 1044959917515800588) (lf 1515577) (lf 1515577)) (node (lf 107598678076773038304280644) (lf 7231979443291280621590) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407)) (node (node (lf 29140078370853) (lf 8412670159695316156468) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294659) (lf 127558583386144) (lf 4765294659) (lf 4765294659)) (node (lf 1663147) (lf 1044925280483508260) (lf 1663147) (lf 1663147)) (lf 3178841)))) (node (node (node (node (lf 548883) (lf 3424615) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670172896167501956) (lf 846773493613166640) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16980484301) (lf 104459779375166) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812062219) (lf 14228168788) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 131956025983066) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 8560117989505461846028) (lf 16040714439) (lf 16040714439)) (lf 16980549861)) (node (node (lf 10182836929063844724740) (lf 98966650126366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 1135023662652391508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691760790363645214744) (lf 1044916484389994516) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293443)) (node (node (lf 12684845197) (lf 837764096744439852) (lf 12684845197) (lf 12684845197)) (node (lf 32439015923739) (lf 846758100450377748) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076870068535266394310) (lf 855768597501820954) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211577))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 126456320278586) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 882808887701962812) (lf 4899528773) (lf 4899528773)) (lf 2089199)) (node (node (lf 9887797121270128132100) (lf 16912523388) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879637135) (lf 16912449656) (lf 11879637135) (lf 11879637135)) (node (lf 1080977173958426768) (lf 675618015336906766) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 7986667575)) (node (node (lf 118207768879251) (lf 8043618172535514284062) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 9372026978707803340900) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725718605901) (lf 1044916484390453268) (lf 68725718605901) (lf 68725718605901)) (lf 3162383)) (node (node (lf 34636696870935) (lf 9371873825534146887724) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 124804636803094) (lf 1548349) (lf 1548349)) (node (lf 132506789388457) (lf 101160975794208) (lf 132506789388457) (lf 132506789388457)) (lf 3260741))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 116561923440716) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 124807723843652) (lf 6107521035) (lf 6107521035)) (lf 974899)) (node (node (lf 1187857) (lf 1026937272333533268) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 8855473095452583051340) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 882783596853854222) (lf 14698569923) (lf 14698569923)) (lf 1040507)) (node (node (lf 5972893719) (lf 918821193455861790) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091735) (lf 1022401787203895308) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 82469277925398) (lf 1859683) (lf 1859683)) (lf 3211553)) (node (node (lf 158331889238032) (lf 112162266251316) (lf 158331889238032) (lf 158331889238032)) (node (lf 69823216705591) (lf 101161713991712) (lf 69823216705591) (lf 69823216705591)) (node (lf 614443) (lf 127550328864800) (lf 614443) (lf 614443)) (lf 3490127))) (node (node (node (lf 1384583) (lf 11543830572) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 117661971955796) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 675616912067182604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056371)) (node (node (lf 3422724115) (lf 125353252028516) (lf 3422724115) (lf 3422724115)) (node (lf 12550840499) (lf 1144027563506466894) (lf 12550840499) (lf 12550840499)) (node (lf 1098995421161226388) (lf 855762000432054286) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1139548161054703804)) (node (node (lf 10404224882845061103626) (lf 9298185920734395400222) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11511025036863824265240) (lf 124804099473422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705812644005) (lf 882787996242837526) (lf 134705812644005) (lf 134705812644005)) (lf 3309863)) (node (node (lf 88255274414891845003001860) (lf 8486529193584326639668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 846766896543399972) (lf 13624729795) (lf 13624729795)) (node (lf 8389533805) (lf 96763197980720) (lf 8389533805) (lf 8389533805)) (lf 3293529)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 10847144912192706764806) (lf 963870383869182006) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98531217785703672605851654) (lf 1022425978875985968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523751535)) (node (node (lf 11476770955) (lf 14630838362) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 126459138850916) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197967) (lf 5682263785514463297550) (lf 13893197967) (lf 13893197967)) (lf 16443547829)) (node (node (lf 12147925139) (lf 100066161770526) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 1035945570093285462) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 7305703368091958116372) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 12617728148) (lf 116559775957036) (lf 12617728148) (lf 12617728148)) (node (lf 94905178115550791936065562) (lf 124804502618132) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1908841) (lf 90165859352608) (lf 1908841) (lf 1908841)) (lf 3326265))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 139650460008506) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 124807186939964) (lf 7047028805) (lf 7047028805)) (lf 7584161841)) (node (node (lf 11611021453) (lf 17046741118) (lf 11611021453) (lf 11611021453)) (node (lf 16040468623) (lf 9298086866831360507980) (lf 16040468623) (lf 16040468623)) (node (lf 6107619411) (lf 6789095451536813932558) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 100615985488019) (lf 116558836432926) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930775) (lf 9298240003512342544486) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794255) (lf 6936669408524805292054) (lf 1794255) (lf 1794255)) (lf 3195157)) (node (node (lf 105014032031895) (lf 963864886311043116) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570810925) (lf 124804904779802) (lf 68723570810925) (lf 68723570810925)) (node (lf 1049465172316979368) (lf 103359999082528) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211591))) (node (node (node (lf 139269) (lf 3408255) (lf 139269) (lf 139269)) (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1044959921408114758) (lf 13758980235) (lf 13758980235)) (lf 111830139851395718072385586)) (node (node (lf 2214731789) (lf 1026938371845161046) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 1080976068808933452) (lf 11879686313) (lf 11879686313)) (node (lf 51133264076869) (lf 1044913185855111182) (lf 51133264076869) (lf 51133264076869)) (lf 2089211)) (node (node (lf 3825475609) (lf 927828392710619166) (lf 3825475609) (lf 3825475609)) (node (lf 100617327796375) (lf 1022413881831981068) (lf 100617327796375) (lf 100617327796375)) (node (lf 811043) (lf 7010555464011580047382) (lf 811043) (lf 811043)) (lf 3326241)) (node (node (lf 87650737709102135901454371) (lf 119858847760436) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911309471) (lf 104460248924192) (lf 105015911309471) (lf 105015911309471)) (node (lf 1941707) (lf 792723700545093668) (lf 1941707) (lf 1941707)) (lf 3473749))) (node (node (node (lf 1384581) (lf 1035926879268028468) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 891789696731185164) (lf 15906480325) (lf 15906480325)) (lf 9224480056518695862450)) (node (node (lf 5570256915) (lf 1080990363466727526) (lf 5570256915) (lf 5570256915)) (node (lf 12282388643) (lf 8486484175180238897236) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 78071500308494) (lf 48934106488855) (lf 48934106488855)) (lf 17114718399)) (node (node (lf 14698143899) (lf 6862999537914772619308) (lf 14698143899) (lf 14698143899)) (node (lf 101717107974313) (lf 1022418280012775438) (lf 101717107974313) (lf 101717107974313)) (node (lf 8707908163813707907236) (lf 828746997589868570) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457325)) (node (node (lf 99517145063587) (lf 1035926878395613236) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1022425978070679588) (lf 1613893) (lf 1613893)) (node (lf 7315693645) (lf 855785090176237624) (lf 7315693645) (lf 7315693645)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1144014369366933558) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044291) (lf 846777891659677752) (lf 127008023044291) (lf 127008023044291)) (lf 8523735119)) (node (node (lf 13624270987) (lf 15436144742) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 139653278580836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1974479) (lf 5682272792713718054926) (lf 1974479) (lf 1974479)) (lf 8121147495)) (node (node (lf 14295670933) (lf 8043600158137004769310) (lf 14295670933) (lf 14295670933)) (node (lf 101716973625493) (lf 8486529214475047567450) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191309338) (lf 7010591491709087449108) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3293449)) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 103916399648939) (lf 1022407285433204758) (lf 103916399648939) (lf 103916399648939)) (node (lf 66528037642341) (lf 828759092217905184) (lf 66528037642341) (lf 66528037642341)) (lf 3473723))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 7896161328929044070458) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1044959920737026108) (lf 15638012103) (lf 15638012103)) (lf 132507057856689)) (node (node (lf 43432789811215) (lf 1035940073541779532) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583311) (lf 954875279242330188) (lf 16040583311) (lf 16040583311)) (node (lf 6107586579) (lf 7305604285601620901902) (lf 6107586579) (lf 6107586579)) (lf 66528440295481)) (node (node (lf 7895918115861830975622) (lf 126454441230366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65425170161703) (lf 9372081023002843512934) (lf 65425170161703) (lf 65425170161703)) (node (lf 2089175) (lf 693636812161368086) (lf 2089175) (lf 2089175)) (lf 3162391)) (node (node (lf 105014031999119) (lf 9371981911925203976236) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 1022424877887946778) (lf 12685107373) (lf 12685107373)) (node (lf 893003) (lf 104459779162144) (lf 893003) (lf 893003)) (lf 3375437))) (node (node (node (lf 335889) (lf 3539327) (lf 335889) (lf 335889)) (node (lf 1417387) (lf 116562057658446) (lf 1417387) (lf 1417387)) (node (lf 14698504387) (lf 127558583386204) (lf 14698504387) (lf 14698504387)) (lf 2007251)) (node (node (lf 11879456911) (lf 117656804851798) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833321) (lf 9372081008709192351820) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632900) (lf 8560081961807954444302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389566557)) (node (node (lf 12416393367) (lf 8486457123895660675102) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 1022424876948422668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859747) (lf 828744800714293270) (lf 1859747) (lf 1859747)) (lf 3195173)) (node (node (lf 11476983971) (lf 12080578612) (lf 11476983971) (lf 11476983971)) (node (lf 12819292319) (lf 15234433056) (lf 12819292319) (lf 12819292319)) (node (lf 1958059) (lf 7010609514903689986084) (lf 1958059) (lf 1958059)) (lf 3424599))) (node (node (node (lf 1646737) (lf 12214902838) (lf 1646737) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 119861129461846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 6493992581253686394892) (lf 1695823) (lf 1695823)) (lf 8121131093)) (node (node (lf 12013723795) (lf 6715389548831227346974) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834773) (lf 8486529211176512684116) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419007622332438) (lf 675621313871790100) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523817073)) (node (node (lf 14698111115) (lf 6863008545114027376684) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 1022425976594284558) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 65427989127207) (lf 891797393312579610) (lf 65427989127207) (lf 65427989127207)) (lf 3375413)) (node (node (lf 125906229469349) (lf 113261912113206) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 1022413883576811558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315497005) (lf 8560172056890246201400) (lf 7315497005) (lf 7315497005)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 126456051843126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 124805710577702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980484325) (lf 103360267747388) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 13691297868) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 139652339056726) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695947) (lf 792710506405560332) (lf 1695947) (lf 1695947)) (lf 7852564565)) (node (node (lf 1220629) (lf 8855211861385427648542) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 9298194957620464107604) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 882786895388737556) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 8043618172539877081226) (lf 102266124582956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638710399003) (lf 1022407285298987028) (lf 34638710399003) (lf 34638710399003)) (node (lf 131407277777095) (lf 6936804518712649908250) (lf 131407277777095) (lf 131407277777095)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 117660227125306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 124806918537272) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17114718439)) (node (node (lf 9887652990688889487364) (lf 983047) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243179) (lf 16107110512) (lf 12819243179) (lf 12819243179)) (node (lf 16174915729) (lf 7010438366023221690382) (lf 16174915729) (lf 16174915729)) (lf 8523800631)) (node (node (lf 84023517438318590189256710) (lf 7600896314765679738910) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 1035953266674679908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020317460381850) (lf 855765298966937620) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260685)) (node (node (lf 34636831121431) (lf 9371864818334892130348) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150619963546) (lf 855766399216762902) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 132506789404873) (lf 846777889042399264) (lf 132506789404873) (lf 132506789404873)) (lf 3547567))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 9298140900131284402234) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1044959920871243838) (lf 5302231115) (lf 5302231115)) (lf 958515)) (node (node (lf 113810124955787) (lf 113258758340686) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176731336846) (lf 9371927886321861476428) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14698602707) (lf 828740400520101902) (lf 14698602707) (lf 14698602707)) (lf 66527500640313)) (node (node (lf 1677910037) (lf 7822338308443889827870) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 124807724097604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114554583) (lf 855766396733489174) (lf 17114554583) (lf 17114554583)) (lf 3162395)) (node (node (lf 1297054836638023696) (lf 100067638165556) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1135011022429913260) (lf 124805575901216) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909355) (lf 108857825738784) (lf 909355) (lf 909355)) (lf 3408207))) (node (node (node (lf 79791760605869320014184452) (lf 86870479274014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1532075) (lf 13825409102) (lf 1532075) (lf 1532075)) (node (lf 51132458639373) (lf 666609712812425228) (lf 51132458639373) (lf 51132458639373)) (lf 2023603)) (node (node (lf 1204243) (lf 1035953267547095140) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9298140911126400680014) (lf 3959857203) (lf 3959857203)) (node (lf 134154714497220) (lf 846754801177296910) (lf 134154714497220) (lf 134154714497220)) (lf 1139548161054703804)) (node (node (lf 50031738740763) (lf 9298140884738121613342) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813337) (lf 1022398488803180558) (lf 31339772813337) (lf 31339772813337)) (node (lf 107598678076773038304280612) (lf 855766398478565398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211559)) (node (node (lf 55528894341157) (lf 954862085102796852) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1022408385884373028) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023323630321834) (lf 792724800056721446) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3211609)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 10846928731713944436742) (lf 139650191573046) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1630279) (lf 1022420481317765168) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 107758314258500) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885902347) (lf 14228185172) (lf 2885902347) (lf 2885902347)) (node (lf 103915728511117) (lf 14630715482) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893165199) (lf 8560136003903971360780) (lf 13893165199) (lf 13893165199)) (lf 16980549845)) (node (node (lf 10182981044251920580612) (lf 7527082316872943042590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447603) (lf 8486529212276024311894) (lf 103916265447603) (lf 103916265447603)) (node (lf 103972048106303450790821912) (lf 7231862348601457147924) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3416479)) (node (node (lf 12684796045) (lf 9371783753541599313964) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550665770) (lf 1022420479438716948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266394278) (lf 855768597770256410) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227961))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 131953878499386) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1022424880169648188) (lf 5973286983) (lf 5973286983)) (lf 1958095)) (node (node (lf 9887797121270329483268) (lf 16912449543) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040468647) (lf 17046683768) (lf 16040468647) (lf 16040468647)) (node (lf 1728595) (lf 675618015605342222) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 100615985504407) (lf 9297996769550045495326) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 1135032458745413732) (lf 1499191) (lf 1499191)) (node (lf 68725718556749) (lf 693636808134836246) (lf 68725718556749) (lf 68725718556749)) (lf 3211535)) (node (node (lf 34636696870927) (lf 7896161321232462676012) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504365) (lf 82470016614422) (lf 33539064504365) (lf 33539064504365)) (node (lf 1080992019110461640) (lf 101161244229664) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 117661435084876) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1044959921273897028) (lf 13893214411) (lf 13893214411)) (lf 811091)) (node (node (lf 1140973581) (lf 1035944471588290644) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227708629008) (lf 1035940072535146572) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14698569875) (lf 891790796242812942) (lf 14698569875) (lf 14698569875)) (lf 1007707)) (node (node (lf 2214797333) (lf 9298077834343338311710) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 124803965255692) (lf 101717107859607) (lf 101717107859607)) (node (lf 827491) (lf 82469546360854) (lf 827491) (lf 827491)) (lf 3244321)) (node (node (lf 1297054836638023696) (lf 113261777895476) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705567) (lf 124806918242336) (lf 69823216705567) (lf 69823216705567)) (node (lf 109412288176133264657432618) (lf 127550328897568) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375445))) (node (node (node (lf 1646727) (lf 94566926450732) (lf 1646727) (lf 1646727)) (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 675616915825278988) (lf 13758980293) (lf 13758980293)) (lf 1859795)) (node (node (lf 5570207763) (lf 125353386246244) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 9372081009808703979598) (lf 12148170915) (lf 12148170915)) (node (lf 1098995421161226388) (lf 855762000700489742) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087)) (node (node (lf 10671579283) (lf 1035914783767707678) (lf 10671579283) (lf 10671579283)) (node (lf 94300641405253634983526424) (lf 1022407284896333838) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 128108474179749) (lf 891795195766030358) (lf 128108474179749) (lf 128108474179749)) (lf 3326247)) (node (node (lf 88255274414894044026257412) (lf 8855464075059188760628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14161600707) (lf 1022420480512458788) (lf 14161600707) (lf 14161600707)) (node (lf 7584194637) (lf 846777890921480248) (lf 7584194637) (lf 7584194637)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 9298122883533751631926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 124806381633584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211023)) (node (node (lf 13624254603) (lf 15301910628) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 131956697071716) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893165199) (lf 666610812324053006) (lf 13893165199) (lf 13893165199)) (lf 16443416757)) (node (node (lf 14295408787) (lf 7527091324072197799966) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 1080981566367072342) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278171) (lf 792714904183635988) (lf 51133398278171) (lf 51133398278171)) (lf 3211529)) (node (node (lf 12617728140) (lf 117659287601196) (lf 12617728140) (lf 12617728140)) (node (lf 94905178124557991190806554) (lf 1044959918052671508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243941) (lf 1044925280483049504) (lf 62129454243941) (lf 62129454243941)) (lf 3359035))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 9298077849736501100602) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 103360737542204) (lf 7047159881) (lf 7047159881)) (lf 16175194345)) (node (node (lf 13758734477) (lf 17046683655) (lf 13758734477) (lf 13758734477)) (node (lf 12819193999) (lf 9371873843126332932172) (lf 12819193999) (lf 12819193999)) (node (lf 5839151171) (lf 6936669404126758780942) (lf 5839151171) (lf 5839151171)) (lf 16577781943)) (node (node (lf 118209782145171) (lf 117658348077086) (lf 118209782145171) (lf 118209782145171)) (node (lf 65425170178103) (lf 9372026979807314968678) (lf 65425170178103) (lf 65425170178103)) (node (lf 2089179) (lf 7010456384819777716246) (lf 2089179) (lf 2089179)) (lf 3277077)) (node (node (lf 10671579287) (lf 8855419034664868462636) (lf 10671579287) (lf 10671579287)) (node (lf 1423205656064114740) (lf 1022407285701640218) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1080992019110232232) (lf 103360267517984) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260743))) (node (node (node (lf 335877) (lf 3441023) (lf 335877) (lf 335877)) (node (lf 3959791659) (lf 13691191372) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 15234465880) (lf 13893198019) (lf 13893198019)) (lf 2023669)) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 9372026965513663807564) (lf 16174686381) (lf 16174686381)) (node (lf 51133264076821) (lf 6936714440123032567822) (lf 51133264076821) (lf 51133264076821)) (lf 2056411)) (node (node (lf 5972959257) (lf 7896161313535881281566) (lf 5972959257) (lf 5972959257)) (node (lf 105015642742935) (lf 846753702403866636) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876195) (lf 792716003963699222) (lf 1876195) (lf 1876195)) (lf 3359011)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 124807320944672) (lf 140200551866551) (lf 140200551866551)) (node (lf 1941675) (lf 6936804524210208047140) (lf 1941675) (lf 1941675)) (lf 3490133))) (node (node (node (lf 1646725) (lf 98964972961844) (lf 1646725) (lf 1646725)) (node (lf 33538393350157) (lf 14228062292) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758931085) (lf 76971719786508) (lf 13758931085) (lf 13758931085)) (lf 2007157)) (node (node (lf 10134659219) (lf 126452897874022) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8855419056655101018196) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 5682272796012252938260) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1148555360443678910)) (node (node (lf 12550627475) (lf 98967589650476) (lf 12550627475) (lf 12550627475)) (node (lf 101717107974297) (lf 846754801915494414) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003056068993060733092) (lf 846761396367786010) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244337)) (node (node (lf 99517413499043) (lf 1080962874669400116) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 124805576327204) (lf 55531042021443) (lf 55531042021443)) (node (lf 7315693613) (lf 8560145035292481929272) (lf 7315693613) (lf 7315693613)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 9372080996614564446262) (lf 12282290339) (lf 12282290339)) (node (lf 127008023109831) (lf 1022420481854636088) (lf 127008023109831) (lf 127008023109831)) (lf 16175194343)) (node (node (lf 11476885643) (lf 16107217008) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 131956831289446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695889) (lf 675618011578810382) (lf 1695889) (lf 1695889)) (lf 8121147479)) (node (node (lf 7822230218758660702340) (lf 8486322015906839314462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 1035947769116541018) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584816600607743361050) (lf 7231952420594004721684) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326217)) (node (node (lf 18144022454295) (lf 11543707692) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399648923) (lf 1022408384944848918) (lf 103916399648923) (lf 103916399648923)) (node (lf 66527500738633) (lf 891809487940616224) (lf 66527500738633) (lf 66527500738633)) (lf 3506491))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 8043735281518988918842) (lf 11342766245) (lf 11342766245)) (node (lf 1646789) (lf 1022424880303865918) (lf 1646789) (lf 1646789)) (lf 16175177905)) (node (node (lf 9961376916589078724614) (lf 112159246712908) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 855780697633505422) (lf 9371900864724097204300) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14430150867) (lf 693632413846421518) (lf 14430150867) (lf 14430150867)) (lf 8121131097)) (node (node (lf 7896026202252887867526) (lf 131951999451166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 1135039055815180400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761439) (lf 738672804677025814) (lf 1761439) (lf 1761439)) (lf 3211543)) (node (node (lf 10671546511) (lf 9372026947921477763116) (lf 10671546511) (lf 10671546511)) (node (lf 16980091067) (lf 1022425977399590938) (lf 16980091067) (lf 16980091067)) (node (lf 892971) (lf 1044939574134423584) (lf 892971) (lf 892971)) (lf 3440973))) (node (node (node (lf 598033) (lf 3211649) (lf 598033) (lf 598033)) (node (lf 11611234467) (lf 117661569302606) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 639588115048153100) (lf 14698504331) (lf 14698504331)) (lf 2007219)) (node (node (lf 1187983) (lf 1135024762902249558) (lf 1187983) (lf 1187983)) (node (lf 132503030833297) (lf 8043735292514105196622) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632852) (lf 6936804512115580141582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566525)) (node (node (lf 12416393365) (lf 9298113863140357341214) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 1022425976460066828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 828744800982728726) (lf 1876069) (lf 1876069)) (lf 3227941)) (node (node (lf 8338730055520019054755) (lf 138550545711156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325175) (lf 15234465824) (lf 17114325175) (lf 17114325175)) (node (lf 1859787) (lf 7305757420083579682852) (lf 1859787) (lf 1859787)) (lf 3473751))) (node (node (node (lf 1384601) (lf 12214919222) (lf 1384601) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 125358687682646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1504262753983479878) (lf 6789140486433576091660) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 8121131061)) (node (node (lf 14161207443) (lf 94568603549726) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 8855464092651374805076) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 8559964871516177481748) (lf 14430134423) (lf 14430134423)) (lf 8389599345)) (node (node (lf 14698373275) (lf 100067101294636) (lf 14698373275) (lf 14698373275)) (node (lf 101717040758936) (lf 124804099932174) (lf 101717040758936) (lf 101717040758936)) (node (lf 57731273252903) (lf 84668301180954) (lf 57731273252903) (lf 57731273252903)) (lf 3391797)) (node (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 846767996055027750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177957) (lf 8560181064089500958776) (lf 16175177957) (lf 16175177957)) (lf 3514795))))) (node (node (node (node (node (lf 286731) (lf 3506533) (lf 286731) (lf 286731)) (node (lf 8412526040113757855876) (lf 131953610063926) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 1044959919260631078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 1044938474623008828) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 13691314252) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 125358956118106) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197967) (lf 7231952416195958210572) (lf 13893197967) (lf 13893197967)) (lf 7852564533)) (node (node (lf 46732801122323) (lf 774706005379743774) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 1080980466855444564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 81369766297620) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227907)) (node (node (lf 10403094669) (lf 7822257251347178405932) (lf 10403094669) (lf 10403094669)) (node (lf 33539064487979) (lf 828743701940862996) (lf 33539064487979) (lf 33539064487979)) (node (lf 135805324288167) (lf 7010591495007622332442) (lf 135805324288167) (lf 135805324288167)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 119859250413626) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1044959920468590648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911055)) (node (node (lf 9887797105876965343236) (lf 1106040) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879669903) (lf 138554572243056) (lf 11879669903) (lf 11879669903)) (node (lf 1974473) (lf 7231799294908138962958) (lf 1974473) (lf 1974473)) (lf 7986798679)) (node (node (lf 84023517546404981246148614) (lf 7822257243650597011486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 9298194966416557129828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398294605) (lf 8560145015501272629268) (lf 51133398294605) (lf 51133398294605)) (lf 3293453)) (node (node (lf 34636831121423) (lf 7896134299634698403884) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224218816401005428890) (lf 1022424877619511318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 132506789404841) (lf 855785088431357984) (lf 132506789404841) (lf 132506789404841)) (lf 3178821))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 1135009369001230394) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022425980218163268) (lf 6107537483) (lf 6107537483)) (lf 1007735)) (node (node (lf 13892837519) (lf 1135020364855738446) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176328683662) (lf 8486529206778466173004) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14430134467) (lf 846754799298019342) (lf 14430134467) (lf 14430134467)) (lf 113643491687329514818043960)) (node (node (lf 2214797335) (lf 8043699237328807100446) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957911) (lf 1022395190134030348) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114456223) (lf 882787994900365334) (lf 17114456223) (lf 17114456223)) (lf 3277083)) (node (node (lf 1297054836638023696) (lf 102266661453876) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1564735) (lf 124805710135328) (lf 1564735) (lf 1564735)) (node (lf 811083) (lf 1044943972181000224) (lf 811083) (lf 811083)) (lf 3440975))) (node (node (node (lf 1187975) (lf 1134993976576671774) (lf 1187975) (lf 1187975)) (node (lf 1400971) (lf 138552290541646) (lf 1400971) (lf 1400971)) (node (lf 12249124504285601153092) (lf 6493920523659648335884) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2056419)) (node (node (lf 1543675923) (lf 1035953267681312868) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1026933972792016974) (lf 3959873587) (lf 3959873587)) (node (lf 117112082825364) (lf 846754801445732366) (lf 117112082825364) (lf 117112082825364)) (lf 139105000128700)) (node (node (lf 50031738707987) (lf 8855464062964560855070) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 1022399588314824718) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598678076771388835266596) (lf 855766398747000854) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227943)) (node (node (lf 88253503491431971867082756) (lf 9371900851529957670964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 1022413883442593828) (lf 13624713411) (lf 13624713411)) (node (lf 1941613) (lf 7231952435987167510576) (lf 1941613) (lf 1941613)) (lf 3227993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 918834387595395126) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 1022421580829409328) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906480301) (lf 127550328897624) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597722763) (lf 14362402902) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 138553095848026) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695887) (lf 76971988680716) (lf 1695887) (lf 1695887)) (lf 16980549813)) (node (node (lf 83418980840614172431630340) (lf 7822230222052832739358) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 8855464093750886432854) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 8560027921910960783380) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3514795)) (node (node (lf 103364428988556) (lf 112161729380396) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550665754) (lf 1022424877485293588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8781695141208057757862) (lf 792723697592205344) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277113))) (node (node (node (lf 106501) (lf 3473779) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 12483231802) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 891816086956720188) (lf 7047028807) (lf 7047028807)) (lf 1974385)) (node (node (lf 11610988683) (lf 16912539772) (lf 11610988683) (lf 11610988683)) (node (lf 12819243151) (lf 139654889193596) (lf 12819243151) (lf 12819243151)) (node (lf 5839167571) (lf 693632410088325134) (lf 5839167571) (lf 5839167571)) (lf 17114783959)) (node (node (lf 118208171548823) (lf 112160789856286) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796951) (lf 1144039658134372452) (lf 31339772796951) (lf 31339772796951)) (node (lf 1567320846287667276) (lf 6493947550754970746902) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3244303)) (node (node (lf 34636696838159) (lf 954857687056285740) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 124804636835862) (lf 68723570860085) (lf 68723570860085)) (node (lf 1080992019110461608) (lf 1044936275599491104) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342661))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 119860458373196) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 124807858028614) (lf 13758980291) (lf 13758980291)) (lf 811059)) (node (node (lf 2214731791) (lf 116557293224020) (lf 2214731791) (lf 2214731791)) (node (lf 1369155862660448272) (lf 9298194953222417596492) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8043744303020015894674) (lf 78071231414286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1007675)) (node (node (lf 3825410069) (lf 9371864810638310735902) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 1022407284762116108) (lf 135802102669463) (lf 135802102669463)) (node (lf 843875) (lf 1044917583901622294) (lf 843875) (lf 843875)) (lf 3277089)) (node (node (lf 158331889188880) (lf 116560312827956) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216672799) (lf 103360737280032) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958125) (lf 6936723459416915230756) (lf 1958125) (lf 1958125)) (lf 3391829))) (node (node (node (lf 1187973) (lf 12080685108) (lf 1187973) (lf 1187973)) (node (lf 33538124898317) (lf 125358553464916) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980237) (lf 738667307118886924) (lf 13758980237) (lf 13758980237)) (lf 1859763)) (node (node (lf 1812127763) (lf 1135032459483644004) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8043744303011894837332) (lf 12148170899) (lf 12148170899)) (node (lf 134154714382484) (lf 882783598196326414) (lf 134154714382484) (lf 134154714382484)) (lf 14093884496544902529086)) (node (node (lf 10671579275) (lf 1134993975838441502) (lf 10671579275) (lf 10671579275)) (node (lf 11511308765289750265880) (lf 1022408384407977998) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9003074085041039229124) (lf 82469546819606) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375405)) (node (node (lf 88255274414894044227608580) (lf 1026919679140855860) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 1130506871569350692) (lf 14161633475) (lf 14161633475)) (node (lf 7584194605) (lf 846777891189915704) (lf 7584194605) (lf 7584194605)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 9372026953419035902006) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768226848774) (lf 124806381666352) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523735143)) (node (node (lf 10403045515) (lf 15301927012) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 15301804132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695949) (lf 6493920524759159963662) (lf 1695949) (lf 1695949)) (lf 1135041811574325428)) (node (node (lf 12147957909) (lf 7600878300367170224158) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 1135024762164019286) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388745191374922) (lf 792714904452071444) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3227913)) (node (node (lf 103364428988556) (lf 119858310889516) (lf 103364428988556) (lf 103364428988556)) (node (lf 105016045559987) (lf 1022401787874983958) (lf 105016045559987) (lf 105016045559987)) (node (lf 66527500755045) (lf 91265370996768) (lf 66527500755045) (lf 66527500755045)) (lf 3391803))) (node (node (node (lf 1155205) (lf 3408249) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 9371864826031473524794) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 138001326506044) (lf 13490512069) (lf 13490512069)) (lf 16175194289)) (node (node (lf 7527046280383705464964) (lf 17046757502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819161231) (lf 8412670172889455689804) (lf 12819161231) (lf 12819161231)) (node (lf 5839151123) (lf 7010456380421731205134) (lf 5839151123) (lf 5839151123)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 119857371365406) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772698647) (lf 1135033558257041510) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794207) (lf 7231817313704694988822) (lf 1794207) (lf 1794207)) (lf 3293461)) (node (node (lf 10671579279) (lf 981879284820557868) (lf 10671579279) (lf 10671579279)) (node (lf 103916399665325) (lf 1022413882771505178) (lf 103916399665325) (lf 103916399665325)) (node (lf 1080992018976014504) (lf 882809985133166624) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293511))) (node (node (node (lf 598021) (lf 3473791) (lf 598021) (lf 598021)) (node (lf 3020251147) (lf 138552156323916) (lf 3020251147) (lf 3020251147)) (node (lf 14698537163) (lf 127550328954968) (lf 14698537163) (lf 14698537163)) (lf 2056437)) (node (node (lf 3288604689) (lf 1080981567373705302) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 1135019264605880396) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 792711605648752654) (lf 48933972254741) (lf 48933972254741)) (lf 2056379)) (node (node (lf 5973155865) (lf 8043735266125826129950) (lf 5973155865) (lf 5973155865)) (node (lf 135802505322663) (lf 1022420478901846028) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892579) (lf 6936804516513626652694) (lf 1892579) (lf 1892579)) (lf 3424547)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (node (lf 12819325087) (lf 124807723647008) (lf 12819325087) (lf 12819325087)) (node (lf 1958115) (lf 7231952429390097743908) (lf 1958115) (lf 1958115)) (lf 3359063))) (node (node (node (lf 1253521) (lf 1144013270325116980) (lf 1253521) (lf 1253521)) (node (lf 33538124849165) (lf 138552693194836) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 76971988221964) (lf 130305886822541) (lf 130305886822541)) (lf 8389599349)) (node (node (lf 10403094675) (lf 1135033558995271782) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 981901275053113428) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788950) (lf 675621310113693716) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8523849849)) (node (node (lf 14698111123) (lf 7822230229749414133804) (lf 14698111123) (lf 14698111123)) (node (lf 101717040857256) (lf 1022421578547707918) (lf 101717040857256) (lf 101717040857256)) (node (lf 9003074083391570215076) (lf 855768595756744730) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260721)) (node (node (lf 99517413531813) (lf 102266795671606) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 124805576359972) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501005) (lf 882806687940509752) (lf 8389501005) (lf 8389501005)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 112162668904506) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1022424879901212728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114734831)) (node (node (lf 13624369291) (lf 16107233392) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 15436021862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679561) (lf 6493929531958414721038) (lf 1679561) (lf 1679561)) (lf 8121147447)) (node (node (lf 1237015) (lf 9297978755151535980574) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 9372026973210245202010) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 828743701202665492) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178765)) (node (node (lf 18144022454287) (lf 138550008840236) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911211163) (lf 1022413882503069718) (lf 105015911211163) (lf 105015911211163)) (node (lf 108807751456828358694338600) (lf 96762929217568) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 8412670162993851039802) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1022425979815510078) (lf 15638012101) (lf 15638012101)) (lf 16175145137)) (node (node (lf 81605370651179753903570950) (lf 1144026463994478597) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071961176731369638) (lf 8486466156383682871372) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698586323) (lf 693632414114856974) (lf 14698586323) (lf 14698586323)) (lf 8121032793)) (node (node (lf 7896026205551489900678) (lf 10604183582) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 9372081028500401651824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2089167) (lf 792716001010778134) (lf 2089167) (lf 2089167)) (lf 3227927)) (node (node (lf 12819095703) (lf 1135001672419835948) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 124804905271322) (lf 12685058221) (lf 12685058221)) (node (lf 909411) (lf 107758045659168) (lf 909411) (lf 909411)) (lf 3457357))) (node (node (node (lf 335897) (lf 3309953) (lf 335897) (lf 335897)) (node (lf 12550774955) (lf 119860592590926) (lf 12550774955) (lf 12550774955)) (node (lf 8043708269824413548682) (lf 6493893502061884063756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056439)) (node (node (lf 11879456909) (lf 119855693889626) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 9298113889528636407886) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974726246480931749908) (lf 7010591488410552565774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8389369917)) (node (node (lf 101165338640532) (lf 8412679154799943008286) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 124803965714444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 59930430971941) (lf 846759199223808022) (lf 59930430971941) (lf 59930430971941)) (lf 3260709)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 16845078560) (lf 17114325151) (lf 17114325151)) (node (lf 1859755) (lf 846766895805202468) (lf 1859755) (lf 1859755)) (lf 3490135))) (node (node (node (lf 1646745) (lf 12483354682) (lf 1646745) (lf 1646745)) (node (lf 97318390292645) (lf 131955757547606) (lf 97318390292645) (lf 97318390292645)) (node (lf 1504262753983479822) (lf 6936714439023520940044) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 8389566565)) (node (node (lf 12013756563) (lf 7527046288075924013086) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 1026937271326900308) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 693635708623208468) (lf 118211661586583) (lf 118211661586583)) (lf 211114689265776)) (node (node (lf 102815008776339) (lf 8043600165833586163756) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716906541208) (lf 124804099964942) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563847118798918) (lf 84668569616410) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424565)) (node (node (lf 6641602578041397330052) (lf 117659958689846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1022424878693253158) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980517101) (lf 101161244491832) (lf 16980517101) (lf 16980517101)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p25191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107a212c04f08491bd636986f4840300ec10043a98dae0ea2292c6d50a491b9e36886e683bb156c0ee43f18ab20fc22c8c5570b2104ee025813a827b012c09e41418096050209fc04b027d032602480c8816f00dc05b411d8072047209cc04b027115c62aa85708aeb15542ba458f8aae163a2c6c5570b19162e2ab858a83ff00ec0ff42078076081a101c03b0405081601d8204880f00f42034405807a1012204c03d0811102e01e840a87431b5c1d043a58dae0e921d3c6d7074d15ce2aa85728aef15542bb46e98da21ba2372c6d10dc91b8e36886e2890f01242434a458d922912591c6c91645007601d801c9df7180c77d4ea78daa3a9a728c03d1ca11c0e381800e8993026c2f243ed884615641f68672898f131c264802c9e2f177c2ee80a11cf93c56242853508bd3c4e014802108bd3c460cc8193012202da70bc6170b011f2e365861b08fe1bbc70b87ca890f03742438f0e8907120c1f584209e1f026c06442a3854a0a8c1ad4f0d84ca0f441614a458d9a1b3c5224f0b8bea079413c4b238d9a1b2c5914d799542103c541401d80d600741014d47809601341b04ccb9996351c0d48d789e1335fc6a681a919a13c1e33f85f10a9a1b243ff877b1082159c18584d90dc13c163c08773904e1dca781c4491c391d163a2816a85030a042f24f018476399277fc4b30a311f2641387c89dfb0c1c402c805104e1e0277dc03700760b5412d829a9df3200c41d87709c6f38dc3294ef783ca2fb277ac229180d3bce15382af07513b5e0328ed701593bc631186409ddf187c37a4eed8c3a1632405c80b10761f1a775c82710093ba61e789f681830104060471790661c5c0324ee7900620ec4234ee582b6020a771cecf0a1d3b863f1873b907a1cea76fc80d0fe520ae422882b0ca53b7676e8985075e25d276ec3b10766271a766c1c70e7f3b3439f4edb81ae073a76cc7e50e6720fc39947e78fce20cc76a4ed79d961c5276ac74d039d3976024804d05811dd60738124859f0b3c1b7878d0ee91c8672e87208f0f20ec3c34ed38d0e20b641d882d0ca51df6422877c9da31d24395c83d0e553b3e3f38ecd90661d32739c6a709ea39cc2bf4ecb907e1c82059c0b305393b263bc81cf0ff61d4238cc0650e321fa2763c049058d1d76419875c9d8b12a40414ec385aa3b0631182c29c331b4470c4ebf87223ae428f4ebd898a0fb420f44ef86c20d6c07c815b0275139e273865b09dd3aee17b82f508a52066369862b10313ae63cf87a50fed3ade36986ad0c4a1bd21a2c6ab068939b636a8e6c9d6b1b44736481f903e1bd23edc83b0fb53ace3fe87ca9d631e943cf480d904e2032737c6cf079639ba757c6cf05ce0f241c64ead9c6a21023e1c8510f8539d62a78e749d57088c1604ea981b60322753c5dd0cda14921a2c12106893a96207857e9d470ef436b86e89d43092c1bf4e9f887e020a741c6d704d60e9c70a82f505ee3a0a3a2c83d0e893a763a78e138e320192135c6d70bc609a41358e129d371d343c6c8330f193a663f587918ff61e4274bc4b309ed207e33283a088b3207c2e644578c06115c22c48438c460afa386c70d10853a5613285e4874705c41d14e938c1e02d414e47ed90a21fb2748c41d1c213a3e34686e69d1b0ef436b8e288dd71b5c3754e6380ca398c1b84e8b81f20502744c68d09d10e8e36b82f107a60e8a743c4c1098600b222cc6210bc9115622c84550059160e2a7858290330f6437a47f5848608f42b847118e2220642e6470f8e1e1fd2742c8450fdd3a0e22e845b0059114e229844f005938ce71987ee9d03027c1f78101005939fe73b88549cfb15642ad802c8f7f209c3df4e7b8962149c28b4e798aaa18247274e779076202a1bcc3790b9939d620785829ce7203441387dc9ce317343f98827103d39be173838c9cdb1a3437144698a2e11a4735c7ed10a21eea734c7ed10a22102733c0f5023939961b780651cc71e3c38cc8250e3139861f28420865700ec11e81d504050c86190865d0655397e3998e5d907e1d2a72dc2eb0741384635a8e109cb300e40ae80829c87162421d8e429caf075410081ff0d260c9272ac1d50401394e12485b29ca315542ac8406892312441f5841e9c9f1b5c12f85e49c83096c7204e43809a390a726c04d0482020a725c23706d5392629185e49c8f096c3078e4588a21792721c2250056108a720c62905811ec62ab86d30d5a19ca3adc83f0eb5005602680148f2b08f402681d50449005611280150105191641e87b08c871b24321851b071e1fb4322871110821b82321c6c90f2a1e74388870f10821fd428c851b0c8616ec3704e3f8da2181434586e49c7b1b2c35283cf0ddd38ee22080829c7338e437088410e221e54414838d0b92194a71cc5b90b7a194c1c68e37905a20ec3cc4e3590a21e52719c70d10a538862a686870bea38822b7c5550add1bae1d183a50cba17543754e318d6e19ca717c1df1c5b0b2413c4e2b8236064a714c60b0dd1389e0b283949c4b155420185769c47214c3cbc8450f2d38860f28566903710fc2da4379908a206a1bbc37900fa0dda70fc2e70725387636684b10a52145a70dc6cd02ca0e42427c851109d386634686ea9c2f1c3c42c4e158a4a19c41d34e138a4a132c266802c9c23155c31482230b2116be03b807d05bd16b62d680810b5d) (q (ReplayFast.packedGroup 6 0x3fde0ae83289feb313c601857d18b13fce26a810c9fe30d2c09f45a18e2a1fec2d04fef820600b241fc437107d0a2614482009fdb103427d4e318dae0bc47184fe385e23f8a664c1a9199131c61818c709fd709947d54fa18d023e827f4c3d904ca206433283a89fcf12bc7cf4f2b8d023caa7d8c5f31f613f9639287349fc70f447f0c2650751207e1ec881e9fbf088c1b04fdd8d5a20627edc0f902753f66090833e9faf1ac41ea86f49fab0f345164fd38d2a19ca20ec6270d6610742c54fd183ca1a1c2b24fcf85c620b27e6c5cb07293f2e3cb88268c97192c3774fc98d1e1b927e3c69b10593f1612d829c9f87096c1614fc184b617927dfca071f7b1ac41ee8fbb8c561bd27dcc0d301593ede0b283929f6b07941834fb3896214627d8c3f90acd3ebe0fe83289f5b0ee41758f6a9f570ee472d4f7782363dda7c9c2e707923e4a7d4c4550bc93e9e2e385169f1b1a0c2fc8f8c9f4b023c01646a98c2e1aa442a8e3c9f47186c71e4fa18bee1b827cfc1211f3b142427b4f9b8a12136a7ccc5f71e593e5e090840f09f53e560ac81389f271fdc3878eb110b2209c2e28e3c9f2307f42b84f8f8d4a1fc4387882d10b216fc71e4f8d87661b82354c54f0d5220b2757c25507623aba74ece9d03893e2e17383449f1308242c84f8782423a5a7c2c5e305393e0e09086ab1d2d3e06173838e903f18ac132881e9eff1a5408d84e89efb13a42738f7b8d22101a7bcc4bd09d13dde34a83249eeb0bac1924f4787763d1a7a6c4af1e993dce0fe86090aed3dc612a82e507253dbe1cc83e09edb11442924f6b84ca0e9a375c3bd0dd53da612f8e5a9ecf07d414c4f6587d210127b1c16107513d86344882c9ebf3bac2b14f21888e059479044f5881a13d23e6c3f90be61a1425784db0fa61f3477587d70ac613d42c9840d0b153d760be8e829eb70f9420f4f5987f2136c2338f578f7e1f4a7aac67f0be21fcc3878eeb1096159437081df07560c827a9c7df0ca53d4633c84b30a12385a7a7c4bd09c9030e13380c305853d3628484f49e971c343ec4e1787f2385a7a4c24f0b613d1e12f83a69e8b093c2da4f4387720e9a407c449096620244078e851d661f7c28f8481035213ea7a0c7150ed6083279fc6550cc613a279ec2c3058a098c1124f3b8966142470e8f3989ea3cde3ed87f09e6b09941d04f339e5a146a3cfc3cd0f3e3c626cbcd970afa372a798c59710bf17cc42f4e178a4e385c4094f2f90a63a144094f2d9cd21b82795c5f90dc13ca620184e49e4f100c25e869109c93c9604b8ea89e47025c0644f2184aa20ea78fc2e507293bfe2f885629de7181c34884030add3b5e3028eb49d7f1f243f94ea58c161b8a73dc4b30a5639ce22385169caf09141034e398c0a1a2c3714e278962387e22485169c2f136c3e887f09c2b03e409c485f87f2158a428c5f10dc1211612685b48f8f1f1c3ed84f4907f0f942114813888e204a41ec02f1dad20ee3678ebe88d31b3423448398d9238e2419c54f1ce513be6a384ee906300ec72b482f8d4e3a9240fc6d3103d20a636b8e14904f1b3c71348258a9e385a411c6d71de51dd60218774902f1b2c77f48138d9a39ea1c8c6cf0721158e2a68562821700c4085457f8a9e15fa0f6c03303d907a601981e883d700cc0f541e78066079a1fdc03507f50ff601a83fc815300bc05440ab805e02aa052c02f0149029e01780a6815b00bc05641278086049a092c043024904a602181288247010c091410f8062043a05ec041017902fe02080be841f01141074211808a0842106c045041908560228214822300c408841ef806607ba109c04504250436018810c90031b3c70f4413808e104a20ac047082910460238410882f011c20b45818a9e16023e7c8450f9d1ff642288008eaf21443ab471b90a21c6a3ebc8510fad1e0e4288782801f209400747ab904a1eaa3b4c8250ed11d7e412875e8e4b209439247b5904a204a3bbc8250eed1e9641287b48e0f20cc383476790661d9a3c4c7a50f111f7e3fe87de8fab1ff43ea47c18ffa1f0222cc82708b1074e41d81d2900720ec41c477f90761dfa3e8c83b0fa11fe641d88028f471e8c3fc47af8f461eba40ac7a3102d1ee63d187b88ff71fec40a47798ff61de23b5c7fb0ed51d863fd876090431fec42f4705907e1c123d4c83f0f511e8641f87a08e0720f43814763907a1d8a329c8310ca5207641786528eaf20a432945cd904617323aac8210b991c7640e85cc83a71d5c0e9471b8eaa074a032c71d00c91c5638d80648e271c5403247098e260192007c709001d1c2e385800e8e0f1c1c00747058e0a003a78ec3f90be61a1423580a3053e077c2b3479f8f3e1e9478dc85b0ddd3c661e68165071e194436583910b96192c2e286ef0fdf214c42287ef0a3d0e36367838c872b1b3c1ca438f8d9e0e3a1c9c6cf07251b8636486e08ddf1b2c377451b8d9a146a28fc6cd0a3d145e36685168a331b3428c451d8d9a14722b2c54d0ac9159e2a685668907013c2414f0f80923c3a777c6d31ddd3aa60248ea89ddb155c7764ebd809e3af2761c25b1d853a3e3688e8e8feb15543fa4e678072399a730c04f1cc13a2e0258e8a9c531b447144e5b8dae396a248c04f0921395611e8e549c87090c7214225809a0892211c04f0845109e02784268843013c210441f809e) (ReplayFast.packedGroup 6 0x1082162c5ff1d690af616285db0579173632486470b9944c6373868f13b544be2ea86e4a25b0bc479a512b8ab215542044833881e165c4194acd81ce2b32817c145205d44a60ad834b0271143e3f4850ea24f17f42b8512588ea02da20bc0c908f6105a07fc10101fd389604391248c0f181c7125125819a029a891c1d104191c8639080a6a24306f4856511f8d8a144288ec439091a107a88dc6bf0a1d446624780dd01910a862be8212852f0a5c2ea82a0a22f1ad42d947ab89ae0f8c09387ab07f944562c48224a22710e4244841ea03710fc2044ee39dc6073a286c50d20361f92888c3e5086e1012887c089014d3b360a3819d1d9a0492886c24f0105442e25f8524959b051480e8acca213416409d51078e96071a882c74b039d438607390e0a2070f5c80650c3a1861d22880c24f06fd43fe009801b010541460088019010540967659024a0834144088400b801600142329041014d43f61f384068b0720ac40485828b5f096c2d7475d80c609cc81181e90eba1d7c3918735014a0014086430f861e080a87dc24f0b650c7608e8311063a19ca87cc6270b1940860a69020a1ef024c04a85e4a1eb00c40e7874b0e9a1ccc38b8003021943ce2b68406a06310fc818452f8dbe14ba845c23d211543c60d480bca1df01e404080b7004a1012823c031208d43b61f1857d08250ace15382b30bc943ae07484d907f543a60da8fdaa1cf13cc092446f81c211bc04a80b6a1cb03a4181810a815309cc0545029887e40a2767c1c71d9e142a2b5c56b06553b660868ed90a15124e2498f0ea1c708a40e881eaa1c3071c72f810c9c77038c71d50df806a10c470950dd811602f286dc4f317611ff63fe8808a1b3025c73e50d58bbe435286bc04b009a402a60ec04b01f239f40b7813897130f3448542ff85fe2fa460e83051711435614f8b130539434e5c1815117b52bee2cc8afa95a70514566c0e702452b2e2cc8a929577155c5658abb07f22b4c2ca8acc9597166c2cb8acb07f22c02867c5550aae27ac4f7859913d93bd68678ef517f143460aa814d17212e3601d8037053d2e160698b1581120292589c5550ab640224fac5550aae2c545898b1093e727d44f942ffa1a22e3417f8b84a1a30c041818bec9fef0ddc7fb837ca19f08d41178be4a19b00d40198bf0a04b1ccc81250cb8636427a60cc04500822dba603d0cb183208ac60350cb847208bc5fd50c98c7e3d22863c4590f360e4a581c07f01020dfa55dc5550aae2c1c55ccaff0b2a2c0a55bcabb1572165c55b4ee1824a3b8428550c58b2a2a7a4fac59513e9430e39580bc8e431c840e350c18aaa155c12785b300fe0dfa84fc5550ab6427a85fce350ef542f62b08bd6a177051c09247ab8f561d0285cc04700862ea285bc6610cda155c2ac8507216b12242104c27984e1afc3608c20984f309c3618c58a167172c28e50b18aaa156c1248202a15f2f5c26b8bdaa15b123c80650ab887a101a854c2db049e190284cc0392131429e2b08afea14b214c3cb838ea147089415f50a186560afa84fc247040542765e68bc506062e0a84dc2d50c81426607b80911cf9425e32c86e2a12b1fdc758838ea127103c629417782f605dc0164f918d263e4238cc7190a153a661b78e990a1942462e785d505851e963d287e8a11f13fc2828672a11b09041124e6782b2399a845c1d503fd42263468ea487430bd413483a0a10f15dc124856ea10b183c14f50618cf24182841c63d0c6e1792840c4b30a3d41fe1fc90709fa7155c35984bd1fa53e6673d852b1f313e267c48342905f153c417507d8ce2148413583a8a0f70b8c3558756a023056c09f4e838a423a0a76ac7171da9098612e8261202138963488e24a0f30bc41d050778d7e136a83ac459103941ce77587f2a0e3158c837c4670f82201a103c249040d41b61718756a0d71b4c358906985d219ca833c2550719419618f84e6a0c707f43048298a0c3166c2b1505f897e3dfa7c8c6091f21417618181e6a0b704f482cc0fd01f619ca7e0c44d0c5a3f0282bc629057d415617a8269074d414e1b590518f221cda1fdc42b07c6043481d83faa09f15f410744178afa083c20b87b90ed941363b1820ca09715a42398406a093034c017804301ce411e80d87128c6b18e431a85e4a08b018c02f805b0fce142a821c31b02391d0e3dc87429fff041418184d709d60c9c4f147599ffe1d62820c3fb0f5e1ca281fc43b08493f063078fc0a07b3b2c055503b8f5e1ce2589c595162540e635a86290446163281bc5d30bc60a6281ac04d02b203d404182190271049e0a880e709e6049a819c80d10393ffe3b1820e81b303647ff50318ada102207fc0ff0ce540be073810ca05b0764101502b8ad6080a814c56d0b6d409e030805d00c6079c3b087370e4e409608580050149408e030805d000e00240528fe502194086074810ca03f1224280841ea03b1cf480dc7330219406600280a6a02f07ac10887630eb140563b08736a0270cdc0e882108e5b3b2c396501185de00b2807c0870181403604780d90191402e337866106bd40261228202a00f091c1004e9f807a3a7a802c56d0815400e36b86d120033b744ee899f075a28c27ffc08f016d279634286870cf227927fec99d076228ba7fdc69f0d3a28527fcc2e7107102fe04580be9a1b00c401a80331a19))) (q (ReplayFast.packedGroup 6 0x1964372520582fa09aa901c5c9105548060b88fe28917132c266848b0bc947fe17583b91e6947f66768d67034636ea749c2d504b63a4a8fdc43d081547e60b291a29e6b0f6479a506d8d3e41b28fbc2e9022e0dd419251f58c4a162a2bbc03d007615da8f9c3d92301385e2588e1689bb12bc26e4f9d895e3e728f8c17d1f5947be0828308a3db0f6c82b51eb8b4640e27e3c54f1f8d38be71785709a8f003c39a43d38cc20bc41e991890302351c0bf8e7ca3d3056c7504ac58a5a14a456251d985ce1a048ec51e78c4e162a327c11722fd17262e4864f0719476625791d8873b09941d483a505ea0bdc1ce85d908ba116c754804d005947962948fb2a31f14a48c74f4385d63d0a8f1c65b0a4947861fc9132a3bf1aac7ec51dd87ae0e928edc7670421476635588388ed31da43a751d7809a013c2c8475d8eba07aa7fcc69f1ff147561dd8f5ca3a70ee47ae4ed19da2071a390c08901a61c828e8c165234947062a791c08917099c24551cf87b63f7a8e6c4d71b911f562fa85628ca7136c3ea8652a397153c30c8458898b131433951c98c321c428e3c13102bd3e6e2578f9aa38b0fe4830519b84460d6a8c2d039230a3842235c5e9096219ec22383f9233641840b088070f821f5423584df014604140cb515da2ba468a8e1c7990a3a171c41651c18d4e20b20fac2ed03e946fe31286ad0b19137628484dca37b03dc08e47f78d9e1fc43fb882d1d6217241ca51a38a4e468a8c8c1651075347e207880f105d347668f8d1d232146b62938447235907d612e81f4a33f15543048f73233e46d28ddd00d0329087e131821f03b946e68c58184a36f061407b8198880b0fa42024f9d8d3a3e728dacf731f22101621f8404a36700a40c251b181fe06127d7c6931f5d39163008e449f9f1a7c7e7510182b644026aacda119b2068c6aa51af81be02da8d6ce71234546ae2fd8458a35303e48944f6987ce117a68fd19109aa13646fb4d1d9a3a134c68f43b7876e3da28d3c19d1ab1469625884490a3d2cf603c807706f92cce13283a496532cf4594859716652cde2cd8b3688ef11c423b85e49fc30f647f051a38962468a78eceeb0f7e3c728d1c4470a39466e293919aa3431d5c3ff519f87ce17928cec24b06f9466e34285e90b3612c41fc84470ac641cc28e512fa25e0e9a8ccc19901be3c426b0cce71b6a068c6b0512d87a244b28cbc3e7080946561eb91808837013c20d802ca327165459d50578446415a7efc6b51fbd46466ff8d2109ae37e28c7c4b10a39463607182de87df0fbc267439d8ce20e742924ea9857e3aa416347f58fea08928c5c025099d1f7e36684b11055160e355854f081e160c32983390fbe13ea843c577210e07fa8c4c2f107a60ea28c3c26507ae0ea28c2c24f087616da7b3c25d1ecd460e0ad813aa303099472d517f81ea04ea8bec2e702ca12cc71b8f80a2f7188c16a86030c820a642c9917983be45da75ed0391c2210ec75e84910a4945de2f8867f0ac93fde7fb832283eb07d40ee48cd8aae233473e517588b611740bb802d0226064a8b9c60322e3097c14c50c78d9e431a8b7c24f0b6d0f567eb85db07a945b6311825b05aa180c15f832b053145ae12d86030bc942167089039201310ec20f460f8c1e4214804829c9e67111c2958f32a2d31ba437385cf0caa1bd2762c4a71d89419e17283ad20cd459e343879b0f323bac3bf85650d820c1a57dc59b15f5160e2a78582a1eb053487a4e9982ae3a62870c14721c114360a8850c863b057418e4f3b8d3a3cea7cfc6ab1f3d3e3e3658f8e8d531b2c35443ed809e0fb2234c44708d1452e21a914a9d9b03bc76642a1845e0a823d5c42d0f5543c604590f0a093051c8244fe78d563f9a81ac0392069385e3428e16906308f4418507985ce41e28b2c5ff22bd409e21a9026a293053c8a450e5829e4392054c0d5015143b621990eca1cf052c87350a98c0642a28b1c14d0219413e117904ea0bb08cc82e41d38aa6074a38dc5530e354536124914ca09711048254421887610827e4c3c11f9140ae124902a861f091c1875029849240a2879c43f21e544561219114a0c317a483050d58ba24352821c15d208520be30c882ea03f10e480f500f819a403a144c24505113fc60ad8ff0904b1a844124775828a1dd27b9c6931ee544fe3058e189eb710dc7ad44838872120a730c4371cc1395601d8e548c5b18b406382c6a0f309541e5838c87ab0f5483c42ef85de44fa8b0c4531d7605d41d34ed982a23b627e2c2d51f89457e1e186e8a2bb3ae41c9515b9c661bba8acc6290b1d455e2038025016d44f612281fe8aeb110431f913c89c71a442ba44e189c2138c33947a58f4a142a8aac04302961c5a8a9c1d103d10ae613382b90991454606e848f229f06dc7915005887e40128a6c56d04053fce07481511fe5452e11d911f82ae1c5a813c157223d408e8119026a2930c0c0885147833e43728a2cecb2209450e0e7874f0eee0b323aec7610ea10186030805d0eb945063bb874ea24b03848924e3b849a38ea2c2c09f013a1792245c263005910862c2848b08411d660e8875921c544fe176802ca27b09342db40c18e560302226c621089a18042f2513b8bee111c2958466a273172c2e287c908f90f7e31583df0de944de7a38e4f226b05e40ba8e7ca267111423346478872) (q (ReplayFast.packedGroup 6 0x19ec34f9272a43b150c29b8f9f01e249ba7cfcf9f0dfa49f425089d89f3f49fc93e9275095e19ec34f82e713ba38a41d5890b079248747cf527f8a8649ec93ed27524fa49fc37e84af0cf61a7c2a1853509424a0e49e90b3151549fe93e927524fe4824940c535151d49fe257867b0d3e42cc9048543128149f630292778dfa03c493b460588c203c43025275a4ea274429d927b81e2277a93ad20924ea2a0c37e84a114fd3ab62fc8eaca4eb482429d80f124ea49e637e927789422aa293ac0f1155d49ce9258940a4df2a4429485270c0b2abc9048a5889eb1ab427a91f48aef18142bb52658ba61b9292ac799072549366dc81a319d548fe3fd870aa1670f24859509b9536194c52c50639536166c5544e5d8c0645ac12d8efb05aa39743209265206d3f3652d82c514c53ea616a90629f270b5439f4ee187ca101a413c7971d0a209a723c6030c46426a5e9c6d50aae18a472346218c423ea2456c14b1dc122a634884e8904f3f3428f464f83aa45322f3c5d908f1096633c82e706ce079483383ad24b61e620e5c6cf04aa17bc22c40f18bce1bdc3278a8f0df62a9c07883cb0dda1a7c1738381065a072c1f089411f2622a453b849b151e059453382590892214c28f87970966209c541825304aa41e44cf82d522da351c301923f053122a634f867b2495072e37d86f70bce2a9c24d85e70dee2f4c53b819b0c9e2a3c45688a901e20f2c34f86cf065a299c12c844910aa214c742853d150612cc28f816102d2059c0c9811b13ba0ddc1b3867d1f9e2f2c2a8855303952f4e2f386f70c9e1bec553869f09362a3c1e58a670c363cbc921464f8df61bdc2f38aa701e20f2c376869f05ce0e04196853709360f84533861b24d6215c429879717a6267c32792438942295a5e9c69f07961bdc2f386fb154e126c533926b10aa1e1c29b8941065a1bb41c083e105ce14c454183450412351a5d2c4871d85193e4a08255249e419c1ca8bd313ba0584298819d0326193c5d24f2f9e5e1bba719ce3324d548fe39f8794a4070fcc27645e78df603c41e58e3f0dd21b9c34785e70bfe18344ec8a95247e266a6a3c25b0c460b5415f40f18dee1bec9268aa701e2126c6a35079897a3dfa737ceb110b61e7438784b30dde170c28f4d478dee49341d58d4720f20efc4cf4d478dee49341e5869f1d62216c12cd26b14cd03c637b86fb249a2a9c37b924d24860eac34f89dd06ce19f493788ad11520f2c17380f11a8e2a3a078c8ad11520f2c173926b10aa214c3bf87870f2e480c1848307067e0cf473780f1205e074412c87310a621c0c25a8a829f03188c1604d47a4d62154429877f0f0e1e5c9018309060e0cfc19e8f81097612e481781d102d2351a926c6fb248649541e182f924860f2c92682c51c72264c9208a6ea4ab4954938c3c113b1495616283c1139d47be3bf91eea487490c1d5867b0dee1a7c92a8a8f07960b9c258920310a649ac53386fb09362a9a92ad2430cf61bdc37d8aa70d3e49527afc81d0d7e3d7a92ac3ab07964954429926b24df126c533525585ce480c25785311505490e1e092430786493637d89d907560b9c4cd907924da38e454a524387820f0c2ff83ab093638e433d869f05ce490c938907924de19ec34f924d13a649545435271932e49344c852438a62490a937ca6124da2732921ce390cf60f2c34f82e724de41e473789950b8a12bc921853711f949be34f8eb110b649ac53089cd132249b60f285f522cd49ae30d86eea4d301c408b9198a4cf096c160428b8ba61764320427f84fe0a2c2f2526584923b12329c54d07f2194a931c0b102de06528e2c1590279470e33d854d2389162e30e86b30b46162a83bc67b20ed3e1e34f85091f0d42ce17386cd02ca49248e190b2a4c3180c3204ead87623abc75686e08e7f187439f525f823a01f4101525d8ba6149292dc77f060d137633d84dca4b3092c72c51c5a342471292bc6551ddd49561e59240a49b0f2c173924c8397003c0e54fa7908e210441687ed1f4d072e3a781c9839201640e545838c32160a929d0590281494615e82431e791cfe2fe873ea0c7096c83150b3a1660e521d2c265077a05c41d2524f8d9e09548d5c44523554936258861b0dde214c90183ab0dd13cc633d8f30a4970f2417386cf09620594924851f0b8f172c2e38e37104d49261e482e702ca1fda923c5990afd1d562fa87549df33be478551e78d6a479a922c1e51fa22016402830aa17f0b9412a81e5072642fc1855243879a480c42986eea4330ef490c52418bea48fa28bc82d0fe2145a91fc2e5075a419c0f29166a0ef0fe483b885ea47b1b2c2a7861720e948ee2ff86e8a47302e41635237872648d671a87fea4671a3c1e086e68e7f168c32041298e7e04a2918c5db053948be2fe856ea45b180c14d48258b2e2092915c603053947262a791c8a453165c7e852279c6a3eda912c193033202440c2517b84b645ea911c5e308b611745c6802ca44317fc371521f85ce3f9c257921da4061f6290dc7970b920de290cc6e70cb619740be83a7242f178c2925215807600e4194517f82b245fa909c5f307f2111c40987f324231efc233520f9d0a3e9a901c6cf0f2e480a245cea709161492906c6b51dd938ce7198e1e894b12947264e958c463a528b5c62322d5482e2a78449239148263058fc8a40f) (ReplayFast.packedGroup 6 0x277c33e8ead155e1bf47fc8aa9067a2a6c34884ad13420f142fc8255183637bc2c18a851f3e0f244a1849b0a6e457c5348a9109ee14ac2c98ef314b1160e348865314b214ac70e44ad81e209844ef867d1d5a2abc37e8aa9067a2a6c2f48a791ff217f445b88b30c460b5432085ab09423b1452c8119115212fc25e8a911f322a1219ec5e901e229e413089df0cfa3ab455786fd15523fe447f832d06ee0b9c36783810a9a157419e89a1078a4a1412a81e524da37bc1e483071002250c3bd85370fbe41b219ec6030be215744ef825b0c460b543208441094229647ff8a910a563e643708a85108e47bc25e84e709d243f472886570bc9098607885e914f23dcc557826113420ec412a85f920f22a1437e8aa90cee046c34a82e70d9e1a7c19e86c10d8612b454d85831d5e250c24d915f14d213dc2a78aa30b46315a27bc82d10561dc440484f7105e2a8a2c1c79b0f321dcc40684f7154620bc7e38a69096614cc54844f78bfa1cfc2d18e2e895b0ec412a82e70d9e15342568eaf071a250c199915f10561f6427b44ad8a9a1e6c3cc8eeb105a1f542569202867b03c42f48a791ee62abc37e8aa904c226841d885f920f22a1433b869505f20b9c367869f1c6e459454d85fd067a0f244a1849b22be29a45c383170ae2168c2c18aa2970f03c42f48a791286046c17c8e2d170e2f2c0a681c91cbe0442716c0f10bd229e47b98aaf20f22a148af826113420ec437e8aa90cee0b9c367869f21e10cf654d825505ce0e347cf879b0f32153c3b9878715460cf439f87591c59459607885e914f23dcc557826113420ec412a9079150a1bf4554867705ce1b3c34f854d1f3e0f244a1915f21e31d5c878515f896649ea878cf73155e17e433b88410dc214dc548852b0942296271bc0f10bd229e47b98aaf04c226841d886fd15520cb471b854d0a9e306c54d8aa30e7e168c8ce8ef324d138de07885e914f23dcc557826113420ec412a9079150a19dc17386cf0d3e3e7c1e489430a6e38ac5488161096638dc4004f9f85ce1b3c1c687990f0e20b419f84b302423e7a130c5e901e229e47b98aaf0dfa2aa445b88b30c0609827b9c3c11d1d09861df825b05aa0a747b380af1d0e3dfa0fec3bf02363dcc0fe8faf08020982823c0e7208d426e22384589fff0b5412d86030c4614dc29983e11a8e3f0c195900d05353fe61d789de8eb308a43ac4fd18bea48a27d8c6cd24153a5636b8e949c8b1b547224fa981a243c2794c6a324d53bf63428fb087a7177c1e9485f8d0a217a187c5f51fa107660ec830e90530ef40be83a70cba49944144eb586c63ffa20bc22f082d3ab62f480f11d5a17fc75a8a789d5b17a407882e714f220dc7478e3907560f0454d88ff13be49f42cd8e19134107f630483bf02363dcc0fe829f1f5e100405782ee9c3317d47e881e51df924363008640906f0f0c3068e188fbf14545484653897a3ca204dc09b1ed117a641b8535121a20dc3ef8ff90d3e19ec29d909b095e187c36985e909a20b9c367853f1f52293c49b852d0ca63ab490f8a87132e0ebc12d919f13a53ea6257867b0d3e0b9c36792811f5224c41e385831d6e24ea7d4c4af0bd219ec34f82e70d9e14a494091d9125e0eac1d783b10ca6242c47e8fa91271426e53d928112693fe62a18836921b20dc3ef86fd0bd219ec34f8a530a5a14ec53f84af0a6a150c94148378fbe1bf42f4867b01e21a7c17386cf14b22aa4296890d150a12bc284909b106e3fe42dc83c91f3f2a4429b8942906f03c441b4f5f893629a2486c0f1121a38762988a90921b1f7c078867b0d3e4a0429e8942906f0eac1d783b113be3ea44d047df906e1f7c547853501e22abc41bc7df0c0a48cc41b8e390a8614d449b83c924ee274a47fc36713bd20de078923313be38e43028a910a6e4a1a329c67b0ca51f7e3ef88ff1c3a17fc7e485e90cf61a7c71c922122ca19547778543078e492c41b8527242624e241bc837121923fe07888ff155d25261df8fa891ff12c42f4867b0d3e0b9c3678e3911fe149c4a486538a9a194c1fc85f31ebd25260788a9a91ff03c452c47df8cf61a7c92587de906f23fc12c89488fbf1f7c41b8e1d8a8649ca41bc4b10bd21a7c17386cf1c72150c49e892f238624e23efc0f1155e3e7c91989df1c721f7c41b92751c393e7e29e927e9c3b1a7c07883670cf63e7a302c60d22bd17a625085e88b7312c42948fa70dc216e42dd882d0fe238722f4c5e90dfa181433d869f243a4a0429a8a8aa50312c429490b2a43b17a437e921d127949de5438259132d17a62f48605250238a41d5921d0c0a14d429d8937243e29ea2f4c4a1243a49cc258921d0c0a19ec34f82e70d9e38e471483c30a7e492c49e893911fa17a449851f58d5a47d290ec5430c0b49dc0788aaf243a18147148e3907864a1e93f83c9250b03c454d8259134149fe0788942a4fb03c4554521da43a03c493dc537152149d62848a848fbf19ec078869f05ce1f7c2a68a9aa43b03c42508497155e12c433d80f10d3e0b9c3678e291c720f0c5548a69153617a44d04f9fa0c61b1a2f4c54d0bd21854224825520e918167cf86050a6a274c90e86050cf61a7c925890aa43b150c7cfd27b0c0b3e7c90e8604a43f0f2433d869f243d181630285290dfa49d429a84a1151549d693b8605a412181429a8a8f24e7)))) (q (q (ReplayFast.packedGroup 6 0xfdc2ce85628d2b165c41743df8966059428f43dd8f821a544038a6d08920f745118387070619d432a862b07be24cc0b28fbd0a761bd44fe8a6b078e1a7c17384b3148d201e29a83868f830e1c34a853f14b50f768ff83878d2a0e1c53c83870706201c37e8aa91052201c29683dd0f820e1c7af4829870e0e0c403927914b11f361d889a08d27180c7e243dd8d262bf440383870706162c34a86750f9a2c041ee8a7907f212c429586bf09b620a43e94b018b2e2a8a3e6c58b0706165c1c38aa316021f341c38a908f9b18744038afd07ba14b42c58655070e0e0c29887cd15092c061c3869514f12bf6250869387060e1c349906290b31a747a647cd8a121a743e64807870e1a3c55747c18b1617cc42f88070f8247821eec85916022bf475b8a1f070617a41ee89f896031a545254afd9fba21661c38a588caf1bdc4a0438787061bdc1c3427984fa035413c4387870e1a3c1c186fb09422a9a1c3c3870706162c347869515fa295c53b8657151e3d4429e8a828caf14dc1c3c3830d1e2bf437d8aa715fa2c843478a31070e2bf458386570706162c347865b14ae2164303c8131c2e1fcc35f8eeb10bd0e1e1c18afd0d321a3c533861b0c0e215c1c3460795fa0e0c3478b070b16196c775860714ae217c35f8e1710b32e1c54746078c46099457e83830d1e299c30d8b070d3219647228a8f0c0e1c3c42c8387870e1bba303c6072349195e32c865716012e1e0be92171e852cb60a981cf1d360daa590c3830dee1a3c59083cd12812c86347858b07062c1c59080f10d3225045058b2d170e1ffc42f9242970f1fb442786ef0b86186c5338533151e0594258851e965b164c2cb903915412c8637d8aa696131bec5844b078d2a1a3c53b8afd8dee0e0a1c3c3c71fd50e0e1c384a107050e1e34a8a7515fa1fcc4248383070e162c2f88675114e228c52a852d0dc20eac58383b1145e474c5468e2709362992583c38714aa14b42c585f1070626748bd88070f822c1a57ecafd0b161efc1c385f107062c1e24d8b0695fb2bf41c34b0794aa47845324b0184ca113257ec52d14a92bee1e6839095733c0c2948f2c948f1fdc28f48b58d56492a458c4b107f2149c26f464b8d96186c22284590f36215c325838c91530ee48ca4383870e0e0c3eac6f915490e1e3478aaa87070e0c4588a6487071f5449f8383155a195440c8a2e8707162c45485f10d922ab42a68675148e22d455c84b10a523c0c22481650fe61c3c42586e1154a185422c8383070e1fdc504853b0d562a0255cca191559291e7de8aac943314d454649498d4e347a454c68f11522c8434787d512de2ab43478695161619d432a88191f7a291c50c924b0d5614ec58b48ff81c612aa45ac69514e922c629f8aac915314d455648298f7e44ea40bc52d10be3b9c37047d58faa2ab2400d1850e8d1f5632a83de8b171a4c54b858b0d261a5453747478cba19548cd47458e8a1cc22c5c58b0d26195454d8fbd10321d1a3c2cd470c060b5410c8641088216ca3bec6011d291d1e51485e91405162e37b858a8e17456c40b458b8d261a3c54c4579951a166c543456f95fa2c1c2cb8b0089732bec55c446b94e629bc2cd8a74883716642ca8b2c873b07941a0c81320e63bf2059c60301650cfe2c291b0853b025c0c2426f8232139a0f1c4412219078604380bc82d7034c74e4163877613da079c3f309cd003e0078aaf04c228cc1de8e3f153622cc45b80f315223a3474786e914b229e42ff852708d62aa2079d2051051003e079800f24f503ce1308a33001e2a440be8fad11fe250c1308a33001e2a440be87d508f622cc34f91f113be0b8c0b188470f0e03ca0b1c00f1522098451991f113be0b8c4a1817d0faa49e452c847b0cee22dc459869f23aa3d7429889a1073a0eac5428f8d078e0484296833f14f21e1425f877d06120c1c08281e511522a6a079c531073a2a141e38fd8801f09bc4ef82e311fe49e452c852b0bee1f5433b88b511620984519869f053a0eac1dd86e11342211c329877f15360c2418381e303c2058c4a18171230e0bd417b8f99150a17dc29586e11082212422286c9116622d44588f331f4e03cc32684b9001e021412b91ab239218545518aa90836162a007c00f0e8e05aa0b1c6770bee14ac37088410fda211c401878710921f2422286c90d3e204c7998fa701e6058c25c800f0e161cd43b5810d205e054419f83410d8e06b41078579209e120227bc26502e2477214ec2611466099413789df11fe0cb41bb927914b214ac3ea847b1bde0ecc4d084f70c060b5414e91730ade188c3ca82bf22060b022b7c2d522e6180c132829d1f2645b4881832b1c8109be93c8a590a56144c3ea84450bee11ec33b86c9116e22cc1308a33077220047758265232a3d0c0b0817502f239f4799851b0fe21f4437e8aa9170e2f2c53c9077153625242b789a11546153c30c91ad04de11a25e5d0790a9115be34985fd0b463a547b4856e90031f541308a330fe620045c3c4b309622a1483c8a78900311241328f4302c2147a3efc601230e19bc75d8e948fab29a437e849b1551194e7c683b303ca496c423460782c23d0a2c1c3b902361a547ba44f78dfa2aa2256c4b31c3d100e303840320c90cf61f9810509d9000645680010e31098607882e70bd21b3c1c0869f065a29e4130837711fe) (q (ReplayFast.packedGroup 6 0x10b462c483d84e620f25dacbc70afa2f8a5b0c433086a3122597ceaf1ccd2b362ab855b211906060c091869563092c8c648f9a15e2e0a050c0a109b9205e7c98be2830305fc0c08e7c89bb0f7455643d38d0a137218dc5df0cde3f1218cc5550aae1104864429f861e48d4833429b849a20d209ac5550ab63a6a099cbc904e22f42050cf0d026a0284062c24f1ca1028655780a1026a2cbc2aa8a9b1342031484f8ebe818b22dc09a80c51d7502862eb85dd0cde174445b88b3226e04d475d88b7014203161b983751fb102865198b2f1ff230ec0508bc303160f4a050cb2f14663fe45f18b2f053e2e540748161187604d484f8555153619fc2f888b3116e09b4196814d0632250c0508bb105362b3409188c1102e1cf45b18ecb1f7102864598557154622dc59785dd0bbe156c2ac813702662a1401680af01420314213909314d10c660d0819d188a0d2c5d8429f863604d414f8b2f0632427c5fc85551536277c0f289a1116e00e4777431b826a0a7c18c818d07a50a7e59785df0cde30ec18d829f030e0e9c478caaf11a33fe4519429f965e04d484f8bf91876177c2e8829e86372cbc61d81350bbe174418d8aaf17f2234414fcb63053e09dc4d048d1916e00e42ef866f0ab6156484c83a714660ec44d08113015e00b243bc5550aae093c43b48c1851a062c7f183c490ef10fc2d944dd8be2205a1e9c135165e3aec2ef85d1213e43047b083c5155e3b7461d42ff969a2f241398bc4826b3bdc17f84dd21ae19bc32c88b3026a0c9c1df811b031a268453c8ea724de2d8209ac9df1166155454d8ef705fe137486b813505360f144d083d3226a07944a18bc5173606745da429b8cda177c33785d10ab6156414d818d015e062c7f7413593be2abc3648555153619fc459855715463bdc17f84dd0756435c2ef85d10ab6156443b829b016a0eec0578a5914663a9c01682e5152204d44038a851562211a43bc8b31dee0bfc26e90d71f3e0f1226ec66f0aaa19641918a9b1c8a2aba17fcef721ae177c33785550ba219647ca84dd06462a6c55788b313be0bfc07a8e7d10ee2fb40f289a1015e0a7a43bc9df1166175c2ee866f0ba23fe41d98a33226e268226ecebb05aa3bdc86b866f0cb221dc1e284dd064e0624089818d1d5a3c5a43bc3ab21ae2cbc75d866d0bbe155432c83d11fc63eac0c49135094200f447c887711e2230427686830be2205c4684fd991663b127e2d135074d2d8660b8bf704e62d827d6c233046e2f9a77bcebb0aaa156c77b824505aa080277bcebb1dee092472842d1846e035c1684e458bbe174414c89df1c8a26827d3c475080d3e7e89a8fe29def175c2e886409c8b0ecc77b4b2f8aae3e7c2aa85571c8a2cba7cfcaa30b2e2ab27cac6610cde0d74154900a9f2742f45e24f8b83763c5a7b0c2d505352cc68c98b309ebf03d40478e7c9e9b17449034ea78ab615647534f3b81ae2cb2786c5d1212d3bbe2eb85dd0cde174489b4edf85ca0ebc1834ebf93be07945fc4ebb8ba219643718e309d4f05dc7534eaf831204540c68f169d5b198433782af05560d6a143c5550ab60a1c74dc24504013a4e1aa82c29d13418c5564e75800a458a737c0f921b138762aa8e1c9ca3110441a4e459546165c54d4e41897a3a2271bc5d50bb61902718caaf15521bf45564e2f81a62c2e0a681c48fab1bdc3ea4b0996122c2a716c6231e19388e22384491491387625e86911c61351e0b891889a3f189435691d698af28b451886fd145d043e087800903d5222e445888d01052f2e19b8210964303d47ca42cf846e0b3a583c20924712c0676f878895fb056c8744ab189664702523c6a31cdd0e961eb83a4904f0f247c545c5889212b475f8480872b12cc7378827072a214c2e286ee884710e421147898d4e1e22502c3ab075a44c2494d0671c463ca248cc4b11ec117362e6926a906b155c2aa85b290672124775830e900f17cc33f87558a561b822c6c54d0d9e09543aa43eb8b2216341f5900889c7100434881ff210e138c2e985fd0b6a10ec1f8437b849e0dea401c24904011f8617a826907511f3e66e81a31aad1f1620084ec8f13186473a46c78892146a347c0910059131636a84c48b170f3437743798c32103c2a783790f8a11f226ec32f007600e419343dd801e28321c3c9290bd224621c1ca050bd228aa1b1cccf035e352a1a1c61910650cbe4038b01065e0e1c32a881907ba0e0c2f483870a6a289a197c3dd07062c0434786c9070e14fc57e8a47095e1a74284858b0a9a19d41a183631e0611243f88f3b0fb6200c416840f1d2e0cbc363859309ea24ea1b1cafd12610d0e34783dd0a520e0c58086fd0b1617c41c3853f148e19d40908f870c0e1f743ec87e10fae3bac74287cf0e1a1e2441a8f0309ba1b8408283ab06c60d0c531436386c61b048bc8320868719541c38eef078e187c29f8383148e1a741ee85090b1619d41a186c70412164c2cb84a10b1a2ac2580c3870caa20641c383830d1e1bf450385350b1617c429f83dd0cea27ec50089f71572181c1d583b113f23a4c4be4afd8a860e1a54ec59b0b2e2a72495c92b140d291e40383dd070e0e0c32a853b1032285651285e913fd24ae2f48a2c923724ac2f4891a905320a450a468f87ba0e1c1c1868f0caa2064521ca310bd2282a414c5e91485201e7de83868f83) (ReplayFast.packedGroup 6 0xa845e343b598aa13cc5d7431987621b82093c4af09bd002633686610a0e31440048c5481d715542ac843d1f4d003602580f90019002662d8baf0d7e13cc4fa400398922f5c0aa80eb177600242138003174e03bc093812501631cec3a481c8800719bc07585df00062e3c004818d074e3d346168bd71776109c33685dd0a4a31240aa865909ca312c01c804b01ea399c73e82f90162023c2148b79019e071c3a587a1037e30f436f8385076900260758bd700062e3c01c8b5b01a61cdc5d380f51ec2000c5c780eb0cb219b42728bd716b6034c39b8ba71cce17742e88479177614947e480091896177c18c473781d62eec5eb8c49024e3b3218cce67037a3d0c214400997ae2d6c06980eb032a2eec62481550cb219b42728003171e15640cd831903422e9c61e901f02b203d4733813922520d54623831f065a307c5ff842d00123d02075cc4917ae05540018b8f03ce06240c38b79185a2d6c06780eb010e4514052472f89e63b32214c4290a962574347c52b12ad152e293852d12c910a621489470a522512213c003171e00e42134429958628d40b2894c824f13c42798126884f0c640cf8ba716f2012c7af44238cc219b4025804f0a0d0ede0248fa48633000c5c7819d03462eec0f38b78860325b44b0840f12a5079e0248eba824f311c076c5570ab2108a075c26d04ee09d45f88135182100362ad8559006e1a3a001cbd700062eec074800d183e03ac17c81050cde1964193814f02161ccc3a58b131db63042075c00d00062eec0748c1f029e03ac08587370f2200247d540eb80062eec0068c1f0012053c08280310aaa156c181830117e230b458990b1040a0cac1498c11189a09b45ff8b5b01aa011458a872316c21c5a001cbd70006033c55840098aaa155c113823b046e3134608863f088216c2001c00d183e053c0e7800d183e053c0828031168a152c2aa85570e961d343a787330f1a1ddc0048bf11626304411b80eb05f2042c1b880030d821c5c62684291ca503ae0068c1f020a2c4c60882370aaa156c102826d059900263a6878d0e961d6c399814f006208cc181914902160dc41b58003001203b4075869f0cf61c5c0f381eb0eae17d43ff87c0801b049c6088bd701ae0534764800d1d96049c39e873317ae304478685d70ba20c645ad818b189630b406286df189a19043198aa68633035c21380a5000a3e4c5f882310599049e39e800d0e6615542ad812716b600dc048828903162fc4616830517ae053408580e501ce39f40258ba6824f2f5c5c2800d1d96049c5bc8087014a09b409a8bf10632313411a8ad30062175c2ef814d16c21c5c709872f0e8207847f783b7058d049e5c288c10632313439e800d0e660124093809717e208d45eb814d021603940738e7d174e01c40d88b6102720aac1968f4117fd23064608b8581a62f5a460c73d001a3b2c46080a5010e2ac68a88b7891830be484f8bf10632313411a8ad3006209b40f28ab10c5e23040a18c4916c21afc2d048c185f23a8239ecbd717761cf45ad80e9001a1ccc765814d170a2304085826d185a0be41bb8fe31e1a0f1239ecbbb01d22b4c006873317ae053408582f9213e2fc47ff873d046208d47dc8c1095a701147ec8acd17fd2306074800d0e66042c17c8305213e2fc239ecbbb01d200343998bd7029a042c17c909f17e20c14616873d18220ddc78688c08e7b2f5c0a68bbb0062035c38b872f0e7a451c5bc473d806e0414336866f0ab61564024808f005a448408144278aaa156c1368273200e2fc21dbc19b1f3e067c5d391a917750836182810a824f0124125800d1d9615542ad803b213e080414482f904da2d6c8128b15028a2eec7378ba6801b175c2ef873d001a2b341a683491fde0cb45d38c3d15a6109c161400d841a3ffc5d38bff0eca1ecc0938439088231246238c4d09e6413c2be800d0829049e5ff820d174e05147e28031008a1cf47ff871301ce198433786670aae196462490b707da311c09390e7067230f47cf83b718213ffe2ab855908520314626842f216a311a213c1ab20110836213820d1821109e1db8bff0456011401885550aae2f5c0a687130852402a1dbc0d717ad0836125815b06fa2ffc7ff820d029a2f5a106c34b187a0cb43b280310aaa156c7e280c5189a2d847f5820d03a22fc401d909f048e080418b83b7185a109c5bc80d1019a4192213c04b0aae15647378bbb070a28ac2be8c47092a1404213506596b60a246084fc580b63f12805cb6121f631327ffc32d0e7a2e9c569900b1ffe2de2805cbd7033a40268a88bba9f3f3e7c7ffc1a317ad3fbe12585570ab60894154834d05560cb461e8ba716f206bc5694feb808a08bc3894fd9808a010c5ff834d174d3f163a581cf17ad3ee618c8c4c9e8301145f890cd03a23d027d5cfab06e12c4e3378659050e0c945894fab8d8631227cfc2af16f13e4e865909f171e0be40a6810a9ec3012c78b4ef782de39f2777ca8703ca265a749c5d70bbe3a4c74d4b71819e035c5b84b2f80722cba728c2431ca13b762cb859515493afe75f819d033e2d9a763c5570ab608fc1124181830201342eb85df07ae3b1c0c0c66f03013afe5cc81a916d53aee01c855b0ab2025c07b802c9d37155c2ad82430449391676890dc988b2e745d8857d17512fe629e8b20976b2ed45ec4bed885e))) (q (q (ReplayFast.packedGroup 6 0x3ac02f866d0ab2000c2aa901b1efe42c432c84e9022a046421f80c1063e0a6c4f980c3015a30545f38155010a3a6c150822917f50216001843f0aaa15642038557010a12847a442a1887e0a6c60a85590aaa406c268803d0aae3a6c3a08bfb216e2e7c022883f0542304a042c003087e15542ac8407053603044f9901b022a118401e855b21ae00b40429145014d02b606180c100be000c21f85550ab2101c14d89f30cda406c32c84e9022a118401e855b015a012c0168085014e3b2c3a588770a5e073a056c003007a017c21f85550ab2101c3368659203613a408c8f7f2162129406180c1053627cc18f846109a2155c85b88c1107e10a45fa8273015a1c9c3bc82cc894b0a6c2aa8557044e3eb4118822b0b622fa42528be4885342e4214827317360a845f94429a28a02b2061c0c100be000c21f85550ab20a6c4f9866d20363dfc858831f0cb213a4268855716be2d4c5a781550462030c85b8b49107e010c5ae82a1885a1e82061c003087e0a6c5a990b1169e08c4060815513e60c7c02580c3165e2d5c1389142818703040aa8003087e0a6c4f9855705422d74023842d1da9017e0608003007a19b432c843d01d644ac2748119022a1e8c02580c30e82017c06580d701a6020c5a38b5304963ab202fc003007a03ac3368659087a44ac2748119022a1e8c3a0832d018615642ad804b005a02142aa840708c203042ab842900be05542978b7d16be432c1a682a1014e2fd46018ff50e4607448ed4429800600f4075866d0cb210f489584e9023204543d18741018615642ad804b005a02142aa840708c23dfc268871f0e42079c0b68b8116fa2d1c8bf8435014e13c4214850a8e431564001803d0096155421e840708c219b432c912b09d203ac06086610bae177c33785571e2e0374150808312ca089c390903506b6092c15f47218aaa066c456832b063e3a740238bbd0e422d72456c6610cde0d6c865831f0e523a723a0c04b183a04e40de8f168e3f012c001843d2256045408c80eb007a1c7c60e8f8b02711c7e0258003087a44ac08a811901d6030401e8557065a0d2c1aa871f1e2e0374150808312ca089c61388a511423b5238fc1e717022df45a38b73183210d401786c51e01030e001843d225619b432c84e9022a15642ad803d0f46012c01680850aaa101c23081191efe134407580c10aae02e45978f1721aa498c60e820522fe13c4061871f0e82259238fc31f019e01044568e250e461c7c38b872b02aa14bc8d48c41034e02f2061c04b0bae089c77a808306aa038c06148ad863e2d8c5af8b4f02aa27d23d1c003087a44ac336865909d2045408c8f7f0aaa156420380eb007a177c2ad87a3017222b4102801d1d5e183a456c0c1019e155c001843d216e20fc4b288c1217244ac26880eb063e22b45b18b5f16922d745a784f313eb08d438c48ad800603ac18f80c1019e15542ac843d080e118401e85d70aae156c0438e250e461c7c38b872b044e3bd40268225005a020c05e80e30186068c7d6834917411e8e2ab8003087a42dc41f912b0cda1964274811502323dfc26880eb018215542ad88ad03ce06243d190d5040922b6060800301d610f489584d10cda19642748557216e20fc4b289f5007a155445687a3003a3c5a456c0c101a600bc2ab8003087a42dc41f90b90aaa1564203846101d600f42ad804901ba00b40418085044e22b24facb4716be2d245ae81e709e62d2c101c19d040527ce06b80d316a522b646088ac92cb2fb4627843518a523060aa8147175522b670987130e9e3b2c0e380a7169206745a547a3863e42e45c08b7d16da2d1c5b38b7b086a055411a80d30f4313cc38c4729808e011460043b5876a3142297c15502a6308218fc033005e2d3a17fc19f1c89083662c90db18a5080e07788ac826b2f545e282ab178e07440728b830cda19bc5cc81030672062c8268bd10e620832060c0c1000619b42aa85590cb22dac21e80eb2256101c5a684d108c20bfc5f18203026a09b45ed84e903ce432c5d98bcd01120c7c81344298e4a1fa209acbe30bae15542e8855b040204d41238bc90c822f3431987a084072f1417f8be30aaa156421e840708c244ac26880eb169a0374024803d0cda155c32c8bdb09d21afc0f38bb3092e12840448e61154a3dfc08c86330406020c5e4823f04962ed45e68b25204e079418fd03d0fc90bfe0758b4d005e15542ac843d080e118489584d117ba0374024866d0aae196414d8bc901aa0bfc5ed84e903ce2ecc58a87230e521e8c2978bd1091e39845ec8047063e2f141188429179a1f061278e58863f0c7c85842ff8aaa156c136880305fd1e863608aa48543123473042038aae27cc86740c1800603042ab847b1cc22f642aa8559087a101c23080eb169a3894391912b0cda196427480eb169a0334017843d225600f42aa855b02362f6c21682a1173245541138203178a20d411a8be28543046c08a81190ece2d34066802f017215542ad804b1d5e39f478b90d502de307410282a1065a2f145f1829b1d262f245e3823122451d0624b8e6082db05b477b40c18182000a39ec66d0cb213a239bc145208d10a6216911e818315542ac843d01d6101c5a68461010e033405380c10e3d109e1a68acc854310bc3b380410cda19648a584e9179a432c5e2823522aa2e64590832d069a) (ReplayFast.packedGroup 6 0x3cb48c743218b2646fa17ec1a7035e34fa15fc3031b1d01d6178836080e71a1c7da40718bea1312037cdd104ee320a01ec681157100ee17186e4807314a434085f71e5a204a00bc3f90a5a3e347738e208027010c39b40118022004c37b88a28027004c44288a30022128437d889c802722ac1e18895114618b477d8869002e01cc038801306fa00e401d803d07820c8201ec3f900e601c41be886f007600f40f28dd706ce21ea00bc5df0a5d004e2ef852f0786004c1db80171122225440987f10fa21fcc77584b10cf6004434c86cb0a9a0fe42f983411e62158c458882d0b260bf481c8872802f0f0c475887511be0d040f282bf10d9004e1db807300e201d41e18013002e14cc29b8531027642142d9837f00de188c2ff86410dc61c9e32a865d06ba1c86154835e80df1184037807509551c7e36186c11c1d18b644e86fb002113be1328fe305e23a4411186b50c5a13ba008c5df00211b962a68ed28c8f12cc7a98f828bbf00e401e84e68aef17dc79945599aee33246a24519a12a146200acdc1239a3422008c8b300220054297c07100de01cc03a888a802b228c7de853b0a8600542f48fbd10f500560388013027a00e401e887911022184284812119f635ac26c8d6e802322cc7f483d90a5e18ac132807100de0044039807502e23adc00a853f1d5114be3158fd6898b1534388876f1e1510de18783ad1df1109e35b832f05d21312208c3f91c410f0e3458576876f0f041db42bf87860afa1dbc32f05d2485215fc25b0c1a2e32144c04d0092178c2ec82c682ff10dc770413782fe0bdc8c34135a0ba40548724133835a4372081c5f320fd00de0588037173103b63628e9880b3277437b89da806f02c408180590ab615540768289030e06345e885d10cb21b945ee800307e60a6c40b803709da1b7c5d98ebf0aaa155c4b58b2703860aa45da40378ab61554144800307e60a6c40b866f030e177c0c683a717a2174432c86e50aae0aac01b82bf176a044c51589eb075e2c9a076c10300b202c40c68bc901a22dac01b811301da432c8588bcd0a5e2f8a076cbd10ba219643728bdd0bbe0a645e281330dbe267a02cc103076e04d420880b100b2000c5ed8b831766135c0738ebf021a1cc409b80ed0e76439c5ec44118ab61554144866d00060fcc32c84eb016219bc0c58bdb17062f145e8832909ae0c144f1829b102d04d62ad81030aaa0a24058805900b600dc1578134876f02c45e48bdb170603440738b6b057e2f642798410806f00dc2ad8559076d104602e800309ae3b6209bc6610cda04da081c6610cda040c09bc5070a72191a081c103016203b42088bdb026e2e62208c00307e60e162ee85d108f104de06a80cd0162016402e80030aaa155c5b58bc917b20a6c15583e309e62ed420a8abf161a19141fc87e30a15040e5a680b180ba000c06980cf020602c45a3829b05562d8c5a882bf16ba0f8c2be8137169245445a580ef033a0e1420a874321750e1615f8b5d09e62d7a09bc0d30162040c14d8b63019e2d1c1558b51057e2d742be8385009239bc09b4385800615542ab803b0822239209bc0b101a6040c0678b4705562d4414d8b63057e2d742be85df0cde155c5a5813716ae0e9c5158385055e2d62208c561169d04de05880d30206033c5a382ab16a20a6c5b182bf16ba15f400185550aae0a1c5a78561152502c62ad81030aaa0a240678003053602c45c08b6d0ac213b45bd841116fa1c840268ec705520cb45bb8727001a109c5b48b730e3e06843628ae712d2103c09b8b108e4f2ddc5be8b7b00061984336855516ce141c27987ab034a2d944af909903851c8606780b116fa13b45bd800302060a6c5c0855b0aaa0a245b685610aae2dbc2be8b2505361afc5c0471f96fa2e042aa855716e61b145924411806e02c42ad81030aaa0a240678b6d09da1044025847b16f6000c14d8b810ac2017406583f30cda19bc32c8b7d09321c7c5b7823f084e020c5b981591d6a2d9238fc00307c6158487687b30eb61ea487183fd05f2134426b8e6716c9104623d80cf16f612640678b6700060f8c081829b1702158402e80cb0aaa155c5be90b709e6104458688d30f6615f43d48b6f07fa3b1c11f84d71f2a020c0ae8b6489db122432342bf891a191a058d151009200dc0478e7d02060aac14d855b0aaa0a24028866f0162123c41184ed0c8e448407280030bba19b42ab8b9717362e745d48c4503a20f8c8278a2b0a4a0afc3b246478aae156432344ed820602c414d912117610afe00180350aaa155c0e885610e0a05a458d429b88820a6a058c2bf0206023c02480371cfa0abc05880e502060aac02c90bb024613c407684ed067230fc8738c4089db039460090e71805040e06b8c1701ae000c08184d31829040e4f98b71009200dc0478e7d00060fcc336865902060454276410381ae27cc5b88103057f066c85641038e3e047c0248037011e39f42eb866d0bbe19bc499915103822edc08183a9181e0afc2ef85550ba206340898c0d06560e145f38299139228fc0f289868e3f44845cf452f8bae174431986c10c822a92252cecb0e6639d4053442981a640847f2910e863f068c87042a1885e384a075c1110e664412061c5550ab6301c1448ef48183093c74f40ad84763092042c5550aae166c2cc88e680bf1a1c92240038006)) (q (ReplayFast.packedGroup 6 0x160e02187a083eb342c67e8d2b18d234a468780d703ea010c017842d09e608c438c40eb82b603aa199c11b08ea139a198c3c306e604f20a8c6331a15014602e805102a10b3621a801285430bbc01681d5065105460a281110e6a384c2e180d118b905160a881451a9507d60a3815519f506ee0fa80af116106ce828912481d70f0c1b980ea8363046c0cc819301223dfc2738671098210f423a91251f5e101a099c047054103ae07c813c817b18cc05e8daf01ae134408d8d23029a0be407540bd817a08dc5b4858302360be4268907916d604cc6858b5f205e0ccc39887351b7a1cac3bb87250362360415b8fa919a506c61d58161031631e406a8dbd17c20adc1668cd303c2403c71281210c2a11141c88a248267134417c811b017a2dac0a4823716d2035c76d8b2d0e921d2c199872b0e66044469381331a020adc43a8c988267349c0c58c69056e32640d180cc817b2da45b381330b06046c05e8326826741e411b82f909a206c40a78b5f02220cb439887330e561d2c76d8d4f1b320cc46de81331b0206cc0dd8b650f6106ce83c81b28f63066c0dd90dd19a506c683c823702360be46888cfd1a16035c0a98b2d065a0cc469381331a0206c40d9c8951efd06c606b819b0376391464c413383663a2a05ed079046e0efc08d832f05f2134472a8ef316e2053c5af8111065a1cc439987950e561d2c76d8d4f036236040c880d919a60344099808b017a36f40cd88950f6106c60c58c791d16066c0d881e119a52dc611b8cfd1a16035c0a98b2d039e0cb43a4872b16e2064468080d905fe32625b8ce8b0316066c0d88c6903c232625b7c0d716db05340754b6b829208dc5b58b5f205e0cdc3998d990e963b6a5b5c2371a22342c19b8f3a96d33ddc5b3c6711efd2d960688cd296c314040a047b18f620f825afc14f20a604425aec32f062a19ca5adc4fd11292d66359850696af111c8c84b53998e35d40d48d4296a334d46bb81a3196d182630481ad034206ac64e46098ab2067c0ce8ca483ff173c2ea82c083db12cc79c84ac8217096c2aa86090bc9029629491e51cd23caa003c10b0e6a1c943af81ef03da016c00380a483af075c0ff4b4f8cba19c4272410f829e0c0c0874b4d82aa3b3a0ecc56d03b219cc25e8a3e9697038c31f84410955114e0ea82ad009a10fc2b68e5504fe114c87e44eb81f2460a20fc41f1eb61304275450d89e6039c2864b49996235c40d18d2e968f12bc3558f9686f344e41bc4b45823e3c240ce81a3197d2cbe73685d3221525ee172897a964b15b41034243809a090c0414b1b896612c44d64b15893a126404149f18d0a1a244f8427784ee15844cc4b13806a00cc0178c808b431a1c17285f310be0fe43ff90711c6a172c1c644338ac210cc2d0497b85c625ea588c2b5090e1792586c45b08ba00b2584c8910fe12b9e11b8ed495a719cc27283f300052b362ca830e812f18a413283d104463f8c2778ea9012e0b1a561c23902921b047324abf9caa27bc3ca4abb8492093c1934ab9a3ae23d2372c2e50dc927be2d1922e93cb27944f7868915fd2ac65588a6d0a56292a558c5290a5a293a51fc43f07d2102251ac1bf1641170e01780d51c2516fe1d390550cde0bdc31045178b8616fc28b439184aa072c3cd839093eb0ba419149f38062053406b8708819b033476881e093d7091419149c9a1ee02da10dc21b0b4e48324c3c5870f2925ae366909a889f113c1f8495f887a12aa3a9c1cd102a1d4a402c8051c411f1e1858f0504f905b6353840f0c32112425987c708f90046008816c830300440c0431b80220c6a4a4c0111d4d1f7e00887de83fb00440fe462180221882245c0110915246600891d491ef00448cc48cd80222332475c01122e9239e0088ec491cb00448b042ef80220bba471c0111eb905de008817691bf004471d48dd802241f2463c0111d05131e00884c69183004478848b380223a02135c01104d51156008845488a7004422948b180223a1a456c0111c9900b6008802c8107004404147a182961e82455c8e311ba231c43b88f6813f027c22f48a38cda480c00148518cfe214244ec7891cfe3ca244ac66d0cc619a432d925283f3020423a90ef03f2102a2dcc6c90b7122463668918815308c405444a581a61292445c7d516110e563518394910b17cc8f0488182a6073a385c6a30e15194e341865280bf17d402f443784aa10da43dc6831dbd0c662fc831887d717641f5458b8c36162a43cc67b1f3521de30c894890470eb4411410b828a042a246c0dd091913be1e884ee90eb033c8a341e1819a0782439c32f23ed21be1978f7490db0cbc8354323865e0c8a194c32f06510c9619783248d2f0cbc34b4869865e40aa217c6cf22f9105e217841690c31a8491e483f8d0e3862411c687217d205e2e99222901719f483647ab8cfa3f3a3d1cabb00051de62f691328217039c08543ed8b120fb22b5c32f0ad51d0607091af08de0b7c04990828e6f250449083b111f918b60cf8cac83a3195432d85068177111405d847e826b074409a4327865e0c9a0f4c155038d078e00881e2815309cc054800703d1177e0ce812485ff033c17f436b829e0c0c1b5448d891a03222ccc69d0c2a103c2cc857f8afe202c23e456384b6415a297c4450c2a11f2262c2e306ce01ca1e1c01100963b921dbc6810a52) (ReplayFast.packedGroup 6 0x35ca20fc7b1083d1f163e281a5034633b23e2cd67034e32b23d8c7b1034a06746c647b19a7606846b347a18f42368406a8c768f43035c0698c848f0b27ec1b389cc8c4329cc54a83f914a50886110802c87370bdc1cd86208eef0b5c16c808285b70b6c16e80828ebf0f2c50347359c2e28a2398c3cd14611cbe2f889988c93186c2fd825520ce192c75886491e351cb67758e2085633c3c15941e19c4a1cb40f042a5854a0ac42f2472b8c8a1052392c6f3199a35240d48d7a8de71bcc65d81a31a711bce0cf819d195104963a4874b0e763b2c80c81248bbf03bc0a385de86d708cc1b5468f8452404a334c22922a500060a5800089c71304271462d8c461e12313c6231cb915fe30c857e89171b5424546258bc62392068c0d119a111de06780d719b10ad61f9800305760ad423b4609961a442a2f3c92111fa242c14f89388ba71bf452a45cf8dfa229a2dcc447076d16de18a8249205908967de82248a4314848dc43319d6e3ef419845b58d0216e22b8c5cf0bcd15a64e58a51143e0a7c4c74559956229dc52b8527151d0b2e66582cb033e0674653454b8a96257434789448a97152c4a3854b0a522532286cb490a1a067c0ce8c9e8a1b330c0d48d3e885f10bc5a2862d1e1113266a681af19a1130e4e389cf138a17a44ed44a5812202da04cc0990191128e2529106893f126449f4383870629c224ec0f52389126637e8940885f2d1469d41359a2e374c6c18de9026a3792147cc6718f60c0c6414281851e0a0220fcd4d1b7606ac6bf429182a6398a141c2830522179220dc5d31f09101e2e7923086e322c41b8440384aa431a1c8c39113390f061e68ee8872325f4130898486e31a443e2802c866743fc82881848133008c04c90a2866318ac79e432982ca0e42193c3b312f90c5e6bc8a66861b2c2c72f9020851b06441468192857f340c15f8d9a8603106c59b8b26804f008c01342cd859a2b2c54b42a1804a46ca0d8c1b1046608ec6f1401380260a82013c02703090bf626184bf24490b362cd90c4859732e40d18d36854315643048caf035e34b2094c147025207120ddc179005906c66ec82351c0105463ad81ea829b013411f8082827b31c4637411199be069465040bf896642ca030c13d00c2067c0ce8c9080c333dc0d48c94802718245a881a7034a326a003c151000e3e441df811b033202bc05a83bf02363dfc27384c10986004c203806d037501467de816e800f046c7bf867100a202fc03b83b90782089c03e8079010212f4261866909ce417c0a8832f1146001c17c84d10c5e05340c8915121d205bc29f85431eb612ac0c291f508e60a842c286f3059a04441658cdb19ae317c0308c9e817f0914125832680ef046c05f8f7680a301dc7b98f7f097a130c08d84e720be054400382f909a218bc0d88133087a0ee40c8918d029e43a40288f5b02de150c8fa818520a2032c1508b6d059b367c69f8da31b3a10d435f850c8543346468a8cf91a06325c68986bf03460c0203bc62f02360a840cc83b9032201dc03f8f731efe130c33484e720be0cbc451816f0a7e150c255818508e618ac2c242a180ee3dcc08d84e7029b18bc23a895f0a7e05ba088c14d0222397c1504133887a04ca165c2fd0346354a150c1c701a6033c62f429d927e166c49c421f9156219a0faca2b144220bc51241b98d5610ba0d9ca67154221dc54741518c5e05420b7c62f03e9054608d8f7f09ce19c421f9029157616dc2da856902a1053e58a854100320612099c0e10365001e08d84e7000e18bc0a7843f22de15a4099840307720efc127881b02de3dfa0a8c671043e05420b7c11b09ce12fc25e866d0cc619a4197829d00ce2cf4070849d03222bf40b785490c4a0cfa0b7c6630ce205bc0dc88b104420d8214ec95f0a82189c19f89c90321054633686630cd218a40a888b121ee16140c841f59c621f540f7c6fb1555054631491d6829f18bc003811b1efe139c3389029064d05160a7904106e104f66498cff034633d209dc26709920b02099c11b1efe139c3389029065103ae23a90f2817f091c19440bd8d661e52030c435209101460db829c802701341504007800e126424b849d20f202f40d8831702360be42688f7f09ce130426184070aba04ec05f819122a204cc0188b6f0026016c0284013828a044439a875f01d608e409e8013086a31d40308d92827b31ac69e827303dd04ce24481f4817f02f483c8007093a12647bf84c3027606c418b811b09ce125c26084070aba11ec1df82f909a2062c06c813d16de051408887310e6a1cac3af80bf047204cc06882cb03de3302099c489026502fe6c08d4f19a606a406880be827b054424480d70c66340467e8d2b0e5e34a209dc15b066103ae6ca8d4f18f208c413990230025001e09d80eb20f202f40d8831702360be4268862f1efe139c260843d1eb6257c20380cb01c215740fa8b6f028a044439a81331b2a353c63c8273000d04ce0a28031047204cc6e182cd1a9104ee0759079017a06c418683170c5e056c025811b065e3dfc27384c1098610f44af8407027a04ec0708571069a06442ea816f03ba22c2075c0bd20f2128c24f811b06660644075832f03620c5c1df82f909a2107c0fa872501ae03541658c7518d631cc27989948e4b18cc5b78d951a9e371c6e58231085a004a0fac63303e9))))) (q (q (q (ReplayFast.packedGroup 6 0x3407283b51db1028662a80031726135c628804717ba02c4578862f006a175c2e880a10c82316c14386bf08662fda005c9490012126c25084ed0cce19bc330866d001602b42a4850702b22be473388e705f2089c1b9855902ae000c01a8bdd18a2315461280b1008e1b0c14840ad8016252400484a7094212a427686670cde066c2ac801182ae000c01a85550aae2f746288c550162011c0aa8e9d044e16cc72c80ad18b5002e4a4800909361284005854909e20044333866f0ab100460018bdd18aa1f545c9400b9292002425086670cde066c008855900150286578815705360314728855b10061ca44698bdb17062f3484e86c30289002e0018bdd18aa2e4c5df80b109ae0c32004c4ed0cce19bc00186610bae15542ab85ad0ade028429d853f0dea150c0058bbd001206341fd84d31866316436f830087f7155c2aa85ad097223a456f418d80060fcc2ee85d1031a11e42ac400b8aae15542d681570cce19bc0018af10e7a02c444588c909722b7c6298b9508c60fec875800b17862d8c0c588e98dbe30ea231c0030aae118c2958add15de2bcc57a859915ed222e2ab85550b5a199c337800318aa316c5c984d7097115be2ab85550b5a199c337800311d2222c269856f18b123a62ab85550b5a15bc62d47d589ae41143ea47a38096013c41a8423117208342aa88d7010a1e8c47648d7884620d4027804b0aaa155c46b88e911e63b74106473d8e7a23e425c8be28fab000c26b8431016243d22b7c7d5060112e62aa8557097215ba469c003006a02c476a456f8aaa155c2b7458389a6160a464c00309a613645c841bf837e3fc245cc0030aaa22e446483f911a5055e0ab800295f32fe424e48d590fe21c41d788ae900723547d6823117d1156e2aa855b21620efc4014af1a1a2434a47cc00307e623e256fcaf915be2c14578887712b92f16124832291ab3eb4604457d8afa235241ac06d00d620d25dec1bf22fd206e848881a977729942f48a20976f0094300c5fd0c0242aa379c435086237ea215c2cb086210ac3798dc2976b22c4274435787c20d5c9334bb38daa39223d8c5fd210d06ae485893f06ce244a0d2c7b1035606946b947b19a82068469841a98f622ecc66281a91a812ece0cf819d19412eae92b922097532e9c3618df0974f1b0435f8dec8f9f1f3c6d24ba1a3c61b8a5cfcd33034632d2596c6550cc649743714157885610c4627414982ae2cb40a48daa844b08941634b9d8df6276a47fd18d010223fa4bbc97709b92e3e5c789ca973711d48884979955627741b38a0a82df38c43ea816e82ff141c0bf84e488e311c47b449778d321a945044973897a141a1bdc15d06f50a5614282950bc90006021800081a311dc068415782aa055a4b8c97312ee25e42f4897097332884532826113f504f609e8c64972f28bc1b389f6971f29541b389f88f0b1e145324b8d897e13a20c1c1e50bea09f209bc183026d2e1612a86cf23912c265848e26965329a42078aa296071bec52a4a6b896612c45354361939e29d41b389fc86bb0d841ae8b0311592c1e5488b291515284e4e98a0106ce2a3220cc6a3142500ee355803a84431ad48f390f9083208823c4ca8b0dfa2a321bcc40f06f1120630c840f0f9220342408b070f11171636686190b89284e3528a12942b29ac50a8a809703280453685e915192df637d8a7496f34294794412787f2049c4424b298df62a3258bc6fb14c920a658b882915e10c061808b2894271a645094b778d461a9c5514ad39c222ddc7ef45c5881e153c2598e1f0b8a2de43f980b904a6203456982c696f71bdc54647df8dee28ba3bec6f714a912d637b8a6482df05bc55341ed89661a742078e1f03da1fcc40686bf105d0a262a884b5105906060c083d70efa0a243ef4b79889239c42564b6f8d0615da09bc181026e0f5c74a87e116dd2dde08f8fec96e72154429920f11212dc62cd830e96df117422d8289005915fe207857e872b0b941ca466f8cc219ba569c2090f112a76257903284d309a417a81dc854b18f415248dd865e2bf4929452191ba1492080c1010a410b361668a95153a2a92337c6590cde19b45694b6d87ca43ca5b5ca83144a0ebc4e8492b925629da5b2c8fd12820ecc485410b8216096c8504b499692331259ecb3d16ca36e25b4c43d1ec92d9e21e919696cb2cf46be81ad199d0ace243863d05652d7e273843d1ef92586174832492ab2554705436392c20d8a5a8c48d004a44725a4cd73035a369a5a2c19f033a328a0f8c1f103b92cf659e8d8b033e33aa59ec1a1034e32f23e2c90b12820ebc49044c98f8a13248fe4b379ad6068c67741578296055c6a04b2d82a6051c6ad4b2781a6033c6314b0d8cc6139257ec32f20d125860d281a71955255667981a71b910e1e4aa838712c1129607084a4829305246a54acb8d0219fc34189e29577068c67148278412209a245c62309152ac60f983228e5f17e43974a719ade068c679494d8a9a1b3c17291a11c41251e6a68dc509e63722372c6cf0dc9251608e88c09257264c1d88a2287170e2c41641279eae049a472cd5f03463392455c033008210ce11a84329147134c85344578daa115a43ac0e113911fbe22487ef24d5219e4338aa481e313745138a0101e22a32433c92b14e50cf6710833d0615206e31192510c811ec66988cb30346) (q (ReplayFast.packedGroup 6 0x282a158ca67021627745e982b1062e058423e85cb1e3d042e36a900d02163c940ca48b984ba1a4c311900d11150ac615881929117180c16a926703aa0a6241bc6eb13a6016429a89de8ffb15ac1f147759f7a130a375c9c713ba1dd44ee851f0dbe1f144e3853b0dd627423bac0591ff11bae05f8fbd1389146625884471eb102fe0b284b305ce0f2405f86dd0a310d460a980d715cd05fe76b83510d1a0ef4375913f225e19940bf43518d1a3a941a887750d1a1b8c7a78ed724422a9429d8539097a1b441308a0712be1adc07180dd07c605fc84847758d1a488451643518d1a3d3c1f98e41020a14ec29c8b2f097a0d4437d8a3314b220dc2f687fd1dae2a6a1a8caad145e24fc5468165106e3dfc5ce8ed7133a208c54b417f9ef205fc1a88a348e8704ec0644689927a0f24516417f897a05fa01bc68909621a9417180368dd30f1c7b145b98bee16e218ac56d062a16fc2708a3e8c4b1954586441b8e86177a203c31307c50a5e0aa84351d39042e14b84070836042a220c4410485183e25e8b5e8b3312247ad45718aae17f48ab43ff890e138c06c43a1957635720ddc3bb03760e841ec84a10c0a05ba0ddc3bb016a097c0dd860e82eb0bdc0ba8f4683770eec3128e79016a15c40ca83ff0375147e28f854313bd147e4ed851f0dee277228fc51f058a276471c90890b32276a28fc5430a6e277c36589cf0db2274c25887750bfe488424d86e91c7218144ed8675139a222c4ea89750d32186c22489c70a9a17d42c682550e1e116483a851f10ae0e24377477593be2e744ec45998b32273429f87748b33272c4ea88b9139e22ec4e88775088a1b6429a88371d1e274c4ba83ab096616644eb888b0a863adc4e3890b078e3c8245dcb9d0a76277a45cc4450b3619e40818b9d0a4e277c29a89d291170ef41dc89dc90cb231443288db10ee2382442c52d1f41220e2fb8acb0dc121d65158a3b147a249c43b8a3890db1354285433981de0ce4091461992a617a44a8446392da17a44ad40bf8d5602fa186c463028100de01b830c8a2b39ac44243198c32153c22486cf0bf209542018b8520ea210428a8318906b168c776908b224d0fde24e81908143293443684af106a0cb435186cb14aa220c33d86fb14a648ec71c92330c0a0eac1de8a511396263c50f854d0bea079412a82e5021e1b94415881d0eae0fdc3b887d91dd61dec78582791f3a0c3c050807290db292c1628b0314a520d652a88350df6294a41aca5513f21bb41308803143d08868f3804f0441200e1de923a864b121c28740fb828203ec19246a78a9e1a9c54e882e8ffb1b3c2a686fb20c229644d08a690ffe095422287d58c2a1c423bac6fb13bd11ce0b28a4688db11cc23683fa8297052c073877509aa40721dac3b512ad1f3651383b1132d1ed63e68a328f471bdc3ef83b113391d0637b8a748e7b1b64148472b952200e452c4729865e3fda1c1c383153d0c9659090110649108e30184228ce72e94271466f9702289a324c3ad0c9119b61d5881e8ccf39ec79b8f868cc317a448441bb82ea06ea32cc1650d020b941d786e1076e21042e592268caf0ecc4e04647924624542f4894a8c870b8c7c746358df624fa313cb7d14e51846496896f12ba17a448f45e5893e24f22eec121141515fe353857e8ab7099425c42bb8576156a2ebc0dd1e4517460b286428007000c5d945c1800618d214ac00305290a9600182a48567000c15945bf80062d722d6c00311b90a0e00182828b0b000c43a44578006115a2c1c00315f90e6e001839a8afb000c884428180060a022b7c00320b504ee001813a8ab7000c58844538006114a0ecc00303b1155e00189c88aab000c3a0427f800609fa213c003084d0cfe001833e8a2f000c313450f80063a52283c0030b0913b60018fc089c7000c8b542b980060ae2270c00309c11136001844c81ff000c07f431d80060c7225cc003210511c6001908e88c7000c82c4433800621b2211c0031c9d0fee00185e487c7000c33943b59236258a1c2cbbb13f50c6e1f18414861b2dcc71e43018f6a143a165c1a71ab106ce0d98a82856345fc009429b9556282c1308a30828b051449942919286195c49f42878ffa3f42106cba71752381a030c06109ae0b2a0c6c69b0319079e3418f988373000c06d82b0831b1844923415786aa499a0a7c3cf1415051649f85091269043e343894c818b025423840c388da2d9a058c6ab0c8d02b6299814e8143010c56140858dae16fa01bc5c10a2d004601584e2801b0f240dc400b8466043a004c72b0e11000e0048835009e012c00186670aaa1964211866f00220034250800b1172083401b852d07f248844774037803600642aa88cd119e165c465400d8022199c3378835009e0134025800307e619842eb800d11ae0e140618037097202142698ff5157100de4b28037000600d462c8bb10b06314a008c423106a013c026804b0aae316c6028c51076a15f2005c04f009620d4333866f084622e4106804d0aae22f445d800b0a123fd2006c6670cde1e8a004cf0d0011002e2aa8557156d0026333866f0cc2175c2768949001212a425084a7001614ec37a800d177a156401b8bdd00222ebc1da8ecd03462efc0f38b7e801b002c2a189490012128427686670cde15644a48157000631545c984d701420c6c0c98199244a) (ReplayFast.packedGroup 6 0x41c304827d0ee21dbc3fc877f0dca38d4183839320ce05a419a82130ace074c1fa8702842715ec10946098b62029a2e7c255075a0b940f285f50d0e208c3e38169014d16762ce8ad88b630eb4044844b0989151e53c851b088e17cc1fc85270a8e156e83784108a8f005c4c6810314f227042c985970bd226ec81c8982802f296453c81030a3615744d08017155e0ef491d8e888a430eec8b9410394f2040c52c451d90663e32081c51b0a4e1a1c22381028a3727842f9844713ce149c1fc84670f7a1fe4258851b0fa641dc4ed451b93ce17cc29383f9088e4842262c4b104aa0b9441183930f361e74775870f1c42136428e430d898a0c32286c6fb1279131e5818a58898b2c8479f44ab8916200c539448b96fa29e423ec3bd103d11ae2328dfa88bf19ec33e867913c511568dd842e85fb489407f819283eb07d4518853524663ef471c8605145e0bf422a8e8f075628a44e38a2713ee12cc366854d10161dec262898488ab38e451185090e6a289a10bd23313b507d636c8535144e28c417e85431f7a07d4490812113ed07d617e8e7b0fe21f6c51784550a8612cc34e84f11d2e13ec7ce86bf0d8610340fa86ad042e21d20fac7f10f0e1fcc4068fbd0c561bd44fb81f5078e3e2222aca2f146211542a382fd1f7a085c51189210cce27da22ac2fd1f7a085c33742fd8a76289210bc5351462118429d85431f7a085c5178677148a289c49089f71cf63e6429584b302421fc41d58bad0f56271c08d82fd1efd085e8bf8141027e225427484e7005201fc7bd41f1842e07c2215c93f079a28ba0bfc17f0a91108e1a489f488073ecc28d8447149510068db819485f70bec44843218432499a0fbc37303ee27d215fc6b70b05031e12d82d507b6031c760428f93fa288c1308a7483bf028452c40bd82fa3f8a027c1df06560c848bb404b8c464604175832f225a099436b860308460b5434991711ece012c027910307c602f4160413d877244b206ac0d501a6035c14740d5857e035409e4223880200b200cc019044506ee00c81ba873700645da4371803214821a8c01909150cce00c9258862700641cd42df80321dda16dc01905b50af600c8608854b00641b8426b80322c52042c0190109030600c80c083c700640f1421f80321f020fec01903f9074600c881682ef006448c4173803223aa08ec01911cd02de00c88e2815b00640bb40838032237a035c019118d01a600c8e9e80c30064263404f803222ca026c01904d5012e00c845480930064458403f80323962016c0190059007e00c8082803b2cdc6df401b88be12e200cc01b003a1bb4447801f007e182c00c403f809e012c0e886e28037018400e86ed009a13c400d847b007e066c37c8549081e226c3be8b2d0032182c1f58ba0807f007400d861b0d4602b403080490096223443185370386224c1e38f2f110e1284035401b9112125c01f8019815a0184034801b003248cc302811d05620642056c03f058a0074035c8a70df6227a033c1891719018601f806102c20074034801b00d648cc3028e3900ce21c44358897015a21fc1d682550a9a17d4411888905ca186c1c984030f36111477588871c420c3c250908909b211aa036c97906c214a4509406780d2019c00d83bd246618147468e8f128901860308161003a013c431854102e605c429e8889112621fc447861b0d8e112438587f307961f2443e847d1c221c92030c01d0dda01840be819b0092012c264804f07c23844034801b00d614c4056804f0092012c44d888f1112251c2078cf1034635b2030c19b00d2019c00d8049009601ac036833309920e6401f8e291d1e48cc41b403f8efa007200fc741115d007645b801f003a22bc2e7889e803f150c29a803f0942126c369801b0032007c22f81850ab6013402483d9057900fe7f4853b0c3e128400e8d1f0da6006400f85351e2a018401f86d300ce006c00c801f0092012c19783bf016e064408d8313099e0f8c378801310c50186250849b0032007c035806d032a0ac414192610b2616cc413821f0cee018471591b480c3224c447888711aa3e6201fc4e30789007629f8d1f0c0a0a94036806709564224752804d0caa01ac034923306fe012c32e835f111a38e400f8409003a006c08e8d0d1d1a0b7c2d885350a8601ac034806d00ce0ccc1bf804f009a00fc024804b1a3a06ac37c80610a1a10ac44d83511b2d0a9629a8e391a3e1b4c00c801f00d601b424d84a10c3e17fc5d5845f07f616cc1528e3690730ebc41c45198be6146241bc6051289209e43288f48ba314ac2e847418e8222da3bec8af0e831bdc4534725881e226a37cc04f0092012c392452f8efa296222bc6f7152d0bbe3a08a788563038405b4223865e0bbc1f141ef93a227fc1b38a80821714d4085853720020eac15888f1078e0f8412d81ef154e188c34982d508ae403453382c10412088c2988aa1113a2daa0f7c10b03de23c2085c10b0a6a234218bc615088a11fa085c837075e14cc08586f91459042e1d590010a6e042c51086ed0daa138c34982d50c4640dc80692671f86082419583e10a6247ac5b5889d1455042e1e3810b1d850ac68008a310a6e1f141d58aaf0e6214cc158853116d50ac60858ec3154e299c30d825b09e23ca442b885510a61f243c387970562295c297840d062e18a470882c7104e))) (q (q (ReplayFast.packedGroup 6 0x160058bfd18620cb42a9854f183608b410887650f5207a45c58005185610c40a840059836002c5fe822d065a154c2a782110eca1d6c0f48b8b049a2fac4b08c310eda20540798c390e663b2c110843f164a15b48a6826d0056102487984d108c202d40868b55000a02aa126c5530a9a0c0c0f541e99862306c19685530a9e002c5fe822d04221db440a80f318721d8c3a48159038a30ac5e782211db6073c60580cb049a01a20e8c43f13ea0c54124856d222d071619685530a9e002c5fe82110eca1ea461885510a9a03f6218809187fa134c61a400b98622d0c2a8854d069a0d4c1ac8c1b01fa1344005815909c230ac21883fd0f5a1ea43fd874b01e630e4048856b07c612f42be819b037a2f3c5ba80cf03d10246618834d183603f4268854d0aa20d4c1ac8b4300161384615843107fa1eb43fd80f318721ea43a587af006a05641aa8c2904422fac1198bcf0882032c03281c5008e0c142808c2e801703f41a68c1b06b20d4c618832d17162584005878b1022024461580f31872193c1b58bea81e7153c2a686c5047610d42cf409181e603f2005cb8b09a2306c5a1854d0e661d6c0058beb03aa0cac34883e300922e2c6188c351fe62ee4048819881fb0d3460d8c31065a08842a7854d01fa30e4362823b086a167c40a879306dd05462a8854d09ae0ff207ec34d18360d641a9832d1686154c2a681d102a20d641a98b430cb609fc18380fd181607441a68c1b186210b40238221179e035c1568c2b080a0fa4818846108ea2fac41e8b5484ff03f460581d1069a306c618832d044215442a784f109fe30bc023842d082a1edc32287911c960be47338b8b13e62f3a07ec27f03a20d3460d835906a60cb45a185530a9a03f40a8c3e30b0615ac7338beb17160c0c0f5875b0f160daa07ec35906a62d0c32d80fd05a20544183cc2f08760fb2168cbcf019e0aac5ba4151986210b402381d1069a306c1108b430aa615341568c2b08a627d45f58e6700662e2c389830302a10ab6618842d008e0cb411085510a9e153401a90df00ca1e3c3dc87af082a0ff428484d706da2e2c17c8e6683a30d3460d835316860b44119823701fa2fac60581d5055a09fc0e8883102b2020a13fc1310105074613f81d107dd0c160cd81a11fb62ee2168cb43045a08ec1198bfd18722fac1a983590ff908865e781551861084e5a481a1034e32ca0e9c2d122823b6a0c0c5270a2a389a0b4c4cd005904261e68648802f005c250800e820f0b5412d922c801f003c0838e8d002d041e0838a32801f041c51980170376003c2f8810913be29e41098161044226f44d58181089205a40e9422182c217c41d983b7089229a2109cfe309b906062248657076d05a67f1912d02c20eac1db400f821209944ef8a79002e2cfc576800f0376270c6a38fe302c2025c8d28b3b0fe63bac566400f943a003c5a041098dae005c27689df0aba29e44f88169042613bc08486fd155d04264e08b4102120602109c4b10a9a1b340e989c11682286c0f283b30a520b8c783851d20f6164c084841d1631074e258854d0d9a166c0e9880b0ffe1bf418789c283a7260c50e81818a5214720b4c4b10a9a1b344de8b3f154a14a47c6851d0b2e211c59a87ab09de285a083c10713bd059e36684490fa9041e55482e5020e29e4258855d13e2153436689a1155a0eb412a8b710ffe38d43ab8fb70d3a250c29e8a84820f181455789df0aba29e44f885f10a520ebc37088410fda005c24b8f0314d1040e2948658818f05c40c0401794f2005c28d84b114b2111c2938605018e097c1dd8103020e468c0b08f4705e21372083c3f90fe6041c3df8f1d0ef2180c59f4103802e031c0ba83bb04be181452c8527088e12c408185930a36157426e82f11e8e05840bc91a30fe6041c78e8aed0c0608845988b3e82133b7459c40c7818e28ca083c3f90d0e15743f987f10e1e3bac3e8884b1dfa137c1828882818f005c081851b0d0e144c063855f020e21040848abd0c0a2b6c56283af0dc1042608387bb0206031c2b0855f088e29e42938466820f29e428d8103002e031c08386870a4e146428d810305ca031c2af8561002e041c343854d0d9a12c43ab81090a4e111c2ae86b908ce1efc4248167168104263028016820f1814343854d157a12c42b0855f0a262b6c56283af0dc2211c3e884db05ca1b3425887570d722b62063c51b05ca005c08186870a9a1b3428980c70b7a04240838abd09621d5c3028adb158a0ebc37088470efe05a2083c0c70b9616f408340c7818e12c453c40c78a360b94343854d0d9a042406387568213005c28d87ff02123bf453c41678a560ebc4414109957a04243028ada82130b941d78f06818f146c172801702061a1c2898e3502122af43028adb075e17c4562838d0dc2031c42383350efe21ea084c4470be6041e53c83f90a4e41bc77e40c78a262af4508860515b617c45628659129e164c81c8ad10b2a3ec456a80c71569005e081851b0d0e1534366801714f212c42a388c3117e269451b85f503ca0b941d682550b3a074c785827904fa08e408385b1014e0424391830b10461d9c3c0877b02ce3bac71a87570ace419c1fa87070e360cec10941d3875a0b940f284b10d0e1dc43bf86e502d30c1c35d8ad8820f09541d682e503ca17d425886870e2e1c2439187630b9e) (ReplayFast.packedGroup 6 0x2f2a014c031044202d2000c0330002002c61580051746010c2a985510052039407b9031177230e4044923f01e5014e0058c2b1686011c60d823b046e08b461c8c0b17fa40c40148452808f410c07b81948013002c615843d001208c41198c0b1836038c1994009806208840048c39086a02d460d80470fd2446a023c001001630ac21e80051746010c1108e130b86032c1998c0a8013011c60d8bcf006200040058c2b000a2e8c0218221168600d40698009025230bc196833700d22ff2023c033006200040058c2b087a00145d180430442057410f8083179e032c60580350012071c61780a90e9500ce018800b185600145d182211686154c2a7854d09a2011c5aa8bcf006a034c0198b4d0252071c6178063086a0cb43a4874b024a0f9461c80690ec61d6c23090f317fa2fac34781eb18360be41bd404789a200c40028ba3030e2ee40238bce806313c401840479d9a01741014033885a1e940224031801630ac0028033174500060058c2b000a2e8c02a805700a62f3c01a8c310062134400084f1006713cc2cc8c2e8063002c6158031171600cc5f5802f16aa30c407084750a9e226421e800517462e6c0fc8b69200a30bc01f8b59187213cc60d86c511b101162a8854f09e61052005cc310a9a154400580fc806b00145d1819d03462ee48a88b748017002c2188c30801730c45e787af0e7200145d1800b1716039c26b9162801700d43d387af179e002c5dc8bcf0f521d2c110818716aa034c0e7400b8e7600145d180430442154c2a885df033a03bc27884f302461c0c617832d011602245ba8b55092a40340e08c2906722ff41558e43181630e406b823900c900160238005036a2ee2002c045185630c42188bcf000a2e2c26b815120764082002c045185630c421880050aa2153c2a6849d09e2002c617831b0f661ea4048400b800a12745e7800b01ae302c21c80cc8017001424e84ff0a0a13c40228c2b186210c4023819b179e08845a185530a9a002c17c832f0b7e11c45f58311183608cc3ae81cc808f2f3c618800516422e2c0228c2b044210c426b81510f521ebc3f287390a1640842788e8b17710116618843d00b6302c0028221179e035c02280ab00f22c845c580c102b6306c11b80eb08ea011c6178b9b09a203d487a8beb086a2db461c404781ae011c2168ae681d710f402280ab00f2001406dcb21033100262a8854f085a0022060c0051642007c70a80e1031d02ae018802f17162d540ac80e1003d01e603c8c39086a016c6058239033601145e780d7087a036c61783e5015604bc00f80dd16ea010414b40ab844244745ba80411d3901e65e7805b181600145a1807901562ff40348c2f0182036c11b823118362fac0ad81d510d2261c0ec856e81832d0c2a78031006622640608b8b17d6161c01583152299036e023819b01ae001411085510a9e384c384874f0c8a1054278849d16162e2a060c033005e2fac0758b5480d30f94210904b00d102ae11580c080f3066c02d8c0b179e035c00282211686018c2168c2f07ca1084825806901562ff2034d1150b12076c24183fa808b016c6058bcf01ae08842a9854f00f201f411380450336036c61c844100d22ff206dc19b044e035c11080c117fa090460d875301e503060cd80d7044202ae2a9854f00d3083c3b481cc808b089c03e8079179e10f402d8c0b000a154c2a88e15027204fc5908bb9004203942788b8b00d200c460d80c1115a30e45fe8435008a02ac4f98b7501161c0a055c553091a105c61740699716153c2a680ab187209242208beb00d22ff2055cb8b177203cc40887331fe630d202dcbcf1862001402d849d1716088461a84d50156118423a8b5501a610a42518bb903363a2a055c0ab1836001402d849d171630d426a80da81eb08cc12690152291036e11085510a9e1b0c2cc8c2f085a14443f587e30ff619140798413187211ec5a5405b8156306c02d8c308157092c07a405b887a03345c584f100b6036c21a8c39010604bc09580aa81b708844368c34815700142168b61185d016e21e80cd171613c45a187eb0fc61d843fd864501e630e4041863f00b6018c216824d185e2fac1f2842121e616bc236405b971615442a780ab082a016c0698c2f049a2d541f280eb17d5033627880e3044205641998083183630e461880b58d8a10d418080f2815730c45e78221171630d43f3886c80d30c0c3ac400b8336399c2688b4c800b08840058bfd000a056c1a58c29015630ac05a8227045e08ac61c8c0b00d2036c06f8bcf16ea2d540d380cc81eb10f407183c2816b001407a8247065a154c2a7800b17fa08443b18749016a2e2c0558c2b069630a421e83c3179e038406e8b5516ea069c71740f5865a154c2a7800b17fa08443b2875b015630ac002815b186215345f5866904da03d421a8c390106093c605813304e62d52054c75b1d9615345cd911116aa118405440f5865a154c2a7800b17fa08442a68005016a1db440a876b171600c40558c2b02b6011461882210e2a032c0608c390d7e167a05ac0ab185600141a7834700162ff41968b430aa6153c2a680f509c2399c82182f917d608a480b40ab800a002c5fe8c31065a154c2a8854f0a9a10c405a8b8b01ea07141148beb2086134405583fc816b30c4218800b17fa0cb42a9854f02a202ae3d6876b0429)) (q (ReplayFast.packedGroup 6 0x11e43cd83f30e5901c62a685ef00e21c7431987f9061d02ae027805d00a218149198537133a276c71c8a8d0bde2a5c2a681e50186059c3ff876f061e18cc785827b0756281405180ab145d030e302899d04aa0e94517405d80ba030c2a1853f12a5030e02e815b0a8224fa02ec05d01862a34299815b962e2baa061ca1900bb030c532805d145d05467488a9e80bb0144302899d0a7e14e45028aad00ba2a02061ca650a7e01443028539246638e44ce89db152e079474683bd03be3a3c1a0848a80a318bc0b780c30dfa014429f8a6480a318bc0b7853b0c5e05bc028814b8a86013a028c0c30c5e05bc0a880c30dfa2a040288a0902421aac0a5862f02de056c7ee8a9e82b7112425985eb0d92103c1bc87dd09f5052e317816f1f7a030c37e8a2f0c5e05bc504814b1502150c24f80bf02a314d43c440bf8d561b2405f86db0275052e317853b02dd030e317816f0a7618bc0b7853f0c5e2a0c0b785350a86052c24f8aab0d9a1a74533844902a2315c1ef87f10fb63ef40618a0b1d2e1af409d41518c5e05bc29a814b0c5e05bc2a18fbd1032127c5558ffb0a7e1ab45418a671af22a8430a880f0319052e3178789151d051600a84d309b2341a09fc38514b504ee17383c90966171c1ef84b3249104e65178509144504ce5a482131b0e067c66f412f834a361c8d38da6822304440d182ca8257031414a4129854e403416a844d01b1049e1978406824b081c72b864082470954172854d0d96019438e40f584aa0b941d680fd07262ba43cd84450c2a03d207fc0f7063903f61728b7104aa0eb491b40f5875a00040e540f38b420a7c4d140ef95fe0a7c4d740cf8c46033a075c2ed156101ae00f821f1789012e8ca91f30096027c0358b8681871774541409f89361522030c485013d012e0778061009607dc08e404b80c21b5c271806105d609941d380ef0bb2030c43780f70095030e854837c80c303bc175806101d6030c1918729233a093c14540c380c203ac1758265074e03bc8a886230dae030c7e9879501e5030e31182eb065e030c55f80f38582035c08e406185d609941d380ef0dae0afc079811d03e60182079c6d7057e0bac1d38e5b08460774030c17900c103ae36b826509720bac1d3862307f645440ff80e301d61ca2077c26505d60e9c03e86d7225a1ca407581170c46454416084b905aa11bc0cc40eba25a0bac1d38e5b065e1b5c15481d50f2a1cfc359820101fe012a071c241047a0c8a06bc24b13d5018e1b98375003d013e00386ed00c5001e003893d01c224dc06b82c51282038c06b804f000e24f44a1893f093624c429d893501c224dc0f6893b01d6139c08c811b06ee086c1bf40eb81ae001c49e8943093624c429d893501c224dc25687f31dd624fc0f6893b058a250433b83f31eb647d42c985a31dfe24e2027c0d7000e24f4162894101c224dc0718007127a250c49f80e1126e14ec49a84b3093624c425681ed0fe224ec3ed80eb0b4e013a075c69d09ea1c7c073c6bf1c01013e06b8007127a250c24d89310a7624d40708937095a1c3c42587f31dd624fc0f6893b09520b144a085930b4a168c00f893902323d5402788510c7e2d9429087c481c714ac250892e800f24fc24c893f000e1bec4a140078c0a23f42f780d7000e242c07089370a7e38e4747893112720ef42a68b7112421ffc12a816681c314d4031c06301ae1cf4162894081af038c14880e71272038c4a0893301c224bc1fc80d681cf039c0758535126d03ae07980e70da6038c4a080e1125e24cc315825b233e03ac42087ed01dd03ae44280eb0f8903ce07380e312820384497893301de1c3c425888501d61cda077c0e1125e204c49940eb8cda2212073c0e3052103962a786170d420e2c22c40e39c720384497893312720fe430288fd0bf6038c4a18535126e48cc29384470ab6242a071c0e1125e24cc49c854d0c0a23f4919890b08221fe407186351279038e365860511fa17ec2ff849b1d4624c4490861b088a095438e40e181c6127c07080e3894224f2070ce39127224cc49f829d0c6a250c29a8ea51c5224dc19784b10a7e24c429d8935028a0d0c49d8eb70c0a0ef41e385e681af24cc34085350a7e14ec49b89310a5229ac78187f10fa2051426d40cf84ce04ec15c82c2819b2c7c00b8b2a819729a437b8a66818329a425a8a66808b011454840b59d560f82058c6291d5502ae0b88194815314b42958a6c814f139c26090aa8123118c515408b8a5e295a044c54d0a9e2b1a041c08909a6020a044cd6319d2068c6db4083a49a359203cc279014e09f2034c6c31f0501963fc877f061e1b040394063927e14344a1405d8c261a8c3cf405b945a1d7c554405789960fc202ac5f7088e1742027c55d009d014e311888a808f033c18f404596f62a3a021c66b062500162ea8004806b09740f8403388be2792018c6cd016100a63428126801745fc59082bf1ccd0026560852915ad00162ed82850aad00066188031000a2e8c0008b8b001200d45e74009829630d2000cc31001200045aa4009806600c40058c2b000a2e8c5cd8187185e2f3c5dc842d08360112000c033014600245f580470066028c0048beb00a6002c615800517462d0c2a9854f183600040148c39206215b401583e907ca16dc92f8869185e0f8c0e8842d008a261c3db8bfd0ed6) (ReplayFast.packedGroup 6 0x144c1de81190312004c05c80dd091e257c0bf8625169e07040de835d09ba25dc5cc8e230f96003c02d40138dce0ef4371860d24423a9471c8013059223fc2ba918d091208fc8ac800f059a2a549388a2d086e266a009c6e30dce0ef408c818909a2000c289801302fe14f402383c70dce0ef4371860d24423a9491981df0a3e003c5548a2d133619247e64047a1221b8a009c5410a7209ac8bf80470026013a023c3e1043207fa00bc017153500760b28f191d72100a001c01d00062c1a00ec4a10006126c0a2923b246618141de8a4f1522274c0278a5f144e04244cb400382ba48ec0a285ff00ce1814001818b08de2e82001ce3901560b148fd8531014248ec90c849b02b61814001807d01aa0b142ff862f0da203bc0278047057606fc00e846518ea31840d18c6c808f033c59e818909d60d8c6b28db919d63494041804680fb000c05582c50a62028490c85ff093618bc0ad86050da201f4077804f1b9203844aa80cf8566033c88c40e1857606fc538407da4320352001c0ab058a14c40509219093618bc0ad8605000601f46ff80ef01ab013c07a816680fb1b4471c92330c0a17fc162923b0936488432a865d0a62486405580a1094e47ec001807d0c5e056c07080ef01aa03cc311812481df013c0b381390a120f347e689291325035621580d5023e134c0778a40823f321c6f38273133903562c98ef080fb18bc72b81b90c7e18dc589807d01c203cc08f86bf01a9047e2358c8a81e7375c2328c7c81ab03544518da881c337dc2328c8881ab08d437981551146321c670804105be063c0c6816a80fb36b47008dff19c637e46ec8b270d7e055445540039c7202ac16284a70a6248ec90c83ab244217fc24d815b0c0a48cc3688623024a000c0ce862f0c82164c03e842b14ea2a5c0798a2e80fb1b0c1b48dc91bc2323c6f5827303a5000e2548e3901560b148fd84a70a62028491d92190756488432e86550bfe126c317815b0c0a48cc36c86d1024a0674320859301c201f42d9804f02ce06940c8815f01aa0584001811f04a606b45118a5b0212264a0d6c01511021d4441087011f3a1f743ec8eeb0f2e217c57d8a28834b48cc73381891742178c24380b500250386121874301c20d7c0d5835f07c20f040418360833b06e416f865d0caa063c0c687270355063e8bf819100060a8c745418d82be0624009872107c1059e52e8a25021226520aec14500ce02ac302815b243214cc298800f0142013c4cd8a2d0212298a0adc605015648cc71c89cb12ea27542fd854d2432271c5c4825502b6276491d849b0756192c4e6415ba4662e72055c4a12432181424b8e290a62013c055800f133628b45318a7f1faa24a2055c00f24e1019e9198e390c0a48640338a7913e2056c05585330a62277c51989a115362a1420886cf0a9a0fe425787ff021e41ec5bb8ebd141902ae0ad86052466486471c816102ba48ec2998a3301562aa20aec16102b61814919921900ce29e41d5815d13be28cc4d082e50822095491b415d9c722a6a0adce39153648cc0338a7902b6277a033ce8f0d1a019c597415ba432181452c8a331342182c298845105ca09541d68aad150a2e84257869d02c21b9492a41458a6e2a441d292330a3e14dc51381450a82297a0a2c5371c722a340788145058a056a0a2ca87151a1b2c5368145151204b4910815b8df62a2a096c65d07b640e48e78747100212a409681e2828b1a1c17285970d4e14f453d40fd8cf219f44f640f5933a28bc215892914c903867ed80c3a2fe0642055caad13be03d44d04015828a00546df84d51a0901c61778a7680bb003c433405184aa1124365906724363ac442985cc80630f340b28394801f0144038847d00a2017437d800f006201c40708e3901561b3430280c301fa147c4e389c5000e14ec34f813b13a103f6366854303ea14ec003816502ba03f44be815b132905763668a0314fa056e34f813a81c33ef403840c38cf219f44ea40ab8c0a14d42f6899713a619f471c8eef0af22a1c2b287ff0fae02ac51383ad05ca20fc7de8a12815714d41de85431d1e0f540038a6d0a7628047f38a7a80e3017437d805100e218144d040718062017437d89df001e01443178e391536418c5b887ff0f8601c454885372432038451980fd248206b4299831714d101c62a689df0bda1b3422380171d1e0ef45198255086e18c43884031a4660142007c05124660144302805d0df618bc71c8031098e277c4d08a9b1d4a4224746800f0cb628cc5488f6d02c203f2018c47d0a6a38e430280311d4a272c527898f143e294407e854302ca001a018c6051c7201c42cd80ab00620eac7149169078e15a2055c68d0ee901c63468a2914de17a47de8a028063195429f868d0cea14d4302854d0a8614ec7de8fbb000e285433783c70062296c4c98a230c2a11241944031870a142403882e3006101c6224861512fa0ca44fb405d80a20174302899c80bb014410b80510156030c546805d0892056c52a8071145e0ef471f8e8f152e0e7453a407180a202ac0618a8d00ba11240ad8a550d9a18540b28255075a0b94038915d152e3b5c53a415b9d4a422474692091c521a2c53a8a2f13b60eac54b81650989030e02e861500a2486451792331c721b3c12a8a0513b62a5c17280710886111452a860b1c522e840b0818b0726)))) (q (q (ReplayFast.packedGroup 6 0x2462d5811c809b05f4026408196a62d145cf407b85ba02ca033c1a513a5017678c83cd08e5004e1d88318800f3eec0038fbd00ce004c02e401b8942006a009c07b05ae3ef42a186d30ce6020404c853b09420ac40098e8b0185004e29f853b1d6e18ac7de85430a6a3eec0038067002605ac2644013876a02441c38013031a059c05585f70b8902663158eb70046099c11240818da60aca03dc0671f7a14d42a18eb70a7614fc02784a1103603748a880c9004205040e640679f76198c32a8fbd0a863adc29f86d309ca074403d8067103603740648bb7019d01ee2a18fbd0c563adc29f807b0102026419840679f7a150c0078a07154a3eec32a86d30a760c340038eb700ce063c0d980ad02423d146b286c31ab107467dd8fbd0cc6195427285430da614ec18680071d6e074421e8845015b003c5038aa500ce063c0d98121015907467dd8f3f094e046416f41cd82d6107a0e5cb010959071e36f84c8838b19c417b844f005906f640c83d9000f19947f091510d6214d435785430cca3f847458f350dda47fc0c48377000e13240068f3f00d906e61dc804a815b35a435f8d6480331b54311860309c6096c16a867308b6117424382c1015a0f8410e801882f705ec15e409784ca351c04b41b582720c9c4e241b3801e29fa0d7c5330926453c885407789a201da0b4cbc117be068462140198daa05a400c40459c0a38346478e0f04ee3782001c0030089030600180c08197000c065408b8006022a036c00300d906b600188f08217000c08541a580061baa0cec00312f1053e001814e831f000c2f2418d800618420c5c0030e6105fe00181b282e7000c414416f800640020b5c0030ab1059e001854a80b3000c02c415f8006290a0aec0031489056e0018b228297000c54c41458006267a09dc00314ad04e60018a0a825b000c4df412580062b5a08fc003154104460018a30821f000c533410d80062a0a07fc003155d03f60018aa681eb000c57240f380062a3a077c003078903ae00189dc81d3000c55940e380062b3a070c003159103560018a76819b000c34b404d809a1f841b883a908b6117417b802c815b197c15d8356814b000c555403585e600d2004c5350006029429684a100110296196868109a202b4052814b116a2e02052c0ad0a8614fc517861f0da60f647f4881f04ca3adc3398161075602944b18ae3163a26dc5a38f4b1e55029605291e5135226e43f98449090102b629d8a8080ef1bdc26e85350bd21a7434084af001e01dc3698a07170202b41d8897d0a86244c0b291e50fee0f1c33940ad8b6a2e0203bc6f709b9015e174842701020dcc071896113ea14dc299917f03f60d7c33186b5084a03ac29a8077010205cc29280ad00ae102c25080b9800605ba055c64714950246048891c814f06540cc810101fd0286001892a8107000c3da8aae80e3000c038407d80060a6a03cc1e50d0e2012039c0e90e8a0432033c689140d01465948a84808f153c30b896a802f07943fc877f067900360888d41198a06bc6d34003800614d43028017058a0034536804700a226dc2f48fbd12fd0146023800d0006005c5d583c71c7248cc29a89d3151a49045434047800614d400b800d0bfe3a8c513400d801a005c00185ff1d4614ec1628e39145e288c5148a251ea2128450f400d801a005c001853f17560f1c023923b075638e491982c50bfe3a8c29d800f0dda1b647de806700a2130a033c1ab00ce419c17287990efe01cc4b48a030bd22562033c9db0cc2243a028c2551c361e6c3b981650dfe29ac42e8b5710763b2c2dd8449089601e40f28a60801b000c00b85ff1d460b149198605001a3ef44b8400d800638e430289990a9a005c29f8bab078e011c91d83ab24660b1401985ff1d4614ec7de897b001a2614028838f02ca24042f488fa801b26cc4838981001a262a028cb1b0f321e74372870f0d3a26b448191d1134d005e00b8047000614ec00792331c722a9407e86050a6a3ef4503869f0d120144516869f01fa1b3c0338a8b0276244412c896680cf27a412c8b0e80a326d4482898913621b3409d40478a86000a00bc47d0005004e4928619122d000e00180130d1a005c2558e39077a3a3491d8046802f1814009868d2466000c71c801700261a340018e3900a2003c5118a29145a128424d8a1f03022882028c00f00ce014403e8a6509362a9203ec0130d1a48cc0018e390d3201f4539849b1f9901f6258807d0942126c5308a49073a273203eca9513b2298c08784970c41019e028899d13221bec24d899a80a3004c34680031c7201444ce899913261bec0c0899b0942263a028c05100ce48cc71c89d480cf48cc02889db0d32095430d800308921b342a685f508b2215c2c5805b8a3e013a028c2550c36000c22480130d1a1b3471c82e5075a01441e683cb00b6019c2a681e50b1a048c388870f1d6629d43b7881308fe078413e406780261a3433a80031c72280c537804f096204b44308a9280b738e42fa85ef0bf629442508a9480a30eb430d906700a23ac42fa885b0dde1a6454b40518c360142009c0132442016c3138a7880b738e491980130dc6183437392211d4a000c28984b1001e03345528699077a188454a8a2d13b2043c4cd4047801e2a9452986071529004e7528e390026029c27440138dce488475292330006) (q (ReplayFast.packedGroup 6 0xf8a062c0c501de23da062c2810506066205dc0ef118102860c8828d235d00d601a801e80ff003c0e2407781da3472029c0530776003c0254053801e021403f805300ed01fe1dd912d001e0eec042807f02ee06f40dd8087809e000c045807100120ddc29388131bde308c6718dad0fe2068c6ae84dd12ee2c8402c82fb1a41021600780be80ff074c11f403b8d6e12f403f81190262139c01d8f7c80f33da4137405382f206ec0ba83bb04be1b5c0e6821303fe061c11c824100a60a94195407782ee097c1dd81d30dae02141008213018a09bc103406d885a10d46fe4069841e08942524041952e07944ce402f83be0aea005d15100d2013c0c4818718fe00bc6c880d317de335403c8041034e45fc5908ddb09e213f4280834b06aa002c6ee8dd51b9e377c268842d02a608b438c4069831206dc0c38cd5033631fc0438d9101a6430c0e440498a46080201dc3e512e500a61cd8049022a088c272401782de046c05040098052284c0048537009d00260048029142600ec2998785033a137437b8a091f46215c3e483cf033601641b2853103de186c00781db08321b5403481cb011617dc0d2844501761b7c00b8a2f07c2192404c8390802f0f3c1718fa310aa1e1c1a282090dee22944508533097e003c364838102fa058c885806d153e0fac0d786550922005c2c781f108ad01b61e78fa310aa1e1c1a282890fb6215c4068121081e20bc8e586a9041613e421a8feb04ae12dc382403b805214d450940298052144c0078009033a01dc36b803b09ba25dc29e86f700b206ac50483cf00da0eac36f818f038a1e1493588531d0a1b1c0b08f47169e0804062821280db003c0e2803b09ba067437b8a09005214f40d583cf12ee003c034878524d6214c386806d017317dc3aa4077805214ec0748029001e13744bb80ad0a7a06ac3cf861b038a1e12014c00f033a01a40f7802900763e64036c1cb011500ee00780e703962e3a004c03b037a090c007803b00da06ac1b0819d0702130c17280e3142615140f780770012282201dc19d09ba25dc37b8a0900b201b40d5800f06c200ec05c878480db003c1b0819d00d214dc0368a130962150c26e86f700b228244bb80dd017e1f7a06ec2e301b9090e5cb84c282c728bc0bb899c80770b8c0ce80690d920f3c7d1885510a61e1c3ed8e851e06284c29881ef03b612bc090803b23820d1427d8a97153e082420681f10b1d02fe0b180be815702ac05f4091812202fa00dc01b017d01ee03d80be8033006405f41b9837202fa004c009017d04a609480be84833e0405f404b809602fa04fc09f017d08fe19280be820f041c05f423d917202fa029c053017d08ee2b880be84730ffc05f42378ce602fa11ac843017d08ce30080be8463170405f422fa45602fa115c351017d08a676080be844b498405f422185be02fa10fc2db017d021604280be843b27bc05f421b9c6e02fa10bce2d017d085672380be84271a4c05f42118c5a02fa107c90d017d081e28b80be840747ac05f420189c602fa08ec11d017d07fe8b980be83f312e405f41f39d8602fa0f8c5a3017d07b62d580be83d716a405f41e985b202fa0f1c63d017d078631d80be83bf18e405f41dd8c6e02fa0edc623017d076630f80be83ab187405f41d38c0602fa0e8c5fd017d073616a80be8397128405f41c5893602fa0dac4a9017d06ce16b80be835f129c05f40b9893602e20d2c19d0bee137437b8a09034a21044278fa30a6e06aa0d2c19d00d21b8407ec3ab016e042a034c67701f900a6074800f017e00a40ce86df03de12cc0d581a500b201a426e87d90a7e3a1470f8784834b067436e80e90966063c0dd8b8f1cf6039c26e86f70c8628220c7c19d076626741b381b481cf06f4073406993b601a44e240fd8d06276a073c0e701d306740d283af172d039e0038543078e06740d5805503e9038654084dd0dee0432061c495018502fe05c853b0366039c07480e101fa02e405f8fbe81d708ec07540678216019a0c6c537035d0186291806082cf0b4c190405384c6014a0b1d201005100162f0800482af055c1f0413783361152092c5f70ba1040e39580fe81db054c0e940eb886a03b2074c0e90f1203f2074c5350171039e0de8a2c81c7059408183af05ca16f42dd83931d72463a070c0b90a86063a06ec3cb1071033e34c86a31501031e10686df0e3e039c6ff408d91ca36ca03ccd9119aa068c6a840739ffa029202dc2090395010e0778194805305c41eb80c702c6099436b853d00523b040e182d70aaa0fda014c17107ae058c45480c7230e1f8429e805b021a150429b84f700860eac06c8191020a01cc087813b029605ac01480d480e704141708b4f07e603ac0a280790295016e2a080cf0a6e13dc0b188a9018e05c48c383d70fc2010c33882e10cba0e045bd872f0756066c039805b0d0629447cc853d14f901ce06e805b0756388c0398a49132214ac3c2865280e71bb4045861b0dee1a942da867f0a9a1b242958577100e212442384590efe02344ce867f03ca194c185836500e5037633f83ab12fa27e44e28039100e27f400b8846819f150c26e409b8d3a1aac50740438cca19741eb862304ca1ec441a85fd0fea04dc287804301360b1a061c2f5038902ce07080e901c61a5409240ad82221f7c51940ab85ae047204cc6730171) (ReplayFast.packedGroup 6 0x47c8f6807c8093003c009807f006a043c30d805302220b940e9859305f21b5429b853101fa013c08683cd0d461bbc5bc885702c220341158237105e116c0619085023d00d6029801300fe1bdc53280130dee00d44208e3500c201240568a810a622a3478c811480c300d4420884f109220340098593105e3ca400783c70dee02b454f83cb000e07342b140358026164c05682e5001e1bdc030868305f202b401a8067153e07540da81cb039a096c0028f99110a000c03886d50a6e063405a809880c31a0c00a8005009202e40018531150101261d780ac8077003c00986f70d06164c17c81f1015a2a7c17280670d4200d45408531151a02e42da80051e4e01c201ac6a10a9e1b2c41788091cee20ac42a84b31e52000c29b842a8027003c03f859305f2025404d86c90d0604fc07b80a105ca004c046804903d607c405980e3019a153c34d803b00c2027441786a7101201c441586910966040403b8b8d0056008c0da803480c3003c04a85310162040201dc00f03e2033407180b3012a1b242c98849108e20347e3882f013a14c408084b100e2072c01d8090809302cc05080f70b26037c03280610f363ac4426800f101a026c08381010daa14c4024809d105e3af40664107801e0254058c0b90225018600780df071a0f1c0e6825b00c1019600780df011602542c98253039607340da800507a601c402f83db00c3415c108405f801e07340ed805f02ce0924806810680bf003c0d785b3003e02c4708803b16a1004e09f80a105ca0be407b80950b2609b42fc825501de02cc009808b03ca019402f91670ee204147b8818302c2028c0cb4013801e02cc09f82f904da03bc05082e501ee0254341807f0136164c0f880cd0d36004c08085370a62013c04e903f00a220bc6d888090f2e018209fc13f020202f4071413f8166003c04a8053011a0ecc03f809b0d06164c09f809d1f32044a09fc00f01be0254029808d076617e401e80711c3a022c09dc51d0a56044a09cc14b03e2047a03ac2f100ea44041ad410b821603ca09ac067144d048e2fa81228257046c08f40278412009a093c61b0c2e2b82092c00f0371048605f804e8237003c10141158a7a013a089c1cb0009040e001852700e1002e073852b00f9001e0058006810f002c043402180160082070c00b01c102660058098815b002c056410180162a4200cc00b0031020e005808280a3002c02840038016000a038c00b00e1030600580c08197002c065409f8016027a05ac00b016903fe005828e81ef002c0d640f58016040a03ec00b00f903c60058f6e81db002c5cc40e9801625da073c00b01e1038e00584dc81bf002c1ee40dd80160982069c00b02b503360058aa28187002c1f040b380162ab2053c00b0a9102860058a32813b002c542409b801629a204ac00b01fd023e00589de811b002c4d0408b80162a6a044c00b14f102061a4824080ef1a445c68029022a05ea01ac115023200d4016406f8dae064c2738397019901a61748ad280c3419c0d08f7080ab111422380f4800b04ec04585d3000900be1d5800f005e23dc08c80aa805f12941d58055001e01840b7912d04ca076c160837700121374845802f00de09d41388c7c80c305bc801805b02f213dc88c405b89ee3dac5998195201a036415a808f018501560de816e8083276c1d980a4805f267437b8144804f0a1c4124025879a49ac3f788530ca23f2a010c1db039a055c0f94015801e072a005c00f0009001e26e8a090dee04e2002c543037a14fc0058027032240340c980070de214ec29a81d90da600540e5802101be0284002809503f100860e5804f044a06d40d782b101de08ec012802109ce133c2d6816b085d0056005802703260eac29f8191201a001c378804f078e14ec29a81d90da6164c02081cb00aa09b414a82930256110c78981af09ce124401781bf02820d542c8805b026a05fc00a8a4b14da0494511401580ee005202dc4e702d500be0c983bf005d015636981d90016009c0c881b50396077c2ab404183220a340f080df0396155a013c04f0016001c29d8bbd004e10bc29a81cb02d6046c017cfbd01a5009e01380070da600ba013c00b000e1bc429f853b0a6a07643698027201a0abc0ca822501de049c88c811b0226462a013c1d90396001c29d8bbd0016013c29a842f004e013c0d7816b0232046c10f816f01de0202013c22500820204013816e808303bc013c11b02d5002e29a802700aa061c36981cb054201840038189080202740fc81d90a0e08cc0e8822f0a7e454429d9113177a026c8fa81af036a1bc402783c700b608140b7800b011a35840b780410d7e380c64684650ad1010602089da80b71b4c08d81170202029c00f84330b7e09440b5813f142a19bc02d838280ab14d4150853b2226026c8fa81cb00c2058400386f10a7e057402783c703b21b4c034832f067e0bf40e882330756139c080843307c60b8404481f5071e1e74758870f109a02cc536844700aa42040b940b3902622140794069818a01a411280ef0331026e369853503960a840308231013a026c10082b080cf0ebc033409b800e1bc4369853503b2077c19f81cb05420184118809d030a03dc1978199040203ba044ca1f14962934044838f095e026c3cd8799101a20b434080b28087036402140d386ee00240d440cd819a))) (q (q (ReplayFast.packedGroup 6 0xa40158025002621240118a271512297c093854f249e08544cb40238046003c0e280c08047003c012802300262124006804f017e000430d8e73015a14f43268215249e2652011c68300463e62012c00f001a013c0e2853701e6043c25680248057003c000800d009e076c016800500120f6c81c81c50a6e1fcc387884b00260154087811f043612040124013801e003402780bf0a6e0be434185f70056004c370402d801e083a015c683004602e2014c00f001a013c05f81db0a6e000417c8095020203dc0148683041e1c3c002884b017100a6007800d009e14dc08081c5013612b429e809c804b0034027853d0219008e006804f05f200241d583a300ce02b2009c13502150036007802d0002086c0078029001200341a6834b005a08d2006c00f0052066c006917f0a02056408e822705f2399c26884f1005a008c00987a1224211da009c001004a38046ff80130d7e0554771402582a6073c3a6878d0041008e004832d000236b46e680eb1b910086004832d00020092006c00f005a066c0048021001a085c0198fe2801b003c0064021801e0714014819b001244b40118021201a084a011c00f036a072c460401b801e0714122913d03ae00ac011801a805b002417c8035005a3f8c00781cd01de05bc6738d89033e36d2016c19b005200b400781af0442003c0ee81cb0062002417c8159238e027c36a8523018900b6007817902fa00241788001033600a402986d701f200c419682f900fe029c27886b70262072c0da81af03c6077408e84a5029a09141ad826907320e7c01688f707f60f9c8de857309a200bc0228def01d6382201ac19b0066003c0cd82af039a002417c8fe302d203bc094819480630be48f44029801e00a401b824b03360be40da81af03c600c4019823f039a03bc01a4031801e00dc01481af036a0ccc0e582f9085e132401888c1073202ea01bc00f0052002400080370436003c0408228806f066c019800f00123f8c0e2800105f208540778136806b00fc0c94029801e00a40cd800900020be40e58033042a3f8c0214033801e07142eb402980520be4018803301de05bc6b0403389920f440044031801e0732014cd5501a200a40a480010e3e003c004832d059d00a61d08dac804b1c7c1b7401380da37fa006c00105f208540774009801e072c0008025001208542524009801e06d40e28025229e072c0608007001214dc0b8853d015a00341d7807c801b03740094009800e058400282f900120ddc000804f001a2be474580db09e214c41d580f100062dbc04a814f0c361a9479787ef1bea37cc68d84bb086a3b62006c04f00120ddc00680f1018602dc3e78053005e021a012c0290a7a003c01480bf001e00940da81cb05f200241bb8001042a03bc0b780bb1b0a369466e849d05fe051c6ab4025805207040124029801e00941e381cb036a071417c800906ee000402780c303b61b5c0298029055e440c15b80c9047e016c0c8802303a20eac082820504a2047408c8033000e0b8c01883090a621dec070878323bd00c603880050006040c01b80f48053003c02986d7009e06bc0da81cb03522be45ad81910b0a11bc11d81d10a4a01bc281809e804b003c0e581b505f200241bb802515f206448908133009e00a405f80ba8053003c013c001042900960078001042a003c17c8377001204bc02781c3039603640ca80bf01dd004e00781cb000a029454681e715010046084812c8003003c03f82f90026009400086f7004e07b40f880c1133a01042fc8029150214c4546803d002229d2014c00f004e004c00086f703e22a7c03f80c10b2620bc4048e770e1a215401d8f29078e013454688770241009e0138001004a1cbc00986f70d0601fc2c980c11502267422b830f0ffe213c79483c70052000c29b804d085500a618787ff0a9a186c365844900521c4412a80ac804f003c000802500261bdc2c98531151a267409d84568003003c012801300fe164c17c810f028a0004018810d014a1a6401a814b061e1ffc427926b078e02fc027814f0d6e025c03a8027023d00d60078031021a009417c81ed03e2004400781f1023e00c40868531000601c42588035078e072c018810d00e2153c03f810f002614c400180a50d32000430d859305f200140b5881316121fcc171880d000e160435b820900e9004600780111e4e183c08c811c806b003c03f810f002600c408685310006029434c861b0dde21540f8811f0a9e00043658e330f56001c70e801502d500c60078001002601fc087861b004a05142c986a3006203cc02683c70dde215c775880d061e20bc09c4031801e004c03f810f000200940a285930892029433e8029029607c42bf811e805312cc22486a30c361b2c2a6830f0bea1ffc3f6884f0e221d5c8408f2904a60b843744001814a003c03f801305f200940b78029021a043c0a281111252062c027853701e612cc22486a301de0004172861b0d96164c33e8123103a052c40681f1105e047a014c111021e186c29880a500061a6429e879f009d0096007801300fe074c02980350222043c30d804901e600c408680a500fa1a6429e804f0f3e0f340b283ab004a1fbc12984b100f6072c0e6823d0426035414c80af00be21a4014403180fe00d40878013009203cc22480530222164c018804f001e014c0e6825b0afe) (ReplayFast.packedGroup 5 0x35c08e400b8016024c00a80d9000e003c0008003075621cc0ed82c104320472005c0150561001e00080e3024a01f43ef800f0002049400680e70146038c074807d002a0014005801301c241e407f84b10022001a009c015000a17dc2598468801b0004092807d00060eac03f85370a62013c80680c301f6071a001c00f0396000a004c06312c1000e0008013027a0024001800d003619dc00c8f990009006e00c8013000a00342fb8001001202cc5468a2f1f3200e473d867f152e01c43f981fd0236267400d8a9e8033004c002800d0bee00240698001003202cc5408a8d145e41e42238a750d02221401e85b9096221244238a6501ca054200cc0ad00120064001800d0cee00142fb8009000241e405486e110821fb400e808923f2045200ec6f70019006e12a80468033003437b809c802700040928013003227fc51280dd150100660078001001204940738005001603a4071800d0dee12cc5048a2f00230f2c71980108027003c0048001024a039c002800d0bee41e407f803d00230714076400d80020294006907901aa0044092815e802300040069079001205ac04a80f30a7a013c00e813d01590036086800f001203cc002800101a60034027808500fa00441df81f710e60472008c00f010a01f404a81450026004430d81c5021d004e2a6854f0256052a008c00f0002021405682550bf601f42598095088e029434c896b0e3a1f743f98857038a0f6c84086ef018201a41c4811f105a1af40b6400d812a0024079800100ba04940564009801e001400091f100fe14dc29880ad0182013c0048095021a062c30d8f2910ae214c3cb85c9249e00640a24009800a01fc060800123e202b429b804f0a620024067858b10a61c34442800c8013001403f80010a6202cc004800da0be01c2004c00f013a0004197852d110a12bc42488471dd61f443ed907710f2216404583f3043a0142000c00100b2023a000c00f001a000417c8009042a05ba004c00d075644b4004400d801e009c007800d0012072c002807f00221b5c05e82651fc602fc0818179002600cc10b4013801e02ac03c81f88023003c17c80ef0002072c006801311ee06cc0f480ad00fe030400281af023a00fc08c820d020601c429b852d009e004404a4013801e0be40778001039600140068009043606d40d780bb0026086408e803f02320834038852d0149004e00781db00120be411a82c107b600cc021400d801e0004006804f017e0be400981cd01de05bc00a81b303d214dc05d8db5186e07243a6878d035e006c08e83330362050c0108dee8027003c000800d009e076c0168005017e002481c81c50a6e)) (q (ReplayFast.packedGroup 2 0x15c00f4005801e000c1d58001009601cc04180050dee01f2002c00f00060eac000804b001606bc0da82e910e60024031801f00d6005c19181fb001e071400a800500060eac06380cb0302052a005c0030f9a03ca003c00f00060eac000800710e6002c0fb811c8017003c00080030756001c43982e90016) (ReplayFast.packedGroup 1 0x1e0004007800700060eac109400180060eac000804b010606bc0da8007000a06643d1811700fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25191 : (runProg 6 (evenMask 217) (s25191,get4 s25191 0) p25191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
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
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h87 h96 h104 h110 h111 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s25191 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,(R (R Z5435 u32 32) u96 96),Z913,Z913⟩,⟨Z1746,Z6422,Z1746,Z1746⟩,⟨(R u117 Z2782 117),(R Z7728 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4386,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1104,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1104,Z1104⟩,⟨(R Z2003 u47 47),Z6798,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z431 65),Z4911,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1300,Z5779,Z1300,Z1300⟩,⟨(R u111 Z2233 111),Z7066,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩,⟨⟨Z639,(R Z5099 u124 124),Z639,Z639⟩,⟨Z1447,Z6094,Z1447,Z1447⟩,⟨Z2635,(R Z7305 u80 80),Z2635,Z2635⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5510 u32 32) u96 96),Z958,Z958⟩,⟨Z1814,(R Z6514 u108 108),Z1814,Z1814⟩,(R u117 Z2835 117)⟩,⟨⟨Z225,(R (R (R Z4457 u32 32) u96 96) u124 124),Z225,Z225⟩,⟨Z1128,(R (R Z5645 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6906,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R u57 Z3010 57)⟩,⟨⟨Z512,(R (R Z4966 u32 32) u96 96),Z512,Z512⟩,⟨Z1335,(R Z5835 u124 124),Z1335,Z1335⟩,⟨(R u111 Z2334 111),(R Z7124 u110 110),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3373⟩,⟨⟨Z708,(R (R Z5126 u32 32) u96 96),Z708,Z708⟩,⟨Z1495,Z6190,Z1495,Z1495⟩,⟨Z2692,(R (R Z7430 u80 80) u110 110),Z2692,Z2692⟩,Z3599⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5548 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6582 u108 108),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R Z2907 u128 128)⟩,⟨⟨(R Z304 u23 23),Z4510,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1178 87),(R Z5684 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2117 121),(R Z6932 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3070 64)⟩,⟨⟨Z545,(R (R Z4989 u32 32) u96 96),Z545,Z545⟩,⟨Z1365,(R Z5872 u124 124),Z1365,Z1365⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7191 u80 80),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3427⟩,⟨⟨(R u111 Z751 111),(R Z5191 u124 124),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u78 Z1545 78),(R Z6280 u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2727 53),(R (R Z7464 u80 80) u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4066,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z6726 u108 108),Z1924,Z1924⟩,(R u121 Z2936 121)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4640 u124 124),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1235,Z5727,Z1235,Z1235⟩,⟨Z2171,Z6984,Z2171,Z2171⟩,Z3183⟩,⟨⟨Z599,(R Z5026 u124 124),Z599,Z599⟩,⟨Z1393,(R Z6014 u110 110),Z1393,Z1393⟩,⟨Z2576,(R Z7253 u110 110),Z2576,Z2576⟩,Z3495⟩,⟨⟨Z869,Z5362,Z869,Z869⟩,⟨(R Z1602 u96 96),(R Z6341 u80 80),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u117 Z2750 117),(R (R Z7557 u108 108) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z5440 u32 32) u96 96) u124 124),Z917,Z917⟩,⟨Z1762,Z6450,Z1762,Z1762⟩,⟨(R u117 Z2786 117),(R Z7764 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4428 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z5627 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u111 (R u104 Z2008 104) 111),(R Z6834 u108 108),(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,(R u57 Z2956 57)⟩,⟨⟨Z456,Z4937,Z456,Z456⟩,⟨Z1311,Z5784,Z1311,Z1311⟩,⟨Z2245,(R (R Z7078 u80 80) u110 110),Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u78 Z684 78),Z5111,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1459,Z6126,Z1459,Z1459⟩,⟨Z2649,(R Z7358 u110 110),Z2649,Z2649⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z5515 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z6533,Z1818,Z1818⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨Z251,(R (R Z4461 u32 32) u96 96),Z251,Z251⟩,⟨(R u87 Z1160 87),(R (R Z5649 u32 32) u96 96),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6910,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u57 Z3014 57)⟩,⟨⟨Z518,Z4970,Z518,Z518⟩,⟨Z1339,Z5858,Z1339,Z1339⟩,⟨Z2354,Z7156,Z2354,Z2354⟩,Z3380⟩,⟨⟨Z716,(R Z5145 u124 124),Z716,Z716⟩,⟨Z1499,Z6206,Z1499,Z1499⟩,⟨Z2704,(R Z7436 u80 80),Z2704,Z2704⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z6610 u108 108),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2920 57)⟩,⟨⟨Z329,Z4556,Z329,Z329⟩,⟨Z1182,Z5696,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6937 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z554 4),Z4996,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1372,Z5962,Z1372,Z1372⟩,⟨(R u111 Z2453 111),(R Z7195 u80 80),(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3469⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z5330,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1565,(R Z6302 u80 80),Z1565,Z1565⟩,⟨(R u53 Z2732 53),(R (R (R Z7479 u80 80) u108 108) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4138 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u40 40),Z6746,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),Z4680,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5742,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7001,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z619,(R Z5044 u124 124),Z619,Z619⟩,⟨Z1410,Z6038,Z1410,Z1410⟩,⟨Z2598,Z7263,Z2598,Z2598⟩,Z3503⟩,⟨⟨Z887,Z5386,Z887,Z887⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2754 53),(R Z7639 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z5453,Z941,Z941⟩,⟨Z1787,Z6462,Z1787,Z1787⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z206 65),(R (R Z4438 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1118,(R (R Z5631 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u111 Z2014 111),Z6884,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z466 u14 14),Z4948,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1317,(R Z5804 u124 124),Z1317,Z1317⟩,⟨(R Z2268 u48 48),Z7105,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3341⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5116 u32 32) u96 96),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1471,(R Z6150 u108 108),Z1471,Z1471⟩,⟨Z2665,(R Z7401 u80 80),Z2665,Z2665⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3840,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5519 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z6549 u108 108),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u64 Z2868 64)⟩,⟨⟨(R u78 Z263 78),(R (R Z4465 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1164 87),Z5658,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u57 Z2089 57),Z6920,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3038 121)⟩,⟨⟨Z529,(R (R Z4980 u32 32) u96 96),Z529,Z529⟩,⟨Z1346,Z5862,Z1346,Z1346⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7177,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3412⟩,⟨⟨Z742,Z5161,Z742,Z742⟩,⟨Z1509,Z6226,Z1509,Z1509⟩,⟨Z2715,(R Z7446 u80 80),Z2715,Z2715⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3881,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1018,(R (R Z5592 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u117 Z1905 117),(R Z6638 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z340 4),Z4586,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1208 u32 32),Z5701,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2136,(R (R Z6942 u80 80) u110 110),Z2136,Z2136⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z561 4),Z5002,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1379,Z5978,Z1379,Z1379⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7205,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3473⟩,⟨⟨(R u1 Z814 1),(R (R Z5343 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1590 87),(R Z6310 u80 80),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u117 Z2738 117),Z7501,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4264 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1087,(R (R Z5612 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1957,(R Z6782 u80 80),Z1957,Z1957⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z402 1),Z4690,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1274 121),Z5759,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R Z7018 u110 110),Z2189,Z2189⟩,(R u111 Z3256 111)⟩,⟨⟨(R u78 Z628 78),Z5073,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1420 u32 32),Z6054,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2608,(R Z7295 u80 80),Z2608,Z2608⟩,Z3530⟩,⟨⟨Z891,Z5407,Z891,Z891⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,⟨(R u53 Z2758 53),Z7695,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z948 87),(R Z5506 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1803,Z6486,Z1803,Z1803⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z213 65),(R (R Z4449 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,(R (R Z5641 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6899,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z479 78),Z4957,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1326,(R Z5815 u124 124),Z1326,Z1326⟩,⟨(R Z2318 u47 47),Z7116,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3355⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5121 u32 32) u96 96),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1476,(R Z6174 u80 80),Z1476,Z1476⟩,⟨Z2671,(R Z7421 u80 80),Z2671,Z2671⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3860,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z5532,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6561,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u104 Z2897 104)⟩,⟨⟨Z281,Z4480,Z281,Z281⟩,⟨(R u87 Z1174 87),Z5667,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u57 Z2100 57),Z6924,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3060⟩,⟨⟨Z540,(R (R Z4985 u32 32) u96 96),Z540,Z540⟩,⟨Z1358,(R Z5867 u124 124),Z1358,Z1358⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7181,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3420⟩,⟨⟨(R u111 Z747 111),(R Z5184 u124 124),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u78 Z1532 78),Z6253,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2722 53),(R (R Z7456 u80 80) u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),(R Z6682 u108 108),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z361 68),(R Z4609 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1218 87),(R Z5706 u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2154,(R Z6978 u110 110),Z2154,Z2154⟩,Z3158⟩,⟨⟨(R u68 Z574 68),Z5015,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1387,Z5994,Z1387,Z1387⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7239,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3488⟩,⟨⟨(R u65 Z845 65),(R (R Z5348 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u87 Z1594 87),(R Z6322 u80 80),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u117 Z2744 117),(R Z7518 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4314,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R (R Z5616 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z1975 u110 110),(R Z6791 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z424 65),Z4730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5766,Z1288,Z1288⟩,⟨(R Z2214 u47 47),Z7041,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u78 Z633 78),(R Z5085 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6070,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2620,(R Z7299 u80 80),Z2620,Z2620⟩,Z3550⟩,⟨⟨Z903,(R (R Z5431 u32 32) u96 96),Z903,Z903⟩,⟨Z1729,Z6394,Z1729,Z1729⟩,⟨(R u53 Z2762 53),(R Z7708 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R (R Z5437 u32 32) u96 96),Z914,Z914⟩,⟨Z1755,(R Z6430 u108 108),Z1755,Z1755⟩,⟨(R u117 Z2783 117),Z7746,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4421 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,(R (R Z5623 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u104 Z2004 104),Z6818,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u57 Z2953 57)⟩,⟨⟨Z436,Z4912,Z436,Z436⟩,⟨Z1302,(R Z5780 u124 124),Z1302,Z1302⟩,⟨(R u111 Z2234 111),(R Z7070 u80 80),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3317⟩,⟨⟨Z641,Z5101,Z641,Z641⟩,⟨Z1449,(R Z6110 u80 80),Z1449,Z1449⟩,⟨Z2639,(R Z7339 u110 110),Z2639,Z2639⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z961 87),(R (R Z5511 u32 32) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1815,(R Z6517 u110 110),Z1815,Z1815⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨Z228,(R (R (R Z4458 u32 32) u96 96) u124 124),Z228,Z228⟩,⟨(R u87 Z1156 87),(R (R Z5646 u32 32) u96 96),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6907,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u57 Z3011 57)⟩,⟨⟨Z514,Z4967,Z514,Z514⟩,⟨Z1336,Z5837,Z1336,Z1336⟩,⟨(R u111 Z2336 111),Z7126,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3375⟩,⟨⟨Z710,(R Z5135 u124 124),Z710,Z710⟩,⟨Z1496,Z6193,Z1496,Z1496⟩,⟨Z2693,(R Z7432 u80 80),Z2693,Z2693⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z5557,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z6588 u110 110),Z1871,Z1871⟩,(R u57 Z2917 57)⟩,⟨⟨(R u87 Z310 87),Z4511,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u87 Z1179 87),Z5685,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u121 Z2119 121),(R Z6934 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3071 64)⟩,⟨⟨Z546,(R (R Z4990 u32 32) u96 96),Z546,Z546⟩,⟨Z1366,Z5914,Z1366,Z1366⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7192 u80 80),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3430⟩,⟨⟨(R Z752 u80 80),Z5192,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u78 Z1546 78),Z6286,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2728 53),(R (R Z7469 u80 80) u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4072 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5604 u32 32) u96 96),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1929,(R Z6727 u110 110),Z1929,Z1929⟩,(R u121 Z2937 121)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4644,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u57 Z1239 57),(R Z5729 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2182,(R Z6988 u110 110),Z2182,Z2182⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z614,(R Z5033 u124 124),Z614,Z614⟩,⟨Z1394,Z6022,Z1394,Z1394⟩,⟨Z2581,Z7257,Z2581,Z2581⟩,Z3498⟩,⟨⟨Z875,Z5376,Z875,Z875⟩,⟨(R u1 Z1663 1),(R Z6342 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2751 117),(R Z7562 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R (R Z5441 u32 32) u96 96),Z932,Z932⟩,⟨Z1764,Z6453,Z1764,Z1764⟩,⟨(R u117 Z2787 117),(R (R Z7787 u108 108) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4430 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,(R (R Z5628 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u104 Z2009 104),Z6837,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z461 u14 14),(R (R Z4939 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1313,(R Z5786 u124 124),Z1313,Z1313⟩,⟨(R Z2264 u48 48),(R Z7080 u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3325⟩,⟨⟨(R u78 Z686 78),(R Z5112 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1464,Z6129,Z1464,Z1464⟩,⟨Z2660,(R Z7365 u108 108),Z2660,Z2660⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z5516 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z6537,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R Z253 u14 14),(R (R Z4462 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1161 87),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u104 Z2079 104),(R Z6912 u108 108),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u57 Z3015 57)⟩,⟨⟨Z523,Z4971,Z523,Z523⟩,⟨Z1340,Z5859,Z1340,Z1340⟩,⟨Z2356,(R Z7165 u108 108),Z2356,Z2356⟩,Z3382⟩,⟨⟨Z717,Z5147,Z717,Z717⟩,⟨Z1500,(R Z6214 u108 108),Z1500,Z1500⟩,⟨Z2705,(R (R Z7439 u80 80) u108 108),Z2705,Z2705⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5588 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z6614 u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2922 57)⟩,⟨⟨Z334,Z4568,Z334,Z334⟩,⟨Z1198,Z5698,Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R Z6938 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4999 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1373,Z5966,Z1373,Z1373⟩,⟨Z2507,(R (R Z7197 u80 80) u108 108),Z2507,Z2507⟩,Z3470⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5340 u32 32) u96 96),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1566,(R Z6305 u80 80),Z1566,Z1566⟩,⟨(R u53 Z2735 53),(R (R Z7481 u80 80) u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4140 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R (R Z5608 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R Z6749 u80 80),Z1949,Z1949⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z395 1),(R Z4682 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),(R Z5751 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u108 108),(R Z7004 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z620 u14 14),Z5045,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1415 u32 32),(R Z6042 u80 80),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2601,(R Z7267 u108 108),Z2601,Z2601⟩,Z3505⟩,⟨⟨Z888,Z5403,Z888,Z888⟩,⟨(R u65 Z1698 65),Z6361,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2755 53),(R (R Z7678 u108 108) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u23 23),(R Z5478 u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1788,Z6466,Z1788,Z1788⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z207 65),(R (R Z4440 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1119,(R (R Z5638 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u111 Z2018 111),Z6885,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z4953 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1320,(R Z5808 u124 124),Z1320,Z1320⟩,⟨Z2295,Z7111,Z2295,Z2295⟩,Z3351⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5117 u32 32) u96 96),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1472,(R Z6154 u110 110),Z1472,Z1472⟩,⟨Z2666,(R (R Z7406 u80 80) u108 108),Z2666,Z2666⟩,Z3587⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5520 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z6550 u108 108),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u78 Z268 78),(R (R Z4466 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1165 87),Z5661,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u57 Z2095 57),Z6921,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3039 121)⟩,⟨⟨Z531,(R (R Z4981 u32 32) u96 96),Z531,Z531⟩,⟨Z1347,Z5864,Z1347,Z1347⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7178,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3413⟩,⟨⟨Z743,(R Z5162 u124 124),Z743,Z743⟩,⟨Z1518,(R Z6234 u80 80),Z1518,Z1518⟩,⟨(R Z2716 u124 124),(R (R Z7448 u80 80) u108 108),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3882,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1023,(R (R Z5594 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6646,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z345 4),Z4600,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1209 87),(R Z5702 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2147,(R Z6944 u80 80),Z2147,Z2147⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z563 4),(R Z5009 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1381,Z5982,Z1381,Z1381⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7229,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3475⟩,⟨⟨Z833,(R (R Z5344 u32 32) u96 96),Z833,Z833⟩,⟨Z1591,(R Z6313 u80 80),Z1591,Z1591⟩,⟨(R u117 Z2740 117),(R Z7508 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4294,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R (R Z5613 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u104 Z1962 104),(R Z6786 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z405 1),Z4696,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),Z5763,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R (R Z7027 u108 108) u110 110),Z2198,Z2198⟩,(R u111 Z3257 111)⟩,⟨⟨(R u78 Z629 78),Z5074,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1422,Z6058,Z1422,Z1422⟩,⟨Z2609,(R Z7296 u80 80),Z2609,Z2609⟩,Z3531⟩,⟨⟨Z892,(R Z5409 u124 124),Z892,Z892⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,⟨(R u53 Z2759 53),(R Z7700 u108 108),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z5507 u124 124),Z952,Z952⟩,⟨Z1805,Z6493,Z1805,Z1805⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z214 65),(R (R Z4452 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R (R Z5642 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6901,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z485 78),Z4958,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1328,Z5823,Z1328,Z1328⟩,⟨(R Z2319 u47 47),Z7119,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3357⟩,⟨⟨Z705,(R (R Z5123 u32 32) u96 96),Z705,Z705⟩,⟨Z1478,Z6178,Z1478,Z1478⟩,⟨Z2677,(R Z7423 u80 80),Z2677,Z2677⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z5542,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6562,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2898⟩,⟨⟨Z290,Z4496,Z290,Z290⟩,⟨(R u87 Z1175 87),(R Z5669 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u57 Z2102 57),Z6925,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3061⟩,⟨⟨Z541,(R (R Z4986 u32 32) u96 96),Z541,Z541⟩,⟨Z1359,Z5868,Z1359,Z1359⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7184 u110 110),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3422⟩,⟨⟨Z748,Z5186,Z748,Z748⟩,⟨(R u78 Z1534 78),Z6262,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2724 53),(R (R Z7457 u80 80) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5598 u32 32) u96 96),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1914 117),(R Z6694 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z366 68),(R Z4612 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1221,Z5707,Z1221,Z1221⟩,⟨Z2157,Z6980,Z2157,Z2157⟩,(R u64 Z3170 64)⟩,⟨⟨(R u68 Z580 68),Z5016,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1389,Z5998,Z1389,Z1389⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7243 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u87 Z1596 87),(R (R Z6330 u80 80) u108 108),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u117 Z2745 117),Z7522,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4318 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1099,(R (R Z5617 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1977,Z6794,Z1977,Z1977⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z427 65),Z4906,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1294,Z5774,Z1294,Z1294⟩,⟨(R Z2215 u47 47),(R Z7048 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u78 Z634 78),Z5088,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1444 u124 124),Z6074,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2622,(R Z7300 u80 80),Z2622,Z2622⟩,Z3563⟩,⟨⟨Z905,(R (R Z5432 u32 32) u96 96),Z905,Z905⟩,⟨Z1734,Z6402,Z1734,Z1734⟩,⟨(R u53 Z2763 53),Z7710,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,(R (R Z5438 u32 32) u96 96),Z915,Z915⟩,⟨Z1760,(R Z6434 u110 110),Z1760,Z1760⟩,⟨(R u117 Z2784 117),(R (R Z7759 u108 108) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z175,(R (R Z4422 u32 32) u96 96),Z175,Z175⟩,⟨Z1110,(R (R Z5624 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u111 (R u104 Z2005 104) 111),(R Z6825 u110 110),(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,(R u57 Z2954 57)⟩,⟨⟨Z440,Z4917,Z440,Z440⟩,⟨Z1305,Z5781,Z1305,Z1305⟩,⟨Z2235,(R Z7074 u80 80),Z2235,Z2235⟩,Z3319⟩,⟨⟨Z651,(R (R Z5102 u32 32) u96 96),Z651,Z651⟩,⟨Z1450,Z6114,Z1450,Z1450⟩,⟨Z2645,Z7343,Z2645,Z2645⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R (R Z5512 u32 32) u96 96),Z967,Z967⟩,⟨Z1816,(R Z6518 u110 110),Z1816,Z1816⟩,(R u117 Z2843 117)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1157 87),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u104 Z2072 104),Z6908,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z3012 57)⟩,⟨⟨Z515,Z4968,Z515,Z515⟩,⟨Z1337,(R Z5854 u124 124),Z1337,Z1337⟩,⟨(R Z2346 u110 110),(R Z7140 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3376⟩,⟨⟨Z711,Z5137,Z711,Z711⟩,⟨Z1497,Z6197,Z1497,Z1497⟩,⟨Z2698,(R Z7434 u80 80),Z2698,Z2698⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z5564,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z6594,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2918 57)⟩,⟨⟨Z322,(R Z4544 u124 124),Z322,Z322⟩,⟨(R u87 Z1180 87),Z5686,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u121 Z2121 121),(R Z6935 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3072⟩,⟨⟨(R u4 Z548 4),Z4992,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,Z5923,Z1367,Z1367⟩,⟨(R u111 Z2439 111),(R Z7193 u80 80),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3441⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5314 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1548 u96 96),(R Z6294 u80 80),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2729 53),(R (R Z7470 u80 80) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4112 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1942,(R Z6733 u80 80),Z1942,Z1942⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,Z4674,Z387,Z387⟩,⟨(R u57 Z1242 57),Z5730,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6996 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,(R Z3206 u128 128)⟩,⟨⟨Z615,Z5034,Z615,Z615⟩,⟨Z1397,Z6030,Z1397,Z1397⟩,⟨Z2582,(R Z7260 u108 108),Z2582,Z2582⟩,Z3500⟩,⟨⟨Z882,(R Z5379 u124 124),Z882,Z882⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2752 117),(R Z7574 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u23 23),(R (R Z5442 u32 32) u96 96),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1765,Z6454,Z1765,Z1765⟩,⟨(R u117 Z2788 117),(R (R Z7808 u108 108) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4432 u32 32) u96 96),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1116,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1116,Z1116⟩,⟨(R u104 Z2010 104),Z6846,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z462 u14 14),Z4940,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1315,Z5802,Z1315,Z1315⟩,⟨Z2266,Z7087,Z2266,Z2266⟩,Z3331⟩,⟨⟨(R u78 Z695 78),Z5114,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1469,Z6130,Z1469,Z1469⟩,⟨Z2661,(R Z7366 u110 110),Z2661,Z2661⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5517 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),Z6538,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R Z254 u14 14),(R (R Z4463 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1162 87),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2083,(R Z6913 u110 110),Z2083,Z2083⟩,(R u121 Z3036 121)⟩,⟨⟨Z525,Z4977,Z525,Z525⟩,⟨Z1341,(R Z5860 u124 124),Z1341,Z1341⟩,⟨Z2365,(R Z7173 u80 80),Z2365,Z2365⟩,Z3384⟩,⟨⟨Z719,Z5148,Z719,Z719⟩,⟨Z1505,(R Z6217 u110 110),Z1505,Z1505⟩,⟨(R Z2713 u124 124),(R (R Z7440 u80 80) u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z6622,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z335 4),Z4572,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5699 u124 124),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2128 121),(R Z6939 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z557 4),Z5000,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1375,(R Z5970 u80 80),Z1375,Z1375⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7198 u80 80) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3471⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z5341 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1569,(R Z6306 u80 80),Z1569,Z1569⟩,⟨(R u53 Z2736 53),(R (R Z7484 u80 80) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4178 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1076,(R (R Z5609 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u104 Z1951 104),(R Z6759 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z396 1),(R Z4684 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z5752,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2187 u110 110),(R Z7005 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3211⟩,⟨⟨(R u78 Z626 78),(R Z5048 u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1418,Z6046,Z1418,Z1418⟩,⟨Z2602,(R Z7274 u110 110),Z2602,Z2602⟩,Z3506⟩,⟨⟨Z889,Z5404,Z889,Z889⟩,⟨(R u65 Z1700 65),Z6362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2756 53),(R Z7692 u108 108),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z943 u23 23),Z5479,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1789,(R Z6474 u108 108),Z1789,Z1789⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z208 65),(R (R Z4446 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,(R (R Z5639 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u111 Z2021 111),(R Z6886 u80 80),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u78 Z473 78),Z4954,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1322,(R Z5811 u124 124),Z1322,Z1322⟩,⟨Z2302,(R Z7113 u108 108),Z2302,Z2302⟩,Z3352⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5118 u32 32) u96 96),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1473,Z6162,Z1473,Z1473⟩,⟨Z2667,(R Z7409 u80 80),Z2667,Z2667⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z5530,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R Z6553 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u104 Z2891 104)⟩,⟨⟨(R u78 Z274 78),(R (R Z4467 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1169 87),Z5662,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2097 57),Z6922,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3040 121)⟩,⟨⟨Z535,(R (R Z4982 u32 32) u96 96),Z535,Z535⟩,⟨Z1348,Z5865,Z1348,Z1348⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7179,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3417⟩,⟨⟨(R u111 Z744 111),Z5168,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R Z1523 u14 14) u32 32),Z6238,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R Z2717 u124 124),(R (R Z7449 u80 80) u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3883,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R (R Z6674 u108 108) u110 110),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z346 4),Z4604,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1212 87),Z5704,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2149,Z6949,Z2149,Z2149⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z564 4),Z5012,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1384,Z5989,Z1384,Z1384⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7234 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3477⟩,⟨⟨(R u65 Z840 65),(R (R Z5346 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,(R Z6314 u80 80),Z1592,Z1592⟩,⟨(R u117 Z2741 117),Z7512,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4302 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1090,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1090,Z1090⟩,⟨(R u104 Z1963 104),(R (R Z6788 u80 80) u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2946⟩,⟨⟨(R u65 Z415 65),(R Z4700 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5764,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),Z7037,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z631 78),(R (R Z5075 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1423,Z6061,Z1423,Z1423⟩,⟨Z2610,(R Z7297 u80 80),Z2610,Z2610⟩,Z3547⟩,⟨⟨Z895,(R Z5412 u124 124),Z895,Z895⟩,⟨Z1720,(R Z6382 u108 108),Z1720,Z1720⟩,⟨(R u53 Z2760 53),Z7703,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z954 87),Z5508,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1808,Z6494,Z1808,Z1808⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4454 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,(R (R Z5643 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6902 u80 80),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u57 Z3002 57)⟩,⟨⟨Z490,Z4961,Z490,Z490⟩,⟨Z1330,(R Z5829 u124 124),Z1330,Z1330⟩,⟨Z2320,Z7120,Z2320,Z2320⟩,Z3359⟩,⟨⟨Z706,(R (R (R Z5124 u32 32) u96 96) u124 124),Z706,Z706⟩,⟨Z1479,Z6182,Z1479,Z1479⟩,⟨Z2680,(R Z7427 u80 80),Z2680,Z2680⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3866,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z5543,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6570,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u104 Z2901 104)⟩,⟨⟨(R Z302 u23 23),(R Z4504 u124 124),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u87 Z1176 87),Z5671,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2112 121),(R Z6927 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3064 64)⟩,⟨⟨Z543,(R (R Z4987 u32 32) u96 96),Z543,Z543⟩,⟨Z1363,(R Z5869 u124 124),Z1363,Z1363⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7188 u80 80),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3424⟩,⟨⟨(R u111 Z749 111),Z5189,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u78 Z1536 78),Z6266,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2725 53),(R Z7459 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3888,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R Z6716 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4616,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1224,Z5709,Z1224,Z1224⟩,⟨Z2159,Z6982,Z2159,Z2159⟩,(R u64 Z3171 64)⟩,⟨⟨(R u68 Z586 68),Z5019,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1390,Z6002,Z1390,Z1390⟩,⟨Z2560,(R Z7244 u110 110),Z2560,Z2560⟩,Z3491⟩,⟨⟨Z859,(R (R Z5350 u32 32) u96 96),Z859,Z859⟩,⟨(R u87 Z1597 87),(R (R Z6334 u80 80) u110 110),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u117 Z2747 117),Z7524,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4320 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1101,(R (R Z5619 u32 32) u96 96),Z1101,Z1101⟩,⟨(R (R Z1998 u40 40) u47 47),Z6795,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4908 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,Z5775,Z1296,Z1296⟩,⟨(R u111 Z2228 111),Z7051,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u78 Z635 78),(R (R Z5089 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6082 u108 108),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2623,(R (R Z7302 u80 80) u108 108),Z2623,Z2623⟩,Z3564⟩,⟨⟨Z908,(R (R Z5433 u32 32) u96 96),Z908,Z908⟩,⟨Z1736,Z6409,Z1736,Z1736⟩,⟨(R u117 Z2780 117),Z7716,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z916,(R (R Z5439 u32 32) u96 96),Z916,Z916⟩,⟨Z1761,Z6442,Z1761,Z1761⟩,⟨(R u117 Z2785 117),(R Z7761 u108 108),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4424 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,(R (R Z5626 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z2007 104),Z6831,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u57 Z2955 57)⟩,⟨⟨Z450,(R Z4918 u124 124),Z450,Z450⟩,⟨Z1310,(R Z5783 u124 124),Z1310,Z1310⟩,⟨(R Z2239 u108 108),(R (R Z7077 u80 80) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3321⟩,⟨⟨(R u78 Z683 78),Z5105,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1452,Z6125,Z1452,Z1452⟩,⟨Z2648,Z7344,Z2648,Z2648⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R Z5513 u32 32) u96 96),Z970,Z970⟩,⟨Z1817,Z6526,Z1817,Z1817⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1158 87),(R (R Z5648 u32 32) u96 96),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6909,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u57 Z3013 57)⟩,⟨⟨Z517,Z4969,Z517,Z517⟩,⟨Z1338,Z5855,Z1338,Z1338⟩,⟨Z2353,Z7143,Z2353,Z2353⟩,Z3378⟩,⟨⟨Z713,Z5139,Z713,Z713⟩,⟨Z1498,Z6202,Z1498,Z1498⟩,⟨Z2699,(R Z7435 u80 80),Z2699,Z2699⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5584 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6602,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u87 Z327 87),Z4548,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u87 Z1181 87),Z5693,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u121 Z2123 121),(R Z6936 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3076⟩,⟨⟨(R u4 Z551 4),Z4994,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1370,Z5954,Z1370,Z1370⟩,⟨(R u111 Z2447 111),(R Z7194 u80 80),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3446⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5327 u32 32) u96 96),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1553,(R Z6298 u80 80),Z1553,Z1553⟩,⟨(R u53 Z2731 53),(R Z7472 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4116,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5606 u32 32) u96 96),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1945 u40 40),Z6736,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4676,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5740 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z6997 u110 110),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨Z1398,Z6034,Z1398,Z1398⟩,⟨Z2585,(R Z7261 u110 110),Z2585,Z2585⟩,Z3501⟩,⟨⟨Z885,Z5381,Z885,Z885⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2753,Z7635,Z2753,Z2753⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3791,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),(R Z5451 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1782,Z6458,Z1782,Z1782⟩,⟨(R u117 Z2789 117),(R (R Z7844 u108 108) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4436 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1117,(R (R Z5630 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u111 (R u104 Z2012 104) 111),(R (R Z6874 u108 108) u110 110),(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,(R u121 Z2979 121)⟩,⟨⟨Z464,Z4942,Z464,Z464⟩,⟨Z1316,Z5803,Z1316,Z1316⟩,⟨(R Z2267 u48 48),Z7093,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3337⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5115 u32 32) u96 96),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1470,Z6138,Z1470,Z1470⟩,⟨Z2662,(R Z7399 u80 80),Z2662,Z2662⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3839,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2859⟩,⟨⟨(R u78 Z262 78),(R (R Z4464 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1163 87),(R (R Z5652 u32 32) u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u57 Z2086 57),(R Z6917 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3037 121)⟩,⟨⟨Z526,(R (R Z4979 u32 32) u96 96),Z526,Z526⟩,⟨Z1344,(R Z5861 u124 124),Z1344,Z1344⟩,⟨(R (R Z2374 u14 14) u48 48),Z7176,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3385⟩,⟨⟨Z722,(R Z5154 u124 124),Z722,Z722⟩,⟨Z1507,(R Z6218 u110 110),Z1507,Z1507⟩,⟨(R Z2714 u124 124),(R Z7442 u80 80),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z6634 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z339 4),(R Z4580 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5700,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2131,(R (R Z6941 u80 80) u108 108),Z2131,Z2131⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z560 4),Z5001,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1377,Z5974,Z1377,Z1377⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7200 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5342 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1572,(R Z6309 u80 80),Z1572,Z1572⟩,⟨(R u117 Z2737 117),Z7491,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4262 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1084,(R (R Z5611 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u104 Z1954 104),(R Z6779 u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5753,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7011 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u78 Z627 78),(R Z5054 u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1419 u32 32),Z6050,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2607,(R (R Z7283 u108 108) u110 110),Z2607,Z2607⟩,Z3527⟩,⟨⟨Z890,(R Z5405 u124 124),Z890,Z890⟩,⟨(R u65 Z1703 65),Z6364,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2757 53),(R Z7693 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z5505,Z945,Z945⟩,⟨Z1790,(R Z6478 u110 110),Z1790,Z1790⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z4448 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1123,Z1123⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6889,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u78 Z478 78),Z4955,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1325,(R Z5814 u124 124),Z1325,Z1325⟩,⟨(R Z2316 u47 47),(R Z7114 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3353⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5119 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1474,Z6170,Z1474,Z1474⟩,⟨Z2668,(R (R Z7418 u80 80) u108 108),Z2668,Z2668⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3859,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z5531,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z6556 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u104 Z2895 104)⟩,⟨⟨Z277,(R (R Z4468 u32 32) u96 96),Z277,Z277⟩,⟨(R u87 Z1172 87),Z5666,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u57 Z2099 57),Z6923,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3041 121)⟩,⟨⟨Z538,(R (R Z4983 u32 32) u96 96),Z538,Z538⟩,⟨Z1349,(R Z5866 u124 124),Z1349,Z1349⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7180,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3418⟩,⟨⟨(R u111 Z746 111),(R Z5169 u124 124),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1531,Z6246,Z1531,Z1531⟩,⟨(R Z2718 u124 124),(R Z7453 u80 80),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3884,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1033 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1911 117),(R Z6681 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z351 4),Z4608,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1215 87),(R Z5705 u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2151,(R Z6977 u108 108),Z2151,Z2151⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z566 4),Z5013,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1385,Z5990,Z1385,Z1385⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7238,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3481⟩,⟨⟨(R u65 Z843 65),(R (R Z5347 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u87 Z1593 87),(R Z6318 u80 80),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u117 Z2742 117),Z7514,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4310,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1093,(R (R Z5615 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1969,(R (R Z6789 u80 80) u110 110),Z1969,Z1969⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5765 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u47 47),(R Z7038 u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u78 Z632 78),Z5078,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6066,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2611,(R Z7298 u80 80),Z2611,Z2611⟩,Z3548⟩,⟨⟨Z901,(R (R Z5418 u32 32) u96 96),Z901,Z901⟩,⟨Z1726,(R Z6386 u110 110),Z1726,Z1726⟩,⟨(R u53 Z2761 53),(R Z7707 u108 108),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z956 87),(R (R Z5509 u32 32) u96 96),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1813,Z6502,Z1813,Z1813⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z4456 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6905,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R u57 Z3003 57)⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨Z1331,Z5834,Z1331,Z1331⟩,⟨(R Z2321 u47 47),(R Z7123 u108 108),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3372⟩,⟨⟨Z707,(R (R Z5125 u32 32) u96 96),Z707,Z707⟩,⟨Z1487,Z6186,Z1487,Z1487⟩,⟨Z2690,(R (R Z7429 u80 80) u108 108),Z2690,Z2690⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u68 Z1002 68),Z5545,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z6574,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u104 Z2904 104)⟩,⟨⟨Z303,Z4509,Z303,Z303⟩,⟨(R u87 Z1177 87),Z5675,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2115 121),(R Z6928 u110 110),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3069 64)⟩,⟨⟨Z544,(R (R (R Z4988 u32 32) u96 96) u124 124),Z544,Z544⟩,⟨Z1364,Z5871,Z1364,Z1364⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7190 u80 80),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3425⟩,⟨⟨(R u111 Z750 111),(R Z5190 u124 124),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u78 Z1543 78),(R Z6278 u110 110),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2726 53),(R (R Z7463 u80 80) u108 108),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3891,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1919,Z6719,Z1919,Z1919⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z372 68),(R Z4638 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1234 u96 96),Z5715,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2161,Z6983,Z2161,Z2161⟩,(R u64 Z3174 64)⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5023,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1391,(R Z6010 u108 108),Z1391,Z1391⟩,⟨Z2573,(R Z7252 u108 108),Z2573,Z2573⟩,Z3493⟩,⟨⟨Z864,(R (R Z5351 u32 32) u96 96),Z864,Z864⟩,⟨(R u87 Z1599 87),(R (R Z6336 u80 80) u110 110),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u117 Z2748 117),(R Z7526 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4372 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1103,(R (R Z5621 u32 32) u96 96),Z1103,Z1103⟩,⟨(R (R Z2001 u40 40) u47 47),Z6796,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z430 65),Z4909,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1299,(R Z5776 u124 124),Z1299,Z1299⟩,⟨Z2230,(R Z7053 u80 80),Z2230,Z2230⟩,(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩,⟨⟨Z637,Z5094,Z637,Z637⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6086 u110 110),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2634,(R (R Z7303 u80 80) u110 110),Z2634,Z2634⟩,Z3566⟩,⟨⟨Z911,(R (R Z5434 u32 32) u96 96),Z911,Z911⟩,⟨Z1744,Z6418,Z1744,Z1744⟩,⟨(R u117 Z2781 117),(R (R Z7723 u108 108) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25191 ok25191)
