import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s22665 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 94566456131628) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 126450683002958) (lf 1450033) (lf 1450033)) (node (lf 1859747) (lf 8117396132835138928654) (lf 1859747) (lf 1859747)) (lf 3391789)) (node (node (lf 1187857) (lf 95663954706478) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 1080989263351119972) (lf 105015911211163) (lf 105015911211163)) (node (lf 1958059) (lf 1153006177068728342) (lf 1958059) (lf 1958059)) (lf 3211625)) (node (node (lf 1269899) (lf 126450683002932) (lf 1269899) (lf 1269899)) (node (lf 14564335817) (lf 1022438072430329888) (lf 14564335817) (lf 14564335817)) (node (lf 974965) (lf 7231916400593078714404) (lf 974965) (lf 974965)) (lf 95666437734446)) (node (node (lf 2751782949) (lf 918836584336949306) (lf 2751782949) (lf 2751782949)) (node (lf 48933972254741) (lf 1044959921273897028) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854496202495295672) (lf 8560280156475442823248) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1080976069681348684))) (node (node (node (lf 303109) (lf 94564443127852) (lf 303109) (lf 303109)) (node (lf 797232803100295312) (lf 125351037157460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 108203214782563297027211302) (lf 6789122476433113088020) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359035)) (node (node (lf 1543675923) (lf 95665968119854) (lf 1543675923) (lf 1543675923)) (node (lf 8523341879) (lf 1022435872064864268) (lf 8523341879) (lf 8523341879)) (node (lf 16175177957) (lf 8117360110635189665818) (lf 16175177957) (lf 16175177957)) (lf 3473779)) (node (node (lf 12819112091) (lf 136347898544180) (lf 12819112091) (lf 12819112091)) (node (lf 42336231399437) (lf 124807187578918) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 7674674293757002055728) (lf 1859795) (lf 1859795)) (lf 8926167092)) (node (node (lf 12416589993) (lf 1116994970223018042) (lf 12416589993) (lf 12416589993)) (node (lf 66526426882133) (lf 6789068428839538032652) (lf 66526426882133) (lf 66526426882133)) (lf 1153060609204256988) (lf 126452763508820))) (node (node (node (lf 1187975) (lf 1116987274044571692) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 131949851967572) (lf 29140480991253) (lf 29140480991253)) (node (lf 62129454227529) (lf 6789194534027151147028) (lf 62129454227529) (lf 62129454227529)) (lf 3457357)) (node (node (lf 83572884127876) (lf 102260219002932) (lf 83572884127876) (lf 83572884127876)) (node (lf 13356277955) (lf 1022424877485293588) (lf 13356277955) (lf 13356277955)) (node (lf 8523735143) (lf 1153011675298037792) (lf 8523735143) (lf 8523735143)) (lf 3473789)) (node (node (lf 270353) (lf 1135019264605519926) (lf 270353) (lf 270353)) (node (lf 8707854107422429315212) (lf 140752723509296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712114405) (lf 140750106329144) (lf 16712114405) (lf 16712114405)) (lf 102263507337270)) (node (node (lf 1417261) (lf 1116994970625966138) (lf 1417261) (lf 1417261)) (node (lf 1810587) (lf 7010483400919983849484) (lf 1810587) (lf 1810587)) (lf 3416479) (lf 126450683084807))) (node (node (node (lf 9597722763) (lf 1116988373153005614) (lf 9597722763) (lf 9597722763)) (node (lf 8120639541) (lf 138546921832534) (lf 8120639541) (lf 8120639541)) (node (lf 909421) (lf 140750106034196) (lf 909421) (lf 909421)) (lf 3318163)) (node (node (lf 10805780631) (lf 5637783604) (lf 10805780631) (lf 10805780631)) (node (lf 126457193447558) (lf 1022418280818081818) (lf 126457193447558) (lf 126457193447558)) (node (lf 13577312604388730732592) (lf 7674701306558673305632) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 94566926155820)) (node (node (lf 8412490009117514285188) (lf 138546787303478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132505178579089) (lf 124807321976894) (lf 132505178579089) (lf 132505178579089)) (node (lf 13872496543863466164312) (lf 972891881338503248) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 8456159239)) (node (node (lf 8707709976289488437388) (lf 1080976068271849548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16913244364) (lf 972880883000999948) (lf 16913244364) (lf 16913244364)) (lf 3211543) (lf 1117019160351539302)))) (node (node (node (node (lf 1138821) (lf 1026915279751790636) (lf 1138821) (lf 1138821)) (node (lf 3288719377) (lf 125351037239374) (lf 3288719377) (lf 3288719377)) (node (lf 107598678076773038304280644) (lf 6789077440436839301140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408175)) (node (node (lf 3288473613) (lf 95663954755630) (lf 3288473613) (lf 3288473613)) (node (lf 846779546229620890) (lf 1117019159881777254) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1071986468854513834) (lf 8117396137233185439766) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3391851)) (node (node (lf 2214813717) (lf 8456421428) (lf 2214813717) (lf 2214813717)) (node (lf 5302231115) (lf 1022413883442593828) (lf 5302231115) (lf 5302231115)) (node (lf 974931) (lf 7231952429390097743908) (lf 974931) (lf 974931)) (lf 1026916381478387758)) (node (node (lf 3825541157) (lf 918836587021303866) (lf 3825541157) (lf 3825541157)) (node (lf 102762089264516544363790356) (lf 1022438075651555408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701) (lf 9060483150))) (node (node (node (lf 1351813) (lf 94564443144236) (lf 1351813) (lf 1351813)) (node (lf 1080961229026295952) (lf 8456421460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076843046387410583718) (lf 7305631310497920057364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491)) (node (node (lf 10403094675) (lf 1116988373556199470) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705583) (lf 1022418280012775438) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980484325) (lf 7969822186842263846938) (lf 16980484325) (lf 16980484325)) (lf 3408249)) (node (node (lf 12819112079) (lf 102260219002934) (lf 12819112079) (lf 12819112079)) (node (lf 100344827939109294114947140) (lf 1022438072832983078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 882808892869345328) (lf 2007157) (lf 2007157)) (lf 9060401204)) (node (node (lf 3154485291) (lf 1035930175722405946) (lf 3154485291) (lf 3154485291)) (node (lf 66526963769429) (lf 8117234002149041668108) (lf 66526963769429) (lf 66526963769429)) (lf 1720444884832141422) (lf 138547525812308))) (node (node (node (lf 1187973) (lf 95662746533934) (lf 1187973) (lf 1187973)) (node (lf 11363716796102272647188) (lf 126450683084886) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 132506789404901) (lf 1153018271562596372) (lf 132506789404901) (lf 132506789404901)) (lf 3490127)) (node (node (lf 10256632912558071889926) (lf 1135009369000722484) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1613893) (lf 1044959918052671508) (lf 1613893) (lf 1613893)) (node (lf 8523735087) (lf 7674638256163890004000) (lf 8523735087) (lf 8523735087)) (lf 3383707)) (node (node (lf 2617548835) (lf 6443089974) (lf 2617548835) (lf 2617548835)) (node (lf 12322920481182758551566) (lf 1022424879901212728) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121147495) (lf 1153025970560024632) (lf 8121147495) (lf 8121147495)) (lf 8926117942)) (node (node (lf 11068532857727317475340) (lf 1026932871938031692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1810525) (lf 6493992581253686394892) (lf 1810525) (lf 1810525)) (lf 3383707) (lf 131948912312327))) (node (node (node (lf 10403045515) (lf 837765193974366254) (lf 10403045515) (lf 10403045515)) (node (lf 16644513944) (lf 125352782102624) (lf 16644513944) (lf 16644513944)) (node (lf 892971) (lf 8117423157731438084116) (lf 892971) (lf 892971)) (lf 3473761)) (node (node (lf 12416393365) (lf 136347495546932) (lf 12416393365) (lf 12416393365)) (node (lf 5436416069) (lf 1022438072027676698) (lf 5436416069) (lf 5436416069)) (node (lf 132507191877809) (lf 8117450185926272122912) (lf 132507191877809) (lf 132507191877809)) (lf 1026915281966759980)) (node (node (lf 56628003282983) (lf 136347495694390) (lf 56628003282983) (lf 56628003282983)) (node (lf 131955422724240) (lf 124809066807384) (lf 131955422724240) (lf 131955422724240)) (node (lf 136905775456473) (lf 1153029269497610302) (lf 136905775456473) (lf 136905775456473)) (lf 102263507648570)) (node (node (lf 91277957943850287122169894) (lf 1135019264605683788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287299617) (lf 1153025967607234572) (lf 53332287299617) (lf 53332287299617)) (lf 3195163) (lf 1135039056419192944)))) (node (node (node (node (lf 1204359) (lf 837764097147093036) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 138546787385422) (lf 7583703081) (lf 7583703081)) (node (lf 9003074085041039229124) (lf 6789095454835348815892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424565)) (node (node (lf 9731956877) (lf 95663954772014) (lf 9731956877) (lf 9731956877)) (node (lf 16912982202) (lf 124809066274904) (lf 16912982202) (lf 16912982202)) (node (lf 7584194637) (lf 6493974574551758274586) (lf 7584194637) (lf 7584194637)) (lf 3408241)) (node (node (lf 6241345557) (lf 136347495694388) (lf 6241345557) (lf 6241345557)) (node (lf 5302214667) (lf 1022424878559035428) (lf 5302214667) (lf 5302214667)) (node (lf 111830139851395718072385586) (lf 1153025969217847332) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1135002772535476270)) (node (node (lf 7046897705) (lf 1035930175722340410) (lf 7046897705) (lf 7046897705)) (node (lf 102762974726248130400518164) (lf 1044959922616074328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1711436586065690716) (lf 138547391594574))) (node (node (node (lf 319495) (lf 1035922479141093420) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 136347495694420) (lf 3959857203) (lf 3959857203)) (node (lf 66527500755045) (lf 6493992585651732906004) (lf 66527500755045) (lf 66527500755045)) (lf 3408193)) (node (node (lf 12013723795) (lf 5637586996) (lf 12013723795) (lf 12013723795)) (node (lf 4228325425) (lf 1022405086275698708) (lf 4228325425) (lf 4228325425)) (node (lf 16980484269) (lf 140750106083354) (lf 16980484269) (lf 16980484269)) (lf 3506553)) (node (node (lf 1269903) (lf 1135009369000722486) (lf 1269903) (lf 1269903)) (node (lf 121510062301387) (lf 103365904982064) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121131061) (lf 1153025970023153712) (lf 8121131061) (lf 8121131061)) (lf 126452763508788)) (node (node (lf 11611234467) (lf 1035930175722487866) (lf 11611234467) (lf 11611234467)) (node (lf 103972048137830297584074776) (lf 6789095450437302304780) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902529086) (lf 8926511190))) (node (node (node (lf 1253521) (lf 1116988373152989230) (lf 1253521) (lf 1253521)) (node (lf 93696104730989123407855654) (lf 8456503382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136905372803301) (lf 7969822183543728963604) (lf 136905372803301) (lf 136905372803301)) (lf 3473749)) (node (node (lf 1677910037) (lf 112155958018100) (lf 1677910037) (lf 1677910037)) (node (lf 1026930679425286276) (lf 1022424877619511318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911023) (lf 7674674284960909033504) (lf 16040911023) (lf 16040911023)) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 131948912214070) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843434573) (lf 1022435875017654328) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 1153029269094957112) (lf 8523800663) (lf 8523800663)) (lf 9060483126)) (node (node (lf 97318390243469) (lf 112155958083660) (lf 97318390243469) (lf 97318390243469)) (node (lf 68725987057741) (lf 7674638245168773726220) (lf 68725987057741) (lf 68725987057741)) (lf 3260681) (lf 1035953267547095140))) (node (node (node (lf 112711552835723) (lf 918829986730311726) (lf 112711552835723) (lf 112711552835723)) (node (lf 1531963) (lf 126452293746784) (lf 1531963) (lf 1531963)) (node (lf 614443) (lf 1153029266679037972) (lf 614443) (lf 614443)) (lf 3375461)) (node (node (lf 14564139161) (lf 6443139124) (lf 14564139161) (lf 14564139161)) (node (lf 7047159881) (lf 1022408385615937568) (lf 7047159881) (lf 7047159881)) (node (lf 132506789224625) (lf 1153040262600785952) (lf 132506789224625) (lf 132506789224625)) (lf 1135001673023848492)) (node (node (lf 88858040197222780681601030) (lf 126452293746742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 1022424880303865918) (lf 1728707) (lf 1728707)) (node (lf 141303956185273) (lf 1153049060707205182) (lf 141303956185273) (lf 141303956185273)) (lf 1080966174076698682)) (node (node (lf 131404458762415) (lf 1117004866230616140) (lf 131404458762415) (lf 131404458762415)) (node (lf 1585320401054597152) (lf 5903624714399380570126) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195173) (lf 783720896652492844)))) (node (node (node (node (lf 1597603) (lf 9150503889449974857772) (lf 1597603) (lf 1597603)) (node (lf 97318524526737) (lf 1117024657037197390) (lf 97318524526737) (lf 97318524526737)) (node (lf 9003074083391570215076) (lf 8117261028144852451348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183)) (node (node (lf 14026940557) (lf 1035923578652721198) (lf 14026940557) (lf 14026940557)) (node (lf 4228341815) (lf 1022408384273760268) (lf 4228341815) (lf 4228341815)) (node (lf 7315693613) (lf 8117288053041151606810) (lf 7315693613) (lf 7315693613)) (lf 3539313)) (node (node (lf 6241394701) (lf 125352782102580) (lf 6241394701) (lf 6241394701)) (node (lf 1663171) (lf 1044959919126413348) (lf 1663171) (lf 1663171)) (node (lf 2007219) (lf 8560118003799113007142) (lf 2007219) (lf 2007219)) (lf 102263507337268)) (node (node (lf 15637749927) (lf 102260353433658) (lf 15637749927) (lf 15637749927)) (node (lf 12618104419557713788950) (lf 140753059471464) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304224653501) (lf 8926265428))) (node (node (node (lf 1368199) (lf 94566456492076) (lf 1368199) (lf 1368199)) (node (lf 3959840787) (lf 125352782102612) (lf 3959840787) (lf 3959840787)) (node (lf 62129454243913) (lf 8117306064141126238228) (lf 62129454243913) (lf 62129454243913)) (lf 3522881)) (node (node (lf 3556941843) (lf 136347495350324) (lf 3556941843) (lf 3556941843)) (node (lf 175926021652528) (lf 1022418280415428628) (lf 175926021652528) (lf 175926021652528)) (node (lf 7584211047) (lf 8117540254620284813338) (lf 7584211047) (lf 7584211047)) (lf 3375485)) (node (node (lf 1564815) (lf 112155958018102) (lf 1564815) (lf 1564815)) (node (lf 8707854109071898132676) (lf 1022435874480783408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564565) (lf 8560280138883256778800) (lf 7852564565) (lf 7852564565)) (lf 136348502523956)) (node (node (lf 12550791339) (lf 102263037886522) (lf 12550791339) (lf 12550791339)) (node (lf 16644776088) (lf 8117261023746805940236) (lf 16644776088) (lf 16644776088)) (lf 17249042680) (lf 125351037239303))) (node (node (node (lf 1646745) (lf 95663149203502) (lf 1646745) (lf 1646745)) (node (lf 3825655861) (lf 126452293746774) (lf 3825655861) (lf 3825655861)) (node (lf 9150666052579048063144) (lf 855787293226024980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424599)) (node (node (lf 3825410069) (lf 1080976068271767604) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 1022405086678351898) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510992464) (lf 972880884343177248) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94566925893676)) (node (node (lf 88255274378863047984037892) (lf 6443155510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192781) (lf 1044959920468590648) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 1153042463234687032) (lf 7986667575) (lf 7986667575)) (lf 136348368306230)) (node (node (lf 8707709976289488486564) (lf 1117004865827668044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6241820749) (lf 7969822179145682452492) (lf 6241820749) (lf 6241820749)) (lf 3244303) (lf 125353252077668))) (node (node (node (lf 918828891648401540) (lf 9150503890549486485550) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105016045559987) (lf 1135043453861691488) (lf 105016045559987) (lf 105016045559987)) (node (lf 1941707) (lf 8117540251321749930004) (lf 1941707) (lf 1941707)) (lf 3359079)) (node (node (lf 1270046982567772170) (lf 136347495596084) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15638012103) (lf 1022421579755667488) (lf 15638012103) (lf 15638012103)) (node (lf 8892402629997261095088) (lf 6789149506826970382372) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 95666571739182)) (node (node (lf 1035920284480454790) (lf 136347898544182) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132995624981) (lf 140752723623998) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812360888) (lf 1153040265016705092) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 112159112200268)) (node (node (lf 8781442908838841073806) (lf 136347495596110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 843875) (lf 6493974567954688507918) (lf 843875) (lf 843875)) (lf 3227943) (lf 94563234906156))))) (node (node (node (node (node (lf 286731) (lf 94563637575724) (lf 286731) (lf 286731)) (node (lf 3288719405) (lf 131948912230478) (lf 3288719405) (lf 3288719405)) (node (lf 1876069) (lf 140750105985038) (lf 1876069) (lf 1876069)) (lf 3440941)) (node (node (lf 2214731791) (lf 1116988373153202222) (lf 2214731791) (lf 2214731791)) (node (lf 855787295844221098) (lf 1117018060370149476) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859787) (lf 6789122477532624715798) (lf 1859787) (lf 1859787)) (lf 3309929)) (node (node (lf 1532059) (lf 131948912230452) (lf 1532059) (lf 1532059)) (node (lf 15638077641) (lf 1044959918857977888) (lf 15638077641) (lf 15638077641)) (node (lf 958547) (lf 8117360116132747804708) (lf 958547) (lf 958547)) (lf 95666437783598)) (node (node (lf 3288670247) (lf 918836585008037946) (lf 3288670247) (lf 3288670247)) (node (lf 51132995510293) (lf 140752723673156) (lf 51132995510293) (lf 51132995510293)) (node (lf 1024123) (lf 1153042465382170712) (lf 1024123) (lf 1024123)) (lf 1117004866700378188))) (node (node (node (lf 565253) (lf 1026915279752036396) (lf 565253) (lf 565253)) (node (lf 1080961229026328744) (lf 126450683002964) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 131407143297191) (lf 846764700808249364) (lf 131407143297191) (lf 131407143297191)) (lf 3391803)) (node (node (lf 1812111379) (lf 1026916381008625710) (lf 1812111379) (lf 1812111379)) (node (lf 8523341871) (lf 1022438071088152588) (lf 8523341871) (lf 8523341871)) (node (lf 16980517101) (lf 1153018271965249562) (lf 16980517101) (lf 16980517101)) (lf 3539315)) (node (node (lf 1319067) (lf 138546921832500) (lf 1319067) (lf 1319067)) (node (lf 51132727140421) (lf 1022421580158320678) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859763) (lf 8117396151526836600880) (lf 1859763) (lf 1859763)) (lf 5637570567)) (node (node (lf 15637815465) (lf 1135009369000935482) (lf 15637815465) (lf 15637815465)) (node (lf 53332287348809) (lf 846758103201513484) (lf 53332287348809) (lf 53332287348809)) (lf 1153060609204256956) (lf 131950321729620))) (node (node (node (lf 1253511) (lf 1135001672554086444) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 136347898544212) (lf 31339638464533) (lf 31339638464533)) (node (lf 62129454227497) (lf 846773496901402644) (lf 62129454227497) (lf 62129454227497)) (lf 3490125)) (node (node (lf 83572884127876) (lf 102260353220660) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161584323) (lf 1022435872601735188) (lf 14161584323) (lf 14161584323)) (node (lf 7449927759) (lf 8117315077937450762272) (lf 7449927759) (lf 7449927759)) (lf 3506557)) (node (node (lf 794657) (lf 112158642372662) (lf 794657) (lf 794657)) (node (lf 8707854109071898083468) (lf 103366441852984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 7674701319752812838968) (lf 16980549861) (lf 16980549861)) (lf 112155286749189)) (node (node (lf 26941055082509) (lf 112155823816780) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728667) (lf 7674566187574735667212) (lf 1728667) (lf 1728667)) (lf 3449251) (lf 126452897726560))) (node (node (node (lf 10403029131) (lf 95665967775790) (lf 10403029131) (lf 10403029131)) (node (lf 8120639513) (lf 1035953265466703968) (lf 8120639513) (lf 8120639513)) (node (lf 893027) (lf 7305766418486741418004) (lf 893027) (lf 893027)) (lf 3375457)) (node (node (lf 12416393367) (lf 5772001332) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 124807187480602) (lf 1646665) (lf 1646665)) (node (lf 132507192074417) (lf 8117423164328507850784) (lf 132507192074417) (lf 132507192074417)) (lf 94566926172204)) (node (node (lf 1026913085091496068) (lf 8456421430) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131955422757064) (lf 124807724630084) (lf 131955422757064) (lf 131955422757064)) (node (lf 13872496543863466164280) (lf 990906279848018000) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 9060728886)) (node (node (lf 1433647) (lf 1117004865827684428) (lf 1433647) (lf 1433647)) (node (lf 53332555800657) (lf 990895281510514700) (lf 53332555800657) (lf 53332555800657)) (lf 3227927) (lf 1135033558861054054)))) (node (node (node (node (lf 1204357) (lf 1135001672419295276) (lf 1204357) (lf 1204357)) (node (lf 7583703087) (lf 126450683084878) (lf 7583703087) (lf 7583703087)) (node (lf 107598678076773038304280612) (lf 1153003977911222292) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457327)) (node (node (lf 3288604689) (lf 1116988373153251374) (lf 3288604689) (lf 3288604689)) (node (lf 855786745484361882) (lf 1135033558391292006) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1941613) (lf 140750106050582) (lf 1941613) (lf 1941613)) (lf 3457387)) (node (node (lf 2214813709) (lf 125351037239348) (lf 2214813709) (lf 2214813709)) (node (lf 5167996995) (lf 1022418281489170468) (lf 5167996995) (lf 5167996995)) (node (lf 974899) (lf 8117396144929766834212) (lf 974899) (lf 974899)) (lf 1035923580733145134)) (node (node (lf 7046766629) (lf 102260219166778) (lf 7046766629) (lf 7046766629)) (node (lf 102762974726248130400632852) (lf 1044959922079203408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347548) (lf 125353251864654))) (node (node (node (lf 1613957) (lf 1026915279752052780) (lf 1613957) (lf 1613957)) (node (lf 1080961228892078224) (lf 125351037239380) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076870067985174806694) (lf 7674566191972782178324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 12013707411) (lf 1135002772065714222) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672815) (lf 124807187382286) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676941) (lf 1153022670011826202) (lf 15906676941) (lf 15906676941)) (lf 3424633)) (node (node (lf 1319055) (lf 102260353220662) (lf 1319055) (lf 1319055)) (node (lf 100344827939109294114947084) (lf 1044959919260631078) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389599349) (lf 140750106263600) (lf 8389599349) (lf 8389599349)) (lf 8926265396)) (node (node (lf 3959791659) (lf 1116994970223034426) (lf 3959791659) (lf 3959791659)) (node (lf 53332287332377) (lf 1153002877862707212) (lf 53332287332377) (lf 53332287332377)) (lf 14093884496544902529086) (lf 8926511188))) (node (node (node (lf 1253509) (lf 95663149187118) (lf 1253509) (lf 1253509)) (node (lf 34638441930775) (lf 131948912312406) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904835916005) (lf 846777894947979284) (lf 136904835916005) (lf 136904835916005)) (lf 3375445)) (node (node (lf 10256777027746147745798) (lf 102263037575220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 55531042086981) (lf 140752723279892) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449731119) (lf 8117360113933724549152) (lf 7449731119) (lf 7449731119)) (lf 3408255)) (node (node (lf 11208532131) (lf 138546787237942) (lf 11208532131) (lf 11208532131)) (node (lf 12322920481182758518798) (lf 1022425979412856888) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121147479) (lf 7969876246530466807864) (lf 8121147479) (lf 8121147479)) (lf 8926167094)) (node (node (lf 103915728511147) (lf 1080976068271784012) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332555767885) (lf 6789140486433576091660) (lf 53332555767885) (lf 53332555767885)) (lf 3178761) (lf 138547391594592))) (node (node (node (lf 7453250302387237781643) (lf 837765194645454894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136351858360472) (lf 1080990361923141728) (lf 136351858360472) (lf 136351858360472)) (node (lf 909411) (lf 1153025968144105492) (lf 909411) (lf 909411)) (lf 3490145)) (node (node (lf 14563877013) (lf 138546787237940) (lf 14563877013) (lf 14563877013)) (node (lf 5973286981) (lf 1044959918455324698) (lf 5973286981) (lf 5973286981)) (node (lf 132507057660081) (lf 8117504229121800667168) (lf 132507057660081) (lf 132507057660081)) (lf 1035922481221517356)) (node (node (lf 56628540153895) (lf 138546787385398) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080978823225868432) (lf 124809335242844) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303956283609) (lf 8117540274411494113342) (lf 141303956283609) (lf 141303956283609)) (lf 102263641866298)) (node (node (lf 97318524510375) (lf 112158642536524) (lf 97318524510375) (lf 97318524510375)) (node (lf 1585320401323098192) (lf 8117504218126684389388) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391773) (lf 131950321844336)))) (node (node (node (node (lf 1204363) (lf 918828887621337132) (lf 1204363) (lf 1204363)) (node (lf 7583703057) (lf 8456503374) (lf 7583703057) (lf 7583703057)) (node (lf 9003074085041039229092) (lf 846761402273316884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473717)) (node (node (lf 14026940559) (lf 1116988373153267758) (lf 14026940559) (lf 14026940559)) (node (lf 138551150198956) (lf 1022398488668962828) (lf 138551150198956) (lf 138551150198956)) (node (lf 7584194605) (lf 846764701210902554) (lf 7584194605) (lf 7584194605)) (lf 3457393)) (node (node (lf 6241345549) (lf 138546787385396) (lf 6241345549) (lf 6241345549)) (node (lf 13758980291) (lf 1022425978070679588) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 846777896155938854) (lf 2023669) (lf 2023669)) (lf 95666438127662)) (node (node (lf 11342766245) (lf 1080966172667134010) (lf 11342766245) (lf 11342766245)) (node (lf 48934106587159) (lf 140751984681048) (lf 48934106587159) (lf 48934106587159)) (lf 14020088513050675347548) (lf 5772050437))) (node (node (node (lf 581639) (lf 1080958476085887020) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 138546787385428) (lf 3959873587) (lf 3959873587)) (node (lf 57731273498697) (lf 6789140490831622602772) (lf 57731273498697) (lf 57731273498697)) (lf 3440961)) (node (node (lf 14161207443) (lf 5771804724) (lf 14161207443) (lf 14161207443)) (node (lf 4228325409) (lf 1022407285298987028) (lf 4228325409) (lf 4228325409)) (node (lf 15906480301) (lf 1153025968546758682) (lf 15906480301) (lf 15906480301)) (lf 3539321)) (node (node (lf 1564827) (lf 102263037575222) (lf 1564827) (lf 1564827)) (node (lf 114912724033677) (lf 124807187660848) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566565) (lf 7674728336952530599984) (lf 8389566565) (lf 8389566565)) (lf 131950321729588)) (node (node (lf 12550774955) (lf 1080966172667281466) (lf 12550774955) (lf 12550774955)) (node (lf 103972048137830297449857048) (lf 846761401736445964) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 141304224751857) (lf 9060728918))) (node (node (node (lf 1384593) (lf 95665967759406) (lf 1384593) (lf 1384593)) (node (lf 93696104730989123407855638) (lf 1117018059967332438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136905372803273) (lf 8117396136133673811988) (lf 136905372803273) (lf 136905372803273)) (lf 3490133)) (node (node (lf 2214797335) (lf 112156629106740) (lf 2214797335) (lf 2214797335)) (node (lf 1026932878448541828) (lf 1022435872735952918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436235950) (lf 7969822190140798730272) (lf 131957436235950) (lf 131957436235950)) (lf 3539327)) (node (node (lf 1351717) (lf 136347495596086) (lf 1351717) (lf 1351717)) (node (lf 53331750412361) (lf 972878682836893752) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 8117540271112959230008) (lf 8523800631) (lf 8523800631)) (lf 125353251864630)) (node (node (lf 103915728511117) (lf 112156629172300) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510321741) (lf 1153018271025725452) (lf 6510321741) (lf 6510321741)) (lf 3293449) (lf 1080989263820882020))) (node (node (node (lf 774698310208405636) (lf 918829987132964910) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11585104751532957909034) (lf 1117024657037197408) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 109412288176133264657432618) (lf 1153030366190682132) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391845)) (node (node (lf 7969822190145161576596) (lf 125351037141044) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13490512069) (lf 1022413883174158368) (lf 13490512069) (lf 13490512069)) (node (lf 141303419117745) (lf 8560280130087163756576) (lf 141303419117745) (lf 141303419117745)) (lf 94566926499884)) (node (node (lf 88859811084653856798556166) (lf 1117024657037197366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728659) (lf 1022435875420307518) (lf 1728659) (lf 1728659)) (node (lf 141303956054201) (lf 7674737355146901635140) (lf 141303956054201) (lf 141303956054201)) (lf 1116994971095728186)) (node (node (lf 131404458746023) (lf 5772050510) (lf 131404458746023) (lf 131404458746023)) (node (lf 12986944727638820388896) (lf 7010429358823966933006) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227941) (lf 783720899605282860)))) (node (node (node (node (lf 7158066364012550996100) (lf 918828890439909420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 131949851967566) (lf 132503030849709) (lf 132503030849709)) (node (lf 57731273252903) (lf 1153006176934510612) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 11879587985) (lf 1080959575597514798) (lf 11879587985) (lf 11879587985)) (node (lf 4228341807) (lf 1022418279878557708) (lf 4228341807) (lf 4228341807)) (node (lf 8389501005) (lf 1153009475872096282) (lf 8389501005) (lf 8389501005)) (lf 3359091)) (node (node (lf 6241296397) (lf 1117019159478976564) (lf 6241296397) (lf 6241296397)) (node (lf 1663115) (lf 140752723410980) (lf 1663115) (lf 1663115)) (node (lf 2023651) (lf 1153029267886997542) (lf 2023651) (lf 2023651)) (lf 112159112134708)) (node (node (lf 11879653541) (lf 102261024522298) (lf 11879653541) (lf 11879653541)) (node (lf 12618104419007622332438) (lf 5682263784414951669772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304224522429) (lf 6443139079))) (node (node (node (lf 1630343) (lf 1026915281496997932) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 1080990361923141716) (lf 12550824099) (lf 12550824099)) (node (lf 66527500755017) (lf 8560027921910960783380) (lf 66527500755017) (lf 66527500755017)) (lf 3547567)) (node (node (lf 46732801155093) (lf 138546787041332) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926021652512) (lf 103364025933844) (lf 175926021652512) (lf 175926021652512)) (node (lf 8523751535) (lf 1153042461221421082) (lf 8523751535) (lf 8523751535)) (lf 3391869)) (node (node (lf 855771900466610318) (lf 112156629106742) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8117504253868195217548) (lf 1022438073504071728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564533) (lf 855787295641944120) (lf 7852564533) (lf 7852564533)) (lf 138547391594548)) (node (node (lf 11745452171) (lf 1026922978078392378) (lf 11745452171) (lf 11745452171)) (node (lf 136354006106264) (lf 1153006176397639692) (lf 136354006106264) (lf 136354006106264)) (lf 17249042672) (lf 125353386082400))) (node (node (node (lf 1646761) (lf 95663283421230) (lf 1646761) (lf 1646761)) (node (lf 66524279136309) (lf 1117024657037197398) (lf 66524279136309) (lf 66524279136309)) (node (lf 8855486620552901755048) (lf 936852086518841364) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473751)) (node (node (lf 5972893717) (lf 1117004865827602484) (lf 5972893717) (lf 5972893717)) (node (lf 109964519030918) (lf 1022407285701640218) (lf 109964519030918) (lf 109964519030918)) (node (lf 13577312605488510992432) (lf 990895282852692000) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94566925910060)) (node (node (lf 88255274414891845003001860) (lf 126450683002934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843418129) (lf 140749837197368) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130791) (lf 990896384243367998) (lf 16712130791) (lf 16712130791)) (lf 138547391594550)) (node (node (lf 8707655931444491223180) (lf 1135019264605585484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8389369941) (lf 8117396131735627300876) (lf 8389369941) (lf 8389369941)) (lf 3293455) (lf 125352782102535))) (node (node (node (lf 9961448974183116652550) (lf 918829989951537198) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105016045559979) (lf 136347898544224) (lf 105016045559979) (lf 105016045559979)) (node (lf 1941675) (lf 8560280123490093989908) (lf 1941675) (lf 1941675)) (lf 3424615)) (node (node (lf 12550627475) (lf 138546787287092) (lf 12550627475) (lf 12550627475)) (node (lf 14027399365) (lf 1022424878290599968) (lf 14027399365) (lf 14027399365)) (node (lf 9445818464107209818288) (lf 1153012775078117412) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 95666437537838)) (node (node (lf 1035923583082487942) (lf 138546921832502) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734814781461) (lf 1022425980218163268) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 1153042464039993412) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 112159112298572)) (node (node (lf 8781505959783715651726) (lf 138546787287118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1876195) (lf 8117288046444081840142) (lf 1876195) (lf 1876195)) (lf 3260711) (lf 94563637559340))))) (node (node (node (node (node (lf 286739) (lf 94563771793452) (lf 286739) (lf 286739)) (node (lf 62125695688749) (lf 136347495612494) (lf 62125695688749) (lf 62125695688749)) (node (lf 64328477483045) (lf 8560280120191559106574) (lf 64328477483045) (lf 64328477483045)) (lf 3457325)) (node (node (lf 3288473615) (lf 95665967972398) (lf 3288473615) (lf 3288473615)) (node (lf 855787295844221082) (lf 1135032458879664228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859755) (lf 8117288050842128351254) (lf 1859755) (lf 1859755)) (lf 3342697)) (node (node (lf 12550627475) (lf 136347495612468) (lf 12550627475) (lf 12550627475)) (node (lf 15638143177) (lf 140752723378208) (lf 15638143177) (lf 15638143177)) (node (lf 958515) (lf 1153018272636338212) (lf 958515) (lf 958515)) (lf 95666437881902)) (node (node (lf 7046766631) (lf 8855355991966666555450) (lf 7046766631) (lf 7046766631)) (node (lf 64327135043605) (lf 140752723689542) (lf 64327135043605) (lf 64327135043605)) (lf 1040507) (lf 1135019265209892940))) (node (node (node (lf 1155205) (lf 1080958476085788716) (lf 1155205) (lf 1155205)) (node (lf 8855234388183685070992) (lf 131948912230484) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076870068535266394310) (lf 7010483405318030360596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955)) (node (node (lf 1812127763) (lf 1035923580263383086) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148527) (lf 1044959917515800588) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175177933) (lf 846777895350632474) (lf 16175177933) (lf 16175177933)) (lf 3252619)) (node (node (lf 12819112087) (lf 918836583665713206) (lf 12819112087) (lf 12819112087)) (node (lf 44535388872717) (lf 1022424878693253158) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 1153022671488221232) (lf 1728691) (lf 1728691)) (lf 9060384820)) (node (node (lf 15637881001) (lf 102263037788218) (lf 15637881001) (lf 15637881001)) (node (lf 66526963769431) (lf 7010429357724455305228) (lf 66526963769431) (lf 66526963769431)) (lf 1153060609204125884) (lf 136348368306260))) (node (node (node (lf 1384583) (lf 95661135921198) (lf 1384583) (lf 1384583)) (node (lf 11363716797751741530148) (lf 138546921832532) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 108807456308923179341512744) (lf 7010555462912068419604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359055)) (node (node (lf 10000416900) (lf 102261024309300) (lf 10000416900) (lf 10000416900)) (node (lf 13624729795) (lf 990873288526495764) (lf 13624729795) (lf 13624729795)) (node (lf 7449927727) (lf 1153012774809681952) (lf 7449927727) (lf 7449927727)) (lf 3539325)) (node (node (lf 6509830161) (lf 5637783606) (lf 6509830161) (lf 6509830161)) (node (lf 44535523106831) (lf 124807187726392) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 7969849224932702535736) (lf 2023543) (lf 2023543)) (lf 112159112134710)) (node (node (lf 11068532859376786292772) (lf 112155958034508) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663131) (lf 8117288045344570212364) (lf 1663131) (lf 1663131)) (lf 3514795) (lf 131948912312325))) (node (node (node (lf 11476770955) (lf 7527109347266800336942) (lf 11476770955) (lf 11476770955)) (node (lf 12416516248) (lf 1080989262411497568) (lf 12416516248) (lf 12416516248)) (node (lf 1007725) (lf 7674701299961603538964) (lf 1007725) (lf 1007725)) (lf 3408225)) (node (node (lf 14563877015) (lf 6443089972) (lf 14563877015) (lf 14563877015)) (node (lf 5436416071) (lf 1022421579353014298) (lf 5436416071) (lf 5436416071)) (node (lf 141303419363537) (lf 1153025968949411872) (lf 141303419363537) (lf 141303419363537)) (lf 94566926254124)) (node (node (lf 1026915284114751620) (lf 126450683084854) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912656949392) (lf 124807858847814) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543863466033208) (lf 990910677894529112) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 102263507550266)) (node (node (lf 34637904994343) (lf 112158642454604) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332555800609) (lf 140750105968652) (lf 53332555800609) (lf 53332555800609)) (lf 3277079) (lf 126452763705446)))) (node (node (node (node (lf 1335429) (lf 94566456148012) (lf 1335429) (lf 1335429)) (node (lf 3288702993) (lf 131948912312398) (lf 3288702993) (lf 3288702993)) (node (lf 107598678076771388835266596) (lf 5903651739295679725588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873)) (node (node (lf 5436088337) (lf 1135002771931168814) (lf 5436088337) (lf 5436088337)) (node (lf 139100906021037) (lf 9298276037806919712880) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584194661) (lf 8117459187627968741398) (lf 7584194661) (lf 7584194661)) (lf 3285391)) (node (node (lf 6241394715) (lf 126450683084852) (lf 6241394715) (lf 6241394715)) (node (lf 5167996939) (lf 124807187562532) (lf 5167996939) (lf 5167996939)) (node (lf 811059) (lf 1153022670682914852) (lf 811059) (lf 811059)) (lf 1080959577006932014)) (node (node (lf 3825606697) (lf 102260353384506) (lf 3825606697) (lf 3825606697)) (node (lf 102762974708232082422267924) (lf 140752723771472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1711436586065756268) (lf 131948912164869))) (node (node (node (lf 122887) (lf 94566456410156) (lf 122887) (lf 122887)) (node (lf 1466419) (lf 126450683084884) (lf 1466419) (lf 1466419)) (node (lf 1908841) (lf 8117288049742616723476) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 14161191059) (lf 112155286749236) (lf 14161191059) (lf 14161191059)) (node (lf 12819325103) (lf 140752723230734) (lf 12819325103) (lf 12819325103)) (node (lf 15906676909) (lf 972880883940524058) (lf 15906676909) (lf 15906676909)) (lf 3449251)) (node (node (lf 1564833) (lf 102261024309302) (lf 1564833) (lf 1564833)) (node (lf 100344827939107644646129676) (lf 140752723427366) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121131109) (lf 7231979457584931782704) (lf 8121131109) (lf 8121131109)) (lf 9060483124)) (node (node (lf 3959808043) (lf 102263037804602) (lf 3959808043) (lf 3959808043)) (node (lf 66526963769369) (lf 5903651734897633214476) (lf 66526963769369) (lf 66526963769369)) (lf 1720444884832141374) (lf 9060728916))) (node (node (node (lf 1384581) (lf 95663283404846) (lf 1384581) (lf 1384581)) (node (lf 31339772698647) (lf 136347495694422) (lf 31339772698647) (lf 31339772698647)) (node (lf 136905372803303) (lf 7010591491709087449108) (lf 136905372803303) (lf 136905372803303)) (lf 3391829)) (node (node (lf 83573018345606) (lf 112155421147188) (lf 83573018345606) (lf 83573018345606)) (node (lf 918844288368394372) (lf 124807187447830) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194343) (lf 1153018272367902752) (lf 16175194343) (lf 16175194343)) (lf 3441023)) (node (node (lf 12013838499) (lf 8456355894) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 1022431476971077688) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 8117450199120411656248) (lf 8121147447) (lf 8121147447)) (lf 8926183478)) (node (node (lf 103915460059277) (lf 1117004865827618892) (lf 103915460059277) (lf 103915460059277)) (node (lf 68725987057749) (lf 1153011673955860492) (lf 68725987057749) (lf 68725987057749)) (lf 3211529) (lf 8926511200))) (node (node (node (lf 1155085) (lf 9150422825756193669166) (lf 1155085) (lf 1155085)) (node (lf 136351858360472) (lf 1117019159478976608) (lf 136351858360472) (lf 136351858360472)) (node (lf 909355) (lf 8117450179329202356244) (lf 909355) (lf 909355)) (lf 3514795)) (node (node (lf 12416458905) (lf 8456355892) (lf 12416458905) (lf 12416458905)) (node (lf 7047028805) (lf 140752723329050) (lf 7047028805) (lf 7047028805)) (node (lf 141303419314385) (lf 1153035864554209312) (lf 141303419314385) (lf 141303419314385)) (lf 1080958477495304236)) (node (node (lf 56628003266595) (lf 8456503350) (lf 56628003266595) (lf 56628003266595)) (node (lf 1728595) (lf 127558584074344) (lf 1728595) (lf 1728595)) (node (lf 136905641238745) (lf 1153040264614051902) (lf 136905641238745) (lf 136905641238745)) (lf 1026922978548154426)) (node (node (lf 105015240155307) (lf 9150666036628746534988) (lf 105015240155307) (lf 105015240155307)) (node (lf 1585320401323098144) (lf 8117540246923703418892) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3490077) (lf 1135043454465704056)))) (node (node (node (node (lf 1335435) (lf 918828887755554860) (lf 1335435) (lf 1335435)) (node (lf 91882494582086001678942224) (lf 1080990361923141710) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707908163813707907236) (lf 7010456383720266088468) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3506485)) (node (node (lf 10805715085) (lf 95665968037934) (lf 10805715085) (lf 10805715085)) (node (lf 16912982188) (lf 1022401787203895308) (lf 16912982188) (lf 16912982188)) (node (lf 8389501029) (lf 7010483408616565243930) (lf 8389501029) (lf 8389501029)) (lf 3482023)) (node (node (lf 2214764557) (lf 8456503348) (lf 2214764557) (lf 2214764557)) (node (lf 1679563) (lf 1022435873675477028) (lf 1679563) (lf 1679563)) (node (lf 2007267) (lf 7231952430489609371686) (lf 2007267) (lf 2007267)) (lf 95666572345390)) (node (node (lf 11879653543) (lf 1116994970222968890) (lf 11879653543) (lf 11879653543)) (node (lf 48934106488855) (lf 140752723837016) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585663037532) (lf 5772050439))) (node (node (node (lf 1171591) (lf 1116987273641721900) (lf 1171591) (lf 1171591)) (node (lf 3691405347) (lf 8456503380) (lf 3691405347) (lf 3691405347)) (node (lf 57731273498665) (lf 846766899831537684) (lf 57731273498665) (lf 57731273498665)) (lf 3473729)) (node (node (lf 7748434236364146507923) (lf 6442893364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259873) (lf 1022408384810631188) (lf 4228259873) (lf 4228259873)) (node (lf 9298240007367613317292) (lf 8117504225823265783834) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3187075)) (node (node (lf 12819030159) (lf 112155421147190) (lf 12819030159) (lf 12819030159)) (node (lf 121510062301325) (lf 1022421580829409328) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389566549) (lf 1153029268558086192) (lf 8389566549) (lf 8389566549)) (lf 131950455947316)) (node (node (lf 11611234443) (lf 1116994970223116346) (lf 11611234443) (lf 11611234443)) (node (lf 16644776136) (lf 7010456379322219577356) (lf 16644776136) (lf 16644776136)) (lf 141304157634800) (lf 125351037239301))) (node (node (node (lf 1646737) (lf 918829986595913774) (lf 1646737) (lf 1646737)) (node (lf 93696104730989123407757334) (lf 125352782102614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136905372803241) (lf 8560117993903508357140) (lf 136905372803241) (lf 136905372803241)) (lf 3539285)) (node (node (lf 3825410071) (lf 1026932871938015284) (lf 3825410071) (lf 3825410071)) (node (lf 1026932878649892996) (lf 1044959918186889238) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1974385) (lf 1153022670414479392) (lf 1974385) (lf 1974385)) (lf 8925904903)) (node (node (lf 55528894341157) (lf 138546787287094) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192783) (lf 990893079735795768) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 1153040264211398712) (lf 7986798679) (lf 7986798679)) (lf 126452763508790)) (node (node (lf 103915460010125) (lf 1026932871938080844) (lf 103915460010125) (lf 103915460010125)) (node (lf 8389402717) (lf 7010591487311040937996) (lf 8389402717) (lf 8389402717)) (lf 3326217) (lf 1117018060839911524))) (node (node (node (lf 918813498284261508) (lf 918829987267182638) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11585104751532957909018) (lf 1135039055815114848) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1958125) (lf 8117504222524730900500) (lf 1958125) (lf 1958125)) (lf 3424613)) (node (node (lf 1269787) (lf 126450682986548) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 1022418281220735008) (lf 14027399367) (lf 14027399367)) (node (lf 9445818464107210014928) (lf 1153042461624074272) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 94567060717612)) (node (node (lf 783718705347707014) (lf 1135039055815114806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933972369429) (lf 1022438074443595838) (lf 48933972369429) (lf 48933972369429)) (node (lf 136904835801273) (lf 8560181070686570725444) (lf 136904835801273) (lf 136904835801273)) (lf 1135009369605242938)) (node (node (lf 7010555477762724118670) (lf 6443139150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1859683) (lf 1153002877996924942) (lf 1859683) (lf 1859683)) (lf 3309861) (lf 783720901618548780)))) (node (node (node (node (lf 1089541) (lf 94563637772332) (lf 1089541) (lf 1089541)) (node (lf 132503030833321) (lf 136347898544206) (lf 132503030833321) (lf 132503030833321)) (node (lf 108203214782563847118798918) (lf 6051252713483388846100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 14027071633) (lf 1116988373153349678) (lf 14027071633) (lf 14027071633)) (node (lf 8523341883) (lf 124807187365900) (lf 8523341883) (lf 8523341883)) (node (lf 8389500973) (lf 1153012774407028762) (lf 8389500973) (lf 8389500973)) (lf 3391859)) (node (node (lf 1279072873855795212) (lf 126452293746740) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1679437) (lf 1022413883576811558) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 8560280133385698639910) (lf 2023635) (lf 2023635)) (lf 8926117940)) (node (node (lf 12416524453) (lf 1035930175722389562) (lf 12416524453) (lf 12416524453)) (node (lf 1777753) (lf 5903624713299868942348) (lf 1777753) (lf 1777753)) (lf 139104664395965) (lf 9060483156))) (node (node (node (lf 79791760605869320014184452) (lf 1035922480751755308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 126452293746772) (lf 12550824083) (lf 12550824083)) (node (lf 66527500754985) (lf 1153011674492731412) (lf 66527500754985) (lf 66527500754985)) (lf 3375437)) (node (node (lf 5704687637) (lf 8456159284) (lf 5704687637) (lf 5704687637)) (node (lf 175926021586976) (lf 124807187431444) (lf 175926021586976) (lf 175926021586976)) (node (lf 7584211023) (lf 1153049058291286042) (lf 7584211023) (lf 7584211023)) (lf 3416479)) (node (node (lf 1318945) (lf 1080976068271767606) (lf 1318945) (lf 1318945)) (node (lf 8707800064226900869260) (lf 1044959919931719728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852433461) (lf 882808893406216248) (lf 7852433461) (lf 7852433461)) (lf 8926511156)) (node (node (lf 12550758563) (lf 1035930177333149754) (lf 12550758563) (lf 12550758563)) (node (lf 1810643) (lf 6493974566855176880140) (lf 1810643) (lf 1810643)) (lf 17249009904) (lf 126450683084805))) (node (node (node (lf 7379454317793767374980) (lf 95663954509870) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8120639543) (lf 131949851967574) (lf 8120639543) (lf 8120639543)) (node (lf 9150634525732254580904) (lf 972880883537870868) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178841)) (node (node (lf 3825475609) (lf 1135019264605519924) (lf 3825475609) (lf 3825475609)) (node (lf 1035937878814244998) (lf 1022408385213284378) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577312605488510795824) (lf 1044938478381236256) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 837764097616855084)) (node (node (lf 88255274414894044227608580) (lf 131948912230454) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 62128917192721) (lf 140752723574840) (lf 62128917192721) (lf 62128917192721)) (node (lf 2039929) (lf 140750240579646) (lf 2039929) (lf 2039929)) (lf 8456159237)) (node (node (lf 8707709976289488486540) (lf 112158642438220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8389369933) (lf 1153022669072302092) (lf 8389369933) (lf 8389369933)) (lf 3195157) (lf 125353386295396))) (node (node (node (lf 9961593089371192508422) (lf 95663149400110) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105016045559963) (lf 138546921832544) (lf 105016045559963) (lf 105016045559963)) (node (lf 1958115) (lf 1153042460818767892) (lf 1958115) (lf 1958115)) (lf 3457383)) (node (node (lf 1269907) (lf 8456405044) (lf 1269907) (lf 1269907)) (node (lf 14564270277) (lf 1022431475360464928) (lf 14564270277) (lf 14564270277)) (node (lf 9445818464106941382832) (lf 846773497975144484) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 837765197128482862)) (node (node (lf 1035923583015338118) (lf 918836583800078394) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51133264076869) (lf 1022435875822960708) (lf 51133264076869) (lf 51133264076869)) (node (lf 9187586568371679461560) (lf 8117540284307098763344) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1026932874152804428)) (node (node (lf 8781505959783715618958) (lf 8456405070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1892579) (lf 1153009475066789902) (lf 1892579) (lf 1892579)) (lf 3309863) (lf 94563771777068))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94564442882092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719401) (lf 8456421454) (lf 3288719401) (lf 3288719401)) (node (lf 57731139018789) (lf 5903633724897170210836) (lf 57731139018789) (lf 57731139018789)) (lf 3359023)) (node (node (lf 5435957263) (lf 95663283666990) (lf 5435957263) (lf 5435957263)) (node (lf 855787295844155546) (lf 1080990362862747750) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1663147) (lf 1153009475603660822) (lf 1663147) (lf 1663147)) (lf 3359083)) (node (node (lf 12550627467) (lf 138546787303476) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1022408385884373028) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 846777896021721124) (lf 974947) (lf 974947)) (lf 95666572099630)) (node (node (lf 3288670245) (lf 9150503897146556252218) (lf 3288670245) (lf 3288670245)) (node (lf 102762974726248130400632900) (lf 1022435876628267088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007675) (lf 112159112544332))) (node (node (node (lf 1220741) (lf 94566456393772) (lf 1220741) (lf 1220741)) (node (lf 1080961229026328720) (lf 138546787303508) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076870068535266394278) (lf 7231844334202947633172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723)) (node (node (lf 10134659219) (lf 1080959576537169966) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 140752723214348) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175177901) (lf 7010591495007622332442) (lf 16175177901) (lf 16175177901)) (lf 3375481)) (node (node (lf 1319063) (lf 102259816349750) (lf 1319063) (lf 1319063)) (node (lf 51132458639373) (lf 1022435873809694758) (lf 51132458639373) (lf 51132458639373)) (node (lf 1108019663920054450) (lf 855787295105073200) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 8926183476)) (node (node (lf 1400875) (lf 102261024538682) (lf 1400875) (lf 1400875)) (node (lf 53332287348761) (lf 7674512144379207122956) (lf 53332287348761) (lf 53332287348761)) (lf 1139544861982818492) (lf 138547391594580))) (node (node (node (lf 1646727) (lf 837765192095268910) (lf 1646727) (lf 1646727)) (node (lf 11363716797751741530132) (lf 125351037239382) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 108807751488355205353373736) (lf 8117360107336654782484) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457359)) (node (node (lf 10201768068) (lf 1080966172666970164) (lf 10201768068) (lf 10201768068)) (node (lf 8338874188302428700867) (lf 1022438071625023508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735119) (lf 846773497706709024) (lf 8523735119) (lf 8523735119)) (lf 3359103)) (node (node (lf 10805772432) (lf 5772001334) (lf 10805772432) (lf 10805772432)) (node (lf 12322920481182758551622) (lf 1022421581366280248) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523817079) (lf 8117423177522647384120) (lf 8523817079) (lf 8523817079)) (lf 112155286749191)) (node (node (lf 11068532859376786292748) (lf 112156629123148) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120960373571738) (lf 1153009474932572172) (lf 120960373571738) (lf 120960373571738)) (lf 3547567) (lf 131950321729632))) (node (node (node (lf 13624254603) (lf 837765193840148526) (lf 13624254603) (lf 13624254603)) (node (lf 16644513960) (lf 1117018059967332448) (lf 16644513960) (lf 16644513960)) (node (lf 893003) (lf 7969849205141493235732) (lf 893003) (lf 893003)) (lf 3440993)) (node (node (lf 10805780629) (lf 131948912164916) (lf 10805780629) (lf 10805780629)) (node (lf 7047028807) (lf 1022435873004388378) (lf 7047028807) (lf 7047028807)) (node (lf 141303419363505) (lf 7674728328156437577760) (lf 141303419363505) (lf 141303419363505)) (lf 94567060471852)) (node (node (lf 1368103) (lf 131948912312374) (lf 1368103) (lf 1368103)) (node (lf 131955422757008) (lf 124808529936464) (lf 131955422757008) (lf 131955422757008)) (node (lf 141303956299993) (lf 140752253845596) (lf 141303956299993) (lf 141303956299993)) (lf 102263641767994)) (node (node (lf 26941189316623) (lf 1026932871938179148) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332555735073) (lf 8117423153333391573004) (lf 53332555735073) (lf 53332555735073)) (lf 3293463) (lf 126452897923174)))) (node (node (node (node (lf 1138823) (lf 837764095133827116) (lf 1138823) (lf 1138823)) (node (lf 7583703085) (lf 136347495694414) (lf 7583703085) (lf 7583703085)) (node (lf 134705543946405) (lf 6493947549655459119124) (lf 134705543946405) (lf 134705543946405)) (lf 3375413)) (node (node (lf 5436219409) (lf 95665968021550) (lf 5436219409) (lf 5436219409)) (node (lf 12685099180) (lf 1117024657439916144) (lf 12685099180) (lf 12685099180)) (node (lf 8389533805) (lf 8560280124589605617686) (lf 8389533805) (lf 8389533805)) (lf 3375473)) (node (node (lf 1812111373) (lf 131948912312372) (lf 1812111373) (lf 1812111373)) (node (lf 5302214723) (lf 1022421580024102948) (lf 5302214723) (lf 5302214723)) (node (lf 679987) (lf 140750106165284) (lf 679987) (lf 679987)) (lf 1116988374025961518)) (node (node (lf 7046832169) (lf 102261024473146) (lf 7046832169) (lf 7046832169)) (node (lf 102762974726246480931749908) (lf 1022438076188426328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1711436586065756252) (lf 131948912164871))) (node (node (node (lf 188423) (lf 1026915279752134700) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 131948912312404) (lf 3691421747) (lf 3691421747)) (node (lf 62129454243941) (lf 1153009475469443092) (lf 62129454243941) (lf 62129454243941)) (lf 3375425)) (node (node (lf 10403111059) (lf 5234933812) (lf 10403111059) (lf 10403111059)) (node (lf 12819316910) (lf 1022401787740766228) (lf 12819316910) (lf 12819316910)) (node (lf 16980484301) (lf 990895282450038810) (lf 16980484301) (lf 16980484301)) (lf 3473785)) (node (node (lf 12819062935) (lf 1116994970222805046) (lf 12819062935) (lf 12819062935)) (node (lf 100344827939109294114897932) (lf 1022418282294476848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121131093) (lf 7674701315354766327856) (lf 8121131093) (lf 8121131093)) (lf 125353251864628)) (node (node (lf 11745468587) (lf 1026922976333529146) (lf 11745468587) (lf 11745468587)) (node (lf 103971162662587912732344344) (lf 6493947545257412608012) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1720444884832075838) (lf 9060483158))) (node (node (node (lf 1646725) (lf 95663954493486) (lf 1646725) (lf 1646725)) (node (lf 34638307581975) (lf 138546787385430) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506789404873) (lf 7231952420594004721684) (lf 132506789404873) (lf 132506789404873)) (lf 3424597)) (node (node (lf 1253401) (lf 112155823800372) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 1022421579084578838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194287) (lf 7010591498306157215776) (lf 16175194287) (lf 16175194287)) (lf 3473791)) (node (node (lf 11476983971) (lf 6443139126) (lf 11476983971) (lf 11476983971)) (node (lf 53331750412365) (lf 972878681226281016) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 8560172056890246201400) (lf 8523800679) (lf 8523800679)) (lf 8926265398)) (node (node (lf 103915728511141) (lf 112158642389068) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510321749) (lf 846773496364531724) (lf 6510321749) (lf 6510321749)) (lf 3227913) (lf 9060728928))) (node (node (node (lf 5167751181) (lf 837765196658720814) (lf 5167751181) (lf 5167751181)) (node (lf 136351858360472) (lf 1135033558256894048) (lf 136351858360472) (lf 136351858360472)) (node (lf 811051) (lf 8560172037099036901396) (lf 811051) (lf 811051)) (lf 3539297)) (node (node (lf 14563942553) (lf 5772050484) (lf 14563942553) (lf 14563942553)) (node (lf 7047094345) (lf 1022407286104293408) (lf 7047094345) (lf 7047094345)) (node (lf 141303419314353) (lf 8117540257918819696672) (lf 141303419314353) (lf 141303419314353)) (lf 1116987274514333740)) (node (node (lf 56628540203047) (lf 125352782102582) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 17181728956) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185305) (lf 1153042463637340222) (lf 141303956185305) (lf 141303956185305)) (lf 1035930177802911802)) (node (node (lf 105015240155303) (lf 1080976069211586636) (lf 105015240155303) (lf 105015240155303)) (node (lf 1585320401323032608) (lf 1153042460281896972) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3178789) (lf 138547391611004)))) (node (node (node (node (lf 1597579) (lf 918828888426643500) (lf 1597579) (lf 1597579)) (node (lf 97318524526761) (lf 126452293746766) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003056068993060733092) (lf 7674539170375017906196) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869)) (node (node (lf 11879456909) (lf 1026916379263762478) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 1022405085738827788) (lf 1564735) (lf 1564735)) (node (lf 7315693645) (lf 7674566195271317061658) (lf 7315693645) (lf 7315693645)) (lf 3506545)) (node (node (lf 6241394709) (lf 1117018059967332404) (lf 6241394709) (lf 6241394709)) (node (lf 13758980235) (lf 1022438072698765348) (lf 13758980235) (lf 13758980235)) (node (lf 2007251) (lf 8117396146029278461990) (lf 2007251) (lf 2007251)) (lf 8925921332)) (node (node (lf 12416524455) (lf 102263037739066) (lf 12416524455) (lf 12416524455)) (node (lf 12618104419557713788998) (lf 1044959922884509788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 141304224719037) (lf 6443139077))) (node (node (node (lf 1237127) (lf 1135001672419639340) (lf 1237127) (lf 1237127)) (node (lf 3959840803) (lf 1117018059967332436) (lf 3959840803) (lf 3959840803)) (node (lf 66528037642343) (lf 7231862348601457147924) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 1220629) (lf 125351036895284) (lf 1220629) (lf 1220629)) (node (lf 3825606689) (lf 1022413882368851988) (lf 3825606689) (lf 3825606689)) (node (lf 1957999) (lf 1153035864151556122) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 1564823) (lf 112155823800374) (lf 1564823) (lf 1564823)) (node (lf 121509793800333) (lf 1022424879364341808) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566517) (lf 8117540266714912718896) (lf 8389566517) (lf 8389566517)) (lf 136348368306228)) (node (node (lf 11745452195) (lf 1135009369001033786) (lf 11745452195) (lf 11745452195)) (node (lf 14564262040) (lf 7674539165976971395084) (lf 14564262040) (lf 14564262040)) (lf 141304157634800) (lf 125353251864672))) (node (node (node (lf 1384601) (lf 95662746550318) (lf 1384601) (lf 1384601)) (node (lf 1515577) (lf 1080990361923141718) (lf 1515577) (lf 1515577)) (node (lf 9150666052579048063176) (lf 1153022669609173012) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359063)) (node (node (lf 2214797333) (lf 1035940071326974004) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 140752723296278) (lf 1630279) (lf 1630279)) (node (lf 62129454063665) (lf 936852087324147744) (lf 62129454063665) (lf 62129454063665)) (lf 783720902088310828)) (node (node (lf 88253503491431971867082756) (lf 8456405046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843434513) (lf 1022438074040942648) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 8560280143281303289912) (lf 7986798647) (lf 7986798647)) (lf 131950321729590)) (node (node (lf 6936768500368374268044) (lf 1080976068271833164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 68725718556749) (lf 7231952416195958210572) (lf 68725718556749) (lf 68725718556749)) (lf 3162383) (lf 1135032459349426276))) (node (node (node (lf 918828891447050372) (lf 918829987938271278) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11585104751532957843482) (lf 131949851967584) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1941731) (lf 1153035863748902932) (lf 1941731) (lf 1941731)) (lf 3457381)) (node (node (lf 3959644179) (lf 131948912214068) (lf 3959644179) (lf 3959644179)) (node (lf 14564270279) (lf 124807187529760) (lf 14564270279) (lf 14564270279)) (node (lf 9445818464107210014896) (lf 1153049058693939232) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 95666437521454)) (node (node (lf 8486285992611741450374) (lf 131949851967542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995625029) (lf 1044959920871243838) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812360920) (lf 8117540277710028996676) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 102263507894330)) (node (node (lf 8781505959783715651750) (lf 131948912214094) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 827491) (lf 1153006176531857422) (lf 827491) (lf 827491)) (lf 3162407) (lf 918828887084269612)))) (node (node (node (node (lf 172037) (lf 94564443078700) (lf 172037) (lf 172037)) (node (lf 132503030833297) (lf 6443155540) (lf 132503030833297) (lf 132503030833297)) (node (lf 108203214782563847118798886) (lf 6493974571253223391252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522871)) (node (node (lf 14027202705) (lf 1135002771931267118) (lf 14027202705) (lf 14027202705)) (node (lf 4228309039) (lf 1022424876948422668) (lf 4228309039) (lf 4228309039)) (node (lf 7315497005) (lf 846773497304055834) (lf 7315497005) (lf 7315497005)) (lf 3424627)) (node (node (lf 1279072873855746060) (lf 131949851967540) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 44535388921869) (lf 1022418281623388198) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 7231952435987167510576) (lf 2023603) (lf 2023603)) (lf 5637570565)) (node (node (lf 15637749925) (lf 1080966172667183162) (lf 15637749925) (lf 15637749925)) (node (lf 53332287348821) (lf 6493920523659648335884) (lf 53332287348821) (lf 53332287348821)) (lf 139104127525053) (lf 125353251864660))) (node (node (node (lf 1106053) (lf 1080958477025542188) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 1117024657037197396) (lf 31339638579237) (lf 31339638579237)) (node (lf 66528037642341) (lf 1153012774004375572) (lf 66528037642341) (lf 66528037642341)) (lf 3440973)) (node (node (lf 83418980840614172431630340) (lf 102259816349748) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175925618933792) (lf 1022421578950361108) (lf 175925618933792) (lf 175925618933792)) (node (lf 7584210991) (lf 8117306070738196004896) (lf 7584210991) (lf 7584210991)) (lf 3441021)) (node (node (lf 270361) (lf 1117004865827602486) (lf 270361) (lf 270361)) (node (lf 8707854109071898132620) (lf 140749300326448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980582645) (lf 972880885953790008) (lf 16980582645) (lf 16980582645)) (lf 9060728884)) (node (node (lf 12550758539) (lf 1080966173606936634) (lf 12550758539) (lf 12550758539)) (node (lf 1810635) (lf 846764700271378444) (lf 1810635) (lf 1810635)) (lf 3162371) (lf 126452763508832))) (node (node (node (lf 1812062219) (lf 1080959575597170734) (lf 1812062219) (lf 1812062219)) (node (lf 3825639449) (lf 136347898544214) (lf 3825639449) (lf 3825639449)) (node (lf 9150666052578913616040) (lf 990895282047385620) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3277145)) (node (node (lf 5972959257) (lf 112158642372660) (lf 5972959257) (lf 5972959257)) (node (lf 126457260597382) (lf 1022413882771505178) (lf 126457260597382) (lf 126457260597382)) (node (lf 13577312605488242360368) (lf 140750106132512) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 918828890909671468)) (node (node (lf 774711505958748292) (lf 136347495612470) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 132505178579145) (lf 140749837393976) (lf 132505178579145) (lf 132505178579145)) (node (lf 66527500640313) (lf 972885284268736580) (lf 66527500640313) (lf 66527500640313)) (lf 8926511158)) (node (node (lf 8707709974640019669132) (lf 112156629188684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16980353229) (lf 855787292689154060) (lf 16980353229) (lf 16980353229)) (lf 3162391) (lf 1080990363332509798))) (node (node (node (lf 783705509597364358) (lf 95663283617838) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916399648923) (lf 1035953267077333092) (lf 103916399648923) (lf 103916399648923)) (node (lf 1958091) (lf 1153049057888632852) (lf 1958091) (lf 1958091)) (lf 3539303)) (node (node (lf 12550627467) (lf 6443155508) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 1022435873407041568) (lf 15638012101) (lf 15638012101)) (node (lf 9445818463007429755056) (lf 7010555471708161441828) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 918829990421299246)) (node (node (lf 1384489) (lf 918836584202731578) (lf 1384489) (lf 1384489)) (node (lf 51133264076821) (lf 1022438074846249028) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445854497302006923448) (lf 1153040265822011472) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1035940073407561804)) (node (node (lf 8781505959233624260750) (lf 6443155534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1859779) (lf 846777894545326094) (lf 1859779) (lf 1859779)) (lf 3375405) (lf 94564442865708))))))
set_option maxRecDepth 524288 in
private def p22665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39c60b3820103d139be6178bc7021e326a720c44d099a13da6f2c58d1ae337947204d699ae2101c6b446478d2a191a5d9cbb3177e043c6494bb3821204545d94e259c4a1882733c6c50b8e0ae270ac5831c2a163268cc16703ed19de0aa86768c07055430143b9805610443eb8d191cc60ee4733873b0de210b433b875a9cdb1b4c7094e6b9c8a398233bc49907ee14ec11782590816091433b86950c2539a614a82829ccf346473186f1005610443eb81550e7539960d58e3a9cc70094014821b035e076a301c53b07ee126410181a90816071433a86ad0c0534661dc844d0fc61c44262842d005610443eb83f71a321d6c2ab816f083e19f434a861d1cc21cea2d8c2030b613986117825904a1181e36486069b6b05545864d8d83022caa68cc2a30fdd3456012802909ee12040ed4c35804e00a405e8295186933e6014802b19f234642038d149a37133421343b987721fba3c8ca3b0c5d0ee61dc879099f70f2c6da47cb87ee00a40158cfb083e101c68d45b1835207a21dcc3b90f9516be2a88de8877316bc26783b909e916be26385850e221d6c2a982ab0b621b1c364862f0e220aac1dc85af09fd0ee6024804f07720d92208c3fb08210ee63e58791069a0c541dc44118a82114420845af840236321dcc4c70b0a00940158341077238d42d785a90fc60a8c2a283fd089a1334213871109ee07ac24443b987921b1c36486630771397e34a8676883b130420e45cf8d4a173c01e4e5d8cea1ab435f4e5783de05da32ece591cae15ea2efc65d0d6a177a72bc0ed1cad1a7635e869d0a21177635b85dc8bb7183433085da9cb70284065461b8d5a186a34fc6ad0d3e14422ebc6b50bad37be14e82a112610e5e2aa83971bde107272cc0ef1caf026c02e4e558c960e2a729c7b70f760172728c03d02b217c42e64e4f806a07fa2f9c6a50be51f763ec87dd00b939366c982b8836b03c402e41b19c660f1c244837306e206d40d8801a9c9708f411d83169c93161c153866a8cb31ab432c46498cda1922723c63b0c55391630e8e438d2a19f26f5c587054e37aa720c6c70c4238fe2c285ab0a1609ca71eca3b0d7138ee2c382991bd538e670484889bef124c6fb4e378d7a1992322c6c90c8910861fc84209c6b153c26085a89c67120c29083c69c630b6420e4e2f8b360f1a716c4c91c41383e10182bc9b170d3421684f49b0b06fc1448d8b0476383a2e8c5d1007906fe24381bd037e36122e4c5c90bfd38ae08581c68d1712ec2d444738d1611ca714c24d117117062e086ba9c4f0d4426e4e258b921ae42c64e2383721222710c5850b5d387e26385ae9c3b1aec35e86308cd7154c2d645c58b8a19aa70dc4bb0aa616a21dcc14307dd0ed61cf8398844f0ed402c83b88447089c02982229c33126c2c54e17899216142a982ab0b55162e2c2858b1c2b37c4709c5850a9e13042d545958a6a1652708c1990326104a343c5c90d0e11ca707c23d06360c6400d4317862e0c4c00d4e0d851a12c40ec4e0b841e136a33dc67b0d9938261ff84010035381e2a885a89c0b1b04320c6950c81380e2498351061201bc19540ff81f603fc00d4e0189b637fe35d86bd0d2137f66c8868e9baf12cc6eb4dfb897637e62c285aa9bef083c26e4de78372379a6fac3fb0a8612a42094df387f612b46eb4df19bca1b1a6f1c5850352378a33dc6ad0cf509a6134847288430b642104def8cfa1a5432d4ded812e08a26f1c2a3040616c46f181e89bd708cc1394de986de0e5a6f3c103051516a62c285a89bcb1b2435c460b8d2a182a6f1c60b0d2a1b3a6f0c03902ea13446e240c1804a02ac06045d18d1a17426efc0290326052c0b140ad8136051a039c02503a601ca055c0ad0156149a6eec4cf00f201cc252806703761222063c027018d108e1fe84230911376601d8dd8859f0fec1ff82ce9bb706540c981d89bb30b1416d4dd7836612226eac039032e01726e9c0a90181374605480e90181373e6e380751b9b06bc2598dcb862a122267bccf709ae33b26e4c1d30455371e01280728be31adc2f84dc5832600e40a58178865b05541964dc3860601726e0c5c30b26367e35c863f8b92188434d827308de14422e1c46308d21444139869f0d5a1892053c0a701890cb61ec82cb0a7201bc1fb840d0cea170c301863f1b3e11c41964dbf80a20eda52bc14307d928ee364862086cf369c1f5436386c601541b34a15950e050c50a86c714ae17243318a3a9b7b0d3c1f74a3b9b7a0fb41cf8a3a9b7b0f3c51d4dbb840636326cfc49f1b3d36e612c82ba9b6f02f41c54db5873e0faa6d9c3fb082136c62f186a50bb136be0a98201038936b618a83c6942b161452b8a150aa2131c2d44dab895e0c542d38517078d18e636982bd0b8f171c31c4da985fa15da6d3cd910cc536862c8846904e5366e29b849d0b19188e2c28da10b921ae46cd86230b821b2c2d685af0a0211842c64d9b84ea14146cd4da58d96368e35e86229b43161431086c704ea142c2d64d9f80de07226cec23104e5366e13b84690b191a2623986cb04d31af4344426784d2015c1334d99874a152c6cbc53104c215926cac20309920a8c15c85ab1b2718bc6c8c6c90d8d363e24e85909b1b050c15e4d8b878e14941444d8987960e1a6c3c0f51b0b0f1c1b883730035116618482d9068d115e22b805b08b1) (q (ReplayFast.packedGroup 6 0x3a4e29b858e8b9f173c2ec4e9180ae0eea1dac36f07693a3e11982749c73185c2884281820e04141408e389d1b171435845dd8bba1732745c4ad08313a2629a8e8787b6163a742c1ab04ed3a061b783869cfb15441cf85ad1cf7369c1f64e738a6a0e7c2c7862107d939b636585c10b2539a624a85330b25398e0328dc69c1b156c7064e5b893a0ee272bc3a507d938de21682d7084938362258de5884a10a423a84d11bca38340ba4e319be20ee2712c4d10849387e05e838f0b26384632986c29c1b052c2094e0785820b6a6f1cdf90d3a1b2a6d0c4a91b41377629f8d0f060a15ea6e7c1a508b5372629684310ac52ee624b8bb89b8312742c94d8985960e7c1b785391b1136862a18db29b3b12bc2d04d958936164a6c7c4af07be168222cc34f08b1343e29f857898c7068c22d4bb98596056a364c3a10ac11af62c18dc08433160c6d040938432024a35bc3fb18c50e5e1fc83968183039c06046b5804a3772356c0251b9d170e23285c28d5716146ca46a58aaa38c2351c4c91bc5116626184588d430fe46874695822e2ee2349c5871b391a360178e5a883b0fe420e46798072395a339c5831b1d19ae2c2866a8813025c6e442778b0e09da0adc3f708110566010815882af00840ad40cb8042055a064c02f019502fe01780c880f7007c05f402d805a01ea03ec02d00f905ce018817282e300c40b8415d804205722d6c5850b59107e1fc841e8c031af430045eb8d7a17aa326c6bd0c9919b635e86728bab1b242ea46578d9219e231dc6c90cad17ee34685fa8bf31a942fc45e38d4a178a30bc63b0c2d194e33686528c8719b432145ed8cda17b2239c69508e51a1634a86928d071ab435546118d5a1842327c6ad0c9d19d635686748c5b18b434246618cc21a0a306c6610c1917f633085fc8beb19842fa45e98d6e17a2003c6b5000d17de35a85f68a231a8c288469b8d4214422eac69b0a2100f62ea803c8ba7174c01e45cd8b9a00f22e5c5cb007918ae315863b0da637e26f3c5851c3d09ce2c3827284eb161c13a45938b06164a2c8c5830b21102e1fb840a881b0fdc206432d893e0cb268dc3fd1a3537860c98de080e7025c0394de587f638426e9c1b31c1937462638e069b57009c6e84d9b804e374a0bac03902e905de01c817682f300e40bc417d807205f2170c03b05c10b7601d82dc85b700ec16d42df80760b7a0bdc03902f5058601481609ad30f7c6d54077804a01da03ac02500e905462008150858f0ffc16340c5804e031203fc03500fd10ae1fe842a814f009c05340cd806e033203cc02500f1030e01380c288270fec209441787f6105a214c3fd0851109e1fe8426884b0ff4212415f8052057a0b1c02902c505960148164859b00ac16642d380560b4a168c02b05a10b5601582d49a23160c6cd441587f6105220cc3fb0831104625084108b7f129c73142cf80560b3a003c5bf000d01ae29380b5090a120c0358e089a1f130420f4093835e024c04c81f91b8a076a671c5150a3615da65fc035007207e2632c49902aa0712631c401090a058c0ed45818b020adc651810b17a5160662b8109195515fe6748407197d144e2bf85130b012f9e5f38c69022a338a614c0ef028d2ee6084811517712fce28f851917e315dc2bc80f104c91e2e6158bf1068a30a23bbcbc1184a046c671476f97e631941a28c628d7718ac31d8e6c8c3f0fe426285570c3d188671b86ba8c3f05bc20f45c98b0637922d5c5c90c41163629984950773160c2c641ef87fa39ca01fc03f1cc60ee42c1802b0822187c3bb81ef0eda1ba40d5829d0ea6154c6f5862b0c761b4c2d584c70f1507be1dc8777007e398c30f802b0822125429981ef0ede0a8414e87408edf160c24a85330b1a1ae43648621005200ac70a8d110ede11346b441ef9cc6160c2c686b90d9218840158411052e38543b783fd0ab607ba3b7ce810dd639943b74777877200fc731861f0b0600ac20887770fb21bcc3af84950a66389473246c7855a379a30fc3b90c3e1cf401584110e5e125429986c70ab61cc473e87168d8f0ee401f861f0e7a06e42c1802b08221cbc29984950b1a1ae436486c71cc6343c734804b009a146438b8265054215e4709844d0e61343e14b8e130e620ff40f746058d2a181230fc03f009601341328e63052a187a33ec2a10db507be267844d084e07bc720461f804e00a46878c610486350201fc03f07fa0ee401584110c3e19f439e467f821e2b6230fc03f07fa0ee401584111cf60ff430f403f877219fc39e802b082200fc006804d02ea39cc33ec67d1d070a8415186fa8cfb00fc026800d02ea19f4384870b0f9712542998e148cfb1cc4264854f1c261b3c34a867d0e5e1c5c0b787ca9d031d4c2998cf8977b324460f810f177919fe1dc802b082200fc006804d02ea39cc33f8e7b9cf604f429b8e810a6e160c15184c919f2154c12c85ab1b27364c15d4e7b8096013413285371cf63a0638486fb0e1639fe24a8e7d8542385273dc537004e00941518cf904b2335462b8e79822a2f7267cc7530eaa125470a467f807e013400681751ce6187e015841100960134132803f001a05d43af87130fb21f9414f822f04b20fdc262855702de33e4128842d0c3e107c31d867e9cef06b471d458f8b06163a6cec1ad1b3939d6617810f178d39ce226855b1a35) (ReplayFast.packedGroup 6 0x22c3e085d10cbe0ecc1bf8217157e1f2602c80c68f830fec1fe87b90f8210bc3e4421787f60ffc1be82d116e101ae03582171bb938be078805d03423e126eec29d16f10d0e28d851514ce30a42bd42179f060ff46ee83ff05ba145425885a107be3e041a18485096238bc10b8f85833a076a1a1c3fb0a3611f424283fd080214540b181db0cf2086c1a18bf09f033e0c6ee851b08fa121428a84b1004a074c65f8f8109f63e1403a806103f23e1c539805717e13e1e6ee805d1baa38ba7c2c51b07f60ff428a805308b62fc27c1c28d055d3e0604c83649bbb146c02c805b04ca37727bfc5f70b9503f608080fc9efb06740b140fd81fa3822717c5150a3615ec7178d0e9ef72bd45778243156138be02981a3185236a65828b5d056e2d02035c28d00d61dac5bc4a6794da3c8a3b5c2a112591da610d84f680d70a341fe89b10982153c4628297026e04e40998df90d9a184430d829707f626bc29d876b0ed2146c23e8521090a148c28a892d055e08bc12c8251048e059c05b81f903a601aa090c28d1372283c24185210962048407a8e2f0a2a1684533851b07f60ff41ff851514d20f7c17089eb1b5228d41658b7a94cf0ff45388a5105b2284a090ca0f07f60ff428a84b10f9a1f3c48a8a7114d204842d085b314ee10bc5338f790ae229cc0638a35017a2b1c55c8119056e2a4c0e98ab69ef32bac5cb811702322b245528f778152018c7044a679c66048c1fe8a7107f629a453b842f122a2c0c5398d9b14ce2ac2539c3fb07fa016402b845a94db014c04d80950d6d04862cd8aed0b3624541188a0f024229b476082b505662d045ae81d31b562a9c08a8aca94db0fec53489150a76146c28a86250c22299c12382570af63b7c56541218b3629b40908b79053225b2536c59b1609299e05e8a34941f0a342588911136a299c5398f7714f60ff4536847d0a9e0a742608df90d9e1b2c7218da30d26227410d84f7149a283c21686a49eef0ff453684830a42166c53d854f053a13046fc8f758d96368c76080f5078d299e1fe83fb09aa115c5368a67085e16f45cc4f73860613c404f83689ee3150c2d34f6f853239943c882bc9edb12ec2a38df89ed712b46d940cd81ca03327b4c19702f13d9e20c819f1b6521c61ac835510e13d960758d9a9e7714b479d4f63812e027c19e4f358752151c79a83ec89d713ac27484889ec3154c6fc4f5583de390427f81951ea93ade29f8eb689ff133422684f489fb13fc23a84fc8d4b0fe43524f5f8a4a0ef41e181bf0515338672d8dff1c15334611785590ba910e60c584389993332467082b119a13d766f88de69eb712bc7acc3df0b4d3cf624c826102aa3cf27abc42f0972382a7aac09f04413d4e6fc846d04e50dd630886830d3e091c1ba85649ea3083c0e24e0b8926382a7a7c6870bfd3d36783822f1c7136a616a82ff1b513d2e11785d49e93112c2be4f4785b237443678647068d3d1612b839d0af51a5e3c882b88c87190c34b4f43835609ca7a0c5470b51219643286ce9e673ccc247859107b6222279fc48f0b213cce2478f328cdb19b43484f019e021b3279ec40b1e72158a79dc43f02b53ce633686a89e6f36446fc48658d0a136a42ac865054e215279acda70b513cce1ea85909e63219c1538858942b2854535445588aa00fc02e4f2f8ada15a429340b38486032a058c0cd016602c42934e9d88ea11fc19e434388b63a7422f433b868611e419d4f2d847606f41444f2b84860e04479460d8ba6183410a493385460a6c14f8932887300c40108149087205cc2fb85ef0b9611040ac4f2980b63c9e02c82649e4b02641b44005817e00140b84f2381da051a790c36900b2051a728ca3b0c5e0aea21cc021087210bc7284e01891e380278fcdb91c3a3c762478f1b8a6e0ee278cc2bf09b63c5e34286349e2b0c5419f414d829a058a0c9c19302e93c4e03180749c7f364451d8e3e9e2318c43178da31b2238fa787c5870a0e11cc31386cf1c7d141e283850d1e1b37e4785cda504e53c260cd81629c0338042c94f07845e3c1612c82449e0714d41e6858e9e031a0c2b14eff94ce0e7c51b4efd88c237e277dc5d50d4d142e285827297f303a4137407d80be01f2043c08d010e2fe261bc01f0046008461b4ef98bea174a330c5d30cc2111a77bca7b086229a2777c0531ddd3bd624e853507713bce77989210a7a290a779c52f0a6223f270fc5371c3d3bc62a78e130cf61072777c05104d93bb602c826c9dd71a0c3664ee98292032a773c02b004a0cf2772ce211dc7369c1f74ee183663b6c75b4edf81d6031a76ec1b3050d3b6e28c82889db337c42c84ed7847a0a2276acdf10b1d3b4e1cf80bd1da30dbc1c54ecf812a01e2766c4c91bf13b2e30882469d931844763c53d1d8b09641178ec3817a091a4f0c34f13c13ace2e283ec876b0e7c75983b4881b125c2064ec1846209d275fc4c911353af62a385ac9d77199c1f64eb9874a0e7c51f4eb789620a342d14eb589361642759c3ed0c76198a758c259045e094a4c9c993069e2612757c1550a76102a756c5350b1d3aae23485929d5306bc0fd4ea7835e1222206c2cb08193a9612e85649d47339413e8c9a9d43164c6f885ac9d3f19343654e0d8a82383274ec55b08553a6e29b85929d3305bc0f44e459c8a094274bc3f90aae1a7a74ac42d084d))) (q (ReplayFast.packedGroup 6 0xff41fd855d08ba2e1c510c3fb07fa288c2188a20970f2e5c1f28b0296e72bd41f28b56969312c446a843300d615741fd83fd08020ffc21a8c29028e016402b80e702c61174574859b05a22cec1d283a9144623bc510843115cd2cee5c883fb16fa2c545a88ac3171e101c1218aeb870623ca46ac06b0aba0fec1fe84010962235421a8adf14da30a40a3805900ae039c0b1845d15d6166c5744aeb89060fec1ff82d106722bac59d8b7d162a2e1c5618b8f0646101c1c189d49677157c5ab83e316992bae5cb8b8b07c62e42574cb99158f2e542af8b5c91af09845ae48d5946e2b1c03584b10b36050c2ae83fb07fa2ba446a8e9108b92356574855d07f60ffc581826715ea0b4457e8b0109060ce457d832304c20fec1fe88d708622352574cafd1602157424183fb0802016402d830505fa09bc0b18b0306722bec57a8aef080e0c8c13088d4958f1ce42cd8ae916022b1c57f4ae995d20fa41f38b8e95d32e241f28b868d6f0fec200819f02c50d0e5c183811729048657d838115fd01ae090859b00d612c435b834295b30fec1ff82d08d6f01245368a36886701240298099013e1ada1a1c4b100d604842cd834308652b5e1fe83ff05b90d0e1a18a3782862c121a1cadf0685283e12b82b8922f155c14f861f02de39aa39ccb95171a0fa458246bb80a6015c10e81a5028e36a2219c1210b3601ac1fd83fd080212c40a18b05086a2b7c5368b5d028e015c07080e702c62b5c5658b1b02f2090c7148b2c824301ac28a84b10b4210cc2d989170d76283c0908057028638cc6cd8ab102362a5c0ea8f7b0e71048610e8053009a11f42418521090a06940ce812109f2076c0a183c700c601d41998a368d770fec2008163122e0ff41ff86bb04de0164025845d02420b440a18a3787f62c045778a3715f51aee48b86ba958f0f8c57e4a73804e3dda39cc7370e7229ca35dc6bb158e23e235dc3fb0802058c241852115b21aec0624ac7879e283a48bc3fb07fa10041ff843515be29b40a3805900ae039c22e816305a2245c5738ac715d2254a48bc91711f12b1e5738ac704b22c2a48bc3fb122e0f3c5bf8b17080e2e5a219c5150962168421985bc95d32b1c1e78b16958f0fec5748ac7158228de1e78407146d2ba61fd80bd04861f0451b4ae796322b241218b5895bf0124025814695b3050c7bd4433896201ac241843300560094024804b0682051c015804f07fa0fec026845b004a00a4507814315f62bbc54b83270efa101c5814433896201ac2218433141d285607480c6941f050c580443389620a3428a85a1088610ca3b3c133078d10ce219814307fa1d9c2b9856f1dbe2bd45818ab1141e2bcc1588ad9142a384c3658da3079e267c47b81111d812b6676f8ab107f60ffc26b8afd06020b4457d838315b223cc1d881d51ef52b662038aef03aa0ec2507c1d307611d9e57f83e3079e2b7c507829d0ece29ce07e8e32941f12ec57e8aff0a360fec1ff85151c42283c36782570d0a15f42168a7306062b6426c80c705a207542468ab115f63cac5774adf87fa28544cf88f71c6a0a7471986cb01ea368c7604a0f9b263882219c143079e197c21946bb81520f1a32fc3fb07fa28e4520842f147910ce0908ad90ade2bfc1f18afd06063c9213ac6cb1b4609d210bc2a90d761a4a090cb971606043408b8b7515d62b240218d9a80d70a342588a0f024201ac2cd85b30866085a221c4350cbd10ce1fd83fd009e0134012845b0885085e10b843315be197c56c851b0a2a0ec42be8a73018e2a8e5738aa3022a2b1a573c11702322a4a32fc51b0a2a29b432f4ad996022c0c54b8a730226046c56c8d9b15612b7e10b843303aa074c56f8ae68cbf197c0a38a730af92b9e71981230ef62c0c2b78a7315fe366c7bd8ab106fe23c23b5c29d0ed52b7e09e877b0f8e29cc56f47bd9b3604343de8ae095bf031c533c11714cd1f1e5ac82b7167910ce28d8515085a10cc2be829d0882197c1d881d503a61dec3e381170f8a1f043de82b701d62ada3e2c3fb07fe1f12533c7bd15711f1e1fd83ff15de101c57d87c585fa0b423dec10d022e0adc3de47c19616101c5a447bd956e366c56f477b96022d5c15b8b3a8cbf29b461443b187622c04551811502162b1c7b28ae887630ec454b810d022e2a547b28a9287630464089811b15b23d9455842178ae215cc10b84350cbe10cc14e83b08cbf2c0c5cb81191549110e24183fb07fa00ac3df87b70f8e0d04217877b172e2a941938b80886b299c0768049028d10ce1fd83fd136226bc21789b28763095c1fe83b116022a5c15d86310c5e368c6c88e13136224340898ec0842f095c1fe802503aa074c5338b73042e377422083b116022bbc15d84050c6618c431786111b46364470989b1121a08c41facec10767044412343b188821f0412b83f507fa0ecc3e289b3121e29ac118853b027e05042608e13086610d42e886cd0d96197c3088da30762091c7608111171d1106241852107f60ff44d7890b14c63dd470943b389760fd41fe842f0882110c4d887bd121a08c429d813f0282174432f83b1171e043408b8ae71b562b0a1d8c58507620ecc2a8836f1bc537765818b97021a04cc5754b75972e04347bc4b7387f60ff414e89b1135e26cc2178b03056a2cf210bcb75161e2cd45bb8b7315f200840c382f101be) (q (ReplayFast.packedGroup 6 0x36fa0abc1810292055a10ec36906ca12941a041d1813e370a057c05f005901ae258806b015e004c10e81d085c707640ef809700e9074624283fb0802074403a8053012e1eea10ec4b10a2a01ac7ac40af815e12c428a806b0b4e03141e0844083a312140e8418b92da0a644dc40af8962145403585a3015e16cc0c584850322110a0e8c1df0bbe07720c5c06b15ed057606880a1017d03ce2038b0c81c3062c6c68b18815f01ac13380e10bee03cc03580af07fe0fec0ae82d10d76038413381d108822d1476f8b6d161a2d8c5b484070abe3bfc52940f3815e03840358ae302162a72057c06b090a12c405780f303be066c0ee40f38962121403580af1bb6014c1ff85150b4e057435d80e10b4611f41fe8f13066a03cc0cd84f905ba0eba079c48503b208742de40af8962145403585a7015e01041d883df1e2502be1fd84b100d6121420087bd015e025c17140af896201ac133815d01c204f4242819100ba0ec40318a731c1202bc11380f2876312c403583fb090a1004171c16303bd0646014802503bd057635d80e104ce12c428a806b0b4e011c027805500b2016c17187b90f7a07045b68b45032203741d881d100c63c4c5398b0d1c120cdc19a83f50f6a02bc5b18b67159a101c046802f02b90ec66cd83b08f7b12141fd84010f77058c0ec47b980d603843e484408d77038413384b10a2a01ac2d183fb07fa115c27785f7968a0adc59945df87f6100478440e1844e038221dc14715e9038603580e107f60ffc168805500b2177a070c4b10a2a01ac2d180e10b79039e04d80e7028d087e09581fe81c317dc13384b10a2a01ac2d183fb07fa1004277821d043e086c0bb8af7028e03840738163168a0fec3da843b162a2e445be8b2715a6101c12688b6887710ec35d88b9164a0934568443b8abe10ec1d48b2b15aa093445847b5957a090c58646bb87fa23e445c891b10a20e040b78ab48bef12c4242806b03b20fec200816300a6015c2efc14715ed17365b383e916d1062e0c58185160d057677c815c8043008c0108b1088832af40848ae2887b3bac70942d3866e0b4a1fac01f00462b021d8ca9d022a2af21d7cb6716420ff45b68b3316ca135c20d814314d50cce0d0826c85eb0bd416e407f80c201fa191c2f715ad0c0e07882f707750bee07380c6827f03242ef83ae816702a4062406b89060fec1fe84b100d61574199813f05f60fd421d8b0301661174182830305fe2bfc57e8afb160a166c580833906460df44e940b380ae031c09f84b100d60ccc17d83f508762c0c35b8aef03322bc40a4803103462bcc57a8189004215741fe83fb08ae0ec40e08ab11ef6036405985ef0be2097415886bb0bee13b40b88afd122a082477882e50b9910ee2ae83fb07fa100456f8a6d028e016402b80e702c611745738b59086b097445a43f585f604fc199806b07f610041ff84b1085a0fd457a8adf14da30a40a38ae916a2016402b80e70b36058c55c8b5705a20dfc3e08a2a87eb0fec1fe83b10862098448543b184c2243217dc13f066601ac2ae828d08fa0fec1fe84b104ae10d40b68aef059e2c0c1d889b114c62434296843f080e29ac57d83f509ea0bec56c43f584620ff42cd8b0114e20a7415d86330c6218446d183f4876304fc258843500d615741678b0306660a341fd8431160a26bc2cd8440859f0fec1fe81a51dda117209fc06b0aba099c09f416d87f610047be413f80d60ccc3de8141027e0b3c09e83fd0762166c5638da91dbe073c0b6890d04c22a6c08a8ab882db0fec1fe8401038210c421d843d0f76242c3dc87b50b9a087410d82610be205dc44b8b0b02b205b458f43b1827a0ec43e381191542157c54d47c796ae157c5c747bd859e2354199806b09622a943de87c716b209845cc872d0e56166c5ba47c78aba06845fc811515911ef624283fb0802076c7be87c6859f2354199806b0aba12c40ea81d304ce0b3a3ddc431086e2992220cef7053a11023bdca3b0c1d0b3e09e847d07fa36a43e3859b0ef61eec218843f121a29ac13087bd09f21f0402c82ce8f770fec48587bb04c2045c0868ab914e62b8246ac33300d6157423e848307f60ff4258845711aa117402c830305fe09bc533859b09f6074c19e8adb11ae234a56dcb8d17060c945534a678aba0ff41fd84570a2a168427787bc91ab299c035855d07fa0fec46a4a678346069402b87bd827a1dec3de813d14ce1dea46ac4570b361aea219cae115b6090c557433380d615741fd83fd11aa0ccc1808b8908652bae2038afa944301fc157813a88672d24219859b146d10ce1fd840111aa0ccc180806b0aba0eec02b816301e23b7c1ff82d11692145425885a115d628842198ab9022e2d5a575cb031592045c5cb443387fe0fec168848308660d040e98a210ef6045c511c2b7156d28861fd8afb15622bbc5808f7b080e2baa219c433090a0dac27981db00ea018c719433396922354035855d07f61004510805900b60c0c17d826f02c62ba4063859b16762e1c2af8b72859f0ccc1674a21969201ac51083a914452e2622b84ed0d761172510cb4900d615745108b8b17122e1c2af814304ce2bd25c3cb870b362e625c4c8d500d615741fd83fd17112e2e5a48a229713115c27686ba94432884511c14315fd28861fe83fb0aba11741d28a230b3628845cc4a23874a) (ReplayFast.packedGroup 6 0x9ca35ec36f0d793dae17d8c5e9ec310b47b04f67852a0a1a7b0c2570af92f160878bc49eb302f439e4f479d8a1d7a7a1c42d059236ca79ec1b9055a0a1a742c83b085e20f2212c55b084938f671e8e5a8d7b156435e4de38356083c7428de31dc13cee01c803b085517ee0b885fb0bc93ce62a6822f06e909562568414846b094c12a823500623dfc0b94e9587f23a52055c0ab018906ee3298614836f06ec0db801a9e570d440fe4f25870233ba747c2611e112d5614c8e8e86ff14bc308868306ea091c2b2837f16a905060a0860c8d9314bc3644ccb8a5e332a784c2311d850b46168833a9afb004c06143259afa0c945f646c98a961b22780c605038d1a5e34b8b869d53045415e41f5835e07d4754814b03b13a562aa869e98a7182c34281e909b6059c74a43758a5e0dd2627c2fd05990df6627837d18a5075e014802503ad37ae29782cb1bd63ce4580431f863e1372336c2cb0cd9372e2528dca9dff01bc24f81c697c7317c5f1811519b511ce24f84729df306841104ee98236336a627cc5306fe0e0c6a5437d989e0df46284e27897a389a30cc3f90aae05bc30c4e9180ca01d2706c38318a919b6246843f160219b426d4097812e01e2650c47508fe0ce260fc0bd18952f9e6508c1f022e2f9a648c4bf09b50bfe225855b084d0bce74882ff05990b062a0844b1c1a104c20b82f3058212ac1664be7983e0444648477797ce1ddc08b81191749307e607810d183d332e2a583a10ac932866658c4702123282453c8a71dd220fa775ceeb124209644bc4ef1869a0cea776c1a30455229e1078203114d10de21b8a7e98a7354c62983811a9907d60ee87bb03e93bae130825d11793aa60ee87bb1d513ba610587f484ff149413f83c685ff3a4402d82ff02be104a770c493038d3a4620c8f6702bd3a060dc82ad0515018e03180769ce3382c343868e8c3b09440f4860b0c39346e26684f91ce2346a739ce73053a0a644ab4e73934a0a844944e6d885a136a735c20b10c938ae2a98d91147637e42368e3a9c53151c2a989529c0f080427e4dff892a14cc2054deb887e2b4a6f0c4991bc1378e08582bc9bc3080c7158e0e95a715345694ddd862a375a6e4c4a7036607626e1c43f1e023db2432c4bb091a3db421f88649b7f12ec10783f49b63080c0d48c649b4f05540d58f509b370ee435c8a3b053a154c71d846d1715363626781af0436129c0fb8ddf03b1119e35c846d08cd0be60d784a709110b6e17c82da9b0f132410586391c412fe61558b671dd63db25c5ce311bf12e2678d8e3d0d252e1e1188f4296cf096c2a6856288ab114c22a46898b0a1a22568c48f15a10ec60c483b096cb14ec79e4b49879a39ca315c5530c55214629a8850814b123c0524b3b80be1ed2582c4c71e8d141e235850695fb08cc57e4a6387be298a3dcc5491b91024604887b8830306047744b01891a3cea352c4c30d491aee1468ee0810f023c04346a18a9e1a82346c0d10d1910762a7841c8cf3065433c440983421022030c0610d7501fe048807e95ff0bcc703414b82963782315c2a70c5637aa57ec1ab054e09ca573c44b089216f2344c3f90d12384a56dc20b0f312b467368f6088cb1194517848f146612444e983df15a12b4e12e856295a328d42328a2f091e28cc249882111e212345158a53051a266c118846108d20a74139891b9c8e246a3ccc29b0d2e157a233ca3b04e5119651a846513362b4414e8ad288cb2b6c230846513a6126c5738a3288cb2b6c230848b0f3a1e6457e8a33092a28ac2328a3108a2150420988f10a6e0c546f984cf099a222451682a30a9e37e436585c10b1e040c1e48d8503aa2b6c4fa846708c2122c18a8df3067e287c266834d1e8e28b2232cafd1466119423184610a56151c2d486cd0d9617042c783c9062a040c1e3836d11e21a7c117894e95fb2b6c2308ae7851a2ba45188afd0a8e37e436686d30c22171c57388f095fb0a844a74ae98b663ada573c1b3091614c413082b9040207640a98f07129d2b6e410849d14662b6c2d98a31146a151c57388890d5609744a74ae7899e208424e8a3315b628d42d98a310a8e126451583fb093e274c230848b08d21e743cc831507be12240dc81b70376266c14e8df90d96368c6c3827695b7208424c8a2b093a28cc2a1849f1b1e274a569cac70aa6253a568c233129d2b1e23084691e1906d60d081b48c331a7430c825080230b3400882d09543026403c4a9d8a82104a536c4a709f1299e04b88d4801703ac00580c294cb027461441d1834607420c9c14b03251dee118855f0ef6091a428c3d71d0107f61848328814b083c72d8dff09b901f603e80a510a107d60fe848103e9298e18a84af112e145c2d34a5389523dc248dc6d31c4122de45b833891af1a2c6d383f091ab018c6e348b987ba0f6c4e948b78966371c19d439785b210bc1cb489782460f1a02ec05b00ae0eda008c4ab0825002e008800b01d60c0402e41e185ee01720ebc1d708f60782428cdb1017d058e0af8f6b02c51f2616082f305991f1e17e83b68f7b0bdc16d47bb80c2024403a47b9855a01fa007c00b00220172004c009001e0172032c06500ce12223dac1e700591aee0488dc68abf0a6c34944438a560ee2220c29d035638fa1fac553054209647268df8876305242fe85f50196080c0b843af80aa)))) (q (q (ReplayFast.packedGroup 6 0x1ee2ee807a81430284153825d1c5618bc09f4173827207e2050cec5014214c447840a1854e08cc2a685070d06186c30886ad0726096c5b38247048a02842b2825304a206140a483a51c8e1a342f381598bfa17d40b987b902b10e4e2a682a70466144428386830c363b142a6825d1b5e094c1c988ee9c8f2bf472386d31c9104fe0a182ba8143153415382330a22141c341861b0c223b1412d8b67048e159412980a101a20bc41c9813e9d970ea40314ec58a5e0a9c2a6823300c60ea428386831b5d3a660d58e989d5708cc1538f8a86f30de41bb8c709d3312ec31543878a5e0e1a72ac1331ad138de5638b8a8ecf363c18a83df0a2e1d9a703c3d7169d37963088244843b129410e480f901e34444624ddf891e164a6e4c0bd122536ce1e483c69b2b12ec2638a0c9af73b2c35f4d559f2616a23e4cdb30f9237926a2c1ab0c55319e0b786250c360942083c1071071317618484d91c6e0d1a60fcdf11ba12f7e1ed8b4e96a7368c2e08eab04e52d3e25d8ad095cf161c0d58473861211ca329c65307150e1e1b78386865f01bc16584991cbe19043028bb9065e3bfc216834d1c0d10d62a584348d5b0aa426481ad1e1910d6297836f0742175472a437f8926124440b41bb8376091a196c6bf0c9e0e2a0facefd0b2507766c88a3b1ea5018e5a980630aba2f7c14681dd0b7a0cb20eecb5302060dfc0318b5317be12c4035828d0aba0774133843503660a1c1448297045a08f40628c1f0aba089c297891511fe16142a38f931bf20dbc1d086cb169e1a720eec1b31c46133c10d81f5063637240ee80910d5a07e404c8dc51bbe13ec5738a6c97bf15742dc837f07c22f7c6a24be19d32234a5a9cf9d134e0e841b788c504c21574113852f04ce2d4a5edc3d71b2907d610d81f48c470a74311406386fe14bc2ae8063052a0a3c133843517b6205c40387ff10720f64150854d1d8a351c30782ad1b223b343f94bdb97b610d42ae826700c60a3c6aa895914a20a842a686ab17c23e225edc4350aba099c031829506fe166c633806f07b22f6c03c807700a2005c0638c5c98cf1574113843500c60a3c1bf89eb1276234c4ef8d7b054202f41d082ad18cd3a66487835111c93a3e550809709f5350622085fe9a7709842a386aa995b00ac013837c96a72d4c5a78efa98bb015402882cd07760df2061c1a904063a62031c55d00c60dfc1138267086a34fc1d089df12b220a4528806f0542153435580c317c30ab44484bdf91720f644f4432d8aba099c21a8d40831736442ff410793d629a4196891480c70dfc2ae810700c5030e69d8bdf1dde01e2031c227134e0e84407898300de2f8403c807700c63b3c0288013195a3364061810918b9041e2ae818b06ea089c08388fe831726e441c818b122a14bc5c386250c223a3a79cc2a10546217275ec2a31d9935ee2a3881711a621dc13086aa9a8b157413384351ab1032e11c8237000e17bc0654b5f9f0a20cc101889a8e5b31f46c183811af50dfe79c85470b0a2d7c6a283df062a12bc21a855d04ce3e8c146827f1f4e3af436686d30b8e0ae4396837f045e201c7d48f97841e259a396c7ff0e5a083c487472d8e561cb47d28f969f531d3c3a888070d5621747d2c4cf1c4606dc1408b469f47040c6b44f39886a2454297896d1d8a185c3598fa29a8b2d7c1ef84350aba099c6a285850a8e3ce41508f9d118a08bc1bf86cd0cd53e766a28f390542151c29782330a220dbc7ce4d479a92166c6a34f39916a0dd44964b5f9f4a151c7d4855d04ce10d42dc8b5b16ba2d7c2978d411f560a8414a8ddd096e37e436686cb1e72170474389129f57157413384350b7235544ac4fa592da3e9453e4fa98aba099c21a85b9052235026aac55d0742089c6aa4fa785420a8c363885c9f4b09742978e870d7e1a0c7d1cccb14a13e862638df88a2316142884f8b958e366a6a2c52f137225b42a6825d04660a64528836f1f15319e6a28a1518cd3e2e7c5850d8b0e368c28641b79c6606dc1e34f9f8d7236447b64ef79dee29c27cec8ff06ea269a7c9c4c91f253e6e79b86b89bc306a46f04f99899e37327cbc7ff0d56213a61ccc3d0b3630e2623c59b188d0dd614e85470b0a0984118846f06ea141e31285068a2311bc288869f1c8e141e3668f5288df11bc2834f95854621aa7c9c4c711013b5626482a31daa37e2711c4cf1c453e4624e8b8a85f3133c17c4f8f853a3e3614d88a09df723147a5892c820f161c21a855d04ce14bc1b783a10a96332c5a786a91df61a7411888b4820b041c0828e089f171aa46654f898aba089c6a48d6d04ba0e844ac4f7186ea1afa773cf7105151436286869c8b870dbc2e141b786e20dcc0db8488843b013c0158025009208747734f878936279a7c2c20f04161fca7c1c25d053236bc7c0c6b30b8e0aea7bfc66707e53d2e6d786a70a9a3d2a77dc5870466153477d8dae9d4f12c40358ea69923082c64842d585fa0b52728ce510abd3df634286689e03082c7804f4384c22b6a780c4bf09b93a960158029083110d613084349b5f153475246c9893a396c10181a91e021b02209c4a109f236bc209438787421b247a183869ef3163c7bbc6170d89329615b8ca49eeb06a41018efe9b3f080427c45c38b060a6411985590b86367c1dc46bd846614d435e4f7183660a52286c46f0a1a) (q (ReplayFast.packedGroup 6 0x10046bd4a9f880e2a7a76dc2610f312b2e056873886870d0c5654ed78b7e1bca75cc09d09f53aae2778b5c8cff19fc5584e85809a0124110484387f6248c4218b0c9ccf2cbc58581c315352afe5878b4704862afa72ec14314e12d2e58f841b16952cde5848407166d2c1e583840716492a7e0e18a9e9c3b2104218883c9c3328f42188a4295df399c2c64aeb95d62bba2e6c5cd15ed210e542815510852a965528e1180c207e255bcab707022cda707cb1b1682070c5534af3828e2bca6cec3fb07fa0154029845a95070ff45414d9b841e209a544c3fb07fa3a12541c437087e10bc544443787f60ff421b8a829b0f146c28a85bb0af134c61fd83fd17322c6c5ae8acb048634c22fbc5f715ed360e1fd8401039e35ee0cd81609af3055441f4b7f9d2a189258bcb17080e2dfa6afc57b060a318a59ac43117312be65a38b35056e2be26a3c30106d12f1e5e384c29a63248448c84311239333e23d848109ed2f1e0318a3497772eec64d8113178d2eee08681191775330603180c08c1318043044ca78546082c6984c3d817a055461e42859dce0a125e6c027004a00a461e8bcd022a33025eac203041e1c322f1c5e30d4d2a3e6bd8592951b0c245824a7b898e3d0253cc53f1b39110e247852b1dd2110a52dc20b1c3a3c02526c1431b0d28fe22684249463357c6bc4a198aa60a847304673893a0a8c7668203035219ca4f6c7a30a6a1e0470c87de935314d476a41e18a6e3b0c7bb8e86807700ec0f049738962169a0fec3cb03f90f362618a3f13522a341e68972935328fc52d84c314620f7c4f689730da217144d48a189463130c51f83cf14b63ae411385bd1b0525ce4b98a8e936b0a745c349698abe16ac6d843b389920eca344c4c10356127c344491189620a340d98edb0b4d22763278f7e8987130c44e40c1818226d4755889c86cb024c1b2489d94f603044da8911146208c429e8649149920d628283b888431554210464986de154428845c98aae192228ccb871b4a3aba0c2c55f030a3242285c3fd07f61172206cbdb1cba1032215c5331b350ece2e483b30a0a3c2a1d9cdf90a02172216dc48f07710b1614e850a850f10ac21382c505b5067e0cf8160837b08ec0de828a81830304261889d055a040c13389691222096465381b9050e0ecc14a810d1a8d0306261889d055a040c740826712d2244412c8ca703720a1c291851f0a320ecc41a8ccf057618c42e08d1114f2351c089811117aa030462646739c1e1b3c36586050b82071c08c8672913b22744b483b3106a080c53d84c907ea2442707c4c91c1e384431785011e6d130e4b482a114f5108626184209c6f14f405e824887670ecc53c828d1c6d38b606280b31dad35261ee849b1d350ece48885370b1225a41178a7b0aa6040c13385b904b20a846a48cab055a38b444e86cd1daa18441d94e2d855a38b271bc911146202f477e85190a3e148c0558e369dfb244451880bd03660a240598e37922225a413382591895119e14e8ac71c6e119c1dc4efb9d9629ec1cf8a5e9abf166c6af4e1d9e2e0af2708ce5b1c3a383a580c4f509ee027c1b248519a6a101c682466d8596151c25d843f160219b43388e5f1b221abc6fc82b10ac50e861d082cb17b63844428443d854210f45694ef3892a10fc2c68ee98976151c36086bf0d721a143418d9109b6158c1588f6c9da3266c050894e9d67040c6d64ea185423a82335c2a10cd521b61cf8ed090c32184153886c9c5b22741518e2c8a1738842d6846d0a15193632686649d570a9c4b44e05891a0f5c1658e0517b525ce50c84c70b52154c4b94e4b89763882702ce051e5537c62a98eaa9b97133c6e54d71899206b41548d711d11367e1a68d9e9bcb12947114db78d96170474443cd9be23c0a0fac3cd0d520a840fa49b188a213f23dcc20b0f7126464c889b099f70e946cb49bd841e1ee24d4c34f19f51a2e2a8868a933b14fc2d98d8e932326746c889a9132226f252bc2a31b0d26764ce83cf14ad299e29e8db694af26a44ce839f0cc6295a4c8cdd11321194e117853d0d3917e610582bc8bc7364475e41eb885a2ee20a7c195029e07ac0ba40058bc617e4002461583a6299a051c53f0b4101ee06d80a300f5153617188fc89cf194c30a421d862a0872171c2e300c6050c1d486a91d661ac2171c3cf00c5077e0d9806b051a128c6e982e303be139c03243ad894a3a042918e4b1c45094e6f286be84a337fc72e8e68848b04a40fc41858d0a189a064c25d0532028411987690a9a157451a8143057618cc31886110c361a0c6d1825304a239945aa8e7701ee3bcc47e8f8315a609141d683a5030a032271ece3d1cc93b1608a8ee89cd70a8c7354b3b810a2cea757c5511f41103629c840c97b714d45ed4bb98a722ee2724c4991d5d319e2188a8083fb125c0fe46498466319c73b46298c9218a2723c30106c938ae2548ea483fb0b2c0fe4e27889210520fec34f03f9368625e835509b12d9e164842d1b4127260d682728f731244713476980c60ea429781431f051aa629783a91b5d087e096821e8d1b129c26787688beb0d6424884dc88e7131c23945e787fa13446e641f58d521a9c2e08d9103e917762f886808acb1a0c283453186aa0d644e4439386b223320acc4c71e6903260ac85e7019105660a48158827f06bc267821b03ed) (ReplayFast.packedGroup 6 0x5bc1fe83fb14fe003c41e891d012709640aa8b0a81230ff420081e302fa020456e8523090a0a2402d809103a62a64087810b156a039c578409180b6148c24280810512360c1fe840103c605f40078b1f04b20a2c1fd891904460ff4200817d15ba0fec1ff812d15e204340858b2d16522a641698b0709de2caa040c3fd0802078c0be8081164609f4590408183c60ff404a816f0fca041202dc1e307fa016c04a816f0fca04141fe816f001e0204597808b84b22472040c523090a0a2c1fe816f001e079c48e825902722aa202dc3fd0802078c0be8b23163a0ff420081e302fa003c58f82b7025a2bc2011cacd049a2c82010c0211731003e0078f2915b1008654183fb07fa0f346338a86801f05b4049809104ae11f41fd847700b625bc00780b702c2099c48c81a1045e13dc2d98a8514d20f5429b8f79048d003e071809b01c60fec02d896f07fa29fc3ed80ed01220384010800f0046024c26a8a3914d203a406d808115222b0c1c2838306f62e3c2cd85b9150a157478184470d7e1a0474b85f1045e022a040c38107520eac3308081028a3c8c55840db81d22b045be83a901b6198404081451e462bea074c2ed05e22df2045c08b0242055c59383811569022e58881571649016e02d816101c60ff401180ed160e016c0b0808b01d2106c0a08a3d027e29c45be839f14b10506078857304d9016e01180ed160e016c074841b07fa024423b809308fa068427b8a3d12e2095c133891d0b6608bc0f08a8a80b7016c56b40ed87fa10047b4408b81c603b401183fd028228f409f8b7d14e20ea4045414181c6008c218808b8116008c1fe83ff01e62c5c1f082f50122024c0a0800f08fa120c291847709f20cf40e9861505263a0477c414188fa120c23b83611ec613e2079c0f3146a0f6c53e40f387aa0f3c522408b801e008c04985b30b36022c16e84c281db15cc18140e3801e008c049809108fa0fec23b83fd080213d427b8f290342027c6c181791e46038c07887dd160e2bac72e841b01d200ec0a187cc81c70244011834301c503a65bd84071625038e28d85150aee022a007c0230126024428d847d08ee145400780e30046024c26a84850a460fec23b80ed0aba16cc07980e902da09940bf81a1032e36ac0ec828910862d8c58681410a6e101c4b7883b1c7a26ea0a0cb63161a2c84176840702ae177422340f3801e008c0b682cf01e504fe2038121962a0e0455940f387f628e40798b6281db008c7738eef02863c8c57b40e389ee15dc19980e90686022e1fd83fd1c3228e2007c0f1001e15cc045400f81e2008c049809108fa11dc1fe840107fe145427a84f70b463ca40d0809f066605e40078009007e006c01d87e7165a106c5c2402381222e64011809b8ae603c4045c26d00b60eea011c023013500c60828e80804702440cb8b2b03422cf40ce8b1917022e4423e848507fa008c50a8ac90702209c0b981c3154a223a011c09101262e445c08091004628545644023838202440cb8b2b0062068459e817f05d6008c26a847d090a0ff406d838102e6223c306813f03f2022c0948b02813702445c08b91012613541fe840102f22cac04d81210382099401882eb0046024412b83fb07fa033c07680e901c62c0c5648ad5070228e451e8957148a05cc0b5824f02822bba090c12102c303a41324121812210041fd816116322e445c08ac9070228e4413815511f9026e0488b99012616cc13340958ec61f9c0b78714812705b40498095086e2a0c2b983fb0cbe16ec0358a89041e04845868b631666101c0d0822b013e29a404d85cc824301ac50a859b043e0684204822b1546026c0908ab0886f02540498091170210dc2dd809116da0ff451e84b907f628e424687ab0f5a095c035859b1b362dd478c4437812210dc50a8ac907020e0c5c88b970ae6166c2da443781222db204ac09301220fec2dd806b012a069458c409594ee0fec540865f012a0b761e78b16812b024453b83fb15020b7404985bb0b36024c2dd806b107e0fec5408f23013602545868a9f166d024e04883fb01262a045cc8b83080e2c6a16ec14305b9024e04983fd080206840bc809107f62e645c18b1b165a2a0c2038ce314fe106c1918b8485bb2bac5814093812211f41fd847707fa0ffc5cc8b8316362d0420387d9150229fc21b84d7041e082c6718b8d1076228c0788f2901263754596841b05ba2e12167cb6916c60e0455e421f956e2ce20d2ca811af2247a0b9ca3d02de255a048c3fd080206940bc842d08fa12141fd8477172a05cc534896d043e1c4c35b89150cee20e4035821b03b2076c0fc80910521087e0d28f27172a0ff420081a502f205cc4b683fb14d210b46e7813f107219dc48a4173972a0b3c2b8857507fa10040d2817902e611f424281f71ee6087a0b9cb9507fa10040d2817908fa1214389873909e205ca39cc2cf0ae215d409687388e270ff41fd8f291b9d087e10f873881ff1214291840107fe1c4c4318715053221bc07f828a972b3bf477b888f11420b3c2b88575172a225277ec2cf0ae215d44b68957172a258a77bc2cf0ae215d41fe8401034a05e42168ef7165a05bc51e8a59172b0e7c5ca4ef787fa245453888a1122e25b2774c0091b8d19fe33f8aaf822a042c557450b8346142a70ec3fb07fa387441d4ee787f60ff477b4d7b87f6))) (q (ReplayFast.packedGroup 6 0x1454045408180d2008c1fe897107f625bc007851b0a2a0204045c579166a25e2040c069004213c421683fb004625bc29984951b060384100875d0ec2003c5bc8b5d16362cb42c68b8d0312052436086c51cbe171c0ad82bd05d2037404685d30bfa05c40f182af04fa2bb408586c9154e074c406406987fa008c4b883fb12de025421680ad12f612542c686c10d0a01a410084ef011625da034c0e907f6008c4b780ad12f60254216858d0d82397c6ff81530d8617b43b184830a42121423b81db00da01a405b8a73010236cc08f40818046050c4b640698046121423b83fb12de02b44bd8095085a01a42c686c11cbe37fc0a980e903b601b436285c70d8617b400788bd05222afc13e843301da0aec1218081023d03b60848a23157103a601183fb12de02b44bd8095085a16343608e5f101a392445e40ad812a008c1fd896f080201ac406819f013202b458480e782aa22f2056c09500d6008c406842d07fa25c41fd896f041e25dc2d989790a922d9445e409989de0242034c09500460fec4b78401013201a44bd806b101a067c02d4069885a0ff44b883fb12de14cc128815300d2080427789770972380204cc02308ee14541e485a7010225ea04ac3fd004625c41fd896f012a10bc218897712f216cc4b6897b07aa0fec011896f12f614cc24a851b001e14541fe8971086225e42be839d085e25dc2c986c30d8a17142e3847d08ee0f540a183f31b3e0af204ac0230ebe1d8c5bb809512f62db42cd8b75025a2c0a04ac00f0a3611f423b85150b1202540a185bb0b722c0c2be80ef015a299427c4095804625b2040c3db12ad01a61fd896f090a11dc034407388fa11dc27d809d08a901a60ec880d00b736d445e40238046026402d80948047008c040805b00d20264073802080b7026403480231b06020402d800f00e603b45ae8d3104ba009c07440738042003c28d84770a2a15e401f81a308a601cc38a88a10cba28da039c02108ee00fc0184009890611dc7b1833d001201ca076c09900d2016c007850b009e2d7412e80e9806222a2010c00f07f60ff40748457004103a628d83fb07fa14546af857881c30ff4200819502f100c6018803901d902661fd805b010201a407480e10242096439f809882430fec02d808100d203a4070800f055a2d1a076c47d090a0ab4727803081c3080445188ab0b1a1b142e380e10579038e07185b681d3008c0348081001e146c28a85bb0b7213bc2be87c501ce008c0348d8300b60fec45182af16ee2c3c2038b7081cf086c14940e3801e361a04cc73d006101a6034873d090a11f404c8cbf0062038a057c5cf015d00c6291803081c7008c04082908153003c28d847d08ee14542bc84f7004101a60118081013202a403480f50102008c242852305160a42034c48508fa026465f80810046003c1fe80a903ee07ec5728dc500d22afa054c2ad052101a6013840107fe01a4054801a8133016c04c80da81c3050c45040db8fea0fec451800f0802059404988528133026402d808111560fec45184950a660ff4200817d0046003c0e08853045e09645a38b2f163e09f40c18ae101363c7c57a81291552021459d85db0429026e0868109151d02661fe840102fa003c1578b4716462be41268127159d02561578b78810301ac011805b001e11f424283fb080205940408b471616025404d8099107614ec07080e301b610b401b81f901ce166c2d984ed16ae210441c8b4d15a60f9c7c040e7825236a2071c06b07f620ec1fe883d001e10040b28b0b08fa12140d2842f16b200dc22b81f916ba01ac007859b0ade2d4441c812916e5038603583fb10760ff441e800f0802059458580e1034a10bc0488b5881c3003c75580db80d6003c28d8b591c3a16cc687409987f601ac007840102ca0204585805b012a026c5a380230126036c070809904020ab434b89ba8133003c035847d0906148423b8e6709ee13e404c859b11aa0f1a070c3fb080201ac0b2800f08fa121401b80e11c22399a070c00f1d55036e1fd806b001e10040b28b0b034a083c5978091001e2d1c1fe8401041e2cbc33c83fb14fe146c28a8b5916962a0c191857c8137228c0aa87f4812b0204007806b0a9a248404a85b316b902561fd800f123220041fe891d123e10bc1078b59165e02466ce8eec810301ac1fd84850a460ff40408259123a1cfc39e8b790122020e082828a8103016c0408259055a214a040c02300d60a3a01bc3fd080206640bc402380b6003c0408b4516c2020c01180370a2a11dc2d1806b07f60246465880112323bac73285b30c4e247c3428f568047003c5a28023090a148c14482590e7a0412041c00f168a020c12c800f0a4612141448b45004611f424184770e7a0a02041c03701222b3400783fb07fa10040978125026a2b8c2fb8af71556017c33c8083164200b42ec85f31232248c46585df0a662c3471e8180812300dc0078b45090a0fec23b83fd0802093459081791b8a06646ed8b0d16da200448c89231196101471e4037801e09645a24023806e00e4011408b8972136a040c3fd001e022c5a2405b87fa10040f1817d00b60abc591816f001e022c5a3405b801e121429183fb07fa016c0408289012205bc53f809500d6074c545891d0a661254117825915c22a6c089810f151d0256040805b0a4612141448d830122) (q (ReplayFast.packedGroup 6 0x2e2c360868509b610b421f841505421d4a0a2c0e7011a024429584b3095a3bcc09280e7011a1df45ed81418d72364470d8752824b024404680e7005200ac37085bf0f46110c216843f04aa1e7a050c1250dd10246073808d0f4a14d404886ef1cb61b142e386bf0c221614025804d0eb209b42a982a11f2211ac39b8121045e091c15c869f04020dec0a24091811a1e9429a85bf079a123c1dc85bf079a039c35c8d911c361d62046c08d0292050404680910292028404a86df01b60522050c14900e60234048816101420984026804b04de009c027876d0dba1d942df877108be10fc05e8c548143039c05083750e95058603980e7004a00a439786d90e3606bc2df84b303b60254399820102c21c620a4c1490e75058614e88648293039c04886f10b7e00940d7808d0f0a12cc01481db0fd212ec09fc20107ea1d6a048c0910e7602443f687a70382012c026826f052a098429780e70b0a009c0158b431a7a312c3ad838106f63d2a048c08d01220504026804b027e09bc0aa8029029209846834149804e009401482611a1a30cc5e5859b0236342a09fc13f02831e0c06dc4af004a00ac06d413f8e42039c2a3871705421c742638df90d9a1a0c3548cc0825f29ec3a4409180e602343be872f00e61f54073879f0a5e1614025802700560134130826f01222d0c69e8c4b07020dec7a58752812307040248027004a00a4015804d017a2e846198c570386166c62080910675036e18a83df068102b60508716811b023409780730096013413680db0faa1d4c056825d0e5e02543748027004a01bc05e8ba081b7039c012802901b61d6409f86ef035e16fc1e684b103b612ec10083f50e6d04fe06d812f05960134025826d005200ac090873702aa342206dc12f05960134025826d01ce012406d8141027e0704115825d028b0094014802b1a122f5c0e18d1e828314e43368756827f1da46f581358ee2025437640db825e0b2c026804b04da00ac02785bf01b61b6c12e83bb1d96352a06dc12f01ce0b2c026804b04da0094014802b009e04d438b825d1a122f5c0e18cc107763b2c51880da826b00a40158155020a3422097c07301ce012c01280290056013471487a50f3e1d2c296872104d6096c1508dc30f4616fc3708155179634246838d0d064e166c68540db8796009c01580db0e5a13cc69b408d8f4e0c74025804d04d60234025804f07760f8465641298542097415c41258b7e1f4a090c1050e6e09643ac410584ba098438b40ff8a6a170a074c027005603a2077cc2d178a3262074cce91e4a30b2073c04b0092009c3d580e91eb203bc76b80e70f9a03ee0a380f9879e050c61640e780e61f64025804907be1f340a3814301cd03be3d58f5900e61f6439e804b0092009c01481550f9a051c0a18c1c81db150474540e98f561fbc1ed873d1d5a1afc308853d1e8d039e3f587cd009200ac027878706d60b2c1ac8ce681c72e8c611810b18250386130837c81b7009401583cb064a35da05bc2d91bd102b604c876901531db4039877481331d4c039875a812b0a3403440938d4e0dec2ea409189e608aa046c75b0e76096c3f6408b87ee1a1c2ff8c64810716cc0514081891e162a039c5431c5501a60d784b1032100d601c8035090e11fc0ff405b81f608f474040598bf602fa02bc5e901f100de6be8dc68047166c2dd4021905201bc4ef400f8c72384a004c009004200dc011800f0532232c12c8291168900de01b8009052e03fc0118021001e121429183fb08ee0ff4141803100ae013c0158029004a1cf414a82590b7e076c3e08c6316b100de010829f0011008e03580230042002414f80da8047008c01b873d0062232a01bc40100d60fec0b28023006e12142918009052e0a2c010800f00ae024c37a86f30209015e1fd87d9006100de010800f07f626ec04988108047002414c80218042016402b80370046218c071821b101a35ec14a83fb00b625ba02cc057006e008427785ba804300dc011886307f625bc010821b101a35ec02c4057806e01ac02b8099006e01ac6bd880d07f625bc02cc0e71635015e02b803700d635ec40683fb12de039c58c405787fa25c41fd896f001e146c28a842d085e10c44bb89790b6615e201bc47d07fa003c0048401052e1214011886303ee05e402b8053006e2cbc1598af2806f003c00483fd08fa0a5c242802310c607dc200817900ae014c15882b50875008e3af876300120a5c2428523010624ca004c00f0a3611f423b851500d200246d4808b004615ec6148eb91b39008e01b806b07f6100423b80690a2a1684045819f0046003c0048da9101a11f41fe845709f6383c19a8ece806f003c0118069001236a41fe89710eba1d841fd896f12f602a424a8533085a00dc5bc8b5d165a16345a0818d0d821afc72f86831bfe056c02c89790a92098c130856107620bac2e9808502522ab202cc023001201a40548b4116f200dc0078da90ec6146c23e84850a2a15ec077807312ee082c1228862801301a45b78069004602044bd806b01160244278896d0012142c02c83051595002601180690a2a0fec4b7800f0a3615ec3e28b830012250c16589568013003c28d80690a2a15ec011875f0116068c3b1806b0122114c72c87c512da13c46c1800901d6050c7bd88bc811701a401183fd12e20fec4b7800f0a36) (ReplayFast.packedGroup 6 0x1afc30d86b91b2200f407380fb0dd900f601e80e709aa16fc36c86db054228643e581670119003e01180910102012c013802b009a003c06f85bf02821b64165840d07ae31b412182651a99037e011800f01ce037c36c86ed1e3a1ae46c880fb9c361b6a06fc00f00460094015813501be03ea09ac00f01020244013802b05960f5c636813502c302f439941358122003c5ed86b91b22009c015808105960f5c636840d01ce012c0268e1b04ca1c5c1218d4c81f7039c07d87811e3a1ae46c88134828316fc10e86de826b386c3a2412f8976136a07dc02500561b6438d80df89660c541a0400f80460204048803d00960124014802b001e1b6439d84b101461cac0a38143079e15fc679856f01d1003e0078023025e020406f86f10fd21d6c01e855b09a202440738553054237ec36786cd1cbe186c50c81670bce109c0f5878481bf024401e804b0092009c01580df01f612c4051856f0ae2051c1be82590e9e03e605e80f881f7037c011812f0dda008c04880810a720fdc01e80e70b0a012c013802b009a099436d8553054208bc12c8dfb195a1b342b7869f06f2356206fc03d0a7e003c2ad804b009a013c13283b70af9003e011812f0102100c048804b0092009c026804f08b6003c39880bd01f61efa007c02301ce009401480df0db21cec0d784b1012a076c38c8201053a1cac0a1800e81bf04d4073854f004604bc04880810a72009c06f87e90eea1234217829d04621444283867502b60dec1bb8c7a81bf039c260854f00460244040853907ee012c0128029009a09940a0842f0dda1d5c0d784b101be076a0a0c09101ce161401380290056050463d8c3b18de31541bb8259047e1a7c3a0829d0a0d050605e8090826b008c09780810122012c013802b009a09c41328161012a04d40a086da82c3009c01587e90eb6050621782591aae38346a7412f807a16fc37880a18946020a011c0810142008c0aa81c1012200f40138029187a16cc61a4023814202040aa8023012214e41fb80e70b0a012c01380290056013413287570aa609647a68c3306f63422082cd910c1d008e0e080910092009c014802b009a1354107822b1a0a340467e8c310706008c68140a183820204024804d01421cec082822b0e66083c097814082931cac02580490b36051c0a18cc6825f1ccc04880490056013c18e82cb0e560dac1ac8d32820b028439d803d0a7e16cc040809101ce012c02682650e2e0a8408287311c261b3c72f812f085a2ee40a0c0db0e3504be01e804b009e0edc28941058ab611345f840a18102024429c80e71cb61ae46c8866b0e2d0206048803d01ce00a401580810e5e01cc2088541082e03b439d8733085a1b6429a84bb19c102060738025005204bc04086e9014206bc25d81050fae12c40ed820107ea1d4a082c0e702823c72040c0910a7a00f40738029005601cc2a08417083212ac22580ed020a1b7c37586f107ae19f4040412f807a039c097814900e604946df875a82931edc09787d701b61df4048804b0092009c0128147017a01bc0a18b9c825f00f4014802b1a221b047218685025e05842a08419095605220b0c12f01ce1f4c6df8752829316240e08091007a039c014802b096a05242a0841707ae10b40a28780825f00f40158411025e1d4a0a4c47b08ea16240e0803d01ce0124014802b009a08ac25a8541082e112c216814513da1f7c14b8d190d41051625d8e0a81db00a401580ec825f039c150849d007a344429b86bf1c2a186c3e88a1902ce07ba092c02b0fae10443f44105807a00a401580a10822106425686ec8123024401e80e7005200ac3a5879f082215043d18417083210b425686e10976382c6fe8e1a8127156c226857681231d2c049874b01221b3436586111b4604bc3708125020a1d92097c72102aa08bc29d8f04824b02542c687a6820b039c01280291cca1b840d785bf0f4612ec246842b0f4e12c40ed872101bf08041fa40938cd6039a048c6b91b22039c335874a811b1bb40f786ea807b0234048852b012600f406f874b0e4234440aa825b045e094a06fc08d0126039c04880df1dea1ae46c8812e81bf024412e8091007a0234073858d0d7e1a0c2c2854701260fdc06f8ccb0e4d037e688825b045e3dc201ec0e7011a0244049852b1cb61b142e386bf0d06186c24e854703c60074092810504ba0a845698daf0252385415d82f101be063c1068445046a18b4017803c820b00a401587530eae128420a842d020a158a092c04d009609b40468091012607042c4804909aa083c2db822b020a3492049c08d012214ac07380290056049404981451de6110c374842d082a12ac36f86db07ae0a845a741458126039c04680910a5600a401586ed028a05243748415085a1124375843d0db50526046849507ee024c09280e7012214ac2a385850db6097436c822f1ee20ee20a2c0930dda049404680910942129405086df07421b8a049c125011a02442c4804b005601342df85b7028a024c25984ad0f020284165826d0eae09746a840938b7e0514073808d0b1216dc0d78125012214ac2a38585004a00a40ed8201012602842c686c50b8e04a43ab40938096009c014802b009a1054216826f0e66098462b856316b635446868241012505160d780e7011a02442958547004a00a401584bb091e05140ed820105b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc3ba4083807a024439d80bb035a0aa426480910462157c35686270a8a153c3058d1b0fc500f6251853f01bd003605d84c90122003437884a7007a06b4315875a807b02ec2648091004a00a43ba81b303b604fc39d400d8096012402780e7051a003401e859b028e0eec04180c10e561c840a183cf01d103060258049028e02ec01382310d5a151c06080f90f49020e026804b04de009c01587730e3203843b2403d851a02ec01e8201010602363b987190a8e09841518e4d1d99020e10080bb099206b4315808304621ab42a38758810702ec0d684c905523c4415e81430e5500f6026804b04de128c03980bb0992009401481db1a2a069c2168083055238fc338808d0e5e036c01e8720811b02ec26482a91e22009c01282310d5a14042a3808d019603ec56f8c2e81f702f43d240cb804e04f415b8bcd04863122046c77b17ba045415d4083817602443b980a90e32151c29682610bc6158a006c0e7051a128c05d804f010616cc07d800d13221c64046842d122e1d02046c0bb0b66128c2648d15040200761fa8740801b013c25180e7010616cc07d8073004a00a40a081db199e10b406d80bb055213240d68e3f0ce20034026800f02ee04d400e854f011a1dfc5dc87a0803b02ec15484c9035a3c3c71f8671003a3b3435686cf0a0a08c4721871b0daa1cbc398830d0616102c20f81690195050602784a3010616cc07d806b0396080405d81ad055216cc25180730992036c09a8f0f060e122427181410d5a08c438d83090e39050605d82a9099206b47888545141e343a09ac00d009a003c0bb80bb026a08c4356854f011a125c3bf41358e36125c39740fb899a113472081ef147e13fc0e5842306622c02073c6d9094602ec00782a301ce1bbc2d98f550dd6384c3658da30d261b740258049004e00943728147028639d475140e781760a8c36c854704c23af436985c70576050c37240df8b66168a05dc00f01761c3437b80910e22009c06f870301ce02f463040e7801e1c0c37b804b009a013c2d9870f04de0eec1308ecb1a7d037e00786f701221c4406f86d70e06003c039870902aa009c01480bd18720f3c38240df801e0244388828d0e06003c05d870d0dee024438880730e12009c01580fb017a1c3c2d98c710596036c37f40bb801e1c0c26a800f0dee024438880730e12012401380290056013411480bb0dae05541078d051a0233f4618859b0706340a05dc00f0092013426a822901221c4425d8025005212c46e981db0dfa069c31586fa814b10b4203857d073a0e32048c0a501be0594048800f01761c0c37e86fb054e2f7a05dc0a50122123c07380bb0e81039e06f816502820242052c0df02ca024426a80e7026a029436d8141841605020b2c5290a6a14cc011879e814b024409a82050352037c24784bb004a00ac0a082a31cb602947c88e150d820d342a287551d3a314a0a0c0df0122123c25d80250056385c15586cf169e1a141e48ef109b904d604884d501be039c25d800f0e061bec36b85350aa60a847c84095801e025436b40e7801e01240128029009a12cc0d9822903b5037e07382a301be02440a081350e8a1d647cf8bda826b037c09a8bdf0121050606f8135012212ec3bc874b07ba2b4209ac52b0a6a1e9206fc13507ba04d406f85370122123c0148ddf0b162d3c35c87550e9636441608dfb0ea614241658e1e826b02443bc87450a6a2f7a073c091001e1bfc3818bdb0d72364470d86fa81bf024438b87210a6a381a05dc2a90281025670b86da8123025407380df099202ec048849b1716154c3a540e78a6e1c8206fc095001e1c0a05dc00f1d05024604a813501be1de43708091001e0a8c38140918122003c014802b01761254381879f082a039c21687a11c261b3c721861f0e9502ee390853702ca38c405d4165801e153c38187a117120ff42668ddd0ec9056e2668a3e828306b41d94135812a003c38187210992080c1fa874a81bf02543d140bb801e3b346fc84c70e01025606f80950a6a003c37d82a3026a1d642a380bb1d9904d600786fb054601340068175005610440f78cf881f7003c37e83750ded037e3ab8095801e037c04a870c81bf003c2a98535012a037c38781f51981039e014802b1c4d037e29a800f009a00340ba81ef0e1600ac2088e7f0e1102ee36585c11d0d02566db8e168123129425386de811b00ac20881ef0fa102063a783590e8900f65dc871a804700a401584ab0831003e0488081004600f400786d90de2012c02480270056036c36f86e5028e0b2c05e80898286309a034ce4d1c41003e0d7803d001e008c04880810a72039c0258027004a00a4026826501be023436786cd0d961b4c72f86110c36368c2e380890eb61c5c258809500d2076c3a0859b017a080414e8ec1057a042c5d54089812214e407382a101121cec04a871904661924393408981ce154c24684bb012214e41fb858503c60094014802b045e096450c8653048e0dec05d8d0902b62f5c21c808907e9037e2df8091004e1ccc3f4875704b201a42cd80bd18ad023604880e71c361d6c38b80950e820a7411886490e9900f600783c900460244040853901ce125473486bf0d72186c6c8803d011a037c70d80fb1c6a1d5207dc0fb0bce1d1207dc0911c0a1d2206fc0e70eae154c750408d8102008c00783c91cd2) (q (ReplayFast.packedGroup 6 0x586325860f0a7a02f405d8f45071505560d584bb041e3504770414f899a128c2444149857a1e44349414786260b1a0a0c48f1db21a2a09fc29d1bf21b2c6d185c10b1e141410c40e78d4a19ec6e840318556039a006c00d006100ee006803a827b00341d64135801a06da07ec00d01f904be0068e2e825300347af4125801a06fa090c00d036103ee0068d8481f3003418b40ed801a382200dc00d0035039e0b780e681d3218415582a9125d039e210867b1d5d03861fb853b045e1a7206fc37105c1036e1518a4c80c7018c76840cb8932369a046c3cf011902061a88080818311fc14340bb8a7a3c22056c539065d02a62c28472814b14f4761409f89263d4204cc5c11b4608c478d846904e502562a884668123191c32d408d8a7a3b4a007c4a502b607bc1fe8e4109fe003c0a78dd909d5022e07587c681130ba41778d74810712f4342864706a23172040c309097a0d1a039c3dd07a629f2027c27114720554027860f147639cc5c3404f947214ec7838956809b0d641a8898e80970e44281838880932ffc0f38d128057003404f81d1036a15e2014c4a108a22a72007c4a5099a0d7c22784f4801b003400787cd0f561ec40a18b48801f003c00687ee804f0a642e44025822a04245d740238b4212c4147401d817a0f3c1d48c78801f00343d5800d00e61f6406d800f0f9a012c02480270056051c7ac8088801f00343c382cb0f550036024804d004601cc05d84c90096013c1518083041600740d68f11057a00340a18e52801b02ec00e81ad054613240078049009a0034114808b1c7e1a3c31580250052008c25881db090e020c2468f01069a0204012802b095e0cf2045c01d04e202ec041820b0546003c024804d001a08a4011807309920244014802b055e33fc696808b0d1e02343748d450131023624684071921022e00e80bb099236442208094803b02ec041820b001e0124026800d0452008c26480290116075c6e9801d0149022e04580bb0106082c26486d907ea1b6a045c083092602ec0d4820b001e0124026800d0452008c2648585004a00a4015808b19fa34ac5e78d29166202340aa84071ce20c1c190871b095e05241a0408d8046020c03980910e5e36fc04c408b8176020c10582a3001e0124026800d0452008c0488027004a0294045808d0151029605d808304160a8c0078049009a00341148023004e009438c808d811a31245e980ad194d02360258049004e00942cd81470eee09f45f3408b810602ec1518db10bfe36447254083801e0124026800d0452008c03980bb09921614012802900561f4c04187711ba61ccc37681a90932180c0aa8bd510a22f246808cfd0116166c2cc8321060e0d043c04083804601cc00687d3010614fc05d87330a76157c11886270c4a00fc72f864f0c2214242a287a302c23b0c1248257014a2ee406d8780810702340608083018202340078049009a00341148023017600a46e986ed1a761cca060c08d001e0124026800d0452008c03980bb012200a473580c10152374c3748d3b0e5d030605d808d1cd6008c0398f430e5d023605d808d1c2e1d62046c02300e61f540078049009a003411480bb00521b3c302808d0ee6374c3778db10e6d023605d86cb1b46157c39b40838a8e003405d8771007e1cca011c023001a003c0248029009a020c114808d1a09020e048800d0fd2082c05d4023812200343f480bb04160234048800d0fd202ec0078049004e00a4015804d010608a41518c490e76008c12186f1057203b431a87d70d0a1234428812e815b09f40878ca28047020c0468091001a1fa405d84c90b0a003c0248025005601340e081a90926055411287d71a6a2f4c59f8541015a008c3488785064209a2041c08d01221fb404180910fda012c026873b04de09846924083812200343f480bb01821f5c041886481830124006800f009a089404887e9017600a401584ad0832105439d8529085a2fe43ad40ad805200ac7528417091639b2046c00d0b75020e155875a807f08c4356400d801a02ec04882030106151c75e86d30b8e00fc094875a807f00fc039872f01760a8c00680830a8e3af436784990352080c36985c70c0a07040078e85004e0af40e3808d022a310a046c027022a04646238c48810700fc39b809101760a8c00681a90992080c0418ebd0d9e182c0f4808d0da6171c0e0800f1d0a009c01285b318923aa45e9408d82ce1fb40f787e302de1d6a041c0910aa61d6c2a78553001a070400784a3010616cc7aa875481071cdc01fc00d0382003c74280bb04060a8c0d484c9012216140148d3b007e153c0418073094602343ea87e1093225a40aa83fd099a022c3b98cfd19fe0c1c13d8488811b128c03981c1001e3a1401485b31eaa34140aa87d0810713543f687e3024a07bc6d881670bfe181c2d8403f8176003469d81c1001e3a1410182a309aa02443558ebd0d9e1b4c30285c71b620af401f81250fd900fe03987d50b66032a006c0bb0122003401f8083094602b406081d7032208040d9808c818302ec01f86d90dde151c75e86cd0d06365c76586e0815b02ec01f80ad0db21bbc11885470d5902b600681d7007e030405687368183080405d803f02421e62041c6f10fda075c2538201032206cc39d8edb0ee900fe0068091007a1bc40eb84a7007e064427784f30106) (ReplayFast.packedGroup 6 0x2f447f430d9b2a16a20c1c817030620ca185c4951f0d0c1e2a58a5080e701cc4f54305917227a41ec8a3285a30b446b74303895e3c52180c19f0b5103062ad80c085ef23f41cf890885eb25841cf895485e30bc41d4839f11250bc644583a5110d0bbe29a85330a6e23ca120cd391aae34746028241191d0bb6267813485d715442a9895885d335144b342d384621432165c2cb05a50b9e32683ea85cb3bec51482e1874a0e7c52142df80ca29da16ec9a7137226dc4c78dd10d961704744899a85b7131c50542d39aca336c1f48d6285970b2c1f283e71ac10b466b683e519c90b3e0a98028859733641f18cd684bb11e423f84fa8007097400142b79cf629ea000c2cb056e0002165c001190a330c1208bfa8003300468b800119110b1e1518d931d7901be4f5806f10710b0e4f7834f1435078e2728ca0839f151c14e82310aca365a04cc5ad0d96368c2e081e3058602640e787fe8587244c5c3883683c7203c4db40898112078a160c305060213f2158c23312cd0aae3658e20854b0ab4111428787aa3a4a0b2c49b07a20d3c0b242838a6e23c2140ce13113109f66c88de684f70a6c4e44279869e3b92138c259000509be1ed8ef51cd205a20a7c14f113d07c60f8833e83c30784148406584de01941aa89ce83e30c4c16841ed83da07c4244426f86b20192135cc6b17d2043c659423f847e0adc73c425b84b6312203ec07d021232046558bf70482327211ac5811cdd086621484d2829f29f44db8913042e29ba015c4a3005501662488058815b0ff40a7409b87b202b203dc5370135007e00f807a80930adc024411b8a6e2a3a032ca1306a227aa019c065023500be019802e83a3164429a832c80c7130c0318bc6810b33345fe808504a5046e0e68dc681d303a44e082a512f103a607488a882270a8c42a41118222308c11a8c5e8223074466d8109195d03be077826b02222eb408d8c0c8223044c0888b9c822f045c10c8c2a842b154401f4117842a045408b8bea84db2eec67a8bef021632ea127c24f19990996630811719bd008e0118290848f0ebc6a34225844a042c0848ba083f307e460b8247192d07e60fc824702162e9a0fcc1f91855096e08a8bd284a733345fe8253190e0004662425399aa321c1268cc483a308d40888c92821b096c0e88c7d021a306a124c1091961073625981cd091100960128bbc830309240c0825302120992135c69501de043408c8b9a84b707440848117197507460e88c9a84ab14fc2d2424584b609541228c2a812f074c04b425584aa096a134c89105b22202132cc4909ae31fa11fcc2f056e315a077c23f01dd096e65a8c75021233aa12ac117021a305a129c1810492042463b425199da31dc0848cb6849f31240848ca2849333dc6664235822e043460941f7852607fa06eccc903ee0372066c0cd027500be0178c8c804b08d4012810b173d091e0848115176d08061008cdc816b148c29080b4848b044464b4243808e010c1db4241849a0002008c2fd058600420f1c1e31b01034e03280d2847f1a5460c810b175108d60128c0e844b2ec408a8c10843f19fc54b8aaf1526042454a421d98860adc62542199786046c6754215974e046463a421184160a6c693420d8a622824298835113cd081645b80748403331c26b8cd683ff07fc5f1811702322e8a0ffcbbf1d8a308a069c31500e9034606980d08163039405841fb85ee0b7a0fcc10f178507de15b82b51a8507d6107820b0fe107ae11e801a83d325ac1aa894a83cf082c0c44149841605220f1c2ed05ce35ca06bcf7d09b9035606b81e281a3034460380d5184103b626a8be106aa0e4a044c2e5011102d605a80ec81af0adc15a8c4c81a7035c06941e3988a0acc62041e184f2149a06cc4b9072d034606c80d701a2320a0ebc35d06b60d5c4e340dd9a420acc697407d83ae01f2069c0dd01a630220c7c4e108c2137a0c4c4d510e2063c43b41878312348c0c38d0a831306240c68d028077039401d40e39766038a000c1e7000107661d78c2883af2fd41a28c7280fb315c5fa8c1b181630fc06a807c813f06ac73285ab013d03e607c82c70035074667a8111185d073e0d5849d106a09ca0e5c17514f502be10980ae83871244342864106522d9c26c402b8ab600aa0dfc4d11d4d066e0cd81cf045502561188537012906de14e8e7c82930a6c0a441b5960a135c07341b1846202f42738e3682a3054400d41af879e1a2c74f886c834b0e7c1b3868a834701e45d541a1982a325408a8bb4833f154c2a7855112b5065e118819683070d640c14199821e042c612407d849a01f20cbc22f12590656668864a83230d8c62d418f91360d44440418386a2207a026c04d132626ca026c04d13060d544be4181994632dc26b8cbc809f23f4413804f134905fe0be8f8d137105f67ca82a9054e21720bcc47104e505de2ea816082eb1b442e28dbc82e70d6477141699012208c417883b05420f3c0a1816882e306b4154827682db0a6415d40af8d0a191c1aa8da104220d241a382e7015d05ae118827282d339f4415416587de18842c841559f363a22078c64f1d75016625d81ab041e0a7422081551e1e1a3c18f402d8a7a08c432440059b221a2a001c2a11b2619aa000c183000a1764016800100060162015c53f089a390427f8f3b1a1e15dc18080f10055))) (q (ReplayFast.packedGroup 6 0xbac0ad8011052e01846fc40119cc63d9a007c29501c5000601b802501aa000476f805d048606cc0ec8011062a04f4007817b005e03ec0778dad03aa09fc038837306e20542017c1d91dbe004400781fb048604f47c9831500ba0bac253839d07920ef4017821f1bae00ec27484e3067a2fcc1648285052e37e436686cb0c9e170402681551b92012a026ca331d2623c201dcedf03b2090c00881b3001e07ec1de802f043e01741d784a70582076c097803b08a2013201dc00f00ba090c09e817b05820edc07280cf03b23b7c5f9828502720212017c1b3094e0cdc19a8071028e00bc0e98f2d03d60a22017c4fb09fa15b42b4802e80230f840864001806e0354012856b0ace15bc76f805d075e090c17584a703b2000418a813d007603ec0778dad0242075400881e280770c5476f8243077a00ec071821f03c23ce40cc403b83660cdc19a8071005e375c536852303a60a22017c47d099a149c0fd823d047603e2000c56f0ae63b7c25384d50b0a15741f083051c8e38cc07d80ef048a07543dd81d301a63a440438029030e2f9c1e382ed033a133416a836d01be05ec6aa8137011230dc01786cb01a21704120830b0cc200040708912806f009401b803d051e009401b85b3075e14fc6c780a11c8e128c27f803b077e00f406a81d900d63b7c17c807d013205f4157819881330efc17c8f93075e391c1de81d300fe0b0427e89b1076e10b479780e5045a04ec14b8df90d9e1b2c72f8e431b46107413489c91336260c5dc89ae80fb264444c803f121900de0ec80d5006e3b7c148811080c31b3436586590b8209bc5278a1114de0b640584037804a035401b8293075e076476f80e300c2371c00b80130f7a056c01d8099052e033201dc5510a9e292201bc02507c20f2402e83af048603540ec8edf0522038c19b841100fa04dc01d8d8d02b63e4c0a782ef006e163a03ec071016a3e64510404d829a3cba01bc6b91b22388471a8f8f132100ce02e83af0116002c19c4025875e090c06a81d9048e009418a8037009a14fc76f83df1ad2363c25780ef1c6636b40ce8339006615bc2b382ad00222bfc0a58218809b03540ec839d0b7603741e48d95009a0bac4b38a2f14ea0a840aa404d809a0c342848551143e293c189848f03a100de0128315048e36541d780d503b200dc29f83df1ad2363c2578e331b5a0c0c19c80330ade3b7c17e8011048a0edc0cd81d501ca2f9c030813b052e3884367868500fa26cc075c2e9106501f67c284d709a2051440f882901ce20c201bc3af0b76037403e829319be32c4124810b18c200dc5f2407d86460e7403e40dd9dbe043203ec07d0d9617046d186cd0cb20f2479f8a4f142226dc05882d914de179c4b58e77022d01f6186807d0aa2179c50f8a4f134e35c444840b1949e16bc519407d861a38d42a88a48809b1b2c2e086cd0c9e3cfc5278a3312260dbc533402580ba0ebc06a81d9009a03ac03a807904563b7c05880251cde2d7c15a82ad04d501d676f853f1d6e0a342b780b11e5a3cf403a8ded002e374c6278162809b076406a83af01d6091c02e80dd00fa01e411581091dbe3654128825b009a060c6a28f9682133b7c058c0ef0b36038a03ec2471b2a0764258806b0162028c76f83bf04a23a9c0df804d17c207ec14e82311c4209d43668611021204dc09c81ed03e601f44b38ec7145d01f6127825103ae06042ba80d100fa094a084cce5021231aa058c53f03b20e742b9856f0ace3b7c0588a4b145e28342a88dd10d9a19646f482d705b2389453540b180d6091c1d780b112e603bc12280ed01a607540268231078e06fc6fa829d06da083429d819f0a2102c603584b1048e0efc2cd80e30f7602c40f68201043a042418b40b1816204ea06ec05d075e08a412380dd1dbe093c128804d03ce2f845258215113503761d780eb00ba08a412385731dbe037452589b31136154415886ac81bb0abc06e804d03ce0624108859b17cd03ae2dd83e104da043403a80eb1af906864ef8f75112105c64ac820b07e904ce1468edc826312ec75f41178342226a080c48f0b2903567b283af048604c409980f503b20f040818101078a0f0c07e80d5014205c408b8a51146a26e453e80f31f1e1af44b6417185f21ad40fb4117822e266c4db89a710d60f6c11f41178c460a745278a1102e2227a06acf65075e0e7412380d514a229dc51a8a1313720dbc08b82c915fe2454118853d017a1dbc3c5838d056606ea08bc205116e019408b40d5848e3d941d78d9504ca0ca418188b715fe371c29f8f6501ea12c44b980a30ae6159c293822d0c2a09d44cd898f118a02f406a878a84eb0a7413a8e2086533c4c3bb8117064f0a7402642659eca16ec14882648343227c0d0889083173af40c58f7482e305c475741a19142220460f8f32806f03ac01b4199834206645e08109174908d62ba8234847f15444d4408584b608fc04241719b4a05c212dc25b199909961328d6684df09bc7348a2a86170c2c7348e9b12150c961fc869f1d2a153c52843138626287a191ca77149629d45068a2f1b6e374206cca51142628d45388a6906de0362190c7c30f5e1d443e7878900621c1a069c47908fe034a0cec129078d057e0ce815e863f26841d28998863b0c741d4839f12090c7647783a511f10c5e6528c9e80ff0efc17c807e8627) (q (ReplayFast.packedGroup 6 0x6a019c37f09762d7c26e8be1030606246df8f751275009e08185510b0a0a340d981331ad238b479e8289052e08b46fd86cf0d9a1a14013836f0066234c42787b911c900ce29e80bd15761a7a013c88913a61ee44fa4021911219cc410400b8042292c175800a80430c8c2a8800b806625ac489800b1465003e4148dbf12b1001e0008037000e269c00789b91336330429f85b306de15442c28021118900967ba860901850086049899107f214f449681971c723b1a007c007136626e44cd88c5125a002e70d81051d8d001e01b8001000e29445e38a350a7e0dbc00580a10b660f240498a7107f2155448a8587046214f401381768017001c5288a3506de00dc5e3800114ee002c25783df062a003c41c81ab041e124c4b68299013e39947b7802102a6189c31286050c9e071c0368119022a0c0c1a0834d0592063c1c7842d0a7237d453440218d221a646d186010b8e378a007ca5106de14fc2c38915046214f4013800f1142179c5388a1307f215542ea869b0c1e390c05d8f610d49003e118858715b6157c00782570c4a12341928a69004a29c2005ca3513d60f641b78bc70a7e245405e8027004215ec2bb816104ae10b432b80bb0c26397c5dc8a691426112c00540278b0e15144b6829900c100865e3853f001202ac1b182df18b6166c63a400f95b63d840c24007806e019c251800f07be0c5405084c3198200443ce8a1f0f2e1e6c232829d004220844fa81ab098e14646e88f111c7e3c3c36585ff06220c3c6d1827704e603d407b823705da001c44485ef04061a8c6f08157038900860508cc100d60be4034400f80ce00dc0078a1f13be33042d98027105200840d5849f12b22bf43138605013607241678a46804f00042d9853f0126292447f895904b2009c0268890801f018c0338001006e003c02584a30a7e16cc049876b099e01740378d4509820b6a037c93b12ca2524184868880bb205c418881f01ce362c546404b80963304444882100ba13246a0404b82fe154429f85b3012611bc03786cf0d96368c7c9804b00e221dc57387f280e306b473b893b0152201a02ec88913a63dd4410400f80ce00dc000800f00c6013610d806b05f2133c251853f0b66024c346805d04b9003e0bf855100d233042a8853f0b66024c03786cb1b46003c026884e80df3af41404069911200fc478406780ce287c14e88ff04620bac4ac8ec90a0d019e031806f006e019c034807106de01f43b5831507be12bc2a884bb1bf61b3c36686cb0da6181472186591b46171c6f186e7100e18ac5aa847101ea04d440f84d110620b6421081b50736093415c4071945e253c74c882080d30a740358dcd096e179c2a88df90d9e1b343658e430cb201c41b7800f121e243447288b505b21084315839b08e209340da806880e328bc4a789f511e228b41fa862b08e206d2033c03700e2019c14e836f0aa201ec03ecd9501d501ee25d8dfb0d9e1b2c36986051b46171c6f18807102e08cc71d83d90a2211c429c81690306070a038c06f006e1dac6ca85511bf201c436786cd0d96156c26881bf0c3603040b3807d11a6239403d890e80fb003c730894e80f7124404140719b2a15446fc86cb00ea003c0388a2e80eb24344698be1151a2392038c9d313ea28b41a88a8c801f0dbc007406f826201bc44881ad0c562562037c55102fe04c46fc86cb00de22241b7800f109d01be2a8813102fe37e43658da30099019e51789d300b22082011c02304a90186119853d1d8e18fc307405d88a60d92026ce770d2622d2025c8811cee252201bc2dd006e293c53e8a3312d60a9c11986490a7a244a01dcdb904b201ea01bc03714a225b407f8a34806f00bc6f88959012a22d2019c4bb0b521b2c2e08f1d1d1223c2017c535050500962ad85411e9100462a3830680030004113400f8a7a0b4a000c0d503b2000400783af00ba004441c8025014229dc115820f1dbe2f9a012c001001e004451a83af1dbe00942d98915017a0f7c03781a2804b003c0008011107201741d78a770456083c53b83af07be091c037807900ca2f42008c001075e003c29f80d503b20e742588edf004a00440508973014603bc53b856f03aa074c6fa8be70416228400480d3037e0362012c05d075e2ba414681331caa01d2008c00f1dbe12c40008a51146a0dbc1d7800901aa07644dc8587077e0f7c0088e4705f216cc45084ff122a29c4118853d0abe0c94312401194ee0f2429f800914a20efc1de83df1426091c03289eb061207e4248806d065618f451d864501020b64538855b037e149c450822d04f5003e0008a51073a003c51a836f14fa14d40798583122a3b7c05e896d158a06541c5400f946a0dbc53e853501e6160c00483e1001e370441c80111f32228401289b91bba2454266896d14e20964117829f0c31009629a8e6914d200a40a981b11229003e1b7800e802329dc51a80f314fa0dbc29a8101001f1afc327838b017a2452005c6a514e1000606a81d9004a00dc00085b30142128c5748edf075e01741ef8079077e087c7238e23044208d427e4001806e009406a81d90002002c0078edf01dd003e06a8025006e000400583af03b201e46e384a500ce00cc14a8110801707641f083bf094a0044007805d075e022c005833c8023090c1f0813d1f260f241d7839d066e371c20880170f7a) (ReplayFast.packedGroup 6 0xf7c0358143010202a4055c3cf073e02f461681d918f102a61188a410292223c6e685e713fa12dc51e835505b239cc4ab8259057618d431886471b4605e41a34017828609c400b892901270f3c0494017828609c42a8831507be14fc118829d005a16b456381dd0d9618bc331868f1b460aec1398ec104ae11b407a83c70a3a005c4a8409f985a04b46344017813e0fc400b84d8813f0d544a240998286026404f89bf13120d641e980a51349027e04c809f0b7a01760a1805d0126290202ec14302920172052c08d073e227202ec06501260fbc4ee89fd111e19a42488309097a191c3428da1068e116421682d700ba28f204fc14307a627bc03289cf097a250c2ac829904b20aec31a86330c6218dc323861b1b4617147588e3b07e20e5423883468133012c0a18271012e026404dc09312fe01644cf409987a6249204bc14304e215440e08231053a00fc56381dd0b5a18bc33186cb057a0aec6d1818d04be09cc760846d08e202641f783ed0746025a038c35906aa01c204bc08f0aa2025c1a780590f1a1e3c3064099853a15442d686cb1b463b04118827308e211b40a181dd0c5e0aec12f82bd158e00fc13883d3012f24f42d686cf0e8e1d0c0578934800b025c1cf8e7d07da0a743318005118d025e47b8059119d024e046839f01e101660b9868a8097012c14785bd0a7e3d6c0498087117e239c47687f900b22332049c28f1eb601da043c14300f6247c400803511bd01ee6e886d10b8a0fbc6de80ed11b1012e14785bd0a7e3d6c043804b13fa286c032807a8097024c0a1804b00f60c9c73e404b93ee012c4c540719396270c03889ce81270f4c1e789c2810f024c043807500f6277441380351481024e0a18dd10d9e1b3436886050c9e171404680931b7a0fbc1aa89d681270f241e98a5313ae25fc40980cb13a901f6118807c81170f4c1e789d0811302244e28359140502261aa89e0810f0d54161408593ba00fc439408386aa0692015c5b3099a00aa040c0b3018a0dcc6d6407b879e0e7c03d407f9c86191c16c8421068e0d2c18887b480fb0aa448d89c880f70b9c046407983720ab40198f6680ef0f3c1e988ce80eb0f3c1e989dc8033161c4f8801913b901ce2c383cd00322902038c0bd0a7a06ba02ac3cf07aa23ec01f89a280a7154426485a90d961704366864f007e023474989a2802f10b41ce857c802b01dc03c8aa1012e3a3c00b801500aa014c27e84cd05e61172026c49f07f206a4262804c80df171c15f40418aa20102034c16f053e08bc12c861c80cf3b1c4b14063901a218c7ba894280c30554458405d89a2109201dc1ad007e38fc284803a809b3d3c7ba404b903a01644e14049940a0dd44714047895214fc2ad844b0f91011629f802280870d440e140418a8e154c4af403b8a8a058201bc9d911b600b44f1402f88422642012c4c7027d006611880188043297c0648962803302f421a4011853e0092005c55902de0a7c7228420800f03f47cc40018016001c0088001003200843e7831507be2f1c0ce853f01420ab415288a7007100861468d688033040c0034011801624540058a5114fa14dc2c18a3501e625b41b780bd0ab23b1c12c822f0c1e046c23185d4800300040058021005e00dc01d8bc7146a041c008841108a200641668f290a2500ee2d98bc6806f002c003802f00422ba45e3402f8016001c01789eb020620e453e8915052a352479e86c1114218147ba402f8042002c4f58a51000e29f424d8103006622844b689150ab20964117829f1a921afc362861b0b8e39840b3816f14e207bc2dc8267007632aa010c00b000e27ac53b8021005e20e448a8a3507b225b476386130c82380c5094035937a190c701402f851a06cc7168915146a02f416f8190804327ac0398a1305be0d8c18485bb14fa040c53b8491122a25b475a8cb704b208bc360811b0c82043c195401188a200a40af85128017002c00380210022040c1ef8315122202847198de50986330444488211a7623c2008c00b0042128c00381030022009e006805b055a009c7114011802200bc41481a1112227fc151827d0bfd00be2a88d550d9e1b343028611005e213c42e8ec7111100be7c9802f1eea080c46983f5127500be3ff88071d8e2082008c00702060084005806b15d20a340d980330d7624442618cc11f26077c478801104c22224716894f04ce064c16383f5044a01fc0244021800e00bc14a81031e7a0bac6aa86cd0d9618442e08037006a0f6c010402f800e002c17580331aaa1b3436586110b8200dc017803507720f6c2324037922625ac7638a32806b00bc2c740338206003402d82ad05f2009e0de801a801f00340dc8dca8017009c003800b11fe292c007810309760a3479e81711121009e013890f145e259c76381050cd5009e00381030aa2002c00084bb004e00d4019800d0372016c15686c71e7a06f4116851f0b521b34308801b04fe0f7c01b401b86360c6400d4037998214fc1df859b0b3e12242bd84d104ae029403a4033800e002c01a8cc10a7e088c5af8037052e37ec36786050d0a00cc01cc10307be3acc0968e330a3a02ac5f34037800e002c01a8cc10a7e040c25d85a90d9e18143428033095e0f7c18a8f5b04fe06741458047008a00e4020804306421204774836905fe07c201ac8f1104236fc4a7401b806a)))) (q (q (ReplayFast.packedGroup 6 0xb60a182710aa2024c01a802d00b227e4022893e805b154408183c907a6244449a8dd10d9a1b4c34185c719f600b440c82a31b7500d6251802715d2200c49b818b10b1009e0818026803b005c0028035007200ec0a1801d04c2151c01e82c707a6072c43f403b8286154401d83d3008a0164441803f132900ee2a881130b5a1b343418cfb139a261c43c84c700f900e60028017006a050c29f80a1005616cc1e480390086131c01d834f1dca011e151829d10d100ee4c089d1022600ec43a4043931a280410b887e807315440498043007201160ba8dd0808702144bf4039931600fc43e4035803200d401c403d9302271414e8d9314f500760a189e307a6007201cc1430116007401c81cb02b2274201cc98d009227ca00ec9e31356007450240358032050c0498035074a073c4bf898b006f0f4c0e54035828627644d089f907a6007614e84c704f1006626784a3007a00ac2d9828f0d1a086c229836509f5005e00b8035028609c41ef82270102010400c8093003a257a01ac99d0009005e00b8023801e001200cc9530086216200bc0050046005c147803d00320f3c01b80348033050c01c40178046001400b899d0031010e13082c680330f7c0a18227010200d400c801d053a26aa00bc017000900d64cc88871c5200fa011c005028600d4147803d004600dc01cc3df14c6336a01bc28f007a089c25183c90b4e145453180811b960b2c0ff83611cc500d6002801707be0284011c14301261544011803f058e09844d0402390ce0bc40e7888a802f01ac7cc4005800a050c00b80231212297401b89e5008a12441ac8035052e0ab452d8894806b040c099882d006a281a01bc7b31212040c0a183df062a28a40ce82970031008e00b81430046240c138895c8047005c00281030286008c01b88d107a612441ac84bb01323b94107829702661ff2011c017000a00e401184bb0206050c13880891dca0a5c0998043041e2012021c3ef0cd21a142fa80990926205201cc02302060f241e983cf122220546df80db0059008e081814307be0c546b4827f0d8e09c406d885a802f001400b8023123e050c0498a408047001400b81430086008c46f83d309220d6401c82ad10a612fc10580988073005c46f83d3020604cc04388ec8047001400b80430e7e040c0a183df062a35a40118911033a165c40082a5041e00e2021c005002e050c0218045008e0194052404b9d8e018a023c10302862774248835907de19a43428f01111e0ab409989fd006a209a022c10302860f241e98911103601944e7820f092612f426e89430d3209640374043800a005c081814307be0c546b48023122209fc2cb86c70126088c45387ad0072067200bc143002e010c02288d907a601ec47340458e6a040c1ef831511ee06741e782971cf9010e0a182710126254200bc14309761a2c36786d10d0a171400b8037008603b41f7404382060f241e989110fee03b46fb403782060f7c18a8d691d66244413f85170d8e295c0fa86f9044600e409440178d161b442e286cd0c9e050c13880db011a00b41f7801700e100b600b83d3126d005e08183df062a35a413f86c710b100160028017005a2974503890913ca0f4c51480370c26019a01bc4bd0612190402181fd14a900b600b8005028600b448188c311a212ec14e83d306b23b92016c005028600b400b8005006e050c14e80450112280c2638ee4808b0a740a184bb01123b9201bc017000a050c1e982711271005e002814307be005c4848a5d140e0d540408a29079e02f46168c75013a3c8200bc0050286005c48188c3053a23bc1e784bb1dca0d544714017800a050c00b802d84e224aa00bc143053a006400b8a2480330f7c1e780bd0102027a00bc14909760a741188e4b04ea1b3c36586d31b46171c0b582bb057a27cc3ca879308d211c412f80ae800b005c0a18005004601d400c891f11fa0bdc46f835907e619a433386470c9e1a0c6c489190952150c1c380471241006600b80050286008c03a8037005a01d4170822717260064039835906c635fa01bc143008a0f2402e802d937e26244d283590149008e1ef8d8f062a29e428b82e1044e225c6784005802e050c02580050286005c0258551004600dc022802d130a0f34036c3d300b333ec7468e56805b15440a1868b0d9a1a0c67d802d130d00de1e4809a8047050c00b804b0aa208c414e85070d0633ec0118037079a00b61e9805880470a742a885ad0d96368c4da802d028614fc04b8023102620941e48058809712bc1ef8d8f062a1d9c0518517044e225c67882d1073e0a7418f4017802e012c2de814300da247c04188df07a60d6447e82f707e619a433386470c9e362448c8047808e23b422c891c8107232c48f814311fa0f3c476839f07da199c33786590b8e01fc48e85e710a60a6c2fc407f8aaa02da036c14300da001603b800480db01fc00f829d118e230404188be803f0f7c2a881430b5a39f436586d10da617ac2e285c707de0fb415e82bb069a023c1d1818d060601b408e811f0e46007a03fc3cf11820f3c14e88f7028615442d686d30b8e0af415d818d14ae084c25d85510b5a1b3c1e780a911ae0e8c1d387230e3e212c47085cb0bce175c03f88f481530d54470409981ae0fba00bc5bd028602641ef80170152269404080aa815316f40258099002e) (q (ReplayFast.packedGroup 6 0x1e0018001000a15440a18007001a2d24460802511c1003646481b711f5001e1ea83cf11f500160028003000e0a54000800d02063cf400a40058006000400285bb001a003c009400d800600040a18271001a005c74986b91b2228ec16289271ba224aa00bc95501262582006c0030002050c13883d512c2000c00083d5000e202c4988def0a32252a002c003000e0a54000814319be048c0028f3d0025001e00380030002003400b8033002b050c13880150032154400d8e930a6e1ae476a8d911ba2215a00dc941008a252a00bc0030002001c006814304e2005c00cc939128e05944b04017828609c400a8551002e00641f7801b0a6e050476a885e803707a44ba40198206016c15686c7037a149400d83e1078d005e33286630b823644143868b12e9003600680330027050c1388013002e251c4b0885b1d260a8c7ae4017828609c40098551012621644aa85371da9003608181430b76003476e812d19bd00360a18271001a005c049895d14ae216a00bc85914ae2542009c3d5079e2552006c315001a1b1c6e685e704fe12dc18083c90d961b442e085c5050e0bd41f64007800e004a00ac3d507a62502009c00300020f8414881430026005400e8cdb017a3daa009c1430126005c6e886cb0b820a1c4ed801187a60112003c011000600040a180070792006400e80bd0522007c57b8c2307823e6405380c5018e004c0288a20803f0bec55e812d1f32011c62c401d93e6266451384c704620a7429b8b53055500660a1809304e2005c6e886cb0b823a4c4aa4017931602544fd40078022000c148800102860204003801516d6336c62f8f99025a02f46ad82a3110d00561ea83cf144d001e14881430aa2024c003805316d6336c0968f991e62356a003c315094e0f5402a87a9111a001c1764011800616ec002c003052200040a18cdf05f6318405c80bd000a337c13883c1024e04b40958cb119163574601815d053a017c02b85e0800b050c66f8d67025a0f546ae829d1345000e0008003002a005c00280111242153445e40118946009c42988ed099602840158ae907be247440088bd0022237a00ac003002a006452f896305c628a200cc003002a005c0028ae9105a00ac52c84a3004e22544b182030352155c00e40158032005c00180050946050c081801f07be0b9411380230042166c2ce80151dd6099c5ec8cd31952043c17d8c5080470a34010ceeb04ce34fa00fc0170206006400181431222007c03a82e5044e32e46778ecf05f62fb40878c78803f001400b8103004200640018315003e002c3d681250159008600b80050946009a00ec4c500d100660028003002e2ba401580a109460f7c013800b011a194432a86050c2e012a005c88f13fa255c51e822f04b2002a00bc0170006001400c88cb11be007449080c911790076484802b123a23f417b88ed08b2024403f40198006006400e80211359007600c80170006050c01189c1003a2622011c0030286008c01683d3069e0fbc333866f0d06171c6cc8eeb02da25e2016c9f10192250a011c143143a273c00ec54b00d9006600b8003000a00ac00c801d135a2254514853d017a1dec12c8962803b00744d2898913220234328864708b2265a00ec01d004602341cf864b147618ec2af807f1149008e4ee8a3d111e1164314855e803b08c42c3888513fa285c2af853d06de2dfa00bc003000a050c1ef80a1002e2424465802d1242214c1d2829b11fa089c1e78cef025a35aa00bc00507be028400180090286005c1478f99003e00744d68a5f112a098414d8e50803f0f3c05e8efb044e020463c401d80120f7c0508017051e3e6418a801d01d209841d2854b19f61abc35886b31c8617142e382bf003e13340e68303069a0fc200fc88f053607940178996803b0f7c050801d0a9615644bc401d948609847c08cfa802f298c172801c8007001400b801f0006128c0a18027004600d44688905006e238a01ac14300ee00e401f83a505460adc42440238946009c2c2802b15d2008c01e88d1109a238c48087fd06120132011c2a305422112001c01f002e0014011814302060f7c6d680a1063a089c133804100060f3c6a98cef006a04b43948128806b0ed473e824b05462112001c8f9000622c2011c023003f005c002801f006a00ec0a180431186234442681ad07a6132471f86631b7a238a021c03b028600f403b803f8aa216b436885c51cae00e201ec5510b5a1b442e2814301420f2473e83ef119e0d3c4704035800a007c00b8019028600d44828003116500d600c8143006a00e41d28e57056e199433188bf1b463644162403991b6011447440358032050c1e988db000622b200fc035002e00141ef80a10286007c48288ef11c60f3c0ac401f8076050c00f83cf07be028401c800311f100ee151829d108d00e62a883df0142212c15182c71d7a1b3436586d10da619646d185c50b8e0af4104820711f20e9413183f111821c8c38f88e104f60d4c28782390ba20e642f280be806b005c002802d899e050c1ef831501423a9c1478a63063a00761138cd8802f001400b801d0946009c081814304e200b401a8039007a131c01d81cb069e224c1518ee48077278c01d8874807b281443f803b84c2151c163403987920f4c48889e310ea34ec40a40358946009c0158ae9033e216c49c818b1009) (ReplayFast.packedGroup 3 0x46000800507aa3a4c35f864f011a27f2007c34d0012290c4fe89a506aa157c520888f1f32372c267804f104e069c22884110052103c24e8412801b040c03c4007800a000c000814301262912002c0030002001c0028143001a241c468816511c500360a1800d07aa2d240078045119d003e4668eb50d72364433588ae801b237400888ea800f00140018001000e003448388ef1e061ae46c8866b1165003600683d50aa2040c18a81431692050439288f7027a212c47084c9054619cc76a87fb05de37cc2668061006223d2006c14311f60f3c73e82a11175001e0028003000e241c46188ef1d121ae46c88a3b0589))) (q (ReplayFast.packedGroup 2 0xb0c006801102ca21ec005894280230f5474986c50b8e050c442894d00170a7c6dc400993fa0d54520800d111e00244138dbb053e255a004c0091bba1334005400f8002001c1ea8e930d8617140a183ef1cae1afc327808d0d7228ec3608605000a003c000800507aa3a4c0a186bf0c9e0234008816513b9) (q (ReplayFast.packedGroup 1 0x1e0018001000a001c53083d51d261afc30889631d8e28a2003c0030002001c002800f07aa3a4c36185c502860fbc35f864f011a1b142e3800900ca) (ReplayFast.packedGroup 0 0x600040a18005000e24244918b4911f9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22665 : (runProg 6 (evenMask 217) (s22665,get4 s22665 0) p22665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h30 h32 h64 h78 h79 h90 h91 h96 h106 h109 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s22665 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5087 u90 90) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,(R (R Z5720 u103 103) u107 107),Z1182,Z1182⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6988,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3528⟩,⟨⟨Z334,(R (R Z5261 u103 103) u112 112),Z334,Z334⟩,⟨Z1487,(R Z5859 u127 127),Z1487,Z1487⟩,⟨(R u117 Z2745 117),(R Z7187 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3794⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R (R Z5385 u90 90) u107 107),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u68 Z1862 68),Z6334,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2914 57),Z7504,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4210 u103 103)⟩,⟨⟨(R u4 Z973 4),(R Z5523 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2151,Z6622,Z2151,Z2151⟩,⟨Z3104,Z7838,Z3104,Z3104⟩,Z4498⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5150 u106 106) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1229 u96 96),(R (R Z5755 u106 106) u107 107),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2639,Z7071,Z2639,Z2639⟩,Z3589⟩,⟨⟨(R u1 Z389 1),(R (R Z5297 u112 112) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1560 32),Z6010,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u117 Z2780 117),Z7339,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3839⟩,⟨⟨(R u79 Z734 79),(R (R Z5416 u90 90) u127 127),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1931,(R Z6410 u30 30),Z1931,Z1931⟩,⟨(R u121 Z2942 121),Z7637,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u68 Z1013 68),(R Z5548 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2245,Z6737,Z2245,Z2245⟩,(R Z3205 u125 125),(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5191 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1296,(R (R Z5785 u106 106) u127 127),Z1296,Z1296⟩,⟨Z2678,Z7107,Z2678,Z2678⟩,Z3675⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5330 u90 90) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2817 53),(R Z7410 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3877⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z5452 u91 91),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1975,(R Z6490 u64 64),Z1975,Z1975⟩,⟨(R u121 Z2974 121),(R (R Z7696 u30 30) u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4314 u91 91)⟩,⟨⟨Z1076,(R Z5585 u127 127),Z1076,Z1076⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6784,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3331,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5219 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1407 32),(R (R Z5816 u107 107) u127 127),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u53 Z2721 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5363 u90 90) u103 103) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6250,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2885 u64 64),Z7455,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4150 u106 106)⟩,⟨⟨Z913,(R (R Z5479 u91 91) u107 107),Z913,Z913⟩,⟨Z2072,(R Z6534 u30 30),Z2072,Z2072⟩,⟨(R Z3073 u64 64),(R Z7754 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨Z1128,(R Z5676 u107 107),Z1128,Z1128⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6843 u30 30),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3424,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5096 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1190 32),(R (R Z5732 u103 103) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2581,Z7042,Z2581,Z2581⟩,Z3538⟩,⟨⟨(R u4 Z346 4),(R (R Z5270 u106 106) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1498 u125 125),(R Z5867 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7244,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3803⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u53 Z1874 53),Z6354,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2921 57),Z7514,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4230⟩,⟨⟨(R u4 Z984 4),(R Z5531 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2158,Z6658,Z2158,Z2158⟩,Z3158,(R (R Z4528 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5158 u107 107) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1233 u96 96),(R (R (R Z5760 u106 106) u107 107) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2663,Z7075,Z2663,Z2663⟩,Z3595⟩,⟨⟨(R u65 Z418 65),(R Z5311 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1568,Z6058,Z1568,Z1568⟩,⟨(R u117 Z2784 117),Z7348,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3859⟩,⟨⟨(R u79 Z739 79),(R (R Z5421 u91 91) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1945,Z6434,Z1945,Z1945⟩,⟨Z2946,(R Z7644 u30 30),Z2946,Z2946⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R u53 Z1027 53),(R Z5554 u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2254,Z6744,Z2254,Z2254⟩,(R (R Z3232 u47 47) u64 64),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5197 u90 90) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1313 u30 30),(R (R Z5797 u107 107) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2693,(R Z7117 u64 64),Z2693,Z2693⟩,Z3686⟩,⟨⟨(R Z514 u15 15),(R Z5338 u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u53 Z2821 53),Z7428,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2001 u47 47),Z6502,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3001 57),(R Z7704 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R Z1101 u30 30),(R Z5657 u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2348,Z6794,Z2348,Z2348⟩,Z3341,(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5226 u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5842 u112 112) u127 127),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u53 Z2725 53),Z7141,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3761⟩,⟨⟨(R u68 Z586 68),(R (R Z5370 u90 90) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1831 4),Z6278,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2895,Z7464,Z2895,Z2895⟩,Z4166⟩,⟨⟨Z924,(R (R Z5491 u91 91) u112 112),Z924,Z924⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6550 u30 30),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z3086,(R Z7775 u64 64),Z3086,Z3086⟩,(R Z4394 u112 112)⟩,⟨⟨Z1151,(R Z5691 u112 112),Z1151,Z1151⟩,⟨Z2472,(R Z6855 u64 64),Z2472,Z2472⟩,Z3443,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5114 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1200 32),(R (R Z5736 u103 103) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2607,Z7057,Z2607,Z2607⟩,Z3566⟩,⟨⟨(R u68 Z361 68),(R (R Z5278 u107 107) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5935,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u53 Z2756 53),Z7295,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3827⟩,⟨⟨(R u14 Z659 14),(R (R Z5400 u90 90) u112 112),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u53 Z1887 53),Z6370,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2929 57),(R Z7538 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4246⟩,⟨⟨(R u4 Z990 4),(R Z5537 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2162,Z6682,Z2162,Z2162⟩,(R (R Z3182 u30 30) u64 64),(R Z4546 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5173 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z5771 u106 106) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2668,Z7083,Z2668,Z2668⟩,Z3615⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1611 32),Z6110,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2788 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3863⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5429 u91 91),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1952,(R Z6453 u30 30),Z1952,Z1952⟩,⟨(R u57 Z2950 57),(R Z7659 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u117 Z1056 117),(R Z5567 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2267,Z6768,Z2267,Z2267⟩,(R Z3237 u47 47),(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5205 u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1363,(R (R (R Z5801 u107 107) u112 112) u127 127),Z1363,Z1363⟩,⟨Z2703,Z7123,Z2703,Z2703⟩,Z3712⟩,⟨⟨(R u4 Z548 4),(R (R Z5354 u90 90) u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1762 u106 106),Z6202,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2845 117),Z7438,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3885⟩,⟨⟨Z859,(R (R Z5469 u91 91) u106 106),Z859,Z859⟩,⟨Z2033,Z6514,Z2033,Z2033⟩,⟨(R u57 Z3011 57),(R Z7711 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨Z1114,(R (R Z5663 u106 106) u107 107),Z1114,Z1114⟩,⟨Z2362,Z6823,Z2362,Z2362⟩,Z3355,Z4674⟩⟩,⟨⟨⟨Z264,(R Z5247 u103 103),Z264,Z264⟩,⟨Z1447,(R (R Z5846 u112 112) u127 127),Z1447,Z1447⟩,⟨(R u53 Z2735 53),(R Z7151 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1838 4),Z6298,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2904,(R Z7482 u64 64),Z2904,Z2904⟩,Z4182⟩,⟨⟨Z938,(R (R Z5502 u91 91) u127 127),Z938,Z938⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6570,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3096,(R Z7796 u64 64),Z3096,Z3096⟩,Z4406⟩,⟨⟨Z1164,(R Z5706 u127 127),Z1164,Z1164⟩,⟨(R (R Z2479 u47 47) u64 64),Z6886,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3489,(R Z5057 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5135,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1211,(R Z5747 u103 103),Z1211,Z1211⟩,⟨Z2611,Z7064,Z2611,Z2611⟩,Z3574⟩,⟨⟨(R u68 Z373 68),(R Z5293 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1554 32),Z5978,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2760 53),Z7303,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3832⟩,⟨⟨(R u14 Z667 14),(R (R Z5407 u90 90) u127 127),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6394,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u121 Z2934 121),Z7586,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4258 u90 90)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5542 u106 106) u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2212 u47 47),(R Z6710 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3199,(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5177 u112 112) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1254 57),(R (R Z5778 u106 106) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2672,Z7091,Z2672,Z2672⟩,Z3619⟩,⟨⟨(R u14 Z446 14),(R (R Z5324 u90 90) u91 91),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6126,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2807 53),Z7388,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3873⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z5445 u91 91) u107 107),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1971,Z6474,Z1971,Z1971⟩,⟨(R u57 Z2954 57),Z7683,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4304 u90 90)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5571 u112 112) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),Z6775,(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5212 u91 91) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1395 32),(R (R Z5810 u107 107) u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2714,(R Z7128 u30 30),Z2714,Z2714⟩,Z3719⟩,⟨⟨(R u4 Z560 4),(R Z5359 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,Z6234,Z1782,Z1782⟩,⟨(R Z2880 u64 64),(R Z7448 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4126 u90 90)⟩,⟨⟨Z887,(R (R (R Z5474 u91 91) u107 107) u112 112),Z887,Z887⟩,⟨Z2044,Z6526,Z2044,Z2044⟩,⟨(R u57 Z3015 57),(R Z7729 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4358 u91 91)⟩,⟨⟨Z1124,(R Z5669 u106 106),Z1124,Z1124⟩,⟨(R u14 Z2366 14),Z6834,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3385,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R Z280 u78 78),Z5255,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1474,(R Z5850 u112 112),Z1474,Z1474⟩,⟨(R u117 Z2740 117),Z7163,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3784⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z5379 u90 90) u106 106),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u68 Z1854 68),Z6314,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2908,Z7490,Z2908,Z2908⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z967 u91 91),(R (R Z5507 u91 91) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2143,(R Z6598 u64 64),Z2143,Z2143⟩,⟨Z3100,(R Z7811 u64 64),Z3100,Z3100⟩,(R Z4474 u106 106)⟩,⟨⟨Z1178,(R (R Z5714 u103 103) u106 106),Z1178,Z1178⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6934,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501,(R (R Z5077 u90 90) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5092 u91 91) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1184 32),(R (R Z5721 u103 103) u107 107),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2560,(R (R Z7000 u30 30) u64 64),Z2560,Z2560⟩,Z3530⟩,⟨⟨(R u4 Z339 4),(R Z5265 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1495 u125 125),(R Z5861 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u117 Z2747 117),Z7191,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3799⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z5386 u90 90) u107 107),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u68 Z1863 68),Z6342,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2917 57),Z7508,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4214 u106 106)⟩,⟨⟨(R u4 Z976 4),(R Z5525 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2154,(R Z6626 u64 64),Z2154,Z2154⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7845 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4502⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5151 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1230 u96 96),(R (R Z5756 u106 106) u107 107),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2658,(R Z7072 u30 30),Z2658,Z2658⟩,Z3591⟩,⟨⟨(R u1 Z392 1),(R Z5302 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1562 32),Z6014,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2781 117),(R Z7342 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3841⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5417 u90 90) u127 127),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1935,Z6414,Z1935,Z1935⟩,⟨(R u121 Z2943 121),Z7639,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u68 Z1015 68),(R Z5549 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2247,(R Z6738 u30 30),Z2247,Z2247⟩,(R Z3206 u125 125),(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5192 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,(R (R Z5787 u106 106) u127 127),Z1302,Z1302⟩,⟨Z2679,(R Z7108 u30 30),Z2679,Z2679⟩,Z3677⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5331 u90 90) u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1694 65),Z6150,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2818 53),Z7419,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3878⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z5453 u91 91) u127 127),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1976,(R Z6493 u30 30),Z1976,Z1976⟩,⟨(R u121 Z2977 121),Z7699,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4321 u91 91)⟩,⟨⟨Z1088,(R (R Z5653 u103 103) u106 106),Z1088,Z1088⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6787,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3333,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5221 u91 91) u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1413 32),(R Z5838 u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u53 Z2722 53),Z7138,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5364 u90 90) u103 103) u107 107),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1818,(R Z6254 u30 30),Z1818,Z1818⟩,⟨Z2892,Z7457,Z2892,Z2892⟩,(R Z4154 u107 107)⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5480 u91 91) u107 107) u127 127),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6538 u30 30),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R Z3074 u64 64),(R Z7755 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨Z1129,(R Z5677 u107 107),Z1129,Z1129⟩,⟨Z2465,(R Z6844 u30 30),Z2465,Z2465⟩,Z3425,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5100 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1191 32),(R (R Z5733 u103 103) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2582,(R Z7052 u64 64),Z2582,Z2582⟩,Z3540⟩,⟨⟨(R u4 Z351 4),(R Z5274 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1499 u125 125),(R Z5868 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2753,(R (R Z7256 u30 30) u64 64),Z2753,Z2753⟩,Z3806⟩,⟨⟨(R u14 Z654 14),(R (R Z5397 u90 90) u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u53 Z1877 53),Z6358,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2922 57),Z7518,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4234⟩,⟨⟨(R u4 Z986 4),(R (R Z5532 u103 103) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2159,Z6666,Z2159,Z2159⟩,(R Z3179 u64 64),(R Z4530 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5159 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1234 u96 96),(R (R Z5768 u106 106) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2665,Z7076,Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u65 Z421 65),(R Z5312 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1571,(R Z6062 u30 30),Z1571,Z1571⟩,⟨(R u117 Z2785 117),(R Z7352 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3860⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z5422 u91 91) u107 107),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1948,Z6442,Z1948,Z1948⟩,⟨(R u57 Z2947 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u53 Z1032 53),(R Z5556 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2255,(R Z6747 u64 64),Z2255,Z2255⟩,(R Z3233 u64 64),(R (R Z4586 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5198 u90 90) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1347,(R (R Z5798 u107 107) u112 112),Z1347,Z1347⟩,⟨Z2694,(R Z7118 u30 30),Z2694,Z2694⟩,Z3707⟩,⟨⟨(R Z515 u15 15),(R (R Z5339 u90 90) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1729,(R Z6166 u64 64),Z1729,Z1729⟩,⟨(R u53 Z2822 53),Z7430,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3882⟩,⟨⟨(R u65 Z840 65),(R (R Z5462 u91 91) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2002 u47 47),Z6506,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z3002 57),Z7707,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨Z1104,(R Z5659 u103 103),Z1104,Z1104⟩,⟨Z2359,Z6795,Z2359,Z2359⟩,Z3351,(R Z4666 u112 112)⟩⟩,⟨⟨⟨Z225,(R Z5228 u112 112),Z225,Z225⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5843 u112 112),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u53 Z2726 53),(R Z7144 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3762⟩,⟨⟨(R u68 Z587 68),(R (R Z5371 u90 90) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1833 4),Z6286,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2901,Z7475,Z2901,Z2901⟩,Z4170⟩,⟨⟨Z926,(R (R Z5492 u91 91) u112 112),Z926,Z926⟩,⟨(R Z2082 u112 112),(R Z6554 u30 30),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3090,Z7787,Z3090,Z3090⟩,(R Z4396 u112 112)⟩,⟨⟨Z1156,(R (R Z5692 u112 112) u127 127),Z1156,Z1156⟩,⟨(R (R Z2475 u47 47) u64 64),Z6870,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3452,(R Z4718 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5128 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1202 32),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2608,(R Z7058 u30 30),Z2608,Z2608⟩,Z3568⟩,⟨⟨(R u68 Z367 68),(R Z5282 u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5958,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2757 53),(R Z7297 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3829⟩,⟨⟨(R u14 Z661 14),(R (R Z5401 u90 90) u112 112),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u117 Z1903 117),Z6374,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2930 121),(R Z7578 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4250 u127 127)⟩,⟨⟨(R u68 Z999 68),(R Z5538 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2193,(R Z6685 u64 64),Z2193,Z2193⟩,(R Z3183 u30 30),(R (R Z4553 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5174 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z5772 u106 106) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2669,Z7084,Z2669,Z2669⟩,Z3616⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1612 32),Z6114,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2789 117),(R Z7369 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3864⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z5430 u91 91) u127 127),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1963,(R Z6454 u30 30),Z1963,Z1963⟩,⟨(R u57 Z2951 57),Z7661,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4298 u90 90)⟩,⟨⟨(R u117 Z1058 117),(R Z5568 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2268,(R Z6769 u30 30),Z2268,Z2268⟩,Z3301,(R (R Z4620 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5207 u90 90) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1364,(R Z5804 u107 107),Z1364,Z1364⟩,⟨Z2709,Z7124,Z2709,Z2709⟩,Z3713⟩,⟨⟨(R u4 Z551 4),(R (R Z5356 u90 90) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1763 u106 106),Z6214,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2857 u103 103) u127 127),Z7439,(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩,Z3886⟩,⟨⟨Z864,(R (R Z5470 u91 91) u106 106),Z864,Z864⟩,⟨Z2035,Z6515,Z2035,Z2035⟩,⟨(R u57 Z3012 57),Z7723,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4346 u91 91)⟩,⟨⟨Z1116,(R (R Z5665 u106 106) u112 112),Z1116,Z1116⟩,⟨(R u14 Z2363 14),(R Z6828 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3357,Z4678⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z5248 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1469 u30 30),(R Z5847 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u53 Z2736 53),(R Z7157 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3776⟩,⟨⟨Z595,(R (R Z5376 u90 90) u106 106),Z595,Z595⟩,⟨(R u68 Z1848 68),Z6302,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2905,Z7484,Z2905,Z2905⟩,(R Z4186 u127 127)⟩,⟨⟨Z940,(R Z5503 u91 91),Z940,Z940⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6582,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3097,Z7797,Z3097,Z3097⟩,Z4410⟩,⟨⟨Z1173,(R (R (R Z5708 u103 103) u106 106) u107 107),Z1173,Z1173⟩,⟨(R Z2480 u64 64),Z6892,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3491,(R Z5066 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5137 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,(R (R Z5749 u103 103) u127 127),Z1212,Z1212⟩,⟨Z2623,(R Z7067 u64 64),Z2623,Z2623⟩,Z3575⟩,⟨⟨(R u68 Z377 68),(R Z5294 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1555 32),Z5986,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2761 53),(R Z7306 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩,⟨⟨(R u14 Z670 14),(R Z5409 u90 90),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6398 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u121 Z2936 121),(R Z7611 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2215 u47 47),Z6732,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3200,(R (R Z4563 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5182 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1279 121),(R Z5779 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2674,Z7093,Z2674,Z2674⟩,Z3620⟩,⟨⟨Z456,(R (R Z5325 u90 90) u91 91),Z456,Z456⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6129 u30 30),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2808 53),(R Z7394 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3874⟩,⟨⟨(R u79 Z752 79),(R (R Z5447 u91 91) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1972,Z6478,Z1972,Z1972⟩,⟨(R u57 Z2955 57),(R Z7688 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u117 Z1065 117),(R Z5576 u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6778 u64 64),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R (R (R Z3314 u96 96) u112 112) u127 127),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5213 u91 91) u107 107),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1398,(R Z5811 u107 107),Z1398,Z1398⟩,⟨Z2715,(R Z7131 u30 30),Z2715,Z2715⟩,Z3721⟩,⟨⟨(R u4 Z561 4),(R Z5360 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6238,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2881 u64 64),(R Z7449 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4130 u91 91)⟩,⟨⟨Z888,(R (R Z5476 u91 91) u107 107),Z888,Z888⟩,⟨Z2046,(R Z6529 u64 64),Z2046,Z2046⟩,⟨(R u121 Z3027 121),(R Z7737 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4362 u91 91)⟩,⟨⟨Z1125,(R Z5670 u106 106),Z1125,Z1125⟩,⟨(R u14 Z2367 14),Z6835,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3388,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R Z302 u15 15),(R Z5257 u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1475,(R (R Z5851 u112 112) u127 127),Z1475,Z1475⟩,⟨(R u117 Z2741 117),Z7168,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3787⟩,⟨⟨(R u79 Z637 79),(R (R Z5380 u90 90) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u68 Z1857 68),Z6318,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2909,(R Z7500 u64 64),Z2909,Z2909⟩,(R Z4194 u91 91)⟩,⟨⟨(R Z968 u91 91),(R (R Z5508 u91 91) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2145,Z6602,Z2145,Z2145⟩,⟨Z3101,(R Z7814 u64 64),Z3101,Z3101⟩,(R Z4486 u112 112)⟩,⟨⟨Z1179,(R (R Z5715 u103 103) u106 106),Z1179,Z1179⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6942,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3503,(R (R Z5078 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5093 u91 91) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1186,(R (R Z5722 u103 103) u107 107),Z1186,Z1186⟩,⟨Z2575,Z7032,Z2575,Z2575⟩,Z3531⟩,⟨⟨(R u4 Z340 4),(R (R Z5267 u103 103) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1496 u125 125),(R Z5862 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u117 Z2748 117),Z7198,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3800⟩,⟨⟨(R u109 Z644 109),(R (R Z5387 u90 90) u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u68 Z1864 68),(R Z6346 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2918 57),(R Z7511 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4226 u112 112)⟩,⟨⟨(R u4 Z980 4),Z5528,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2156,(R Z6650 u64 64),Z2156,Z2156⟩,(R u57 (R u53 Z3116 53) 57),Z4506⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5153 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1231,(R (R Z5757 u106 106) u107 107),Z1231,Z1231⟩,⟨Z2660,Z7073,Z2660,Z2660⟩,Z3593⟩,⟨⟨(R u1 Z398 1),(R Z5306 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1564,Z6022,Z1564,Z1564⟩,⟨(R u117 Z2782 117),(R Z7343 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3854⟩,⟨⟨(R u79 Z737 79),(R Z5419 u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,⟨(R u121 Z2944 121),(R Z7642 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5550 u106 106) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2248,Z6739,Z2248,Z2248⟩,(R Z3207 u125 125),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5193 u90 90) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1310 u30 30),(R (R Z5788 u106 106) u127 127),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2689,Z7109,Z2689,Z2689⟩,Z3680⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5333 u90 90) u112 112),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u65 Z1698 65),Z6153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2819 53),(R Z7422 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3879⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1984,(R Z6494 u30 30),Z1984,Z1984⟩,⟨Z2999,Z7700,Z2999,Z2999⟩,(R Z4322 u91 91)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5654 u103 103) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6789,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3337,(R Z4657 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5223,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5839 u112 112),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u53 Z2723 53),Z7139,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3759⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5366 u90 90) u103 103) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1825 4),Z6258,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2893,(R Z7460 u64 64),Z2893,Z2893⟩,(R Z4162 u112 112)⟩,⟨⟨(R Z915 u90 90),(R (R Z5489 u91 91) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6542 u30 30),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z3075 u64 64),(R Z7759 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4382 u106 106)⟩,⟨⟨Z1134,(R (R Z5679 u107 107) u127 127),Z1134,Z1134⟩,⟨Z2467,(R (R Z6847 u30 30) u64 64),Z2467,Z2467⟩,Z3427,(R Z4706 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5101 u91 91) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1196 32),(R (R Z5734 u103 103) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2585,Z7053,Z2585,Z2585⟩,Z3550⟩,⟨⟨(R u4 Z352 4),(R Z5275 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1535,Z5869,Z1535,Z1535⟩,⟨(R u53 Z2754 53),Z7274,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3823⟩,⟨⟨(R u14 Z656 14),(R (R Z5398 u90 90) u112 112),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u53 Z1881 53),(R Z6362 u30 30),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2927 57),(R Z7521 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4238⟩,⟨⟨(R u4 Z987 4),(R (R Z5533 u103 103) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2160,(R Z6670 u64 64),Z2160,Z2160⟩,(R (R Z3180 u30 30) u64 64),(R Z4537 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5164 u107 107) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1235,(R (R Z5769 u106 106) u112 112),Z1235,Z1235⟩,⟨Z2666,Z7078,Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u65 Z422 65),(R (R Z5315 u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u79 Z1593 79),(R Z6098 u64 64),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2786 117),(R Z7357 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3861⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z5424 u91 91) u112 112),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1949,(R Z6446 u64 64),Z1949,Z1949⟩,⟨(R u57 Z2948 57),Z7652,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5558 u107 107) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2261,Z6764,Z2261,Z2261⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4588 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5199 u90 90) u107 107),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1349,(R (R Z5799 u107 107) u112 112),Z1349,Z1349⟩,⟨Z2697,Z7119,Z2697,Z2697⟩,Z3708⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5352 u90 90) u103 103),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1760 u106 106),(R Z6194 u30 30),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2833 117),(R Z7433 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3883⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z6510,Z2030,Z2030⟩,⟨(R u57 Z3003 57),Z7708,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4334 u91 91) u107 107)⟩,⟨⟨Z1110,(R Z5660 u103 103),Z1110,Z1110⟩,⟨Z2360,(R Z6805 u64 64),Z2360,Z2360⟩,Z3352,(R (R Z4670 u112 112) u127 127)⟩⟩,⟨⟨⟨Z228,Z5232,Z228,Z228⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5844 u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),Z7148,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5372 u90 90) u103 103) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1834 4),(R Z6290 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2902,(R Z7478 u64 64),Z2902,Z2902⟩,Z4174⟩,⟨⟨Z930,(R (R (R Z5493 u91 91) u112 112) u127 127),Z930,Z930⟩,⟨Z2083,(R Z6562 u30 30),Z2083,Z2083⟩,⟨Z3092,(R Z7790 u64 64),Z3092,Z3092⟩,Z4398⟩,⟨⟨Z1157,Z5702,Z1157,Z1157⟩,⟨(R (R Z2477 u47 47) u64 64),Z6874,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3456,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5129 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,(R Z5743 u103 103),Z1205,Z1205⟩,⟨Z2609,Z7059,Z2609,Z2609⟩,Z3569⟩,⟨⟨(R u68 Z371 68),(R (R Z5284 u107 107) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5966,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u53 Z2758 53),Z7298,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3830⟩,⟨⟨(R u14 Z663 14),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6382,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u121 Z2932 121),Z7580,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z5539 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2198,(R Z6686 u64 64),Z2198,Z2198⟩,(R (R Z3184 u30 30) u64 64),(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5175 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2670,(R Z7085 u30 30),Z2670,Z2670⟩,Z3617⟩,⟨⟨Z436,(R (R (R Z5320 u90 90) u91 91) u112 112),Z436,Z436⟩,⟨(R u32 Z1614 32),Z6118,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2805,Z7384,Z2805,Z2805⟩,Z3866⟩,⟨⟨(R u79 Z748 79),(R (R Z5443 u91 91) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1965,Z6458,Z1965,Z1965⟩,⟨(R u57 Z2952 57),(R Z7666 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4300 u90 90)⟩,⟨⟨(R u117 Z1059 117),(R Z5569 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),Z6770,(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,(R (R Z3311 u112 112) u127 127),(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5210 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1366,(R (R Z5806 u107 107) u127 127),Z1366,Z1366⟩,⟨Z2710,Z7126,Z2710,Z2710⟩,Z3715⟩,⟨⟨(R u4 Z554 4),(R Z5357 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1764 u106 106),Z6226,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2859,(R Z7443 u64 64),Z2859,Z2859⟩,(R Z3911 u90 90)⟩,⟨⟨Z882,(R (R Z5471 u91 91) u106 106),Z882,Z882⟩,⟨Z2038,Z6517,Z2038,Z2038⟩,⟨(R u57 Z3013 57),(R Z7726 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4350 u91 91)⟩,⟨⟨Z1119,(R Z5666 u106 106),Z1119,Z1119⟩,⟨(R u14 Z2364 14),Z6830,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3359,Z4682⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z5249 u107 107),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1470 u30 30),(R Z5848 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u117 Z2737 117),Z7159,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3778⟩,⟨⟨Z599,(R (R Z5377 u90 90) u106 106),Z599,Z599⟩,⟨(R u68 Z1851 68),Z6306,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2906,(R Z7485 u64 64),Z2906,Z2906⟩,(R Z4188 u127 127)⟩,⟨⟨(R Z964 u91 91),(R Z5504 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2140,Z6586,Z2140,Z2140⟩,⟨Z3098,Z7801,Z3098,Z3098⟩,Z4414⟩,⟨⟨Z1176,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1176,Z1176⟩,⟨Z2507,(R Z6900 u64 64),Z2507,Z2507⟩,Z3495,(R Z5072 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5138 u103 103) u106 106),Z35,Z35⟩,⟨Z1221,(R (R Z5751 u103 103) u127 127),Z1221,Z1221⟩,⟨Z2634,Z7068,Z2634,Z2634⟩,Z3577⟩,⟨⟨(R u68 Z378 68),(R Z5295 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1557 32),(R Z5990 u30 30),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2762 53),(R Z7331 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3835⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5411 u90 90) u127 127),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1924,Z6402,Z1924,Z1924⟩,⟨(R u121 Z2937 121),Z7628,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4270 u90 90) u103 103)⟩,⟨⟨(R u68 Z1010 68),(R Z5546 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,Z3203,(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5186 u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),(R (R Z5782 u106 106) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2675,(R Z7094 u64 64),Z2675,Z2675⟩,Z3671⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6130 u30 30),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2809 53),(R Z7397 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3875⟩,⟨⟨Z758,(R Z5450 u91 91),Z758,Z758⟩,⟨Z1973,Z6486,Z1973,Z1973⟩,⟨(R u57 Z2956 57),(R Z7689 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R u117 Z1067 117),(R Z5580 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6781,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,(R (R (R Z3315 u96 96) u112 112) u127 127),(R Z4653 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5215 u91 91) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1401 32),(R (R Z5813 u107 107) u127 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2716,(R Z7132 u30 30),Z2716,Z2716⟩,Z3725⟩,⟨⟨(R u4 Z563 4),(R Z5361 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1814 u103 103),Z6242,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2883 u64 64),(R Z7451 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4134⟩,⟨⟨Z890,(R (R Z5477 u91 91) u107 107),Z890,Z890⟩,⟨Z2050,(R Z6530 u64 64),Z2050,Z2050⟩,⟨Z3052,(R (R Z7740 u30 30) u64 64),Z3052,Z3052⟩,(R (R Z4365 u91 91) u127 127)⟩,⟨⟨Z1126,(R (R Z5671 u106 106) u127 127),Z1126,Z1126⟩,⟨(R u14 Z2368 14),(R Z6838 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3413,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R Z303 u15 15),(R (R Z5258 u103 103) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1476,(R (R Z5852 u112 112) u127 127),Z1476,Z1476⟩,⟨(R u117 Z2742 117),(R Z7169 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3789⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u68 Z1859 68),Z6326,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2910,(R Z7502 u30 30),Z2910,Z2910⟩,Z4198⟩,⟨⟨(R Z969 u91 91),(R Z5521 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2147,Z6610,Z2147,Z2147⟩,⟨Z3102,Z7833,Z3102,Z3102⟩,Z4490⟩,⟨⟨Z1180,(R (R (R Z5716 u103 103) u106 106) u127 127),Z1180,Z1180⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6945 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505,(R (R Z5079 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5095 u91 91) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z1187 32),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2576,Z7038,Z2576,Z2576⟩,Z3536⟩,⟨⟨(R u4 Z341 4),(R (R Z5268 u106 106) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1497 u125 125),(R Z5865 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u117 Z2751 117),(R Z7201 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩,⟨⟨(R u109 Z645 109),(R (R Z5388 u90 90) u107 107),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1871,Z6350,Z1871,Z1871⟩,⟨(R u57 Z2920 57),(R Z7512 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u4 Z982 4),Z5529,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2157,Z6654,Z2157,Z2157⟩,(R u57 (R u53 Z3123 53) 57),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5156 u106 106) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1232 u96 96),(R (R Z5759 u106 106) u107 107),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2661,Z7074,Z2661,Z2661⟩,Z3594⟩,⟨⟨(R u65 Z415 65),(R Z5309 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R Z6026 u64 64),Z1566,Z1566⟩,⟨(R u117 Z2783 117),Z7344,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3858⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z5420 u91 91) u103 103),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1942,Z6430,Z1942,Z1942⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7643 u30 30),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z1023,(R (R Z5552 u107 107) u112 112),Z1023,Z1023⟩,⟨Z2249,Z6742,Z2249,Z2249⟩,(R Z3209 u125 125),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5194 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1311 u30 30),(R (R Z5796 u107 107) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2692,Z7114,Z2692,Z2692⟩,Z3684⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5336 u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1706,Z6154,Z1706,Z1706⟩,⟨(R u53 Z2820 53),(R Z7424 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3880⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5455 u91 91) u103 103) u107 107),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1998 u47 47),Z6498,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3000 57),Z7701,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4323 u91 91)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5656 u103 103) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6792 u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3339,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5225 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5840 u112 112),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u53 Z2724 53),Z7140,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3760⟩,⟨⟨(R u68 Z583 68),(R (R Z5369 u90 90) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1828 4),Z6274,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2894,Z7462,Z2894,Z2894⟩,(R Z4164 u112 112)⟩,⟨⟨Z917,(R (R Z5490 u91 91) u112 112),Z917,Z917⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6546 u30 30),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z3084,(R (R Z7765 u30 30) u64 64),Z3084,Z3084⟩,(R Z4384 u106 106)⟩,⟨⟨Z1135,(R Z5687 u112 112),Z1135,Z1135⟩,⟨Z2469,Z6852,Z2469,Z2469⟩,Z3428,(R Z4708 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5108 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1197 32),(R (R Z5735 u103 103) u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2606,Z7056,Z2606,Z2606⟩,Z3563⟩,⟨⟨(R u4 Z353 4),(R (R Z5276 u106 106) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5870 u127 127),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u53 Z2755 53),Z7288,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3826⟩,⟨⟨(R u14 Z657 14),(R (R Z5399 u90 90) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u53 Z1883 53),Z6366,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2928 57),(R (R Z7530 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4242⟩,⟨⟨(R u4 Z989 4),(R (R Z5535 u103 103) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2161,Z6674,Z2161,Z2161⟩,(R (R Z3181 u30 30) u64 64),(R Z4539 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5172 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1239 57),(R (R Z5770 u106 106) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2667,(R Z7081 u64 64),Z2667,Z2667⟩,Z3614⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5316 u90 90) u91 91) u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6106,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2787 117),(R Z7358 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3862⟩,⟨⟨(R u79 Z743 79),(R Z5428 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1950,Z6450,Z1950,Z1950⟩,⟨(R u57 Z2949 57),Z7654,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4290 u90 90)⟩,⟨⟨(R u117 Z1053 117),(R Z5566 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2264,Z6767,Z2264,Z2264⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4596 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5201 u90 90) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1358,(R (R Z5800 u107 107) u112 112),Z1358,Z1358⟩,⟨Z2698,Z7120,Z2698,Z2698⟩,Z3710⟩,⟨⟨Z546,(R (R Z5353 u90 90) u106 106),Z546,Z546⟩,⟨Z1761,Z6198,Z1761,Z1761⟩,⟨(R u117 Z2836 117),Z7435,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3884⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2032,Z6513,Z2032,Z2032⟩,⟨(R u57 Z3010 57),Z7710,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4342 u91 91) u112 112)⟩,⟨⟨Z1113,(R (R Z5662 u103 103) u127 127),Z1113,Z1113⟩,⟨(R u14 Z2361 14),(R Z6819 u30 30),(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3353,(R (R Z4672 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z5234 u127 127),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z5845 u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u53 Z2732 53),Z7150,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3764⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1837 4),Z6294,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2903,Z7479,Z2903,Z2903⟩,Z4178⟩,⟨⟨Z935,(R (R Z5498 u91 91) u127 127),Z935,Z935⟩,⟨(R u57 Z2086 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3095,(R Z7793 u64 64),Z3095,Z3095⟩,Z4402⟩,⟨⟨Z1160,(R Z5704 u127 127),Z1160,Z1160⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6880 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3488,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5131 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1209,(R (R Z5746 u103 103) u127 127),Z1209,Z1209⟩,⟨Z2610,Z7062,Z2610,Z2610⟩,Z3570⟩,⟨⟨(R u68 Z372 68),(R Z5292 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨(R u53 Z2759 53),Z7301,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3831⟩,⟨⟨(R u14 Z665 14),(R Z5405 u90 90),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u117 Z1907 117),Z6386,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2933 121),Z7584,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5541 u103 103) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2210 u47 47),Z6694,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3197,(R (R Z4561 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5176 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1253 57),(R Z5776 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2671,Z7087,Z2671,Z2671⟩,Z3618⟩,⟨⟨Z440,(R (R Z5321 u90 90) u91 91),Z440,Z440⟩,⟨(R u32 Z1623 32),Z6122,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2806,(R Z7387 u64 64),Z2806,Z2806⟩,Z3868⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z5444 u91 91) u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1968,Z6462,Z1968,Z1968⟩,⟨(R u57 Z2953 57),Z7678,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4302 u90 90)⟩,⟨⟨(R u117 Z1062 117),(R Z5570 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6773,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,(R (R Z3312 u96 96) u127 127),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5211 u91 91) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1394,(R Z5807 u107 107),Z1394,Z1394⟩,⟨Z2713,(R Z7127 u64 64),Z2713,Z2713⟩,Z3716⟩,⟨⟨(R u4 Z557 4),(R Z5358 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1765,(R Z6230 u64 64),Z1765,Z1765⟩,⟨Z2878,(R Z7447 u30 30),Z2878,Z2878⟩,Z4122⟩,⟨⟨Z885,(R (R (R Z5472 u91 91) u106 106) u127 127),Z885,Z885⟩,⟨Z2040,Z6518,Z2040,Z2040⟩,⟨(R u57 Z3014 57),Z7728,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4354 u91 91)⟩,⟨⟨Z1123,(R Z5668 u106 106),Z1123,Z1123⟩,⟨Z2365,Z6831,Z2365,Z2365⟩,Z3382,Z4686⟩⟩,⟨⟨⟨(R Z279 u78 78),(R Z5251 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1471 u30 30),(R (R Z5849 u112 112) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u117 Z2738 117),(R Z7162 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3780⟩,⟨⟨(R u14 Z605 14),(R (R Z5378 u90 90) u106 106),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u68 Z1853 68),(R Z6310 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2907,(R Z7488 u64 64),Z2907,Z2907⟩,(R Z4190 u90 90)⟩,⟨⟨Z966,(R (R Z5505 u91 91) u127 127),Z966,Z966⟩,⟨Z2141,Z6594,Z2141,Z2141⟩,⟨Z3099,Z7808,Z3099,Z3099⟩,(R Z4418 u127 127)⟩,⟨⟨Z1177,(R (R Z5713 u103 103) u106 106),Z1177,Z1177⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498,(R Z5076 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5141 u103 103) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1224,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1224,Z1224⟩,⟨Z2635,Z7070,Z2635,Z2635⟩,Z3579⟩,⟨⟨(R u68 Z379 68),(R Z5296 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1558 32),Z5998,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2763 53),(R Z7333 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5414 u90 90) u127 127),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1928,Z6406,Z1928,Z1928⟩,⟨(R u121 Z2938 121),Z7635,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4273 u90 90) u106 106)⟩,⟨⟨(R u68 Z1012 68),(R Z5547 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2243,Z6736,Z2243,Z2243⟩,Z3204,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5189 u127 127),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1290,(R Z5783 u106 106),Z1290,Z1290⟩,⟨Z2677,(R Z7106 u64 64),Z2677,Z2677⟩,Z3674⟩,⟨⟨Z464,(R (R Z5329 u90 90) u103 103),Z464,Z464⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6134,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2810 53),Z7407,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3876⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z5451 u91 91),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1974,(R Z6489 u64 64),Z1974,Z1974⟩,⟨(R u121 Z2973 121),(R Z7692 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4312 u90 90) u127 127)⟩,⟨⟨(R u117 Z1069 117),(R Z5583 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z6783 u30 30),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3317,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5218 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1406 32),(R (R Z5815 u107 107) u127 127),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2718,(R Z7133 u30 30),Z2718,Z2718⟩,Z3729⟩,⟨⟨(R u4 Z564 4),(R (R Z5362 u90 90) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1816 u103 103) u107 107),Z6246,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R Z2884 u64 64),(R (R Z7452 u30 30) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4142⟩,⟨⟨(R Z911 u90 90),(R (R Z5478 u91 91) u107 107),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2068,(R Z6531 u64 64),Z2068,Z2068⟩,⟨Z3072,(R Z7743 u30 30),Z3072,Z3072⟩,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z1127,(R (R Z5673 u107 107) u112 112),Z1127,Z1127⟩,⟨(R u109 Z2382 109),(R Z6839 u30 30),(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3422,Z4694⟩⟩,⟨⟨⟨(R Z330 u103 103),(R (R Z5259 u103 103) u107 107),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1479,(R Z5856 u127 127),Z1479,Z1479⟩,⟨(R u117 Z2744 117),(R Z7172 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3792⟩,⟨⟨(R u79 Z639 79),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u68 Z1860 68),Z6330,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2911,Z7503,Z2911,Z2911⟩,Z4206⟩,⟨⟨Z970,(R Z5522 u106 106),Z970,Z970⟩,⟨Z2149,Z6614,Z2149,Z2149⟩,⟨Z3103,(R Z7836 u64 64),Z3103,Z3103⟩,Z4494⟩,⟨⟨Z1181,(R (R (R Z5718 u103 103) u107 107) u112 112),Z1181,Z1181⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6982 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3527,(R (R Z5081 u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22665 ok22665)
