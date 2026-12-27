import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25076 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 12550791339) (lf 6862999539014284247086) (lf 12550791339) (lf 12550791339)) (node (lf 132505178579089) (lf 8486529206778466173004) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194287) (lf 5534689831825006821388) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 8926167094) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 837768490630168628) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043081) (lf 1135032458745249876) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114357) (lf 6125057704176870785044) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256777027746147745798) (lf 9060434004) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325167) (lf 1080966172666970166) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 9372026978707803340900) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1144052852877934716) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 102260621869114) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 1022424878290599968) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244369))) (node (node (node (lf 1335443) (lf 1116987274514333740) (lf 1335443) (lf 1335443)) (node (lf 11611185293) (lf 7527109347266800336942) (lf 11611185293) (lf 11611185293)) (node (lf 5973385299) (lf 1117005965339295822) (lf 5973385299) (lf 5973385299)) (node (lf 132507057856721) (lf 7010510422517748121612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 138547525812278) (lf 13892722831) (lf 13892722831)) (node (lf 9002839869819446395028) (lf 918833286070501428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794715) (lf 1117010363385856086) (lf 794715) (lf 794715)) (node (lf 17114800375) (lf 104463537258516) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780631) (lf 1008923970718318599) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 1080977167783411766) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022405085738827788) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 7231952430489609371686) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 94564040228908) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 1116994970223067194) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 1022421580158320678) (lf 2056429) (lf 2056429)) (lf 3514795))) (node (node (node (lf 581639) (lf 1026916381478387758) (lf 581639) (lf 581639)) (node (lf 7010555477762724118670) (lf 8265069182209072152622) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038939215151174) (lf 8486511193479468286030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 82472901722126) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 1116994970222804999) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 1080962874132299828) (lf 16711622837) (lf 16711622837)) (node (lf 1024077) (lf 1026943867054456922) (lf 1024077) (lf 1024077)) (node (lf 136904835801273) (lf 96767089967126) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214813709) (lf 138547525812314) (lf 2214813709) (lf 2214813709)) (node (lf 118211393167559) (lf 123151745499190) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 1022401787740766228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 118759067680816) (lf 3440943) (lf 3440943))) (node (node (lf 783718705347707014) (lf 8265069181109560524844) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644899552838074382) (lf 927853679062138956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 12348842040) (lf 7584194637) (lf 7584194637)) (lf 3285391))) (node (node (node (lf 1187973) (lf 98961684070407) (lf 1187973) (lf 1187973)) (node (lf 11879702697) (lf 1080959575597465646) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 123151745499220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 107761669537806) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 963883579015348302) (lf 14161191059) (lf 14161191059)) (node (lf 16980074677) (lf 8412724202890844700724) (lf 16980074677) (lf 16980074677)) (node (lf 15101321423) (lf 1135043453861691482) (lf 15101321423) (lf 15101321423)) (node (lf 1711436586065756268) (lf 6125057710773940551712) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966595727) (lf 1135032459483644004) (lf 14966595727) (lf 14966595727)) (node (lf 7047094345) (lf 1144050653250650166) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 15234940950) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 8560226106682844512324) (lf 3309881) (lf 3309881))) (node (node (lf 11879653541) (lf 1080958476085837868) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 1144026463994544204) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 1022435876628267088) (lf 16980484269) (lf 16980484269)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 138547391594503) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 8264952088618760306734) (lf 1417261) (lf 1417261)) (node (lf 8265082710607389065360) (lf 8855473095452583051340) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718415) (lf 81373255860236) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 9060433974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 1008905279020384308) (lf 31339638579237) (lf 31339638579237)) (node (lf 1117015867454570696) (lf 1135033558256894036) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1135043461982748852) (lf 90169885884436) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642899) (lf 125353251864660) (lf 14429642899) (lf 14429642899)) (node (lf 17114325179) (lf 927853678659469366) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 9298240003512342544486) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 96768029491236) (lf 3260681) (lf 3260681))) (node (node (lf 1319057) (lf 783720898799976492) (lf 1319057) (lf 1319057)) (node (lf 13893197963) (lf 1080966172667183162) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 1022439171941974048) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473751))) (node (node (node (lf 1089541) (lf 95661135872005) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 8412553062806469427246) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973385285) (lf 8265105228598277226574) (lf 5973385285) (lf 5973385285)) (node (lf 1085498367919587504) (lf 96766418878476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 113811198697611) (lf 139647037456438) (lf 113811198697611) (lf 113811198697611)) (node (lf 30239992635415) (lf 9371864822732938641460) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389353549) (lf 9298167937122211463254) (lf 8389353549) (lf 8389353549)) (node (lf 17114783959) (lf 8560181044298291658772) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 1117010363385823239) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 6040485942) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 1022425976460066828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 8191210143922015158310) (lf 3277089) (lf 3277089))) (node (node (lf 125906229502117) (lf 1144008871808253996) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707800064226900869260) (lf 9298167921729048674362) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 1044959919260631078) (lf 2056431) (lf 2056431)) (lf 3457381))) (node (node (node (lf 1630343) (lf 1116988374025961518) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715618958) (lf 95663552102446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748119) (lf 9371981930616901648462) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056437) (lf 6125057700878335901710) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 927853682350473292) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 963869282344288308) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 1135030259721961562) (lf 69825498701915) (lf 69825498701915)) (node (lf 9187586568371679461560) (lf 118757322850326) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 221197) (lf 1080987064797626464) (lf 221197) (lf 221197)) (node (lf 127008023109831) (lf 138546787336246) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 855765299705135124) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 7969876246530466807864) (lf 3309873) (lf 3309873))) (node (node (lf 1035923583015338118) (lf 1026915279752036396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609573945487) (lf 8412643151291691417676) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693613) (lf 999903577525436478) (lf 7315693613) (lf 7315693613)) (lf 3457393))) (node (node (node (lf 1253521) (lf 1026919680013271092) (lf 1253521) (lf 1253521)) (node (lf 132503030833321) (lf 8412724199592309817390) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 136347495645268) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599349) (lf 122055320911886) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 1008919572671741959) (lf 12013756563) (lf 12013756563)) (node (lf 2072749) (lf 9371972909123995729972) (lf 2072749) (lf 2072749)) (node (lf 17114587351) (lf 8855464099248444571744) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529118) (lf 101165807632416) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819062927) (lf 1117019160351539302) (lf 12819062927) (lf 12819062927)) (node (lf 14564270279) (lf 918836584605384762) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 1022418280818081818) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473723) (lf 114362497499206) (lf 3473723) (lf 3473723))) (node (node (lf 15637815465) (lf 8412724198492798189612) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461298454544) (lf 1008918473160212556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523751535) (lf 16846028880) (lf 8523751535) (lf 8523751535)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 837764097616855084) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292772) (lf 963865983540707374) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8855446076609772716176) (lf 9298276018015710412876) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 6493974566855176880140) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 123154362794038) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716796102272647188) (lf 7527109350565335220276) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9150593986187843141784) (lf 1144046255204073556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 136348368306260) (lf 3825410071) (lf 3825410071)) (node (lf 1564833) (lf 1026932871938015286) (lf 1564833) (lf 1564833)) (node (lf 123709957996704) (lf 9372081023002843512934) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244303) (lf 8560172045895129923620) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 9371729710346070769708) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 963872580879171642) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 16845635616) (lf 909411) (lf 909411)) (lf 3277145))) (node (node (node (lf 565253) (lf 837765197128482862) (lf 565253) (lf 565253)) (node (lf 34637770743823) (lf 9371783754641110941742) (lf 34637770743823) (lf 34637770743823)) (node (lf 1761367) (lf 9371909873022863589454) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 8560181039900245147660) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1140973581) (lf 963872583764852794) (lf 1140973581) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 8265069185507607035956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389402709) (lf 9371972927815693402198) (lf 8389402709) (lf 8389402709)) (node (lf 13872496543863466164312) (lf 122055723565076) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139161) (lf 1144031962157006934) (lf 14564139161) (lf 14564139161)) (node (lf 918844288368394372) (lf 131948912214070) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 1044959917515800588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260711) (lf 114360350015526) (lf 3260711) (lf 3260711))) (node (node (lf 8412526040113556504708) (lf 8855274919476792344620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 9371972912422530613306) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 1022431476434206768) (lf 1859755) (lf 1859755)) (lf 3424615))) (node (node (node (lf 598023) (lf 1144009971790233646) (lf 598023) (lf 598023)) (node (lf 62125695688745) (lf 1116988373153251374) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 117653784674388) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 8560036925811680657422) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 1026932874152804428) (lf 14027071633) (lf 14027071633)) (node (lf 11585104749883086422042) (lf 9371909858729212428340) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 1135032458745249882) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024123) (lf 90170288537626) (lf 1024123) (lf 1024123))) (node (node (lf 172045) (lf 1135030260460388448) (lf 172045) (lf 172045)) (node (lf 8486466157489772093574) (lf 1135030259721961526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 1044959918052671508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 122058139484216) (lf 3473717) (lf 3473717))) (node (node (lf 7046766631) (lf 1144008871808499756) (lf 7046766631) (lf 7046766631)) (node (lf 8191291231262545068174) (lf 9371873843126332932172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 1044942873944719428) (lf 16175177957) (lf 16175177957)) (lf 3391859))) (node (node (node (lf 1646745) (lf 1116991672560844852) (lf 1646745) (lf 1646745)) (node (lf 16174686353) (lf 9371972905825460846638) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 1035951066443415636) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566565) (lf 82473304375316) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840614172431630340) (lf 1080977169192976462) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638576148527) (lf 9372026952319524274228) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338137) (lf 9298194964217533874272) (lf 6510338137) (lf 6510338137)) (node (lf 115457101795695841518534718) (lf 114359947362336) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966513807) (lf 1144040758250029158) (lf 14966513807) (lf 14966513807)) (node (lf 15638012101) (lf 9298077849736501100602) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 1022439171539320858) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 122060286967896) (lf 3547567) (lf 3547567))) (node (node (lf 3154485291) (lf 8855464070661142249516) (lf 3154485291) (lf 3154485291)) (node (lf 123709085573321) (lf 1117004865827717196) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927759) (lf 15235481688) (lf 7449927759) (lf 7449927759)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 1008900883457245228) (lf 1597575) (lf 1597575)) (node (lf 11611234445) (lf 1080959575597170734) (lf 11611234445) (lf 11611234445)) (node (lf 6107619411) (lf 113255738146894) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 6125057699778824273932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961448974183116652550) (lf 131950321729590) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 8855274923874838855732) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825607806998102042) (lf 1008923970718351446) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800631) (lf 7969822183543728963604) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 138547525812308) (lf 3825475609) (lf 3825475609)) (node (lf 1450145) (lf 1144026463994478646) (lf 1450145) (lf 1450145)) (node (lf 843875) (lf 1022395190134030348) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 127554355527716) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 8264952087519248678956) (lf 12013854883) (lf 12013854883)) (node (lf 5167947789) (lf 1008908577555562554) (lf 5167947789) (lf 5167947789)) (node (lf 614443) (lf 936838890701586468) (lf 614443) (lf 614443)) (lf 3473755))) (node (node (node (lf 1613957) (lf 95666437783598) (lf 1613957) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 8412634127599762243630) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 1117005965339344974) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 127552744914956) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1026922978682372154) (lf 2214731789) (lf 2214731789)) (node (lf 66524279119897) (lf 98962086985780) (lf 66524279119897) (lf 66524279119897)) (node (lf 1024097) (lf 9372026971011221946454) (lf 1024097) (lf 1024097)) (node (lf 136905775456441) (lf 87970996813846) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 126452763508826) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649892996) (lf 1035945568885194806) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 1022431474152505358) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 8191210149419573297200) (lf 3440941) (lf 3440941))) (node (node (lf 88858040197222780681601030) (lf 8265060173910305767468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232104534087) (lf 9372026955618059157562) (lf 52232104534087) (lf 52232104534087)) (node (lf 9224444023323630321834) (lf 16845766704) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359083))) (node (node (node (lf 1187975) (lf 837768495663366196) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795094032) (lf 9298122879135705120814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 1080981565829988436) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056419) (lf 101164599672846) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1135019265209892940) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 1080962874132348980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025162959) (lf 1135033558256894042) (lf 123710025162959) (lf 123710025162959)) (node (lf 2072827) (lf 114359544709146) (lf 2072827) (lf 2072827))) (node (node (lf 14966595739) (lf 1080989263820882020) (lf 14966595739) (lf 14966595739)) (node (lf 5436416069) (lf 1144040757645852726) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 1022408384944848918) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 8560262132181328658494) (lf 3424567) (lf 3424567))) (node (node (lf 11342766245) (lf 9298122878036193493036) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 1035940071327039564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1022435875957178438) (lf 16980484325) (lf 16980484325)) (lf 3539315))) (node (node (node (lf 1812062219) (lf 102263507337270) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 9372026949020989390894) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297449857048) (lf 1144037459110920276) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564533) (lf 6789122476433113088020) (lf 7852564533) (lf 7852564533))) (node (node (lf 98966046916740) (lf 1135020364855738446) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819325103) (lf 102260219002934) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 9298194966416557129828) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148555359906676926) (lf 127554087092256) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 999903581619568790) (lf 1144050653720461432) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1663051) (lf 8855364999165921312826) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 16845586458) (lf 132506789388489) (lf 132506789388489)) (lf 3440975)) (node (node (lf 11745468587) (lf 9298276000423524368428) (lf 11745468587) (lf 11745468587)) (node (lf 123709085556937) (lf 8486511192379956658252) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449731119) (lf 16846143582) (lf 7449731119) (lf 7449731119)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 8925921287) (lf 155655) (lf 155655)) (node (lf 11745452171) (lf 7527082325669036064814) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353737) (lf 8855464088253328293964) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 5903624713299868942348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 117656670355510) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 918833285130797108) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 1144039658134208596) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549861) (lf 7010501419716539875348) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256777044238889312262) (lf 123154228576340) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 2089151) (lf 1116994970222805046) (lf 2089151) (lf 2089151)) (node (lf 123710025179345) (lf 9298276031209849946212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707))) (node (node (lf 1297089471455625232) (lf 783720896786710572) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758980291) (lf 1008908577555513402) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579048063144) (lf 1022425977802244128) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342673))) (node (node (node (lf 1597587) (lf 1135001673023848492) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 837765193840148526) (lf 15906218125) (lf 15906218125)) (node (lf 48933972369429) (lf 1135020364117213262) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057660081) (lf 8560036924712169029644) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113811198713999) (lf 139646432886789) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638441930791) (lf 8265060178308352278580) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603021) (lf 1135024762163773526) (lf 6107603021) (lf 6107603021)) (node (lf 16712130791) (lf 7969876226739257507860) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 1026938369496236039) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 1135020364117164086) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1022407284762116108) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 8560118003799113007142) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 1008900880973873196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886822541) (lf 1135009369000984634) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 1130507971215212582) (lf 1941707) (lf 1941707)) (lf 3375461))) (node (node (node (lf 1171591) (lf 1026916381612605486) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651750) (lf 9298086850338686091310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151126) (lf 9298167932724164952142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 84671925010446) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 10805715087) (lf 10805715087)) (node (lf 16711622825) (lf 1116991671688134708) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 1035951066443415642) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 101165136543766) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 270363) (lf 139646903238746) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 125351037190198) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 1022405086275698708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 122057602613296) (lf 3457327) (lf 3457327))) (node (node (lf 8486285992611741450374) (lf 963864884029325356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945543) (lf 7896134317226884448332) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 15235219512) (lf 7584194605) (lf 7584194605)) (lf 3375473))) (node (node (node (lf 1253509) (lf 963869285229969460) (lf 1253509) (lf 1253509)) (node (lf 11879702673) (lf 1116988373153300526) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061472918) (lf 125351037190228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 108861181181966) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 113258623877198) (lf 10403111059) (lf 10403111059)) (node (lf 16980074669) (lf 8486511179185817124916) (lf 16980074669) (lf 16980074669)) (node (lf 17114603743) (lf 1144050653250650202) (lf 17114603743) (lf 17114603743)) (node (lf 16980549869) (lf 90170691190816) (lf 16980549869) (lf 16980549869))) (node (node (lf 14966841505) (lf 1144039658604183652) (lf 14966841505) (lf 14966841505)) (node (lf 7047159881) (lf 1144052852273938486) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 16845553686) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 114362363281476) (lf 3359035) (lf 3359035))) (node (node (lf 12416524453) (lf 1116987273641672748) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434513) (lf 963882476483821644) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906480301) (lf 1022439175163199568) (lf 15906480301) (lf 15906480301)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 783720902088310828) (lf 286739) (lf 286739)) (node (lf 26941055131685) (lf 9297969756748374245422) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855378520966094717072) (lf 9371981929517390020684) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718383) (lf 82472767504396) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 123151745204229) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 1080962874132054068) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 1144040757645852756) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023543) (lf 7010510426915794632724) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 125351037140999) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325167) (lf 112155823800374) (lf 17114325167) (lf 17114325167)) (node (lf 123709958062288) (lf 9372026979807314968678) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293449) (lf 7010591500505180471332) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 783720899202629676) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 1116994970223018042) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 1130525562998865952) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490135))) (node (node (node (lf 106501) (lf 95666437537838) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 8855274920576303972398) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973385237) (lf 8412679181188222074958) (lf 5973385237) (lf 5973385237)) (node (lf 8892402629997261095088) (lf 101164465455116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892968591) (lf 918836587491065914) (lf 13892968591) (lf 13892968591)) (node (lf 34638307581975) (lf 927840484922605620) (lf 34638307581975) (lf 34638307581975)) (node (lf 745549) (lf 9371954913417183887446) (lf 745549) (lf 745549)) (node (lf 16577781975) (lf 114359142055956) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1135024762163740677) (lf 14563877013) (lf 14563877013)) (node (lf 97926090784102505085681668) (lf 123151745450038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 1022431474018287628) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293473) (lf 8560145025396877279270) (lf 3293473) (lf 3293473))) (node (node (lf 6641602578041397330052) (lf 7527109346167288709164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062963875027697804) (lf 9371954898024021098554) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958091) (lf 15235072038) (lf 1958091) (lf 1958091)) (lf 3539301))) (node (node (node (lf 139271) (lf 1116988373152940039) (lf 139271) (lf 139271)) (node (lf 8781505959233624260750) (lf 1008901980485746734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 9298239990318203011150) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 7674584203072756809742) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 112159112200268) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 8265105214304626065460) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001999) (lf 1144037459110920282) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531562716496056) (lf 122055857782806) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214764557) (lf 1117015861816655968) (lf 2214764557) (lf 2214764557)) (node (lf 7896134315035445444742) (lf 139646433181750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 1022425976996937748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 107764488110136) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 1080958476085788716) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 8486430127586663841868) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501005) (lf 1044959920871243838) (lf 8389501005) (lf 8389501005)) (lf 3482023))) (node (node (node (lf 1384593) (lf 1026919677798285319) (lf 1384593) (lf 1384593)) (node (lf 16174686381) (lf 9298167915131978907694) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882133) (lf 138546787336276) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 127552879132686) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 1008919575289135182) (lf 14161240211) (lf 14161240211)) (node (lf 16980025517) (lf 9298194940028278063156) (lf 16980025517) (lf 16980025517)) (node (lf 17114587343) (lf 9298185957018279116896) (lf 17114587343) (lf 17114587343)) (node (lf 14093884496544902529086) (lf 104464342564896) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966546575) (lf 1135033558861054054) (lf 14966546575) (lf 14966546575)) (node (lf 15638012103) (lf 8265060181606887161914) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 1022425977399590938) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506491) (lf 118760544075846) (lf 3506491) (lf 3506491))) (node (node (lf 15637881001) (lf 8486511174787770613804) (lf 15637881001) (lf 15637881001)) (node (lf 114912858317001) (lf 1026932871938129996) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584211023) (lf 1022439175700070488) (lf 7584211023) (lf 7584211023)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 918828890909671468) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292748) (lf 95663551856686) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 9372062994310682837068) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 7010483400919983849484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891447050372) (lf 125353251864630) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416622771) (lf 837768492375031860) (lf 12416622771) (lf 12416622771)) (node (lf 1117015867454455960) (lf 1135043453861691476) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121147447) (lf 8560081965106489327636) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893719) (lf 136347495596039) (lf 5972893719) (lf 5972893719)) (node (lf 12819308721) (lf 1035940071326974006) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976446263456) (lf 9298276037806919712880) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293455) (lf 107763145932836) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 7527082324569524437036) (lf 2617548835) (lf 2617548835)) (node (lf 5167996941) (lf 8855401027962940342330) (lf 5167996941) (lf 5167996941)) (node (lf 909387) (lf 1022408385884373028) (lf 909387) (lf 909387)) (lf 3342681))) (node (node (node (lf 1155205) (lf 837765192095219719) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 7600977388355065577518) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775721043) (lf 1008919572671840334) (lf 52232775721043) (lf 52232775721043)) (node (lf 974965) (lf 114358605185036) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 102263507599418) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730988573316399126) (lf 8412643138097551884340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794709) (lf 8855473100950141190230) (lf 794709) (lf 794709)) (node (lf 13872496543863466164280) (lf 127553281785876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969822190145161576596) (lf 123154362794074) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412634141899923931268) (lf 138546787287094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 9396051980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 122056931524646) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113757855876) (lf 9297996777246626889772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232238784583) (lf 9298194943326812946490) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056395) (lf 1044959919931719728) (lf 2056395) (lf 2056395)) (lf 3457383))) (node (node (node (lf 598033) (lf 1144009971319816199) (lf 598033) (lf 598033)) (node (lf 62125695688721) (lf 1135002771931168814) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211661586583) (lf 1008923970718318676) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 91268994875406) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 1035940073407561804) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 1008905279020679220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 1144039658134208602) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 96767358402586) (lf 1040507) (lf 1040507))) (node (node (lf 10805797015) (lf 1144037459580928096) (lf 10805797015) (lf 10805797015)) (node (lf 8486466157489704943750) (lf 1144037459110920246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 15234924564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 107764890763326) (lf 3522869) (lf 3522869))) (node (node (lf 3825541157) (lf 963864884297777196) (lf 3825541157) (lf 3825541157)) (node (lf 8781587041621250719886) (lf 112156226519116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980517101) (lf 15235317828) (lf 16980517101) (lf 16980517101)) (lf 3424627))) (node (node (node (lf 1646761) (lf 1116991671687872519) (lf 1646761) (lf 1646761)) (node (lf 8855234388183685070992) (lf 8855473078959908634670) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769417) (lf 1080987063388209236) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566549) (lf 8191048004439824875540) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 1080977169327194190) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705591) (lf 9372062981116543303732) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 9371981940512506298464) (lf 6510338129) (lf 6510338129)) (node (lf 1148555360443678942) (lf 8191327234213792120864) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14966841495) (lf 1135039056419192944) (lf 14966841495) (lf 14966841495)) (node (lf 14564335817) (lf 9371864826031473524794) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 1130525562596212762) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 127557845188696) (lf 3260741) (lf 3260741))) (node (node (lf 3959791659) (lf 9371981911925203976236) (lf 3959791659) (lf 3959791659)) (node (lf 132506252353743) (lf 1135019264605634636) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927727) (lf 16846094424) (lf 7449927727) (lf 7449927727)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 1026915281966759980) (lf 1204363) (lf 1204363)) (node (lf 11879686309) (lf 1116988373153005614) (lf 11879686309) (lf 11879686309)) (node (lf 14430134467) (lf 1008919572671791182) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 7010501415318493364236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593089371192508422) (lf 136348368306230) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025301) (lf 9297996781644673400884) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510305365) (lf 1026938369496268886) (lf 6510305365) (lf 6510305365)) (node (lf 7986798679) (lf 101165002326036) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 139646903238740) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 113255335444534) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 1022398488668962828) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 7010555472807673069606) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 837764092583657516) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 1026922976333479994) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 15235055652) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139))) (node (node (node (lf 122887) (lf 963865986829303854) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 9371864819434403758126) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 1135020364117262414) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 8559955861018387841038) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1035930177802911802) (lf 3288473613) (lf 3288473613)) (node (lf 11511025036863824265240) (lf 1008905279020630068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389304397) (lf 9298276023513268551766) (lf 8389304397) (lf 8389304397)) (node (lf 136905775325369) (lf 6125057705276382412822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550627467) (lf 131950321729626) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1117010363385823286) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 15234875406) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 104465416306736) (lf 3457325) (lf 3457325))) (node (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 9298276008120105762874) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 855785090914435128) (lf 1941613) (lf 1941613)) (lf 3391851))) (node (node (node (lf 1253511) (lf 918833288956182580) (lf 1253511) (lf 1253511)) (node (lf 11216124826914660876304) (lf 1008901980485795886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 1117010363385823316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 8560145012202737745934) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 1135019265344110668) (lf 10134659219) (lf 10134659219)) (node (lf 1532085) (lf 1116991671688183860) (lf 1532085) (lf 1532085)) (node (lf 140202833862871) (lf 1117024657037197402) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089211) (lf 118757591285786) (lf 2089211) (lf 2089211))) (node (node (lf 10805764239) (lf 1117018060839911524) (lf 10805764239) (lf 10805764239)) (node (lf 5973286981) (lf 1135039055815114806) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 1022425977131155478) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473719) (lf 118760007204926) (lf 3473719) (lf 3473719))) (node (node (lf 11879653543) (lf 1008900880974168108) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 1080976068271833164) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 1022439174492110918) (lf 15906676941) (lf 15906676941)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 112159112134710) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 9298276001523035996206) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509769) (lf 1035953265466703956) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852433461) (lf 7010483405318030360596) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966248267908) (lf 117656670355540) (lf 98966248267908) (lf 98966248267908)) (node (lf 1564859) (lf 102260621656118) (lf 1564859) (lf 1564859)) (node (lf 6510288977) (lf 9371981942711529554020) (lf 6510288977) (lf 6510288977)) (node (lf 9408965512754617893054) (lf 6789149506826970382372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581619568782) (lf 1144050653250650119) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5302231115) (lf 9298086856935755857978) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1022407286104293408) (lf 132506789388457) (lf 132506789388457)) (lf 3457359)) (node (node (lf 11611234467) (lf 9372062976718496792620) (lf 11611234467) (lf 11611234467)) (node (lf 132505178579145) (lf 8855446073854818779212) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 15571116136) (lf 16175194343) (lf 16175194343)) (lf 3441023))))) (node (node (node (node (node (lf 548871) (lf 8926167047) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 810743596075876398) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353681) (lf 9298185946023162839116) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 6493920523659648335884) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 117656804573238) (lf 11476885643) (lf 11476885643)) (node (lf 837768498751226002) (lf 98961684086836) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136904298930377) (lf 1080990361923141716) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549813) (lf 7969732111551181389844) (lf 16980549813) (lf 16980549813))) (node (node (lf 118207768879251) (lf 123151745449991) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819325103) (lf 1135009369000722486) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179297) (lf 9372063007504822370404) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 1319065) (lf 6862972516317008347180) (lf 1319065) (lf 1319065)) (node (lf 13758980235) (lf 1026922976333430842) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1022431475360464928) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408215))) (node (node (node (lf 1597603) (lf 1144008872278605868) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 837765194242801710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933445) (lf 1144027563506171982) (lf 5704933445) (lf 5704933445)) (node (lf 132506789224625) (lf 7231916387398939181068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11745222795) (lf 139646903238710) (lf 11745222795) (lf 11745222795)) (node (lf 34638441930775) (lf 8412634130898297126964) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389353557) (lf 1144031961552732246) (lf 8389353557) (lf 8389353557)) (node (lf 16712130775) (lf 8560172037099036901396) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877015) (lf 1026938371845161046) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 1144027563506122806) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1022408384273760268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 101166210285606) (lf 3178785) (lf 3178785))) (node (node (lf 99517413499043) (lf 1080958476085542956) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062963875027697860) (lf 1144016568389943354) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941675) (lf 1022425978204897318) (lf 1941675) (lf 1941675)) (lf 3391845))) (node (node (node (lf 1237127) (lf 1035923580733145134) (lf 1237127) (lf 1237127)) (node (lf 8781442908838841073806) (lf 9371873826633658515502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038389123694614) (lf 9371954909019137376334) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 6493974567954688507918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 1135009369739460666) (lf 11879456911) (lf 11879456911)) (node (lf 16711622809) (lf 1135006070466052148) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 1080987063388209242) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521933496) (lf 104463671476246) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812111373) (lf 1026943867054456839) (lf 1812111373) (lf 1812111373)) (node (lf 118211393151171) (lf 131948912263222) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 1022408384810631188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 127555160834096) (lf 3244337) (lf 3244337))) (node (node (lf 1035920284480454790) (lf 94564040474668) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858267791) (lf 927853679464792140) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 16845832248) (lf 8389501029) (lf 8389501029)) (lf 3408241))) (node (node (node (lf 1384581) (lf 98964972716084) (lf 1384581) (lf 1384581)) (node (lf 16174686383) (lf 1135002771931217966) (lf 16174686383) (lf 16174686383)) (node (lf 9076798001593970114710) (lf 126450683035732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 114358739402766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 113258758094926) (lf 12013723795) (lf 12013723795)) (node (lf 1482925) (lf 9371954894725486215220) (lf 1482925) (lf 1482925)) (node (lf 140202699579599) (lf 1144052852273938522) (lf 140202699579599) (lf 140202699579599)) (node (lf 139105000128748) (lf 91270202834976) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10403111055) (lf 1144039658738401380) (lf 10403111055) (lf 10403111055)) (node (lf 13490512069) (lf 7600977394952135344186) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 1022405086678351898) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391803) (lf 127556503011396) (lf 3391803) (lf 3391803))) (node (node (lf 15637749925) (lf 1135001672419590188) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 8412679180088710447180) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1044959922079203408) (lf 1957999) (lf 1957999)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 810742499852582956) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 9371756733043346669614) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906966672) (lf 9150666036628746534988) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040714415) (lf 8191048000041778364428) (lf 16040714415) (lf 16040714415))) (node (node (lf 5167751181) (lf 123154228576310) (lf 5167751181) (lf 5167751181)) (node (lf 11363716797751741530148) (lf 1135006070465806388) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867454570648) (lf 1117024657037197396) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523817079) (lf 7231871355800711905300) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 126452763508820) (lf 1677910037) (lf 1677910037)) (node (lf 1564857) (lf 112156226453558) (lf 1564857) (lf 1564857)) (node (lf 1013431976446263456) (lf 9298276032309361573990) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326217) (lf 7674701308757696561188) (lf 3326217) (lf 3326217))) (node (node (lf 1843361) (lf 8264925065921484406828) (lf 1843361) (lf 1843361)) (node (lf 44535388921869) (lf 1135009369000935482) (lf 44535388921869) (lf 44535388921869)) (node (lf 909421) (lf 1044959918857977888) (lf 909421) (lf 909421)) (lf 3178841))) (node (node (node (lf 172037) (lf 95661135872007) (lf 172037) (lf 172037)) (node (lf 34637904994319) (lf 9150422825756193669166) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972254741) (lf 9150548944137946316878) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 104463000387596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7600842263877932630150) (lf 927843786745823290) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 7896134304032744914996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1024091) (lf 8855464093750886432854) (lf 1024091) (lf 1024091)) (node (lf 2039929) (lf 8560262109091584475156) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 1135024762768031830) (lf 12416458905) (lf 12416458905)) (node (lf 97926681115941660810297348) (lf 125351037141046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705812644037) (lf 1022435872064864268) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 104464745218086) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 837764094328520748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062962225558880396) (lf 8855464078357723643962) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958059) (lf 16845684774) (lf 1958059) (lf 1958059)) (lf 3359079))) (node (node (node (lf 204807) (lf 1135002772535476270) (lf 204807) (lf 204807)) (node (lf 1450033) (lf 1026916379263664174) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 9372062995410194464846) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 8560027918612425900046) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 963882479369502796) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 9150548929844295155764) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 1080989262411497562) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121530463204868280) (lf 87971265249306) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 270357) (lf 1117015860944044039) (lf 270357) (lf 270357)) (node (lf 8486430125394151096454) (lf 1026943867054456886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 1022435872601735188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391797) (lf 114361557975096) (lf 3391797) (lf 3391797))) (node (node (lf 3288670247) (lf 1116987273641623596) (lf 3288670247) (lf 3288670247)) (node (lf 113813078204559) (lf 8855365009061525962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 15235268670) (lf 8389500973) (lf 8389500973)) (lf 3539313))) (node (node (node (lf 1646737) (lf 1035926879268028468) (lf 1646737) (lf 1646737)) (node (lf 132503030833297) (lf 9371954891426951331886) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 139646433181780) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131093) (lf 5903633724897170210836) (lf 8121131093) (lf 8121131093))) (node (node (lf 7748434236364146507923) (lf 1026933973664432206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138550948823212) (lf 9371981916323250487348) (lf 138550948823212) (lf 138550948823212)) (node (lf 1144037465621446862) (lf 9371972933313251541088) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 14093884496544902398014) (lf 7969930276531855818784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966841499) (lf 1135033558995271782) (lf 14966841499) (lf 14966841499)) (node (lf 14027399365) (lf 8412634134196832010298) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803303) (lf 1022431474957811738) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 118761215164496) (lf 3522875) (lf 3522875))) (node (node (lf 8560118009301034123428) (lf 9298167914032467279916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085573325) (lf 1035940071327088716) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584210991) (lf 1044959922616074328) (lf 7584210991) (lf 7584210991)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 94566926155820) (lf 1138823) (lf 1138823)) (node (lf 11068532857727317475340) (lf 1008901980485500974) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 9372081008709192351820) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 8191075021639542636556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891648401540) (lf 126452763508790) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416622757) (lf 837768492777685044) (lf 12416622757) (lf 12416622757)) (node (lf 6376087579) (lf 1144050653250650196) (lf 6376087579) (lf 6376087579)) (node (lf 8523800679) (lf 96766955749396) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 138547391594580) (lf 2214797333) (lf 2214797333)) (node (lf 1515697) (lf 1080976068271767606) (lf 1515697) (lf 1515697)) (node (lf 123709555343520) (lf 9372081028500401651824) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326223) (lf 8560226089090658467876) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 810742496564248620) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 9150548933142830039098) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 1022421580024102948) (lf 909355) (lf 909355)) (lf 3391835))) (node (node (node (lf 1220741) (lf 918829990421299246) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 918829987132964910) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587159) (lf 1026933971449757774) (lf 48934106587159) (lf 48934106587159)) (node (lf 958547) (lf 118756651761676) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 1008908580038639674) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 9298086853637220974644) (lf 1515577) (lf 1515577)) (node (lf 8389402701) (lf 9298194958719975735382) (lf 8389402701) (lf 8389402701)) (node (lf 13872496543863466033208) (lf 6051225692985136201750) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269787) (lf 125353251864666) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 139646433132598) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 15234859020) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375405) (lf 127554489745446) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 9371783753541599313964) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 9150666026733141884986) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 11811971120) (lf 2056363) (lf 2056363)) (lf 3506535))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971924451374) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695672337) (lf 1144009971320127534) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 1026938369496236116) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 8560081961807954444302) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1080976069681348684) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 1026919677798596660) (lf 12550824091) (lf 12550824091)) (node (lf 69825364451407) (lf 1080990361923141722) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 101165404979226) (lf 1007707) (lf 1007707))) (node (node (lf 10805797007) (lf 1035953267547095140) (lf 10805797007) (lf 10805797007)) (node (lf 4899528773) (lf 1144039658134208566) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 16845537300) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 114361960628286) (lf 3359031) (lf 3359031))) (node (node (lf 3825606697) (lf 8265105209906579554348) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125297806) (lf 1008918473160163404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177933) (lf 16845930564) (lf 16175177933) (lf 16175177933)) (lf 3473779))) (node (node (node (lf 7379454317793767374980) (lf 1135006071070359604) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 9371981913024715604014) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 1117015860944044116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566517) (lf 84672327663636) (lf 8389566517) (lf 8389566517))) (node (node (lf 83572884127876) (lf 1117005965339246599) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705583) (lf 9372080995515052818484) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 9372026976508780085344) (lf 6510338081) (lf 6510338081)) (node (lf 1148555360443678910) (lf 118757993938976) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 855771900466610318) (lf 1144046255673950320) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15638077641) (lf 927843783457488954) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915945) (lf 1044959918455324698) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 127558247841886) (lf 3342661) (lf 3342661))) (node (node (lf 3959808043) (lf 9150666019036560490540) (lf 3959808043) (lf 3959808043)) (node (lf 123709085573265) (lf 1144026463994593356) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735119) (lf 14898978910) (lf 8523735119) (lf 8523735119)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 1035922481221517356) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 1135002771930923054) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1026933971449708622) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 8560027917512914272268) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370723237347941498886) (lf 136347495350279) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148056213) (lf 9371783757939645825076) (lf 12148056213) (lf 12148056213)) (node (lf 6510305357) (lf 1035945568885227606) (lf 6510305357) (lf 6510305357)) (node (lf 7986798647) (lf 7231979442191768993812) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 117656670388310) (lf 5973155865) (lf 5973155865)) (node (lf 104465954111648) (lf 113255738097718) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892579) (lf 1022399588180606988) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 918828887084285996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 1035930175722438714) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 1022413883576811558) (lf 1958125) (lf 1958125)) (lf 3539291))) (node (node (node (lf 188423) (lf 95666437832750) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 927837186387722286) (lf 97318524477583) (lf 97318524477583)) (node (lf 47834326425623) (lf 1144027563506221134) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 81373390077966) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 1080966174076698682) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289750265880) (lf 1026919677798547508) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 696397) (lf 9372062999808240975958) (lf 696397) (lf 696397)) (node (lf 136905641238713) (lf 8560036930209727168534) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102264984453258) (lf 136348368306266) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630687948871) (lf 1135024762163740726) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 16845488142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 107763951239216) (lf 3522861) (lf 3522861))) (node (node (lf 96218610196643) (lf 927836086876094508) (lf 96218610196643) (lf 96218610196643)) (node (lf 52232104501263) (lf 9372062984415078187066) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194661) (lf 882806688678707256) (lf 7584194661) (lf 7584194661)) (lf 3457387))) (node (node (node (lf 1384583) (lf 927840488210939956) (lf 1384583) (lf 1384583)) (node (lf 11879702701) (lf 1026916379263713326) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 1135024762163740756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 104463134605326) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 1144026464464650316) (lf 10403094675) (lf 10403094675)) (node (lf 1532077) (lf 1135006070466101300) (lf 1532077) (lf 1532077)) (node (lf 15101321431) (lf 1135039055815114842) (lf 15101321431) (lf 15101321431)) (node (lf 2056379) (lf 122056126218266) (lf 2056379) (lf 2056379))) (node (node (lf 12819112087) (lf 1117018059967332359) (lf 12819112087) (lf 12819112087)) (node (lf 7047028805) (lf 1144046255204073526) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 1022435872735952918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 122058542137406) (lf 3522871) (lf 3522871))) (node (node (lf 12416524455) (lf 1026915279752085548) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 1117004865827668044) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676909) (lf 15235334214) (lf 15906676909) (lf 15906676909)) (lf 3375481))) (node (node (node (lf 10403029131) (lf 113258623778870) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 9372062977818008420398) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 1080989262411497556) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980582645) (lf 8191075026037589147668) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 117653516222471) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 1008908577555300406) (lf 17114325179) (lf 17114325179)) (node (lf 6510288929) (lf 9150666049822886068324) (lf 6510288929) (lf 6510288929)) (node (lf 3416479) (lf 7010510435711887654948) (lf 3416479) (lf 3416479))) (node (node (lf 999903581619536014) (lf 1144052852273938437) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 6107537483) (lf 9371873833230728282170) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803273) (lf 1022408385615937568) (lf 136905372803273) (lf 136905372803273)) (lf 3490127)) (node (node (lf 12550774955) (lf 9372080991117006307372) (lf 12550774955) (lf 12550774955)) (node (lf 132506252353741) (lf 9298167931624653324364) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 5903597691702104670220) (lf 17114734831) (lf 17114734831)) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 136348368306183) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 810743596478529582) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8855446076609906966728) (lf 9371972922318135263308) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040911023) (lf 8191020978444014092300) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 8926216246) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 98962086740020) (lf 1482805) (lf 1482805)) (node (lf 136904298930329) (lf 1117019159478976596) (lf 136904298930329) (lf 136904298930329)) (node (lf 16443547829) (lf 8560027921910960783380) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429659287) (lf 123154362794068) (lf 14429659287) (lf 14429659287)) (node (lf 140200551866543) (lf 1144016568389681206) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 9372081021903331885156) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227913) (lf 91270471270436) (lf 3227913) (lf 3227913))) (node (node (lf 15100813465) (lf 7527055302971760164908) (lf 15100813465) (lf 15100813465)) (node (lf 13893198019) (lf 1035930175722389562) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 1022435873407041568) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 810743599364210734) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 8264979110216524578862) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 963883575995449422) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587536) (lf 8560081960708442816524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892706443) (lf 139646432886791) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 8855355988668131672116) (lf 31339772698647) (lf 31339772698647)) (node (lf 745557) (lf 8412724221582542372950) (lf 745557) (lf 745557)) (node (lf 17114783975) (lf 107762072190996) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 1080981567239487574) (lf 10805780629) (lf 10805780629)) (node (lf 55531042054213) (lf 117653516222518) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 1022421578413490188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 7231979452087373643814) (lf 3244321) (lf 3244321))) (node (node (lf 125906229436579) (lf 1135001672419295276) (lf 125906229436579) (lf 125906229436579)) (node (lf 936861435992506508) (lf 8855446063959214129210) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958115) (lf 1022435873809694758) (lf 1958115) (lf 1958115)) (lf 3424613))) (node (node (node (lf 1368199) (lf 1080959577006932014) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651726) (lf 963865983540953134) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748167) (lf 9298185947122674466894) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 87970459942926) (lf 2023669) (lf 2023669))) (node (node (lf 14026940559) (lf 1144016568860000314) (lf 14026940559) (lf 14026940559)) (node (lf 1116994424494424216) (lf 1144013269855010868) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690034767) (lf 1117015860944044122) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531563521802424) (lf 114359276273686) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 221205) (lf 1035951068658057312) (lf 221205) (lf 221205)) (node (lf 127007486173379) (lf 136347495645238) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 792714904921833492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260721) (lf 104465953177656) (lf 3260721) (lf 3260721))) (node (node (lf 1035923583082487942) (lf 1008900880974118956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131406606508239) (lf 8265069198701746569292) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693645) (lf 972881979761164350) (lf 7315693645) (lf 7315693645)) (lf 3441009))) (node (node (node (lf 1646725) (lf 1008905281503756340) (lf 1646725) (lf 1646725)) (node (lf 132503030849681) (lf 1144009971320176686) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777753) (lf 131948912263252) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 118756785979406) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1008919572671741957) (lf 14161207443) (lf 14161207443)) (node (lf 2072757) (lf 8486529193584326639668) (lf 2072757) (lf 2072757)) (node (lf 14967038159) (lf 8486529217773582450784) (lf 14967038159) (lf 14967038159)) (node (lf 2089087) (lf 96767761055776) (lf 2089087) (lf 2089087))) (node (node (lf 12819062935) (lf 1080990363332509798) (lf 12819062935) (lf 12819062935)) (node (lf 14027399367) (lf 918836584202731578) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 1022413882771505178) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 8560226107782356140102) (lf 3440955) (lf 3440955))) (node (node (lf 12416589993) (lf 1144008871808548908) (lf 12416589993) (lf 12416589993)) (node (lf 101553310987325458780586000) (lf 9371909871923351961676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211047) (lf 15235416144) (lf 7584211047) (lf 7584211047)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 94566925910060) (lf 1204357) (lf 1204357)) (node (lf 11068262641749675245580) (lf 95663149203502) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8855446076609906933904) (lf 9372026965513663807564) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762097385646) (lf 84671790792716) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 774698310208405636) (lf 123151745204231) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363716797751741530132) (lf 1144013269854765108) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117012018962432152) (lf 1135039055815114836) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147495) (lf 8560036929110215540756) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 131950321729620) (lf 2214797335) (lf 2214797335)) (node (lf 1564849) (lf 1008918473160097846) (lf 1564849) (lf 1564849)) (node (lf 123709958062240) (lf 9372063008604333998182) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162383) (lf 104464611000356) (lf 3162383) (lf 3162383))) (node (node (lf 15100813465) (lf 8855220876281263800364) (lf 15100813465) (lf 15100813465)) (node (lf 5167996997) (lf 1144016568389894202) (lf 5167996997) (lf 5167996997)) (node (lf 892971) (lf 15235022880) (lf 892971) (lf 892971)) (lf 3227993))) (node (node (node (lf 303109) (lf 95666571755566) (lf 303109) (lf 303109)) (node (lf 25841409253391) (lf 9297996778346138517550) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704818709) (lf 9298122896727891165262) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367650955440) (lf 8560172032700990390284) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1187857) (lf 102263507550266) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 927840485325258804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256205) (lf 9298185951520720978006) (lf 6510256205) (lf 6510256205)) (node (lf 66527500640313) (lf 118757188632596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 1135024762902249558) (lf 14563942553) (lf 14563942553)) (node (lf 125907840311491) (lf 126450682986550) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705543946405) (lf 1022439170599796748) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227943) (lf 8560172046994641551398) (lf 3227943) (lf 3227943))) (node (node (lf 8412526037914533249156) (lf 837764094731173932) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062963875027648652) (lf 9298185936127558189114) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787)) (lf 3408231))) (node (node (node (lf 335879) (lf 1135002772669693998) (lf 335879) (lf 335879)) (node (lf 62125695688749) (lf 1080959575597416494) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 9372081009808703979598) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 90169483231246) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 112159112249420) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957843482) (lf 9298122882434240004148) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701903) (lf 1117018059967332442) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056315) (lf 6125057707475405668378) (lf 2056315) (lf 2056315))) (node (node (lf 270349) (lf 1135030260326170720) (lf 270349) (lf 270349)) (node (lf 8486466154191170060422) (lf 1080987063388209206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 1130525562193559572) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424565) (lf 118759604551736) (lf 3424565) (lf 3424565))) (node (node (lf 3825541159) (lf 1135001672419541036) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297862) (lf 9298086866831360507980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 16845881406) (lf 7315497005) (lf 7315497005)) (lf 3359091))) (node (node (node (lf 1384601) (lf 1080962875541815348) (lf 1384601) (lf 1384601)) (node (lf 16174686377) (lf 8486529190285791756334) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769429) (lf 1026943867054456916) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131061) (lf 6789077440436839301140) (lf 8121131061) (lf 8121131061))) (node (node (lf 5704687637) (lf 1026933973798649934) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8855473106447699329120) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 8191291205416773091360) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819030159) (lf 1144040758115811430) (lf 12819030159) (lf 12819030159)) (node (lf 14564270277) (lf 8855355991966666555450) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 1022435873004388378) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 122059750096976) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 9371954890327439704108) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 1080976068271882316) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735143) (lf 14496325720) (lf 8523735143) (lf 8523735143)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 94566926204972) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786243596) (lf 1026916379263418414) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 963883575726997582) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992464) (lf 87970325725196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 126452897726518) (lf 1171471) (lf 1171471)) (node (lf 12416622741) (lf 8264979113515059462196) (lf 12416622741) (lf 12416622741)) (node (lf 6107586587) (lf 1144052852273938516) (lf 6107586587) (lf 6107586587)) (node (lf 8523800663) (lf 7231952420594004721684) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 138546787287047) (lf 3825410069) (lf 3825410069)) (node (lf 1515681) (lf 1135019264605519926) (lf 1515681) (lf 1515681)) (node (lf 827491) (lf 9372081032898448162936) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 114360215797796) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 810742496966901804) (lf 11476983971) (lf 11476983971)) (node (lf 5436448781) (lf 9298122885732774887482) (lf 5436448781) (lf 5436448781)) (node (lf 811051) (lf 936838889090973732) (lf 811051) (lf 811051)) (lf 3440987))) (node (node (node (lf 1351813) (lf 927837189676056622) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 918829987535618094) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721031) (lf 1080977167783510094) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 122055186694156) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 1026922978548154426) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136309) (lf 963869282075836468) (lf 66524279136309) (lf 66524279136309)) (node (lf 794701) (lf 9298239994716249522262) (lf 794701) (lf 794701)) (node (lf 113643491687329514818043960) (lf 6789122477532624715798) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 125353386082394) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 117653784674358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 16845471756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391789) (lf 101166881374256) (lf 3391789) (lf 3391789))) (node (node (lf 56628540203047) (lf 918828888023990316) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232238784527) (lf 9298239979323086733370) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 15235153968) (lf 1663147) (lf 1663147)) (lf 3228009))) (node (node (node (lf 1106053) (lf 98964972421172) (lf 1106053) (lf 1106053)) (node (lf 11215841098488869093392) (lf 963865983809404974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068439) (lf 1035945568885194836) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 8560117990604973473806) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1117004866700378188) (lf 1543675923) (lf 1543675923)) (node (lf 12550758555) (lf 1035926877187555380) (lf 12550758555) (lf 12550758555)) (node (lf 69825364418639) (lf 1117019159478976602) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007675) (lf 104463939911706) (lf 1007675) (lf 1007675))) (node (node (lf 12819112091) (lf 1035953267681312868) (lf 12819112091) (lf 12819112091)) (node (lf 5436416071) (lf 1135033558256894006) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 1022401787874983958) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408183) (lf 8191327250706466537534) (lf 3408183) (lf 3408183))) (node (node (lf 7046832169) (lf 8855401020266358947884) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125265038) (lf 1026932871938080844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177901) (lf 1022431477910601798) (lf 16175177901) (lf 16175177901)) (lf 3506547))) (node (node (node (lf 1006739467) (lf 1144013270325116980) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 9298239972726016966702) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297584074776) (lf 1135030259721961556) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852564565) (lf 6493974571253223391252) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 1135020364721520718) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216672815) (lf 918836583665713206) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018385) (lf 9372081019704308629600) (lf 53332690018385) (lf 53332690018385)) (node (lf 1148555360443547838) (lf 122056528871456) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 999887088542466190) (lf 1135043454465704056) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15638143177) (lf 927843783860142138) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803301) (lf 15234973722) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 3959775243) (lf 9372026947921477763116) (lf 3959775243) (lf 3959775243)) (node (lf 132505178595473) (lf 8412724216084984234060) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735087) (lf 15235530846) (lf 8523735087) (lf 8523735087)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 1080958477495304236) (lf 1597579) (lf 1597579)) (node (lf 11879686285) (lf 1144009971319881774) (lf 11879686285) (lf 11879686285)) (node (lf 117661905731730) (lf 1080977167783460942) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507191877809) (lf 90169349013516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11745239183) (lf 138547391594550) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 918833285667848244) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402715) (lf 1080981565830021206) (lf 8389402715) (lf 8389402715)) (node (lf 7986667575) (lf 7305766418486741418004) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 117656804606038) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1008919572671742006) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1022401787203895308) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 7010591501604692099110) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 94563637575724) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1080966172667232314) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 1022418281623388198) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 319495) (lf 1008901982968873006) (lf 319495) (lf 319495)) (node (lf 105015240155279) (lf 927837186790375470) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641372183) (lf 8412724217184495861838) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 5903633721598635327502) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 1116994971095728186) (lf 5436088337) (lf 5436088337)) (node (lf 12416622745) (lf 1035926877187506228) (lf 12416622745) (lf 12416622745)) (node (lf 1024085) (lf 9372081014206750490710) (lf 1024085) (lf 1024085)) (node (lf 136905641107641) (lf 91269531746326) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2214813717) (lf 138547391594586) (lf 2214813717) (lf 2214813717)) (node (lf 98531217821732469624815622) (lf 1144031961552699446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1022399588717477908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 114361021104176) (lf 3408175) (lf 3408175))) (node (node (lf 127005338427555) (lf 927836087278747692) (lf 127005338427555) (lf 127005338427555)) (node (lf 100949364644900102929465414) (lf 9372080998813587701818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 1022435875017654328) (lf 8389533805) (lf 8389533805)) (lf 3539307))) (node (node (node (lf 1646727) (lf 98964972666932) (lf 1646727) (lf 1646727)) (node (lf 132503030849709) (lf 1035923578652672046) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 1144031961552699476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 8560172033800502018062) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 113258623828046) (lf 12013707411) (lf 12013707411)) (node (lf 2072763) (lf 1144013269855060020) (lf 2072763) (lf 2072763)) (node (lf 140202833862863) (lf 1144046255204073562) (lf 140202833862863) (lf 140202833862863)) (node (lf 2072701) (lf 127553684439066) (lf 2072701) (lf 2072701))) (node (node (lf 14966595735) (lf 1135032459349426276) (lf 14966595735) (lf 14966595735)) (node (lf 5973352521) (lf 1135043453861691446) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243881) (lf 1022439171270885398) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277113) (lf 127556100358206) (lf 3277113) (lf 3277113))) (node (node (lf 15637749927) (lf 1035922479141044268) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 1135019264605585484) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484301) (lf 16845946950) (lf 16980484301) (lf 16980484301)) (lf 3408249))) (node (node (node (lf 11476770955) (lf 113258757996598) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 9372080992216517935150) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509721) (lf 1117018059967332436) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712114405) (lf 87970862596116) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256632912558071889926) (lf 8926216276) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564847) (lf 1026922976333217846) (lf 1564847) (lf 1564847)) (node (lf 6510223393) (lf 9298240002412830916708) (lf 6510223393) (lf 6510223393)) (node (lf 3482023) (lf 7231871364596804927524) (lf 3482023) (lf 3482023))) (node (node (lf 999903581216882830) (lf 1144052852743716988) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 6107553867) (lf 963872580610719802) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803241) (lf 1022418281220735008) (lf 136905372803241) (lf 136905372803241)) (lf 3178833)) (node (node (lf 11745452195) (lf 810743594062610478) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556881) (lf 9371954907919625748556) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 6493893502061884063756) (lf 16175194319) (lf 16175194319)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p25076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128c60a4961924a18942b6857f0aaa0e5c28b88430b6616a44f6848708fa2f5c6158cf10d2e1b3c2d985a90dba010c02488c512da25841e985ef11f31bc460288f899e3259403a80cb1b22053c69b4c2b925e41025ebc4c317ae134c26a892f185e01d406283d497af130c4a08ca300ea135c06283d5187527b636e89ed17ae2e8a4f6c9250ada210c6158cf11f52120c65484d30d2a17bc36e8ba9049a1b3c135826513da29ac0f982f51b463f6a7d4c9512081368e0db8b5098571b745eb849b17192f5e4b0830f1b9d259609780cf819e01d24b0c2f305ea099450e493785ea287248cc49b123124962d489250c51236e1fe88db09462462492c6490ca23ea2477c1b71b45210e32885a90c9215f431383730d850e5e328864910861b1c1cb88ef025e3642477c3970c92194442186c50afa15fc82289611b2224dc2d985a90c5a37a482780cf00ea3efc0218ddf07a634f41da88ee872f192432888430d8a15b42be857f0d8e41144b085a912ca30ac3168de9072e11f47db4397a09e16cc2d4839700ea3efc0218957124a377c1e9833d11dd0e5e0658d371bd216cc1d5839717d612945eb4c2b8afa15fc49bd051094a12c482a893692cb2594324865110861b142b6857d0d8e41144b0806300b6121c24181250256358c6aa904d18560fbc19c8dd5085e4146828849f18c530ae36d84ed06a237e46ef8c2b087e326a826cde91f6f13fc66084a518dd259636d90450c92194442186c50afe15f466986c712c2259424f8cec92cb1b6c4b289630b52121c8239041080a18b249bc937126a01d2615c4d309aa30aa45ccf8d0ead210e82686c11be615b42be81eb208a25842da85a9061a0c5c18a82c51b9e36443168db909fa41547db88431b5a090c114884090871b6c16290470dba3eac82488b905ea210a82ac401080a2fdc2548cc0a0a70bcc596505198c631bc25483fd17ad413e6f485b3007200cc1d48dd51a6e0e54468504d8b52412e18a8628a09316d42d48fc900ea010c125504792c6259403a50458ca216a432485770c523ea618a86c499d7031c03a4c058ffa40c4813496199a225842508cea92c333444b0895f1f5212ac602504389aa30ba7d4c6510b6616a432483fd0c5a189c1d581e90afa032c03a8487031e3ea2820c27104de01d281fc601048d40f6167903b0931402e36d860b201540ee3b687710f3940e636d86a70c061bd281bc6d705e61bb23c3c7e30f0d1df63d0877c9f0317a426986971f0140d63b8876ca0671d6c818c7cb0f653dee2718f7a9fcb166c7f287689fc71b5c1798fe2a05f1fd43b186eb8da61bac31e82caa05b3e7c3f4502b8c3209341214fe78a323f9a814c6950bde1ba2813c33d0a7d40961f783d2a0470e041d247098e1201523b0c79f0ec1408636e83070df1407e2a285868e071c0c39a501d8bd21ba280dc6010c5940663de859aa02f17f437947eb8d521bca37ec6fd0fd540561ee861aa0271c0c3f486e09fff02ac1ea46ef8da61bba794c5fd0df11bb634c86ec891b0bdc0db8f2889131224038848c88c71b747ff445d88c6195422e50118bee1b4c34c82f70dd50e1e1c48387004d403e39f900d8da61a542f786ea8a8714642a1500b860e1bd2804c1df03b214ca803c51d0a42070a7c0cf810dd1401638187b90b351e6e26e85128e031c043cd47958fda1e52206c40d0f29400e7f587faa003147c29080269fff0bec16c4ffd8d2e135c3744ffb8fd61fb43e24ff98b061f0a7fbc5e91feb1b4c3754ff38a361a0c2ec85329fe33bac750814b1c593fbe0558201060a091a7f6c24f0c351cfe7ef87f4847314642cd87bb0dfa1cfc3d787f90472150c1de86f08dff14643b287690dfa1bfc39f87af0f7a08e42a183bb0b351d063a08feb8fc61ec27f4c1f1049e08d27bfcf7f0b353f9e19e85428f131ecc3e587889fb71bc47ed82349fcb1f2c3de4f999f321bc27cdc1371f353f8e13d82ca9fc307d413d82d28dd31b4c3744fdf8fee1fa27eec7cb0e853f6e3a187cb0ff93f660e0860703891d7e15e80550ebe1c263e087089faf0c841a640e1806e07640ca81ae811f00cc10f808e81bf038406f86649fab195c331845a9fa700d409480749f8715141b58fc29fa314742a385b89f9f06540d6432380920c8c1c0834a87970f2c191834a9f9b18147e5c3810b713f0e0238fc29f93011c0ee807481e703740794fc783aa0aea7e2c0dd025203ca7e1c1c5004a0d3a7e0c3670786103a7dfc04906d601d27decef90c2a3bc27ddc033011d3ed60238fb49f730764023819503893ede02381dd1f6b071400880749f67011c0ed81c69f631b6c3508fac9f5f0fe403a4fad8c160c0437a4fab85860b1403a4fa98a2a1b1c36180cd05860b141ba80749f4f0b2c7d2c7d30fc61d9a7d1c0db01f13e8630683d89f3f1fdc3b14f9d8da609ec34c82d31f1e1baa206c6fd0ff1101e203806d08190d161a280269f17173c7c54f9b8da60bd42fb81f50dde3e667c782ce9f0b145c33c85c91f093e5e28d85309f2b1c743ed87109f270dbc3614f918cea17343704f8f8ff23e363f687649f17023410a4f8984f20b2a7c3c4a119a93e160d0852a9f071c3c3f3877e9f03166c3fc8f7f8fda1eea7bec6690b961b827bdc6db06061be27bcc27b05a13dde19083650cfe0cd22c1c7f70fe916062c080730b05) (q (ReplayFast.packedGroup 6 0x18a4313826b07e6208c47b834d015a0eea387c84d00c2019403180670a763ed4019800d00ae004c01b85ad0bfe23dc1a680ad0776208c1358224877707c42e481a10775109e189868110ea24543338647007214c44af8057002201940678707038219244b5842712fe17f418186f4884f1c1c42681b700ae019400881c104ee1b4c34c85f705ee109c156875b0eba1f2c3b8874310021c3c3748629099e17fc47b4427806a00dc01c84271dfe0a2c74644278a2e00d401b87791dfa3a0417d8427118619140fa8fa68ef314941458e8e8ecb00dc01c8efb1e46149479046498bf61532189c0cf0c9225fc35085fd0d8a18a418986f48e1f17bc126870704d6213441182f7036e07c411a46498c9223dc2ff862707e60fbc46c894f093a24fa324c649099e135c4a7892d0d4a11f436146498c921c1e30082650c5119262fa884d0e0e227c34c826b0c911c1e01c853112be015c008806510461c1c4b586a30bf607042a6470780ca015c008853b0386019c00983b1069a1a542e4884d03e2003403080ad0bea1b4c01b889f05ee06dc1dd86ff03423f8c43a86cf85b6230a1ddc6950bea1b4c17b81b71c923c041dd82388a63146c2984649806600dc1728875044a1b4c0f781fd11860bd437882790eca1fe22d9c7b10fc61de2298c67f0aee14c21cbcf530a4a3c3a067c0cf006600e42d983ad072d0fde16082a0872f0fdc1cb893f094624521cbc4bb072d11e63e587a887ef23641f4c8cf094a0e5e4658359895223fa133c03b0fce1c3c04d42458bde14fa11fc7db0e0e0152067c2670c92194442189250afe16a4122862d072e08fc1fb80cf0ada155429186cf0cba19642da86110d5a37a46c880bf07d21b041388075090604940958d55005a0d646ef83570f1e09ac13281b308f23ecc0ce478f8ce2171428b82a1033e14a437087a70fc61fba1accd55005a02fc1a78025064237541ac826508f3358c01e8dc50232070c6d682a7039e1d7a1f4cde90c9219440678d91017e1ab43638df306be046c28083e90f021dfc3ed87e70f1e1c3c23c8477086220bc1a78023064237542168d55025203d2417cddf008210ec6b1812300ea032c0628d371a7a01dc04d426787620e5c492823f048a0fdc2d4862d10861b6c328864904e241047d586c70906121c13340cf92ca033c363478d8f1a1c6e3f3871a8e27121c03a465ba0621e62067c12d019d0fde2d4856d0aaa145c2d9804300920f4c1fb86c10e2620bc32d47d18fda1f44322482f9bd2377c1da8d3c8cb7196c02280490ca211844708df30876377a389c0451ac50fde2d980430b5201241e980450db6194432486c707ee358c38982a71b891c4e0238dac87ef119c4548889112e21fc2f784d507ee11f44428419067a1e221fbc49f112109161cb823f124a210c38986510c920fdc36386251f5637cc6dc865b0ca216d42d480450086011c0248d631a7a36b41228ddf08c208ac21d883a8e27210c1cb8925047e0fdc06680d1080a10042918df31b2234dc19c8dd508520e6427e8bd487ef18942b6857f0a461844360882f00b202bc06680d1080a031c1fb8401126e0ce43898df91baa364469b839909ea23164628be88e271c4c2258dde8e2701046e28db91a6e34f40ea80770e26089c11581c71b59260624f88c4926f1b6c133471384b202643a4879f0e2520be36086250afe20bc03a812f025636440a68d5491b7318425d8be8918b12a42528bd4905f16a402185b5008e09140228dc51b72358c69e8dad054e08ac41744c781ae0402133c4ed1bf21b6c13384c5918a131426384c9186123164628c4509a232aa462c4d309aa30a2133c6db04ce332c265cc3309ae3262133c6db04ce32942658c3c84cf13342678c26847f24942b6857f0aaa0e5c42185a9047e18b449b8266895f12bc4628bfd094631da462c49b093a2f7a257ccc917e612bc6354267982a0bfc32886490d8e16a42da86cf0db6231413388a11302236c0638075090604bc0958a6b185613d46c84c2b8db633dc66484d3195129ae53583c91bf129ae06386db015a13b40418d731b1604fc6a7498191422994535849b14a5236e32886490d8e16a42da86cf0db6231413381c71b5a34f41158db89143121c427c40500e9099e28b8043008e25044c0896d048a236c2f78695109e22844a881b70992099c2a04c158ca219243638dcf118b0bbc4628c1500ea04bc18e4c1585de034418e49378b5208fc3168843182a231417785b50b5224dc12380c71f5524de36d86dd126e30ac5df82f7145d30ae17982f114fd24de36d86dd160a24dc5b148c58db61b744c088c505e6228260ac30d1b9d1d963f6876505952f5e13c827b15191d663f1875893db19e44b0c7e30fa619123a6c7ed0e9924be3ed878e91f31f9c38748ef91de410c65148ef89a6135c61d423f924a0e5c42186510c92258436382c5047d099e80186f0847f15fc2b686510c921b1c4f686250aaa145c367865b0b6616a44778267209201d47df82ef047e01144b6846107a617bc34a8bd711f224ba477c56d0ca2192436389ed0dba0c4c8208fb3118a25b442788a105ea23ba602d0310ed127b636d8981058a41024b0c96113da30123c4c69b08821e2429f4c058db6339464b849b19ed27b642189250afe1b6c4b089810c4a121c03a8c9701961b6c67285b30756) (ReplayFast.packedGroup 6 0x9ac21382f50bee30c42aa8cf112aa1da428c86950f961ecc2a081b7112508e633a8d7304fa00cc02b8011006e01942e287430382192411c880b10622144422826b044a0bcc2f781ef17a908e613e82390fa70bc417b88c68473015c03280110382192413b85c50a2e19d413e86d1006600dc11c4743905635cc13e87430f7b21e417a88a48e87171433a8d7304fa00cc01b883b1bbe17dc135822503de2f5413e8878884b063418e43bb8626033c13e86d1007214c402b801100ca0bbc6e781c10c920eec413886910b221b428b85c503ea09ec16581b70d3a17cc3b486ff0f961d0c42e43bb80ae019400880cf062609f46e781c10c920bbc36880390a6210942e683bb108222dc4aa81f119e214640db869d0be61da437f87cb11da1d0e3a187b30bfe08d46aa854087770c4c067827d1b9e109413b82ef0da206841dd883103e60b2c3b187f71b5a20e21ddc0cf062609f46e784250342145c008800d0b9a19d402b80650382192417786d100c200cc00980370072019c0f887bd19e21d8c3fb87a30e6a358c29582150b5617f42ff8399015a0d341d688d311920eec46e47bd8342192401b88891175109602b80650022070432482ef04fa1b4401c8531084a210445b881b12aa33c41358519036e1a742f98769084e1f2c2aa87b30a811096019803700721094405826b044a16dc2608caa884b171428b82770cea015c032801103821924177827d0da200cc01b8303047320ec6ef86990bee09ac21382250aaa07bc2d6862d1c360ff41f9823919e21d8c3b487670fee1f2c3f187a30f7a1f4c293859b0c8a0e3c21288ca847317dc34c88bb115622b40db837b0471386e2fb85c50cea2f5445a4e19836e150245ac4b9116937e62fb8bd58da22f526f9c1170ebd37a645584bb115d1c0e38187629bbf19d436880390a62202c408881b19e2171449b4dd58c9a11243634dcf8982373c446483b807214c44b1882504d6109c6188555107625ba13ecdd50d0209f41fb4dd580ae019400881c10c9200dc01981fd007214c417d8d731baa015c0328011038200cc01b80391bbe37a434c8df3104e21a443685f703e20bdc28b81b71e4e3bf47108525041a15043a0c741046937ce02b80650022070401a8033006e37cc420895505ee06dc77e8e211d1608341458f1b062a3c7a6f9c5cd034209dc33a869900ae019400881c1006e371417b8df3051a0a8c7834df38a2e1b443a887530f961dc43d487d90a56191421288389bd300d4019803710a221dc4b1896f034206dc77e8e811c3205140a58ecf1dc2054c18b8ebb054a3bea6efc0350066202c412881d05ee06dc71081511d15375601b803303fa224c42b882b101e17140d081f11baa0844415805700ca00440e080371b8a08a47834dd58da21cf43b887f31f21373e69b887a9b8b00dc7874db98a2e1e8c3a58529051a155415a86c49b5b19c42e285170f461d2c295842f0521368e3388d8b8b8a1b8636886e08c93147432441fd84d607f41124d738d421de26b1c5170f461cd429482111aab155412686289a9f1d4439dc7cb0e7534de019803907fa0eba446c4b9111933c60fa8f888c9315b4351864899570eb441a4ca9986206d41268234988b17fc1f9862c986315b4615c5fb0c512f563708fdf205d1dee3e5877a929f134c374483b8b8a145c33a86d1006600e4463883b10a207d413c82cb06f21d8c3fb87a30a4e0e3c1d688dc926f404c3b1483b918e21440fa8279059617cc7f243f7806a00dc1fb4313862615b44b58555007214c44af806300c200d4019803700ca019c49b883b0c02224441182651f6218b44bf894f17aa21d4160889f1f6a0b6c188824911860bcc77e8e831c363c2c0a282a702aa056c75a4bd58bde1a5436985c90a2e19e429487a30f4e1ea43fb87e30f961d8c3d687390ea22f542a081b5048607bc10088c304f230aa4a7c96b1f6225fc2f786950da6018c0308035006e01940338311034221d434082c10542227c7da82db0cae090c12488c30d8e07bc7f182f30a121db44a787710156200447b84cf0de130ae1688c15842a05141484bfd8dae07d417882ca97af20048064937862615b44b58555007214c44af85171076180444888230b9209947d8897f0d2a17bc49b88750cf2068429487a30f521fdc3e587630f5a1d442a081b517aa0c7412182b504020a345eb88c297ab0be444f88c314d707cc7f149378582249617f831c91c30a3444bc7a90f961d42448c033006e097c0fc8224907720ec0328057062615b400881c3109a25ac01b889f111306dc7834885842221fe3d387e30e7120ee189856d12d621342f98555007214c44af8517006a00dc43f88750d020b04150889f05ca0b6c13a869d036e208c461854103e21b5c178883a90ff0c4c2b6896b0be6155401c853112be145c01980370342208c135822503de07f446186d704f2227c34e81b705e2210e2a0883b980a0b2a417cfdd0ed11f9e7d2864486270c4c01b8d9b062600e4298895f1ba614946fd47b180723d923c7c5ff07e6189a3bcc5fd0de91c3e3fb87630595109e01980370c5216b41124313913e0c4c323805700220194213894f0e1e25ac2fd86490c5209940e0470f8c8e033c387897f09c6405a387c68110ea00e4298895f00c2019403180670a763ed40068057002600dc383884d0e1e))) (q (q (ReplayFast.packedGroup 6 0xf462d583d099e31a0c3724bd786420d3a3afc1190ebd228623586b08fef19e46dc43bb90860eea37fc5f90dfd1fb636b903c8fc71b4c7c047a98a361ea23c4c5190f111f8620188a08fb71a6c81347d985e63e723ebc51917ad1f5632a8dd48f971b5c67844c7807a131a122c519048907f62eb81fc8f8317b47f447b785e23f82376c6d30dd90b3e36b82ce8a4f145c293453f8a3214fa0d1c02f03450cae018832a865b00c41964101807a0402081c03d020503fe01e80fe81e300b407840998076026204ec03b0139026e01d809a837700fc0dd41b9807e06e23d6c6d71ef10cfe020833e8a8314642a047378fda1cda3d2c7ed0f491c363fb870c8f431fdc3d647558fee1d523b9c7c10ee51cc63e087308e8f1f043a347718fb61eda397c7db0e5d1c763ed871c8ebb1dc43ae47538ee21d4a39ec7710e791e2e3d0878a8f931f2c80c47a78f961f223cfc7e30fc11d3e3f1874e8eeb1f8c3d3476f8ede1dd23c9c76f0f251e0e3b787828eef1dbc3bb47498f3e1d22399c79f0e651cb63cf872c8c8b1f6432247cf8fae19123dfc7d50c891c363e786448b371efc2cd40558e1a0152385c70b00a91c1638280549d6b0bd42fb86d3026e07d47cc476d8eda1dc440086f085971b5c16542d38dae0b4a166c6d705990b4636b82d09d1f1b447be46f18da61bc224cc6d5093114a628b85288a57145c2954d738db635ca3bcc6db0ef10fde34083f684fb175413e4d378baa34da067c6d9019d3a3636d8f289d17182c81047eb8db61faa741c0471fb1023e065808e9d03146c8044e4980923f5a710c60d1fdd386e2fa8ffc879701241e54e1983b23f3a6fcc0351f89377e0ef8fc281e700d40794dcf8db63eb20e0c0470381070e02381c2838b011c0e241c9808e07221a7c049069d0d4e0248352869b01241a6434b80920d2a1a8c04906a11bde36d86f68deb1b6c37a46f98db61be2379c6db0de51bee36d86fa838f011c0e341ad806e06b216cc6dd05b1024e0198092812300cc048419d8a42067207cc03501f103d601a80f4815b010c05645538a3a154a6e2c0351f45042e022810a812b00cc04a40f7806a03da07dc03501f514ce28d85328a6f146c29b45518a3a15422a7c51d0a9d153628e854c8a9714742a541ab806e06aa0d9c037036506be01b81ae836300dc0d8433380720cca198c03906610cde01c8336866b00e419a433980720ce26d6c6d11f2114d628d85348a73146c29c46e58db21b923fac6d10fe91ee636887b88a63174429848918bae22426c5c047200d358e01c8f769aab0e041d54cab836e157479a4bdf9e8a3d043578f3681db19940768bde8837106c20e802697bf16c42d780892001107e00d841e97af17bc2a049378c96194c36147f58daa1b5c5d147bb8b92068410847b98daa1b4c67247b3809211723d4c5210b6206bc11247139cba08ac796470f8d4a117c32686c68d9b132461d46cb8d96191c3664497890a1c4a189c31317be129c5f943b9829a053c7034313897a12ac635427d8bfe0fbc316423980ce0194030806304720994300862d0e0e15b413e8fb111220c4c01c853107721a041fb8275092e1c3c45b889312aa258c0f982f31fc61db43b88bd68e1f17347d886d10e1e07cc3a187a91fc60b4409b88868f5319c436889368ec704dc4a14743897e246a387c06700ca0184031827d116a0ff46f44497807214c440e88111036209440786710f650ee6033806500c2018c11c87070ada09f47d88313007214c43dd85cd077222dc434889312aa258c0f9867505e632aa1dcc06100ca018c383856d00ce3ed4132860104fa15547d882ff0492090c0f783b90f52125c42b82f30e85125e33885170b9a1b440d082790e1e358c17987f7112a1d8c3e7869505a2191424b88868f5319c428b85cd0da2229443b896f04ee1a740d08d630fee1d8c3e78f790c8a125c4a143b98ce2145c2e686010da2216445d88c710f2068434a85ef04ee02ac2948d63115a1ea43fb87cb0f5a1ee43fa8751048a15042cd828d07720a8c37847438b9a1b44338874303e61c3c43b886d195717bc5ea470f83e6068413c870f1ac51d0e01b874310b11eee033806500c2018c11c87070ada09f47d888910626203440e8811104a19d440787b385e6403c01c85311b16206a13ec2650c02080417c8fb5048508e618980390a62015c0088065019e09f411c868105820fdc13a865703820b9436286490aaa1ecc1778d7310861eec476882b05e62142476c2f505e22292421c80f10160bc440847b38da20eec3dd81f305961da43e587b31086222625f88389087210c44989551077146441d48438a2e1ef441d84bf121920ee2f9869d1c311ef625f88808f7717343688033007222dc41888791176145c33881f1036e17cc34e85410f5a1ebc3fb87ed0f461eec444852687772074407880b102214642f9869d036e07d44214239819e0c4c13e80390a620eec6b98239104e21a442c88770b8a19c40fa87d28473033c1dd8d73062609f401c85310cea08e42e687bd108222dc4b181f10fa70bd46fc47bd8626033c13e83bb047235cc0d087bd0fa620c442882f31b891f4e3e9883a8f7b033c189827d077608e441580cf1ae61ef441d48898b360de41c783ad115520ee01b874383423c3a11ccd7304fa1b4401c85310472210445b881b12c6) (ReplayFast.packedGroup 6 0x394c0208e631a7a34ec0258125089e0da4085802301ca15241a7404b807e394c07381dd03be1b2c72c8e671cd61abc0ed80411cc6012c723815d1cba22740c0845908aa39a437b897b031a0bcc17b894d1182212c2678e2111e9060601f8e5301ce07740ef86cb1cb2399c73586af1226012c7238929031a11a449040e78096391c07383171cb1039e0258e470312012c7238121007e394c0208e631a7a34ec07381c500420664027810a81cf399c01f8e530082398c0228d3d1a7615142a483cb1cd60394357810b100e0d0c03a404f88a61164332404b830200fc72980411cc634f469d804f08a611643328199009607140e481db03ba2492025c0411cc634ec69e845908a619942188e6706a200fc7298545079639ac02586af1cb20a4c847404b809601340288477125e039a027ce67007e394c0208e63124614ec2a285490796013c73540e78e4e060a027cd3b1a7a03941a8803f1ca60104731804b009a014402780e71cb21abc489810b00e2047c71e8183085a1c9c73087710642159c291833481cf048c847810b0502039c33249239cce00fc72980411cc62f5c73090e51f72377c72785371cd61494485892308d62572872cddf21ca048c36550e58216377c01086cb21c707740e249219cce00fc72980411cc62484482846b129a0f2c5eb8e61085a38f4838c0db023e042a1e5c5450a921b0a1a8c03f1ca601047318d3d1a7613bc28084f91cca39a41b383c320e211541e58351004600942a28547021601bc03481c11f8210242ea86290476188a870c1950355437e0658fbaa1bb06bc07081e50a993e662a98f990a95436e29c81e51f2d03ce09580f2a13719ac84d50bd8d4242f24c4c989149a068450246238c46187c2dc50d9808a010c0bf431b8c5e0c6c36550d79f5601d42bf86caa1ab1a647fa50d387020fbc7d950d188ca049424950cf8bf615b431350cd8e7e1ba2318d0410c5f18c42ce862ea19717541fe86268fb714643ed50c988da0adc7a750c789be1be27c8c5eb0a3215747c850c58fe21e9c30b50c386921aac22d50c1831a143a4a7c697129d42fe2b086b09f9b14747e650bd85fa1bd285dd03510023fd23a6c74d0fbd42e67fa85950595108e3a7879f12c20a3c21186b48f8f1e7c3e350b78d56152a85ac5d30dc91fae2fe87eaa16706843df84790a5142c63e487bea15f137c3794f7983163de27c9c33906e23e4a856c1e5036542ae2f485c107ca185a854c1f30595429e2aa824d0c3142960c690a389c21442850c3ed2045427e25f84ad1491426684c87fca13b158429487a50d65426e2b085268f4b1e943ef47cd8e7a1f3284cc7a70c31425e33a86e0835317740d4476f85e6283a2bac5750ede154a84ac57f047201d2082c0210036041482d50938216039607380e50cc90ebe2ce85ab07510e9e1d785a3074d424609380f4a11f048c0ee82c69f970cd419885db1f95214e2d285b707551dde010801d027918861ba84110c4218742dc47238d0e14e21ebc7770e450f461e883d69067180c37d482d90a620cc179882ca11b14047b8508b81a61042844c0690921421e066840e801703fc00581b8a10b16742d583aaa10704bc2484f758c2a3dd2840c07300d6103a133c07904cd0e861cd83a10b7141fe1258272a0fb0f1405640e981d201f416a813ca0f740c43df507981d2199283bc1d9038141d606e80f4a0e71b041635071878611541a5506f80fa024204ec07701391bae2c18f9f0dd541b636b86390f921da43fe86ea8c7318e4320906b9fea41a67c782ca868b106c82d845b02120d12833c4d31d69419620c841518d51f7638687dca0c701e404d4de586be3792830c419082a31b282fc5cd0ce61b8282ed05d15e619ec64a505d8cda19bc563505b8836117a5ebc36517ad41663cf87faa0af04ac07d50558a2e3e22828c0c90129413e0608094a09b17dc378504984ee4116077828ea0170c1c100900b0cae0b62821c67d0d8540f62d682d8a067181435583490a9540be0d086790a51409e13b8960a0431664169501983f2091a80bc1a1051927c62e285cd13e13ece3028fb2a0271a1c7cb4e818cfe3a02807c6a10ded3f5e3058fd694e717dc53950078d46401a804c6a1200d110e23584429fbf09ec7ef50078d020b0436341a9835214ca7fec1b710763fbe81982ac9fd3146434e89609fcb1c343f44fe180e601bc2494fdf84ee2a627edc27b05993f663a986449faf0c0437d4fcf83523f162ee85389f8701a42494fb780fe3eea740c6a31d013ece1a483ce8de71a9c30186f29f5b19ec4b04fa985821b127d3c33b08813a062b5854b0aa216743038e811f4e070239fc73f0dc13e9e0ca85329f4b0c841a54fa3890a15cc3614f9d860240e27ccc1df03811dbe0cc81c080ab0cac3b780549f231f6c35887a18f421f727c4c7d10ff13e06100824a9efb1bf43ef4f7987ea144a7bbc1eb0b093d9633585590d6507fe123824903fe071207bc12901ed3d4e0d087f69e8b1c2c3a482589d77171c75d4f2987da1442793c3ed07020f3a131c6a10de50986131826100e93c8e180860b0df13c863548dce9e3f18243f54f1b8bbe1b92787c60909be1bca780c6830bb21b9277fc67d0d893bf60f485849df719b423786b09dc31c2c3a4825a9d9f19f43724ebb8652149a6eac1f505a536e635086090de5)) (q (ReplayFast.packedGroup 6 0x6dc7f790a98ab220ea654cca90c91426e33c8561203d42562ce86470de91e962e486790ac2407c3d2902ea1230bdc80f905900a142260f8824f1b5a1eec39e87f2a0f31cfc7fa484f8806213a83bd097205a1f2a839c557107540fe13c90a88e4f1584393501f856e1a4c35940558a32015272cc57d21290d16273834486ab16fc72c40e786b6039a020c355008115d632b85749f231a6c7c84e678d32399a6b1c35f1ac52536346894c820b018c08246398b2218e2731c6031cc51c2e2f490d480f302dc03c409b816e026a089c1130e153de62708f789f471a8c7d14f658d1e3d92727c6a71c9d11460928450a02704ac83a492183d6248248bc1df122d06a62cf81a89f9f16f484d47db8be21f6a04ec0b1013927c62df89f08faf1a543eb44c7821a131a122c69504891ede36b87b6900f01ec40340038076000a140c36505011af606086bc90671a9c4194fa58d0e3f3a78fc3651f49033e2d080ce9c930d947244e19806e3862735c60d0156092a733c2f321763f8a731c6a71f31396639f90d499e316ec72c8c6f1cc2271c2e68cf118ed398617487089cb3171463b85c905d2271a2c7cf0118dd16362c6858f20d5393e27488329c870ddc249445188a2042a720c7d10eae0ab26efc0cd012915463558550847f00f4089823e9b6706ac80981ac9b5319fc2994d8189ce11726b1c4f7076e0f9a6afc0cb18f535467c183e69a9716b42db83d884b7096c3a38728810b021c04285b89a7f034c0f4862504e534f606884108123033404848b9832a41da195c27b056622e416540e781ce0caa69cc6a90ef134ae33e8f1a8fab117435287d508b533be1b3834c849301b48444241849216b412042378bda08da4a2c5190bce4012384c709128933a633a90cc93031c244c04cc984ca40fa643c70918d531fe0648c7b80fa3eea62bc18d18ae1c26250870898af06344a2c94518c2260625f8cc892f71a6c2358f9092bb16fc84b494d8cd24332462c4c11189251625c892f896631aa3c4c33d0aae1e223c8c33d0ab21e22384c4ad094e31da23bc7090f2211da494c5d10a6521861a58861069d03ae075907880f301e404d4091873e0242491c3d7067d11d600d8fba81cf039c23a4921826241ca48bc545038906be1b88334800b06ac00281ae922703247dd490b83d601d23b0c7610e412416071810a91fb01ec060809091eb182437c48db801e005c03a48c1801a005403a489d81be03d2439c35707660f9a02ac7d10f5e150a020c041063e0152435c1eb0b0d2186302854c90970a5c6fc407f80fe02042dc41d983b2438204dc3b50135201e0608fba900b182437d47a98cd21b82272c4e51e3d12d63d484b48f1f17443c744b5895e236c25884b517a51ea64c084ae86270c4c25f84ad09822f4a385c43b0201085e03780710a8a1622107c20f0b1e085a01fc03f0e161d8415d4793881e10243c6c5d507591dce04190008ee302cc69c47278aba31ea38cc10d01ae03fa38bc11b022a353208fc11f01b603d235fc0b9017e34aa35ec07b0159159e2b38db3039a36a22b3c1d703a236722a4c6251eed151e6a5843b1a7d14be3e4876905a114b60a18d708a03049c07d44f998fe155c64344cb82021e3423a44c581ba03e2234c46919ce158467744698ab2157467444559f3e1d2a229c5251b010f2e087810086a3010401e8d5a8687146c28e8c570ab23152196c6530cbe147428f846108be0f0c1a6429f89fe13f46f0429b8a3614840f281ae8533374c2168df08527146c28f83348353018403580cd01a61ea20c0cdf11bce14046c74129825203ea0aec14d029e346a072c14301c9048637384c5099503c66ed8deb0876357a072cd75029a053c6a88d3101ba01f480040518bd21a347fa404d8d0e06a2001c03d00063902025c70b0ec23f1a010c59d0b4a091a002c5dd1f2d000e02580411cc603942278e6700420a4c71e80031cc2358c19082810d0e14b40ae8e6a80070a4c71e80210082398c072844f1cce11547348431009600fc729842d100a000c43080050302148c0708e4f0a4a0a2c7358e590d7a423a002c04509f213dc7238e650242034403a8fc903b239641458e4e800710b421880050006013402882870d0a03c448b87170e321dcc3c9832b096a11d2149c0210082398c072844f1cce012c01f8e531b8a0a7c14d86810d0e393c72c82811cc20a4c73581df203d0a4e357852512b90a0619083348043010473180e5089e399c22a8e690862012c01f8e5300e60d0c1b5836706ca3ee40e28e6b1cca3984727802109ee14940c0842d1c7a371484886870a2625120c0c005009a014423a832d01cf1dcc3c840e5809600fc72980411cc6377c73580e51cce0604038807306ca042c730802101c6036c0e28e431c7a039c216891311fa11b4482818d027e391a0c0c0e51cce0104731803f1ca6377c73581810216047c0918e3d1cb21b2c357842b1225060602580411cc6008c01080db069e38f4073815d0d0e0cd4730842d1226242c35785251cb20a64727415d809600fc729908f1cb21abc4898873085a0a2c7308e4f0a5e0cd2073c0411cc600fc72985470c8e1a046b1867f21ba3984727842d0a4a242a072c0411cc600fc7298ddf1cd6012c09283690216123c06d86811ac61afc33f8e3d1cc239640708e4f05161494435404b807e) (ReplayFast.packedGroup 6 0x1d44445c4a719951d7607784548ea326048c5866d0ea20ae65a0841705ce2a24445888f0c223c041748b4d0572268a3a8c9811e021d44653898120721d748c582f304f61a342fd82e70dae19b4565918d12c21d9c4e0903f13aa0fbc17484a31371275665389810ba6429c313855513a927064e084a304ca09f45514ca7882e105464c49d5a3160bcc56582b704f61a344ea918c95971ab424485171b8e11ac65349d58dae19b487389610fbe1d9c35b903f13a9270635684890d1a2b2c5698a0922f6134c2fb88e98ff61bc23aec6ad0912462c179868d0cda13b40908f5708d632648c78c288ea3462c179827b0d1a17ec4c082e70dae19b435686ab0ea240cc1a484e70aaa154c86981b511d20adc156875d0fca1adc233845b1b02104c8478e4091d32b4c2518aa28ea32604780875091cf1a34308918b0cda46348c788e711d227023a8c66d1302462c2e982e720721a345589191082e1d42558c2f304f6451c558917915a530fe08381852291270661f82b913811d4666080ef0ea20ba44ed51918d1a26041738611231619b48c6918f11ce23a45588c3f05720ba44e0518f85e609ec26a9178a31b462c13d868d13020b9c36b866d15a6330415b851722fb03bc386917ca30312f45f44feb8c8e42d22a0c55d0d263fac3cf854105461aca204c5d304ca1804314862d231246041ba80ab0811462e2538b98a117139c055908aa31301ac04f81fe8f9f17c43e751878ba215a4383511b8fe21fbc818879f2235422e306903306923e846a583d10702091c1ba82652115446e88d82a30a8146162ae87b7180a20ea8c1c707230309040ef81fe8247048c08551678ba2459a8bdc66d22f545fe0f9905f205a0b2a8bec74b051d45ee20a846b1b8e25828bcc4170bea1bc489f87f8838f077c0e351778d1a4072206c40d129d45d62f4894ea2e709ac13e5171810a04f27a4c1f30b863d228b7cf8f00a145b628e85811bf544be2de824f205e21fe43f87baa167093415a831ca16306848178897052141ae2ff83ef225e330e14083a488ab09e40f981a105a21154148475184f207cc2e481a105221d4423c873b0a5245843dd8555198609346154fff84ca406a7a2c2f50bee07d483547bf8a520a243594645815618347ff85b7048d159634686d30a2e158485945638da614642f790b0857309e40f9868d0da6145c2e481a10f7e191423c873b0ea640d481787bb042a0a3416585650ac602ec15c82f51e8945ae7cf87a2a2d31fe47c6903ea2cf15a431451658bf20dec802512186fe44828b1c0ab02f945862ac902e8fa707cc2e687d2809707540254fe584f23f9484b47c98b7a1f228afccc50a82330a8aec7a70f7d456e3418532a2b3023471451579bbe442431641a7a1d6069a836c5f506f641b28aad11f0ecd2a5e54b8ad304f6454e20b914d8da6453289fc6d71f1a44fa8a8c5f71fe944be1f7912f2279453e2f485bf20f13f3e2b08fcf08521ac28a5c7672295453631c864512c240d48a5c7fb217118e62cb8638a29305f40bc80830159451e5698ae509aa2ac28a2c36b08b9450e3268464a28313a437b49d588d627523f6c1370fd90b5e16b85b8a27f19043e8513d8baa0fbc6aa513b87de0e041d4480589d62012888c085222142767218377213944e6301854aa26f13ac41950eb807200dc29c41a7834e43aa89ac12508c9110e20a8442a267065411251318a3217c41bf87c8a25f201c1e9512d86c611da7a4cf4905a1442e270910aa25719cc3688415221d19062cb86410595436e33f90daa25303bc43b510b87da442a893c6a30a95449618290e4a2470dec3e451218bf21f22398c0470092154a38fd11d108106e60dc87310e3d447e3498277084515062f3855d0d1e150288ec5dd0a69446e2ae868f0d6544662ed8534a22f17ac30c510f8a32443a06fc0df01f10cbe012832f21b5228633688a0a1fb19b487e427f8cda09fa88ac07d0279444e00d80f491431a4445047cd8f9a186a888c0eb02794276037858a8c7b170c0d08561213a14a431e88e0a21f1a6c4b0427f8a321a3c873419d84fe067274bc6030d4e1532211c66d084510ae2158e96833b07ec0ce50eb8e4643ac29944438d22110a286c36f0a1943ae1b88330a04f0fb46aa4f498c821f22720cdbb1c813a6634990268b9f02342e78212885710ac2178f489d2f3a5c2148e98a02b0dfc24c4d0d8bd64052684c1b721d533fe6898cff0ab234221d1c5611a190e761ce83a30b7142762de909ca21b1c343d1510b87023ffa884c0cb0129441e2ce85ab074944161b78334a20717b430c51018d4615320d3c1a7004d43fe33f856b1d0214cc29b83650642176c19850fd8d2211ac35a50fb80e6123a87cc0cd18f543de2ae8cfaa1eb021c03e83aaa1e712f42538bf4a1e30114021817ca1df03bc57850ed99c631342688cbca1d71a3c2f3855d0a821e8435950e98b86084a873c6d5082e1f424bdc66d12f51f3e34f8519067a01543e782ab0f161112872c4e1015605ea86dc53921b606aa870c68d0d2e316a7ffc60d1ffd4376100830505b1435603e8092a14f09ac2eb862c8eb706dc15682351fba1d6a839c6070486429c2a64faf8aaa18620d2c5c50ce214a20cec1a503390ffe1ff8fae8e8306dc3a090728a5f1b5c29750998bd216f40288561213142ee35086f49fdf)))) (q (q (ReplayFast.packedGroup 6 0x17ac1f086168c7b01442538cdf094e014433682e71e020ba456f8cd313ce0adc31e4ac585e2283255fc76705a12ace81a82d095630c0c72747a18f423bea4e7c69304f61b5c66e8cd9139e29924f5c6a9060645024e7c55d15c5262613d8bfc8fbb2bc457485170fba064a3f5c4db0fd524be0fa82ca8e43170468641fb83f60702265cf8d0f2a132a366c4a1125d0f8e1f183be8997408424c44098b96448a1bec5ab07590ab627390c283a319bc80f41938cd642fa070c3f32145035e07089a31f71014602884cb06fa0bcc204819309b2132406b903683270bcc13d869300a2452c3cf87590e9e3d1415b866f203e0a3c14682af055a1ad40e8846d03261c8426341a381560bfc12e860d2031064e0c981a288130144265869304f63d14277837d03e629ac73390350bde17d44009037099a13243668ca314ca102466c476b831a2ac226ccadd05ca279206bc7f91f1a3f6c26c80d68e670994396c2ff0849097e0fc860104be090a2c9d03510021dac380841909a61bc42c9849889b30b94559443387fa2d3206bc13715b901461be805101ae132c63b8433191e17a473381f305ca273a219c37d00a21a4c13d8f450996294c179914b0f3e0b9413289cf03e629ac73390350bde17d44008c89184640dc4d183f3188a130c640862f0b4619ac2aa8fb3229a1ac42198c5c89971a4c26540d786fa014434980d7158a132e334888a81af19bc06b41bb8aba1f6a0d1c7330e5a06ec7b281a286fb1a4c13d8f4500a20ba4173837d0cd619bc55e8995140a07cc73385e90bde2b048c38abe88130bfc845437d8d260bcc13d914d05ce0ba40288409132a2ae40f98a6b1cce40d42f48801158240dc264837d1575102617382e905e609ec349914b0f3e1d3c7a28051056e407c1468555033e132c7f982f30812272484d89ca881310240d08c7c8997067c2e981ef22b6262206bc69305e609ec8a6914b0f3e1d643a78051056e407c14786b5055e035c0868363086a132a1bec5d305ce0bcc4ca8ab914d6106481a8ab710020df462284d9049a0c6479489eb153d0df6555864115710146028827f896609fa0f7c5d30e0d01463368c3f05e61a4c13d805103de0df4172915313ca3374552c1f319cd0df6028866d05e61a4c13d91530cda30fc1be8adc83df01440f782e5094e1a4c3368c3f15662a941f9827b15c23d145324ab385e63f6c535813713c92a96253903510020bcc61d85f50de2130c0c689998a221d561fe831283df01443368c3f05e61a4c13d82c905da09ac5528fdb1fc604dc0f781f515ba299415b89db0c020bfc3a582430eaa2662552c7670e9e276c2c8c4a715b9014617482e70b220142320c5f509aa1bc2028c2f30c821d9c81a874f1002276c0288997894e2b62320c2f31fb629ac09b837d132d164617382e90ba61644622830f06323c042e982f30bfe0fcc28a856320ae455c7f8459185d20b9c2c885d305e619047ed8a6b1fc604dc0fa898b09ba063413282ff0e0e143c49084248c833c0433682f30d2609ec36b8767206a1d3c40089db0c820ff4552851712c2105c55785f50de2130c556c18d0a212a9656a918f1565190613d86d70c82258420b84bd1541190628b8ad509462a922c8c6411e021642320c66d05e61a4c13d86d71fb629ac3208137132e274c4ed84151fb1164633682f30d2609ec36b8767206a1d3c40089db0b222ab48c78ac8987f1a4c4454591882a258428b8591187e2aca6c0c5f5187f135c37849db8cda09ec4ed49eb83e630fc535478f8bee1e3a445c27b05e61634370888b13d5339e2f48e669983168c2d58628994f01ac03482c6987f1c0c2e74b4d8baa3ffa3c7c5f51485153e1fe862e8a67328c53289d50a2e14646688cd90ba21a1c2b4878f0a6617ec7cb88b91e3e153a571c51920f620ea570cfff0baa12f45f94ad387fa1442565c17702f20bfc35e4ab185fe439254bc069187d18e613f8638951307c412785ce834f174434381a694d307d4046824f05961c0c87449eb8b1a41e2445c7e90b2a3e7c7f14563870241aa13fc27f0ac60c0c44547af8cda1eba2b1c27f05f6158a4f4c607216d276e15b904493ab07d413d86930cda10544b08767059527063368fce934717ec8b34999836a0ab24c0c5e906a9239e3a7828c911f167484283ad06da103a13fc27f05be2602435c06904e51ebe15b90488ea300e401983ac8d6f124c230427f8c72260478084a7231609ec349875104fe1b5c33686ad10d6223c2448ccb1982329c64c90390a2e15843e8846b0b021ebc3ef8f5922be0a8c35b488f8ea2332c354914090d709fc66247518ac618e62538b408ac71a348c589810cda0bcc173837d152d10268b4805086fb0adc179827b0d1a1b5c8a58639223d09fe4c085d304fe1de415cc6470dc909fe4458981231619b415c89811e02462c179827b0d1a2604174875105ce19b413f837d0812223a1becae315a62b845518999082e17241be81f30ac509fe8c582f30d1a1ab44c082e90ea2174c173827f056e223c13286010e0e09f431690ad11ce0fec20b886b1982276c0d08f0a84ff09ec34686e705ce19b45718ad315622b8413f827d0f5e09948548a08931b07cc733488f856e09ec4478ce713d229a481f81b70ece1d64156488f856e09ec36b8517111e455481f488f93d63fbc4c64751a072) (q (ReplayFast.packedGroup 6 0x42821aec5b70b4a1d420ebc7f91f1a1fec3a787fd0e7611e42e481f304f219e40d0803f1fc608441468fcf052214ac1ae81d71be520be2f9882e8ebb17dc5d945938d2e164a2cac59513ea3eb41748d128b2b336c2ca8bb50eba12b4689475d8eba0b9c577475d8eba30340f98cdb026e09e416887690e763e2c78081a119f91d7666d813705ce3c6c7808aef191a199c3ae8cfc8b2b0b7c7d944cb89a610642c984cb05a61fe42ca86f09f67344c7d6c4ad19b5331e20c90148f9b17042f6824f0f9a173a63acc75198d1f1e34d87c69e173e7c4c44efb882a1a5c8a64dd58d2a1bc26e7d03f1f1e2b9a6cac4171f59029e1c480a707b11f2628b87c898eb129c63a463f8c7e12625eac51d0a36161a5d9cbd5176618dc8344bb39fea18cc5ea4b9785e61c2a5abc5bf0dc12ac634c90b8905f0bc44c481b7105e08d2516c07f011d1f960d08d948f8f17c47f347a18cf603bc148476d80fa009a321c6430c760bd43b68dd48f2305e4041817c8d0f1a0401b803505411a162f887908d033ecc18186470ea61a045168c810c721e84402869108d61a1c34284b1218216f43e3849b18751e863408a2d21463bec3408a2d21463c2c31c8b971f661a1c34286470f420b2413f8bb316461d4c55890bf16ae1f92210c38108412ece5cb84e51f651e8634287a105b62c123d0c2db172e3ecc3438681145a373c85186390f421a145588bb28f431a4c2ac87a12151430624d8cdc96af1a3c3498b56972f0b6c3408a2d21821a143408a2d05b62e5a860d0c104fe129459b50c1894a2e425cbcb97167942fe5ad827f176d373e85f8a2d1f661a0434286471b9e287413f82db145d2e5e13f8b96a17f42fc5168fb30d02191c6e78a1304fe0b6c51250bf894a28b651690a3097212b463050b7a05a368a516ca2d21473ecc83dc64719013ece7d9868520f6325c84dc4ad18d9423e26e90c0a1170dac1a645298a52082c30c507b8d0a3ecc673c4bf19cd41ae26e850ea0b309fc5a54b2584fe2c92824cf3d0a4a3c22819cb5d04fe2ee2817cbbf04fe2d8a7becf7d0f51408613f8b18a03f09fc5864fff963a01445bb4fef8b0640427e1cb8300a22caa7d9cfc30d023ecc25682db17023f6e0288b289f9f085405d82109f8712fc7d9cfb30d0a1a04599805105b62e327dccba300a22d227d9c4a70d021a145a4805105b62e8a7d3c05114252c9e0288b269f2f014458d4f0b88de18e258bc051162d27064e09176990f01445994a2d8d0a321a0c9c68d22ee41640c94a1b94360bcc51640e1831a038275dc1f522411f9e369827b0fce3f8a340cebb0d023c2c6344f5985ee2d1a785c4bf1e153d5e1798b469e173aec340868519c13aee3408685094e12b464946ef8bd21bba720c5571ec132061818e4091171a64445468799021a1c75d84ad18c53bee258863895ff0bdc57f4ebb897e320273ec2650849320634286871902129c6684e4f8612390627186f693831ff43fd84790f3e2702522c5eb0bda29123ecc1f30fb11c9e63e8c8d0ab2321227cc72709f1307e60f8c210ac23072681c55d0aae340a5cec07100de161436549c18d1a2702485c37512152e1e5ce8b869c4718247bd4db989d636e2266c4cd0d2e40726b9c3031ae53856181900e9bdf17f47bd4dc78d1a1ba25cec4a71739370613b867b0fa13606097807506d21cbe1b983d08477076c0cb823b0381002e38e872f001501de03b80989abf087c6af43ef87020fbc1d24d63811a38aa686c559036e388a473c8e70fdd16462ea859099633fcc0ec854c991f17248b04c778a3645b2197c5db065d2ba605b8d62820b016c0824ae78d2e3602568c5d52275276e33b8eba807f1724817402f805e00fa470c5c9205e068447049d58ab234024e7d149018a05f21dcc3b91cfa054470a47dd8216006c07180ad02f518f60f989fc8b2f1a9c89c438387fa0eac1d39085070606bc865459187fa18b2299c7970f3a258481a859705a110861f783ce84ff14cc13f86d704f61a4c31e84210b220adc3c2c4bd094e2a823a6c4bd1551164623584150cda1ab42c8427f8a6618f433686930d5a09ec36b8421082a11ac13f82b70b2343f43ef87d11b8237bc09890fb058d09fe25f85330b221084235841504fe14cc336869304f61b5c7808f1b0c8e373c3a682f1131244fc3b387850fbe443c4b088a10a2e155463b8ae68e9b129c5034421897e14cc31e874d1b8e3c0415b85330c7a19b434989cf0a2e1f742108c8e939f129c64d47dd84f61b5c8be474d894e2b2213fc27f13b611ac3a684bf139d1d364ed846b0e9a3c044ed846b082a14cc33680510d2609ec36b8ae90fba145c21989d51419276e299863d00a22b44336869304f61b5c25f89db0e9a32fc3a584211e021c3428b8cb0939f14cc028874d15e914ce25f827f1a1a138c31e82e71b8e1054686866d0dae1bcc79184a7139e299417885329b8f129c6514d0d80a20b9c673c4a719c9323e20a84170c7a1d345644c898c163dea4eac2f113a931de35386f32272130c7d34ae99e020b9c57445d98bb243aa61fc5690a692ff63818f8a969b01b47e14af181563e823f2c5bd0f8f15840c987c715c11d4e18187788c7b27ac02884a7097e339431e80510cda0b9c56f89db0e961d4c7cf87e51312407c533855503dd1d363368693056e276c3a686b495c3) (ReplayFast.packedGroup 6 0x363a53ac51b0a3e06ba506cdd301ba22a6149807101e9229e1b682928243130c32985a70a3a14840908c41005e1bec7eb81571482072458f81b71af9228e5e384ab18650ef61db83bd1bad221628f8dd30a360cda234c51b0a3a11a23f2c0db20011f7e8898fba8eeb12dc25c8bf28edb326425c8ca28107010c04147078a42147c019876c8a4f076c11e8d8a86c701ec04741a984961f9412341a583be3f3a0c0c5550d8900be0d48dc3030200bc151851d0a42069453c435b8c323fec5ab41a5805e0bbc0d483631bf6169c2d8851b0a3a2834121826515da16020c0c51b16aa060417489a90b921c1c1ad824d05ce0b7c6798a8f160e00fc0f9888483030d6c45288a90352198432587df043609c40d28a8f05420604329864b0d8a1b1c0958c8c83031c1c1ad87df0632229445485270c4a439c1bb81810a2a2d4a293c0e51b1906964518a1f06b62d8c3ef826b135207c4126851d16b2146c5aa81a90ca6192c0d087bb0e721dd40d28c8f0aaa149a451c35b04ca1f7e1ad81a915da33b2383c51d16b2146c5aa81a90ca6192c2aa85590a4f1b145b0435b805e0bbc28e852106b6072453a8a1e86b706a401782ef0ca6169c2d8859f0c96090c50686c50c5233b2017c51b0e0e2d540d486530c9600bc362855506b60ba417382df13522a3c87d8b0686b71c1c622802f0352194c32586c70d8a229445485a70b3e2d8c1ad862d0afe1f845a984b116690d6e28d8707005e194c32581a90d8a16bc2cf851f16ba0d6c59a81af09760e9458c435b8a3a2d642f3851b16aa17142aa83db218a368a017c51d0e0e2d6428d8b5516c2156463b8dcd06221c1c5b08c450b4e167c30890cb0c5a28347e781cb03ca1f7c28d8b550cd614745ac85591146229c0d48db71b86366c6d58d8f1be202f408c8cf316c617146d187f108f2149c1ad802f03423b82679c51b19e62d523efc51d0e0e2d64347851b16aa19ac2ac84671b361ac43ef86fd1b462d8c679c2e905ce26a40d08a8e99db14745ac851b16aa41a45b047078e0e31161878dcc95db194c28d851d0c96410c36247e58a3a14840ed81c48e0f1f9417f83630e0d020e01a85210a3e020c06e80268e0f169c2d88243141a372a1b1c1a90ca6167c32585550e0e1b141b147e58fca29c453f8ae5895a299a538c59f0c961b92506c51d0a4227ce0ef81c48fcb27cc1138a0d036e0bec3f24a0d8a3a148453c49f3941a14742908227039229c46d547e58a3a146c67d852105b60b7457689f303621f92506ca0d04f6147428d892f0ed240d481887f3107633ec57282e905ce146c28e8cfb13e643ec5764ae59b46344253cc1c91b55283628e8521044e07246d586530c9606a42aa86c5044e1474622827f141929c65c381b7146115268178c96835306a46fd8ae50a920c3418a81a9209629c453acdab19da3732538c51b0a3a29d453c855714e131166878b61036e29f22a4c5a70b620c542a449d5988a360a1b1cd050a3614742ca89d51a150d86679836306c23782679cde51bd931166be853d1b192b9628e852121c52b1625c84b3192d283628d851d1af6320a4f7c297025125c66fd8dd30a4a366a14dc139027640020d4c51d22421b0428d829b1eee0dd40d483170a2921565628a9c8537215414d90e49263322c0db8b3490ab44842be81a90d82147429081eb038a169c2cf862d188a422c4f78a0d0a3a0114454897110aa0cb40db89311b4e356421d8da4941b448416089ef0afa06a42d3859f0c5a101428e852103d607147e98fab114a25bc428891b036e44a46a249ef8b4e147429081eb038a16c42a4c30d048506a618685a7035216c428e852103d6071418a82428537146c28e83750a9106a689086c10a3a14840f581c50a360c3416082c5053627bc50683751eee2b940d48cf31b9906a628d8a7110a206a46cd4cf38a3614741ba8f770c4a33b61148db695cb147429081eb038a36aa4f7c51b0a3a33cc6768a6d16a62b940db8da11b260bc40d08bab05ba27ba506d1210d820c5c0c041a9941a21540d090d703522642890c51d0a3616040f58fcf21c9447e39e8214a1f700fc8b5903ea1ef23047dd50ef86ee439a874c1eb1f9d439e0f48bd4a1cb169c2cf83150c59412e2d3859f20950a6614c8d529efb3df435950d386ee2f52865c5a70b3e18a2861c39f066535ee64585591929114e2298d7a9893179c2f58c48a183366c6db820d1a6942fe036806b0b09422e28e851f2115341628e8d04a1730dbc1494d059a0a15842ab8d0e9a0b146c28e90f71a09086e28d8521043607840d650a38b5e146c2cf851f06da42861d58336a0d3156463b50438d8e0ddc77e477381c61dca812cb4d06e6103a63ccc7918e940568778c909fcf07c48974fcf86ea2f527d9c47d20853eb657a80ef192d385e6488c950ac2320a63cc63918f1383e7078ecd0292385a707c143029e383a7b6cea11d2a08b471e4f179e2e39fc0a78e089e2f053478b4ceb86e633aa7b4c63918e93c5e0a88e169be707c42ab912e9b8f03bc0d08e889a273cfc78b820d1c6533f601a8033006e3a2470f814b1dc5336e31c890289ff13fc27e8f6c991b15f42bf8074981b0ef47b44bb58bfe0124021838120492ece7198ed9028a3aaa577c5f51b8d23ce2b6912691e323cc478802693eb09dc15b84228ea30fb41d3452b8bc6))) (q (q (ReplayFast.packedGroup 6 0xc02237c55521f511a64638035001e003409b813d1ce910ee48d912904ce258c43b867b12860f9c16f88c687cf04dc22a43b58cfe3f12180c3b512360f9c41281f910ee03bc01a8033006e00e412e8ea7044a17742f1830112c50f9e1da891b0496082443b80ef00c6018401a8033002200dc01c806500ce371c7049047011a436c2ed88dc876b246c17383b486c70ca40468e24869f0eb41d38381081d0c0619488dc8497092c1808362861702ac6a58e6a8603092c031801300ce0c044888c890926240c790830b1e4623ec81c84eb08da24341a7847711bd0c0618083e7191231d21f3c301191218e2180c0630026019c2778493087611a41f3843106960c0413f887d08de3e7444a446f88de11da180c067002610c41a5846f115a0c0481c88bb08ef0cf47b543e787ce3c8445843e784fe0f9a234c4eb1e4510ee24d893c87cf3c8444143d7913e09fc46143d3916e099c46143bd9126099c44f424b84960ef2183c5c50b9a206a125ce8b201601943058307040200440b5824b207207121e5c89f10ea0adc4bb43bd877a246a1e4c4a712850ef616f83b5897e25fa1b1c8a5123625e413f88c686c3145c80287350f750d5e47f84c912050d461a684648687217426a8864867f23dc26a893e865b21dc43384c910c90a6601b80390bb60a6214fc87f007d0a6687585350cfe1622141c3dd1c81099e34185d8827304e414190dc8373415c340889c82e328b42c840bf88ce02be1ed850a814b167c32586e50e11023e03c8325053101ee329865f00f61182041c5af0b3e0eb203dc3670659014e02980af00f202e405980bf00f61afc68c80b70a4e34c4692808f1a520c7c29e80a51a3a020c68f80d902e20cfc1eb83ca82e3023c6948079064a16bc21f843b1a5e34b41e4850306e61e4a041c079011e34a418f808302d6346c697843f1246131a052c0b900f602fc35f80b71a6202cc68c85271a4a023c694853d02e2010c3b980a482e301e428d851d006e25542928d22814b06e401a83bd00f602e405f80b31a32149c69286bf016e34c40478d290a7a01e410d8d230a4a0c3c32985a70b62198428d851d1a4e0b645c38171014a1bec4758a6e837302e403d8d1f027e346a03dc0b300f634ea047c3c50a3a147c677407b80f6023c05f40b786ea02da090c1b901fd02fe05e8db680f3374c85c8dd3114e374c28d851f0b3e01e42d790a080f301e46e9812104ce02fc05e835706c636c2133cdd304ce0a4c036805f0a360a041da812100f200e4072829f028605346a0429f876e1c5c32f8361053e194c28d851d0e0e31ec230835105d20f4c1a184bf195e32d4495855b0ab211da1e9c3b7029a151a1dbc14d1a990d0e329864b06861b0c62d4267876e41d41db80fb052e099a1dec0450fc9099e1da8dd30242169c2cf8267077a18aa133c0790286194c1da864b0d92374c0908d751ada099c2ca86151ace0ef6047801b11510ede4428dd2876b29d46e943658cf242c21afc1191b7d0d5e05f8770866731c42ac8c6e84cf35bc6ba86af1ad103c62568be280f301e46c78dd301e242e4133850b02c234ea133ca751a7605842cf85a70c4e24dc6fd83b7022711a463a40f1914e374a05bc51b0a3a189477e40799ba603c403c8d6506ae04846c280b72172361c27d835f04ce0e2c0898d83076a3112089c0b70a3a39241d8811284cf04846c280970b4e16bc28d851f066601b41b2809507a6360c174826686af35940a48d2080f3374c03c90a30525099e1da871482c712843b64079812e374c2d385af0a3a048403c8e4917ae139c1ea40799ba603c4506812100f2375c6b583bd016e0e2c85c8dd906be13ec089c3e704ce1dfa03cc0f1092a374c2d781210b4e025c1e98a0d0b3e192c03c85050dca21cc61984ad1885026e7ca84c680f3197c2d781210b4e025c1e98a0d0ca61e0c1c58a79016e0d5c0af846102c613bc1f387810efe1c7447c8079013635bc6ab80070225058e0b186530b4e1bd4276488580e20a4a439c4b9094230ea3c1c0c9012a0ba438ac715179e12b45e247158956130461d44959ba6048450688a3217230a424a838b1109125632f865308b616bc2d3809707a612546eb8dd915da3e0c57444958e2a378421b8495184d1c5605b80790e2a1e0c27988729853197c329845b0b5e169c04b83d31ade35ac6b6843709e6142c6144c459aa201e2451cd711bb604846f18357016e16bc2d3809707a6283485c8deb09f62bb438a878307ce0e2c4514aed816e418a451cde31bd613ec28588a2941b04845068de694f304846f34a0d8a3a0ec472483b51bb914362d3851b0b3e14742c090e70c590ef628d851f066d048628d851f06da430a078c0971ba6169c2d7851d141a29e4090850d00fa02441ea8e49077a194c28687070cbe14746e985a70b5e025c03e809107aa39242328c7f05d22bb428e8dd31c9242e40784aed8b4e16bc04b83d5184e12b461748eb85ea00ba286cd5302a234d21dec3bd1bc60ed46ed43b79bce37dc27b8df081e303c41db84370872356a1dbcdd9087e3572090ca79141a025c6e985a70b5e36246a18aed07aa36141db851d1c92350c5768d851b1205442798d21024214341494707808a1c1a090c6530cbe048447584650e0f038c3834aed8a36147c1b68333073e2bb2620cd4315db05446904a7982b2) (ReplayFast.packedGroup 6 0x7441e988c30a2e19dc17482e7102221640d088790d3209dc07782910e961c3420b88b283a3074444f81d105d2203c0e882e701fa0ef442b867701de0f9c44341d18846092c17983d700960c2c535903510020fcc11e826712b20744806895487e7092c535876908f21d9c13d82f30d3203f402586d30a2e19dc4b08415082e10b44b9892d0d4a08e42ea88d90652276c1f985550d023ea221cc4bd11a910b6173893b10ca11bc0f7430b8846092c17983d70616207a211c24b0bd20bcc1eb842305ce26344114423849617a417983d70846263441182671035108e025824b084610b421c8d2b104510e6552824a885b17a44c688128847092c2f482f301fa0ca41f9842d0f46108c4c6880c885b03f433b851704f6092c34c86d31f3e1c345358417102d108e02580fd065200d401c8f8513b615542ab80ef103a3a74351830d1dfd0fce411887514d645ac7c243d781fa012c01a8033006e00e40fc82e904ba0a344af82e5044a21d407785e311b20ca417f8e9c876b00dc01c85db0a710d5e077886e867f17a430c430b8096224441182b18ba63b3a156c035006603bc0468e08851b00dc01c83b484ab06d4324423d8072257c298897281fb03f4025824b00c6018401b803900ca019c440890904ce14c433f90ff122a243c29b85391f6a16fc2f485550b3a16942ee8815047a217c6d686750fe226043d382ef205508f612582db131a22ba07ec0fd110208f46d18914847b012c69588cb0496012c76785d3121e17a42f08815006a00cc01b808d1c3e38240d081470fb21afa0e8c56d03dd03f612587e90b0603f4440869906ae40dc374901d115e17d4487850b11bd03f607e82b503a2130c3f485830496220434c823d1fea0bcc45782dd031a0b6c40a885f034233f211ec04b049617942f485f50bde243c46f890d0c9215b41f986270c5e168c11e83d483a31fa42c1824b11021a6437686e905de17a473e890e81fb1fa42c1824b110203f440a8891121e2e5c16e88ae81fb03f433c867103a2245207ec24b0fd23e7c07e885f14d60b6c45741d185ce217a07ec7ef0e9e068413b828c8097092c19f83d70cd21764025855b1102014445782db10be36b40d082b704ee239a025c24b067e0f5c334868d0da6018c01c80650a761fbc3cf804b058e03f4484889310d20adc12a86b481fb012c19f85d904121b7c07e82c905d903f6025853b0fd2160c3f7879f0eb20c2c125833f07ae19a401b803903a214dc29a86470c9a16742e885db01fa0ab442d84a310c90ab629d87ef0f3e092c19f83d70cd21a3415886b5056e0ab2158c33f00ca018c02582c70a761fbc12583d70cd21a34369803904aa0ab625d887a84ab1d3c15b827708460a3c2168dbc81fb1a34440890d10be243c2a682b704ee45dc0da86b509860ac423380fd0872117c47d41d1809614ec3f7879f04960cfc1eb86690d1a1554358825508d622040e8885e84ab14ec3f7879f067e0f5c334824b0d1a155435884670d661fa42c187f10f4e0c2c2ec85cd00220ab415b8879112a220c10082f90c0e15a4355825511310ab629d87ef0f3e0cfc1eb866904961a342aa86b108ce012c3f485830fe21e9c18585d90b9a0044436885910c6181c2b4820105f21aac43782558bd218648bb9073049a130c48b82471faa11740b290dc809714ec3f7879f0fe21e9c19f85d90b9a092c1eb86690d1a00dc01c806500ce0a1c34082db0c161c8c29b85d10bb615542c486b30d620ad423386870cc6012c45788bd115611ac2f4861711620f7415688ac8097047401480511102200c44c84710bd2186412a804a8c172424449827f116d0c2e19f85d90b9a0f5c334873f061614ee19f83d70cd217641d9c5cd0dc10c2e12583d7201a0bbc030806500c6019c29d8fb50d1a1b4c3f7830b0aba182c4ac890911261804132827f0486080445b430b8fde1e7c3f887a72062092c19f83d7201a0bbc81485ef0bb21734334868d0d6609143eb830b056a0a8c26783b319b6185c73e88988c17146401b80390aaa157429a85370ba21a0444c890f13ea21ba185c7ef0f3e1fc4818824b067e0f5c80682ef2052130c030806500c6019c29d8fb50cd21a3435982450fae0cec151830b10f917661eb824b0ab6205416e88af00a222022adc4bf067d149e2df90cc87af24f419f84a512210cfe2ad833f05d220542538816867f182c4bb852710ea176446c8915049600cc01c83d711861b74100866d0ff61b3c37d8ad1067d1bee0328067113e092c4b987a512be0a642ed8fcd067d19b630589770a4e21d43368277113d19b6305891512ee149c43a874f0cda0f2c82243d785920f5a367c033007245dc577897315a223da364c6990fcd1afe42f82e1115d182e133860b0c57242425389348c1718ac16f82e70c16092c0d086be8c570b7c173860b049618ac35fc85900a2215a315c2df0c1600d401b862b1b8e22ba315c2df0c56003c006803711fe04f409b8ed08c5709e433585c901de129c85885550ac207bc49d460b922219dc173887105be22fc07783e7127917662ad84bd12222204125805105be22ba2adc91512ee0f5c16d83cb00ca018c1638875006a03bc74d45278a4e092a2a3c8690ac221ba293c89f00a21b3a285c2651c4114162678aee892b15744aa44778cd20a2c7be43018a2e27b2125c24b1f62)) (q (ReplayFast.packedGroup 6 0x3d8479787a306ae0f5c1c6822f128910b62b0855912cd0cb603280670b160ca403180350072123c211856106ae0cb4493442386521ec21ccc9eb0732129c48e439980ce018c247806504ce0e642c5846b084641ec78d4423806a23540e885611d590e6669b84a7119d0e4647f8063006a00e403387eb10ca123c48e80ef065b11ac7514327809600440098067215e0c2e30186a704ab1bcc26d834b1f31094601a80331c4e0544749424b85ea07d43f64235847a0b9c11a423d83422ff481f4235897a217a0fec2f50f95074612588ca805300a41748029061617dc0e882df0731074618581d103fa09441298029046a068411e425390de093c406425183a20184025806504e600d40198e9502a238a211ac061009601941398267006a00cc01b8959103621a41278f091d2a38a41458f37062e052c77341fd85ce00a6185832d00520b6c46181f5084500a61968875065a01840e8804b00ca00a4139830b113e1a641b081fc805308d401480371e1108d6014832d03a225cc18585f7049e208c16e88c305ea07d413c83610dd618cc3a58255052100a619681d112e6202418585f7006a00a401c823504a2093c129882305ba0b94461887505ea07d42168e6704f20d8437589770c661d2c146895f122a03bc8228ea71d420c9c188875f1cfd0de60a28ed2846b0c2c2fb832d046a21d416d889f11860d0e0fa8e66846b0cb41858379104608d40fa81fc846b0cb40e8897306860de4411828d12be16f401a8039072208d43e1833f0a4a3a9c14583151e950e4619681d112e60d0c1bc8823051a257c2de830b0bee00dc01c904905ba186446187c305ea1baa1bcc343065a07444b9830b0bee1b4c0258061006600e4032820903e2170c0d0827312be3cf47148db50cfe0f4c1da87c511b20e447bf4343865a0c2c01a897706863a54238882303e2108c43a828b1e6e0de448a442388460c2a238c32d12ee10b40fe4343865a07444b9830b08e2257c1a1909888e301840e8804b00ca09cc1968973061600dc01c85dd1f4a14e429a88750cce1554848889e87a700dc01c90eb0a6e16ec7d74235865a08d4185425581de245211acfef113d07f616e88c283a30cb401a803303fa08d40e8847110ea0954106891501de38221a1c2f7113d095601a8033006e3a240a88e1e83a308d40fe830b065a00d401982e7047a083470482df03a2068414583d31c560bd41868e2c83a30c2c2fb81d110b108f616f8033006e387c01a8e89001e00340a2813d1da108d618581fd03e2184419684a9046a095411e895f0a160d0c4b54379806a03bc18a8e9486c309e47a24343865a25dc34688750bee227c1e582f704ee1d6a12ac32d046a12a443a81fd006e0684784831919f908d618585f703fa07c42548267065a0b7c1a1886907a60bd481f82790ed23d147ee868d0d2a08d44ad825512a90d0e369830b0bee07f40f884a905be00cc01b80390b920d0c29d837903420d8470f83911e250de618581f10bee216425d85ce8687012c008800d03fa0824369830b0bee07c425485d305be081c36c803300722b441bc885910ca0d0c7cd43798b9200cc01b803903420d847848d9b06f2188c1d4453b861607c42fb885b11561eec25dc2f50dd61cd2254c2e708e30c2c0fe81f1084717dc19682db113e399c46141fd865a108c41185d703fa08e44bb41fd865a00cc01b842d03fa230a216c68d06160cb47a2827905ca21d2211c2e90846174c18585f7101a0b7c40882f503ea09e43e58f450ed21a3434a8fdd104232a440e4423861617dc17582e1073320440fa8e67101d0c2e196804b109a0b9c02588390096209c025832d109a0c2c174880a8617012c196884d04ce0c2c4204355806e00e488c432d809622241cc832d0b7e0d541c9887886ab0d64211832d0bd20bdc1aa44238cce19cc33883b512110fa617b853a87330b6c02584bf1072217c33a832d16ae1fa42c190110f790d661f484bb06b10e4e17a856c871f12a449d41a78b96145c0d081a71f0a0e3c1cc911f0b35069e2e587a30f56401439e83930429015e02b800f001a004c0d3432d898212fc196855b0bca232c2118d370bc1108e2118d3708e20bd421688b488e3012c2b4442d806600dc0fe44238846012c01b803908e2171441c89090a6a10b42aa890d201a1ff4818883b110111c62388d3710ce127c43244718cea176439f84708bb31b7c34685d88cc717ec47945e5897e243a2ecc423047224422adc32d006e00e42ad84230e4617622f0c817093e20622ecc04b05b60b941f983071016210c2b6c1f50eb9156e19682e5103d0cb625f855b065915a625c883e8ab71a04025883911960ed4484867105b61f4c457432d8b9a12fc02587bd0d320cb4423886f05ee17dc29dc67520f10cb636f832d04721754465432d80960cb46d687e90b06404441c432d8b9a1b9c025882710e2216c2fb8d37065a2532285c5d1085911c60258033007245447fa88350bea2b4441b446f806e00e42e88535085a155441d8968885b00dc01c8c3e884717542eb881287e70b9416d881087af03bc436424b81de216a0e8c98d10ad03f633f83b48097012c25f80fc8097074416e824b10460b6c43a804b12be03f4185c035006e371a025c24b009619fc1da88d903a20b7441182db10ea0ab407e424b85be074607e824b0da6) (ReplayFast.packedGroup 6 0x25a42ab895a802703f40098354815b234c2ab88d0801b03f4006806100960cb40568e5b00220194025835501fa40e40e1800d00c20cb40568253006a00dc7288e4d1c7608a41458e55062a395a07ec30306a9003e0d380fd001e226207ec1a7050603f44ac83550aaa0ab4216859504622354009c033007242ec2ce837c801f012c0d3884706aa0a0c2aa82ad12ce06dc34e81d112e603f44ac85c50da20044006800f065a004c478825305de0bf445e81f50dfe1f2a141c1a701fa0044006800f065a004c478835500ca019c141830b069a16144b3829913d6249a14cc03500660cf471881511d510a0e0d3832d00c2019c207833a81fb08c40d388d506aa019403380fd053240e417e8282867700e40198231034e0e9c46a428d806e00e40328067051a17742c48534846307441968231098223da118c06100ce069c196838b0816012c019803700ca08c442383dd067609cc689880a8677012c0d38231108e0f742f581d1109a172c1bd806100ce0cb41c5840b06aa094c008803700ca0d742618391071e1fc43bd87a7077e185c19d8555071a165c0e188450a7a3c0a1c8c0391ec50e3e2e59096871b012c01b80390aaa149438f435d8096069c118884707ba0184033832d0716102c1aa80130de60d341ae8c0d1edd0d76025800d00c20cb40568e64846308c40d381d1071e25ca118c06100ce069c196838b08160d54006804b015a00dc1ee835d1b2e3664725823106063c32118c5c1045a08c439091650f850d7601a8eab04a60a2c7a68033062e38cc0a58ef086af16dc1d44355805207441ab432d8052012c196885106aa231c0fa81d112fe094c13c81a712ea16fc1ae909686ab00a40d3832d12ea094c1ca839112a60e340e8802912fe16fc02588510bda36b484487f112c61e9c30d861907ca15541aa88dc872b00a40258851049e0e321c8c029065a00cc01c83910ea223721c8c1a7065a00a402580610066019416e827322b220921c6c2dd10490d8e2df82f120ed0cb61818609218e2014350832d09720b8a196c1a703a225cc025884d04a60c0c275900f1066227c4bb83cb12d619bc684425384a60cb40148c8110ed0cb60d3886f0096209c01488770022019403386a70d42070c43688710b1232ac42b43298d423202185c04b0022004c033830a834f0cb40e882390bae17542ce80390a620ca4014804b00c60184008806500ce070432482ed217a21444bf8825208e23740d3896e865b0744014832d06af1d0c4bf432d86520cb40328063058e0bf469c8def05c60d5c0338063091e244444090c911f50d5e0338063091e019416381d1006a00e421584b107950cb6196832903a20d5c13b83910cde0d8c1c689148723012c42488bf12b62624602846e871b19d413b82b70d260d8c02580370072242445788390ba2142c29a82f1121a15547fe43638d2607443fa804b006e00e413f860b106222cc2e8850b0a6a2e1c20b855515c50d5e3de83bc865b074419681d105da00cc01b85d704d60d5c112435d8fd23e7c3b182d086af0744014897f09820d7446e434f8052012c42885550ab23a5c422432d85da17f4291804b00c200cc0088013006e00e403280670bae429c1358427044a161c2db86a71f321bcc1e1834b0fd61e4a194c06500c600a443b832d058e21c442b804b00220704413800f06520d3c42c82fd207234e4436810b036e0d5c43485d121d50d5e03280670a4615642c38ebd0eca0a94795434f84fe217a196c0291ae621da0d3c6d103e217cc0d343298c8e00a43a9887683a30b9c0e842e399b6252a156c04b002201940e08e96850722f42ca889904fe243a133c42d092908d633c901683a308d40e88303046a0956350867d0dea167437242518ac23f9a117c04b03ea07cc40541d185d208d412886470dc609543a9822f00c200cc01c8067069e074212ac22f04a7219c259885e84a3099c025806100ca019c37290b50bbe162c13981d1104e21c4129854704a107460308067045e104403282670b16074421c890e83a30a0c0e88561122212f446b41d1806a00cc01b803904aa3c447438e1d1e2a0e540e8428384ce242446882ad103509560d088150846204a11ac02905ce0ba421d8824845f08bc158832d045e34ac133802900c2004c0328067046a246c465890f0d423c3c12a88df081624341a6858507ba155c7d98f67067a23ea11ac32d045e34ac014804b00c20194141885111ba25d4171882504e6093c11a42e380520a0c4a182eb05c644a42344283845e34ac02586a11e1e0ca41418835094620f2194c8c90946238a141c06504ce019c11786a104aa16140308d2b1e1e102c19680390bf20d5c467893b12720ca414142559e1e012c008801300ce180c12a4357882e08bc350832d1a5619f4133806500ce16143618fb308ce0d5c26184a311aa23343c488d286af1a8477f830d201d0cb6133822f121234ac46884a3126908be11782670c5508be025822f107a129c41c422f845e24f42538910846b00cc01c8362845f08bc11a82e7121e0ba442f85611fce205211ac22f1a6e232c16f82e9115e205444081f505e208d2117c22f00520f22117c2e704ce0e64194822f09460e42117c3290b8e0e2c0258061006a00cc006801100720194033858b065a139426d80ad08161bcc0e1842d13b63a946e88e2f1cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc2b242a18dae3d2214cc5d507050a4e2d5888e851b17542b142838bce1d0213ac2931f9509ce2f583e284cf1b4420442538cf2238211dc67b208908e633c8454808319bc74c403180620102119c233093e2462119c90109622502118c67d00b60124022805f0c8e193435b422f89f63bba067c6810541003e2ea86630c9214740678c31219e003c11d83230c4508462b88c2a841b00347d54203801a242a0e8c02b01621c12035c06d00d616220e1c6910bd60cf42ae853f0b660efa0dcc0ab0c1a0c147c040a7801a183435583490aa62bc405381bf070e106c0848464834f1a3434a8cd6830319a43398c6881fb00b40158e02815b04ac0dc40a989ae064a044c2bd0ec2040a033c5c303e2093c108402f9906068433c85c904f207cc017803f21621e8c032c7ab1f3e1cf41688145042900be0178c830b92325c84b81f304f2068433c85c90fe21fbc3f4873b0e9e3e7c10a8291028a0b42017c55503e609e464181a10cf20a1c104802f0db2019470b8d7b0ba617ec314824d04de1eec0d987390e6a1d3c7cf8a2d05220b440a28e1e80cb1b642aa81f304f21b5c64181a10b9219f459a806500ce1a2c35286a318be322c2ab8c9103de29544c482f1126217cc3b48767065640c4180843d0a85019e13c86d70cf2145c01787f70d8619947cf841313121c3452a869d0d3e322c62f8607088e152a032cb3504f2320c0d085c90cae01943fb8f0b14a901961648c83034217245c781f300ca325c03390350fe6425a033cb8f03e609d41688c97034219e42e48dad0fe21fbc39d874f182901962aa8c830cae09d432781ef1c2e1fdc6368f9f026e0b42030c01f004604f202bc0c720f9012e10180a9011100de33e85550aae1b0c019c6a3170d00a62e885771b51004e1528718802310bc2148e84801f17542fd83fb0ade189a006c02900ae03f400680ad118d003600680fd04ea1a1c18a830d00ca012c00881c100c2004c2918057006600dc03390390b0e003c13d8831117e0fcc5c38559036e3434782820d1e39003e3de800e81fb060407e82b50026003c0148da30fde1fa43cf8f9f034e070c7b281d1045e0c9c452422f8302004c0078da30fd23e7c0e187ef0f3e03f415a8065009600440e0867113121a4c1a786b283a3012c42289891129070e030804b1092262444d41a780c2003c02582e3096222044c4883881fb03f40c0c057001e12fc45740fd801a0b940078013045e03f400686870cae019402580110382018400780130ce2148c014806705de0604428882b10921de4423858b1d2e368c88d8844830300343438657001e23b41788c81111903f685b82ca80c742dc4c44061801e00a43a1800d05820fdc32b80610c22004c29186810096018c008806500ce402436285851cc60c9c379844b09150186032804b002200340e0800f0d0200a416083f70cae1b14030864912ea0c9c25c894880c3004c291806500ce16140e882390baa0d640074039860640e2009c0570026003445b8681076a37a40074013801a0b940e1800d006e00e40d380610e46206c44989890ed240d43d387f301fa256c00989590bda093c0c040fd8f52003a030c1c3001e0034340806110360ed4407881301fa20844c4902d1d1d03f6006880f04f600dc01c86810a6e155402b800f0da2012c2b583ba80c3069c0e181f5001a01841fb827501fa17b412781810f8a3e3439b82d10292084a0c0c00d07ee195c16086810302186207ec00f038608cc178898922fe40d43f986e101fa2422030c00f0386012c0088065038208c43e2806104660bc44c490350fe61b8433480fd12b508ce44985d11131018600686810052018c030806500ce18442f6824f0c320f4c2aa904712b63a5c1334231801e3e3437e89890dc219a444d41c3801a1a0402580370072210439185371f4a16742dd85d1101608bc0258847105609ec2aa802910a2019403381c30fe21fa43d38f9f05960bbc7bd90bb107e16245709137106d070e007804b20be20e20d3c00f001a00dc01c85bb0e460c1a07ec0370072003434085370aaa1c8c2e8800f0c6e19a449785950ed215ac81888991076259a056c27b1149015e16d800c801f003416d81d1001e2364025884d118607d444f89890ed21cec05688230b9e0744056882300962134461889f13121da4818800f005225fc006824f12e6015c4af80fd0d4e1a844b590a912ed03f60e8802912fe012c42680ad1046093c3a98972815b0b94006403583e2173c38189888027074411c400f83a2003434083b5001e25cc2ea82db118608e444f897704fe2452007c1d100962134006800f049e0b94411400f83a2257c308806500ce003c2c581d1009621342f6802912fe0034008806505b6230c0e0889f03ea0bc474b874112d5003e308800d00960184032800f05ca09ca007c1d1005225fc4af861100ca019c00785850c060c0c85d400f83a2227c032804b00220704426802912fe3a5c4b58557036e3c72006c23106aa094c0e8804b006a00dc00780fd2072069c0e180ad001a213441a88450b7e004c424868f1d6611dc78c41c3806e00e429b90950a6900360d3801100ca012c1aa80fd2072070c119800c834f0d5407e9039034e004401c806500ce16142c4828d2176167486d42339ebe08cc79a40ad86aa03f481c800f0462069c13380ad0026) (q (ReplayFast.packedGroup 6 0x6442a386a505ce0b7c15882e90cfa15bc186831713de3c042ac853505a30b444e38abb1656162463742d187163e4c2c583e50ac60e5c26d82f3150a023416881a10aa604fc77143978bd20e5c2c245638ac610aa2c5c9cb15822cc463e858985e608f2017cf01005d161685587c30b061bac5cb81f3133d15de4e38abb18e6292c2b8c27914d115be3528eff0aaa128c2a382e705d219f42b78cf1138e2aec2c7806584f201922b7c4b70321128e0c8854705be15a4251456d9e022e6a251c4b7170506460c88d2b0ad227ac23884a317fd15a623e908e8acb0bd43b740c3a1b205fc0bc80c300e9066e0cd82070037006c14242d184f207cc1688f9f0952158e5528b2c8323151c17382df152627ac0c8453b8a762a9a0c8c54705ce0ac4174819115822b1c2adcaa51509156617382e9036642b41618efe8a8f12cc2a345539c12377c75545478d4a19f42a3847d0d8e0c5c83545479a56129c8c04543808e077c03a453f815607fa29ecfd90f4114ee55485e9131a2a0a29cc6a31dfd14de2f485f7131d037e06f812901f61a8c5ce453585be00ba298c42b17362d0c5528ccc8a4b278466690fb173d105e20c84171385142e1fa83f100e900d65338cdf17ea279c5a5824f006913968468f6e89b7267c17989ac846b08d444b8f8489972bfc51444bb83f62a0221ccbb9153a2ec44da8439006f00dc129449f9da63b6430a8ede83af20a450f89ff142e286450881d7099900be56389d1005e2e3a24bc2df17711256352849480ef399403b8e32892b451436143b5930a0bdc4cd43a987520ed223bc47717562d4c1788a6c88ef11dc51382f715f911de17a82f3142911c6238819f05e62c3c2508b0c80cb07cc0d087f7007e0194182447185be2dac2508b688067170c0d087f7084e00ca237c2e908de0ba4141c99d05e60bc4238419f85d2067c3fc8f8d050640fc13c82cd026e26da141c28304ee0b7c57b428385d20a0c237c2df13550a0e0cf828308de1ff423c82df170e109c7808b6c88df0ac424a42839e020a0c16f8b6c85071a8c0cf85830cfa12a20cfc46f033e11dc16f8283092e36e45b9449785d20a1c302849f0d4619f413c903f1f3e12a46dc8c06850711dc237828304f2125a141c2df05622dcc5b78b871f62288412781f11e022bdc1418b6c892f11dc23782b10cfa40fc7cf84971816302435085c31ea63c04600449788ee067c15884971b72303a24bc46f08ee067c6dc84970963155c87d44979e02301a23bc19f08de0ac4174847704f240fc7cf849717f6170c258900d17f112c6143867d0d4618147a9849f17ed125e81f8f9f04f20a1c15882e90cfa125c5f784c907ba3e1c3518605093e300c254c5c91ea5127e351849e892f17a44c684a888ef11dc15884970d3212a658a8b0d09921bba24bc2b11fee125616f8b6e88ef0b7c5b5419f88de067c5e38477161e1a643208be888ef0ac45fd85c30cfa0b7c5ff8b6b0d4209e481f8f9f1ea63c045fb419f8562101c237867d08ee09e40f9903f0ed23e7c39d8495179a170c24b8bd11f621a845198f53049e019c5e4819f1fe615ac5e5882f1611125e1588bcd0bd22634584449588de0ac42038477092a0ac424b84a117dd125e24b84a389422fd224bc3e10bd63ec424b84a1146d127e2b58cb0892f170c81f87690f4e3fb223bc2b108ee125c16f8b6f16e60f841818f54892f0ac424ac5f5099e1bbc3788699162911de16f8b6488df0ba423789b888e326ec7d8898688df0ba425089b688d3008c012828488ab230446d813c889707cc81f8fe3150d10f657b8277152110ee549827715f110e65838277153910be2aa8304865704dc1958abe876b26a4178899087530bd41798982863712744f3419185ce26520c7c191031e0c6c1da84850a120ea218dc191031e0e3c1da8403063510b62028403041a1b2c312831c885710ac4ee42cf83ea0bd4167442b894e2722213c557007d108e15b86930d69106e0e081dd03be1b12205c67b04f23bea204c1e503d6033a1ffc27906010fde2f785e914e507ee42a82f305ee2802090c1f903f5002e23580a880131e643ce90350541001e0e6800b0e220264003800902410fce17a904c87cf1a8c2b5867f0d890b4e13d813705a50f8e16f82e715310f762f78dd487af17fc2e9862687a71b642fd85d30b710f2e0c4818500e90f2612791028317019c7f78734830f061c0c58074877706342708f790776144a1e1c18d09c2143a1dec24d0e590eee1f8820c85531e1c20a912b055211121aac2f706a90a4614882159a9e085207fc111054a03fc3b08fc6801b0034675429b801a0a6a1dac00d19190ea60068630873300346c04395801a0ffa1c8c00d109d0e3e00690d681cb00340724345801a0d121c6c00d20b50e26006841a84c3003413040ed801a03b21c3c00d092d0e0e006896486fb00343f0437b801a41021b2c00d070d0d760068fc886b300347df4027801a009a03ac00d00e90d560db833a869f286c17b82f516050cee3e3900315cd0cb628b867904ee1f4207fc11101fd0ab62e482ac86571b546ca43278cf20f9a11ec1f304790c8e34b84ca861718e47e143078daa3aea182c5c906c9029e27380a6853f07cc14f42fd89421dd2171c5f70c85012e1c4804a85971a8472742c98bd2291203bc0b100ed0af63408688855b) (ReplayFast.packedGroup 6 0xb9c16f82b105d23f7c04f849717120f8c5c989b10da61a64077867b082a028c5c385190e1a1d2c3d081a11e022eb2051c6a307ce3bfc2178bac813f0b9c158809f132e2b0204fc2df05ce0ac47ef801103220ba405180c313ae32e404f82f30ece40d43a788010f42068465683e7201a32ca061c2e90562064400882df05ce3f7c05180c313ee40540f980c71a161a8c1f38eff085e3402063c69f0a320cac66f40c38d3e0ba4158819100220b7c1738fdf0146105433d82f3227e1fe406180c70a320f7436484d303e62782063c4a719a9030e17986a307ce3bfc2aa84a70a49028e33e89cb192229ac81a8f9f1002028c64286a307ce12a463e40a385e631641ee84d318cd027e4eb8a6b1971024e306853e8023024c186867d0dca167485d85df1e020b7c0088037097a129c60380a316d900de17382df05d214d48298b848023024c008865508260c3433e86e50b3a42ec16182e705d23c040d985bb0b4a27bc18b8315058a064416f82b1018612f429a84db006e031c2b282d10042090c7d1809f06b9031e369851708762a4c5bf8f530cf21a5c38640c393de3c0433e86e50bbe0c342ce90bb01260b0c17382e903660b7c11a80c31522371c4d540c39e0219f437285df061a167485d8093046a129c4f782c305ce0ba40d982830146371c3a640a385e62c32049c2e913de19f437285df00220c3418b81911fe2024c00f841e804710ac0118a39049e300a011c4bd170a293455e857118f90046186867d0dca167417382e90bbe167c4f78317058a064416f86d900221aec36086650036024c051848b06d2152c01140a385d219f437285df05be0b9c36c859f00221aec332801b012611a44f786c1061a0c5c18a82c503221214051802380463fc200dc01d0035028e2ce854d0a9606641ae834b0836028c01040238db219f4372859f00221aec332830d0b3a42ec2ef85a51e020c5416182b505ce0b7c15882e90046090c06183370aa60c6c51d40c3897a00de186867d0dca167485d85df1e0227bc18b831505860ad417382df05620ba40c5403587520ed2011c19903890046186867d0dca177c2cf89ef062e064417486d90046128c0088ff1209e43540ba40118562064416182c5061a0c5418b867d0dca3c0401186d90b3e1ae433282df05ce11a401a84a30b3a42ec2d280370022075c121819913e5004615882df05ce064416182c5061a0c5418b867d0dca167485d80230d721b642cf84a31e0219942348035006e15cc398820d018612dc00840c3813e008201bc6d90cfa1b942cf86650b4a167423b824303320714142857301d6030c46d40358d72167428a83751eee1cc4101850b018e0d2c010857480470c3433e86e50b3a42ec2ef8f01056a0b9c16f82b105d21b0c3518023006a067c19b828306360f945548c0b181e00dc603433795222e1c5b7843d16da00dc4d5431b856a0bcc1418b13162a2a0c588855704f2094a11ac2e705be0ba429a8b6705e62c2a0cfc0350cfa1b0c351830d0dca167485d85df1e0227bc18b831505860ad417382df05620ba425e818b8a6a062c54982f31509062e26d818b0aca07fc8278f1683172e1c21d8b85171200de2ab8252806b19f418686e50bbe27bc18b831505ce0b7c15882e9006a12f47f8904f1bbe008428a8577170500d633e86e50bbe27bc18b830d05d200d428a8ddf1fe100d6173819f1545008e33e86c30d46008c01a84b309de0c3433e86e50b3a42ec16182e705d23c040d985df056a0b7c1588535031608d418d89ad08762e1401b8b888637162c1cb8562846b2b0454983971579062e173819f153d00d6186867d0dca167485d85df1e020b9c16f82b105d212dc23784b30a6a2d9c5858aa517b50046186867d0dca167485d82c305ce0ba478081b30bbe27bc16f846f0ab215a401a81a10022062a0ebc30d0cfa1b942ce90bb0bbe3c0417382df05d212cc25b818b8a6a15945b34035861a19f4372859d2176177c78082b505ce0b7c23785590ad208d413c843c804719f437285a50b3a0c5418682c31e02177c19b8025038a090c18b833906da1454174806d012a42ec4f782df004611dc7f84023862e0b140c88f010cfa1b942ef83370046042c16f8061061a05e426185a50b3a0c541618025038a090c19c836d0a2a42ec15a82e705620ba401a81d7076a10e40c5834283af064417382df05620ba435683a903ae0c6a1f2c27904f62a3a1a1c2e705be11c454882f31505062e17382df09760ac45c383430996068424e818a86870b7c15884971762155c2c241d783ae0bd41788b5916aa2a3c6f98b5c86370b9c16f85530ad211c451d403585be0ac4174853b006a0c6c24e8537135e262c1a189a0806b14ec16f82b1006a12742258a25173e07c41f287cc889714ec17382df05620ba4225903510021bbc56c8f01047a14c201ac53b05be0ac4174849d006a2e920ebc82d03ad161617382df05620ba454e89b5176228c47f384968adf1a6434a86971671062e5cf8a2515f6062c5d2456995522a4417a8a028ab32db460382f51471154e17882f51631075e1d481d705e6127453343b5876a26d229dc2e705be0ac4174853a8187030c0ba80a109d904ce0c28132818b031403a45478a8e381c0a38e0c8a8f05240a88e728a77067c4c9853b1521128e16286b9212506462b484a313d6))) (q (q (ReplayFast.packedGroup 6 0x3444f780d1062e0344098831b1c86124c1b98327029a0b42013c17d21e2038c01340d18e12034436c8a71025e054405686a5169904be53886d901a200445a6813f025e124c174837306de3edc7dd9051220e0e142ef85b8827f004478080d10c2204fc47e85df0dca191c326816f124a1af42738381074a0dbc14090d082df0dcc84383c50926139c89a413f8c223c04008909d073205bc812813e82df139c1ee817682a304ac82b82eb0fbd034606884b502a20b9c82b40d181a205441d3836f0e121b6409584930d4a02b485c808282a31c2406886111e02004484e815081a318440b7831d01a20c8c1b9812f092634ac62b416f876a139c30883bd014205bc19182750e110ef61cc83b50622139c308817707ba0ef438443b58c220ed481242338466241c4a884a512650f66068840e87330e640aa8169063909d613a85df078a0f56372864722850e6618d8b4d0732398463d439986362d341ea84e707b204bc249805f00e60e621eec4e7020e113c397849287b3404c78b43d58c220c6c3848f01213a404c8128150879f31d41858c78877b1a9436c8eff1e023b3c695859d0b3e168c2d283d507b218841a490be876b101c69587088753128425b84b317a50e8e2d785a707a90b5636e82d5053619921cbc397094212cc524439794b6129c52540079dce391c05a800684eb355484285a104e90d5e8378f16869f194c32883571f750ce67b78f751e8504367658eb11ea239a47ae8f431e660434152833886430c8425f84ad18310546193815106550bc61a78397177a0bc45b04397869e29f21bed0ed06fa13542698c2c86fb30e426b8ca086f301445a1433f9fee3fe419f433781ca3632196c30306390c8661184a71875074e19683368317074c37b412586f20c84791848900da0c0c0c5818d229204943ee4215860623d20e9c6f90cae40f20a5ce0b029639c208ac1d3039e3c1a058c2150161043e08a810f1ce10de61908e1486cb0dcc1d341e783ce0982196cec71e620a9c7a640079dce391c1968eb9000e3b921adcd5f06390c862718320865b3ba475c82a71dc90a8e19682a286970d2c0cc81431ce90d5e2f182190b71045e08681171d850c86244831b80221c2209fc2d1093e0c6c09f8320842b02f410a434b829a06660cc8ecc8243048445c8224866f3cfc7988f4d1d8e0cdc73243439e0e3a447968f251d7e0a2c0094339816a001a19bc0b50222001a196c2ab054e3d1a151cec51d7e0a8c761432b9c5238e430a8e32864f3a5475986151d550c8e1b9841086433a5430a8eb28637127c168813f1d550b467de8ee684eb0e9c429838106de09d419083ce853f044414f42c5848e00841ab40b98172053c0a68e048587167c2d783a4835316c40d442bb918a12ba14fc2a7000d01b60368069091d098609882c68173098473b409d813a02e2142c6db22210a0e482817c84c30544708425583e614ba0e8c5e91891065609289048233340c1d18cf88173046473681111cf1027608a80b8800b0014012819510c100f60e888f9013900ee01e803b1c7d08d611a82608233045c08a810d1d6d031602180c481670d947d040b1816639140588e10817304640878e6e816702e40598dfe84a716fc334835a846b181c3984215816a02ec6fe40ff8a42167c3308db3019d036606c80fe841f17541f742039ffe30e20ebcf25039a3cda0d9c0dd22e1004e08682a500261d8415d419f84f20a7c8598252800f08ac003419b86f238a2051c485014506660a38e7e832311f43cd418b89be23d2063c32d0ff1027e2168403080a0df4106826f063901be7cf858304f60bcc558400d80860032032c6d11fc9008e037886a802300441818022805f066c2dc402384aa00466958011005e0b7c011803f897a2da2011c4a7005d004601f802f01de027c0c8867d04f23c6c06385c303e612f4780801117ca068411c87a102920852008c02f097a19f478d84a7161a0044063802f082a1b6433e82b105ce1b942cf8f0100ca07cc78d803f01de19ec16f82e905e61b2428b8d49061e0bfc0118d46818f00bc33e8f1b05d212f425389b6802319f478d802f05d2004425e89ba802319f478d803f005e027c008818b018e3c0433e8f1b097a301a063c41504f203bc33d84bd060a031c2aa85391815062e33e8f1b005e064425e8be681bf093418e40c78a2e09e436b869b221a109a01fc67d1e36027c17482df05ce00bc01985e9007e2a0c548898d132500fe25e802e8067129c56f402f813e0b9c0178ac705ce0b7c54982e90ab62652017c2e705d200bc29186790a6a00cc01f4065a0ae037a01fc2e905be136c0c889c30d2e26b413c914d082e2712019c2e905ce00bc2918535013e019416f8011007e1eac39e819116fe0684173867d087600cc2668b831e362d9c0468a89041e0ef4511403f807e109c2aa8539170d00ce3fe858308f200ca032cd2b0022027c01782e905ce148c29a80650d4607cc0d080c7084e12c43d582350e7a3e2a063cb2f0b122f62032c5bd0cfa3bfc2aa8064805f0b7c01780379e022e12017c2e705be0ba401782791e02064401b8c5518c6030e09b83228147121c130872c813f0ac404f8b31013e0b9c1588a8b0cfa0ac405184bd0dca3c042ef8c028147028c04f82b105d203bc4d283271689028e04f82df05622c0204fc0110322) (ReplayFast.packedGroup 6 0x63416684fb895a12fc5c042cd80a209ec17985950e161fe47c682cd026a051c0a181491cf6384c83882e50769125e238869f00ca125c27d8c4f177e2bd468b8ce5091f106409b84d1091e122227dc69f09e22dec54d8bbb0bea135c15b86e90ff61e7c279d0fd171913c6028827b05e6030c670449788e2019424b823500ca11c424b84e5899609fc84d44df89822fd2265c4ad19c5125e26584ad092e386c3fc86fd173e257454a4497895a125a265c69f00a209ec03782f3095a16343f4909715b511c62388b6309962c1226dc79f0cde16f42b087bf0601132e5918e1b09ae12ee3fc879509122d22238c06508e2128a254c4ad15f511c625485bf0bd212b458e84d7129a2d1a1ffc78f11de0ffc20dcb8d094e2e8a1ffd0650d3e09ec17980c30de231ac1ff8cd0867f12fc636428f897e12b46334235895a2e92032c0650c6a18ec20c8415051e31ac20a86350d46063419f86810582401c1728fa307ce0c742438471046a1fa42c18f9f080a2e3c70d8b74880b222c4c48a54867f001420a863b0c6a0cfc5c28b8f16ea17141cec5f509ae433219fc63511164182147cb3316362cd459885f509ae149a032c40500ca0a3c1f382c100090a3e34f86a3031a0a3c34082c1200e0b947d186c5063a121c2aa824d046a0e745df8baf176e28bc2de82f7067d0e7636b827b073a106c6838d15192e145c2de85eb0c3219dc8ae441b84f617d41798f45131a163419f898e873b313c7a28a42851f1a7c1ce828f018d0ffe33b9054818f2efc36980c6851f1a7c0c686d704f6106c7d68d0715ea325c28b867907fe1c343b3874b13120a3c3d08a7f056a068418e825d13f9106e0c684a480cb10140c6841b095a019220dc6a30d020b0480382e51f460f9c18e86c5090e27c411a824d0aaa106c25884bb08e21fc43f487a70b06445c70d8bb8897719cc3388b84896312fc5ba441b8836129425785eb0c321f147c6898915c9106e20d86730ce23072032c405031a001403244af897e324220dc88b097e3092063c69f177e2ebc0638a9a873b313c5bd8ab5188e0bcc13d841a80cb1ee434f806519ca30ec56e8cd1018f031c70d4065892e019456c8cdf073a2e7a032c5eb0b7e1a7c0328ba5152a135c67440658b7e129456f8cd30a2e0192252c2f3029d125e5578c3d073a2dda202c497080a129c5994405831a12942024497831a125c5a484a58d46129434082c1200e0b947d186c507ce0c7424389f1046a155412684af222e2d745808393143112be3e287c30dfa160c6d18e1b16a9129600284a5095312fc59840058d4619fc740856b21fe0f9c7d18f1f03c60012252c42d16ae1fa42c18e1b094712fc59a44979646101625f8b1a83771c2416f84050e1206ec245cfeb0ea506ee20281bb042b13ac10a41bb8e12125c38481bb002231d431c8b8283771014384848b0946004463a863918e618e42528c710c7204dc20c8f23098606ec60d44a58c7204dc20c8c71094a13440ddc37f0375129658f91851481128e0088c750c7231820ddc4990cb606ea245c039080910d613c848a855f1a6c3ac879f221e0abc21a86b4893f0c0c746449d8c0a440224bc49718a5101638482df0809125e0088f688923050c24c448f84f219bc245c6d70a65122609b8cc688e3368c37085cd085509162df86690bd22d5c86687f10fde40c43cf8244886f0bd48b782ce848b157412284370d6111be04b824080cb19d4032439d8cea222a1b2c0951f7610ec1ce85d501020e92095c36502561242234cdc50695053e7758143029a053c76b8ea11c5a212c1ad4247803a3a0c12343d385ea0f4c3e54327864e2b9a231c2e918f50c9e7c782ce843b032c10e90f6853f201c7074283850605ea05dce2d1e7602ec19340b5816a0a7a195c5a30b56189a0dec1bd04810c9e79d8ec51cba3d1c14f8f2c8043008480d4323864e0c8c195444f834618347db824688970dbc841436b998a129c639421786d6085c2a1407180e201a4207443d8af615e403a437186e2150a203c623080d10163848011079d09b663a826d080a12b45cc8051168110ee0668ddf1f6e0e82201c4030b2910e6066906e885f317c59f827f197910b633986710cea2af217cc20105f23322213c5491a2d108658b8c10883f37c427e8d8e883719e48a643ff8dae0ffa117c41b045d100620083fb00e9105e27f8ef509f63bc2117c4e5045e3bca208c411082d106e27884f509e63bb220bcef709fa3dc2209c5170b7a1f8a208c4f109ea3bd2202c4ad199509b61368ba8880740cc648429b8b62198414d846286ef128425c837687df12e42508cdc84db09b467b43e599ea2e9c0288b4e845738f41158e9082f30bec0bc43e38b4e167c286862687bb18048c1437799c23ee4672436f86ee0dcc317436586de0d92136c05116a109a6134826d00e90f4e7c783f2879309dc11d43bd973e0bcc5a243b5900e05d2068c70901a20c64173905705163c5a1a8c54d06a10a2e6af834a845319f424941159eda026c79b811505163c2204dc713045208b472940779d5601dc04d8ec6822b3cdc08a8f371d823a540098f3a87333a8471681451dad066e0cd8e9483af07540eb4323828a127a168c80718f605fa13aca130992287a017c65d005d06a636a913082df170c1e441518b4e06a209fc51d07a504be2ff842081a3)) (q (ReplayFast.packedGroup 6 0x105413c84a7187226fc1568c34833f2aac4de8c1d183e067a0fac051168906d62f58ce3197a27ec09b837f0012030a0c9c68d0d322cea04cc0990542064c25380111f4e298a0c9ca4900220b9c12f4099832602640da823d1a560b9c780905d05d207d42538cdf15be334c4f3829904f203bc0d085c901160a4211ed0f3036907de2538c3c836b309462f8c6d20c204dc061827317c234ac78d82e7192a199c56386910869026611e8d2b05ea0ba417381b50132129c14a80510d1a07dc17384d707a62a1a0dac2f5036a04dc25382cf0b26305a0fbc36104a106d661381b503ed08f678082f500220ba4173823d0132129c3c284bd17c6373c4db409985ea438404c813718a22ae46e789c4847b08f425384bd178908f65558c1d137a08f45e0425185ce2b220fbc2e7155d026617a82cf013240d462888010c81064e16481f704a2064c150ca67094e29520c9cd2b032634ac17384a704bf28f452890e1148e123c50241939492298c52b8a3f09ae11ac0c98f0114b9094612f8251094e07d436b8c2518be0dfc06187990f923c0464142519a56338c17482e71e02279c56f825119a5097e12f84a71a560bd417482e7052a09fc3468361150d0a566508c3913c6373c56d425f9a56438412f8137086e0df475a425f86c207f61738ab883ef004412f81fd03ee12f413941fd85ea07d414a85c120da0b9c0fe4295852a129c80f8bf0852b2f745e98137086d09ce2558c6c84bf097c25584bd1491097e51b84a7146907f60fe84ab18322abc2058c2683fb07f45e1425d8d22123a125c561033d07f612e8e1b0ff21e547c680c3146e07f45504225a10a0e9c5eb8f268233046467f400f8376003c11281bb214a003a112c3ed062507e62698b3c836b1a5c1b040d78a261b2c69f831c818f1dac8b181950785027e34686971729013634b8a5f048a298a007c1bb009a37bc02681bb001e027c06b8cbf189e2efc67284d1091204dc3ce903516c6099421982ff018e0b9431e87ac81af035c0da843309562dc20dac0d704ca1ccc21982ff018e0b04255842081af328c5d182650e6610cc17f80c7058213c45a4409f89f612b404f843309bd027e25680d7013d03c61bc8cce81af0634132873308660bfc063868105820afc14a80f101ae09ea078c6010ba2268c494918907ba010c21e40d789ae17d40a782f3168e2d0c2e2894c818f180417685d703f2097c80c88fd01ae089204fc8e50c02063439982ff1ffe30e4160809f214e0bb2007c00f0836003c0638a7f197e313c67280c3026e1e7481a87b716c5031e063813711de03c46178a5906fe0b8c12540f18d2e03c406187010ffe2b9c1f982f3143903c675a8a42818f23bc6518a650d2e0fcc3fc8f8d03ea3f8c5a4400f801e13ec256833f095a080c13d82a909ae1a5c139400f8376013427d81b5031a0b3406380f1001e15bc15084c315a50b3634b832109ae0a8484f42a9897e2922150ceb504e70fcc3fc8f8d131212fc594425d8d2e2f148338a32847f321c64941f7982640845f041a99f2e3082078c4c101e1026617a832680c731345928c24809b06ec02684e3031a0494287404d809a0d8c02682ef009a06ec16682d30b7e0e4c063818d05fe12942568b36809b0134031825d1a22313c4be8bbf1a2a339419e85f10d36146420c84d106fe030c3cc87970ef640c43c383c1077e09cc3ed8441088a184c1ef855f047e0c1c0d4871103ee026212ec063036b12b419f406380c606d462585f5176e337420680c2836b013403181b50835074620a82770cf61f3a0dac1d111de1a5c37487f90f2a1b4c0da80c319b214648328c6b169237044c684d8836b1a5c37487f90f2a30ec20c8137093216647338b2280c701340da8b870bde1a5c03187fd0ff640c425884d7067a12b43e38afb05522e020dac04d03760a841f383ff05fe12b426b85f519aa2d141de833d06762b9c0da87fd0ff21dec7c68a6b1fc627842cc825d08de0f021ffc4ad19aa2d141aa8a6087cf12b461b42a1831a1a5c0e885bf095a0e4c15084d7219a19cc84f82ff094a2ca2150c5bf07262c7451f82ff0949013602682a086c732fc2568ca485430a84177cca3094e3172169c4ad193d0b362568b90854312b425f8c5084f7328411ac051166d031e2568a5680cb2c9c62d404d809a06ea031c94f1c362dda026c06505de0bfc026806316c6313c5df8a7f03ea3394169903b018713442444063809a08d402680650946031c25f82ff00c6030c265406385820f9c52a80631905031e032804d09460bfc063827b018719a4061427b95e629f41b18594818f0bfc002842d018712bc5ab87e91f3e12fc202404d80ca0bfc17782cd0542030c0638b7b15ce1fec3cf87870ffa3f7426b8a2f176e09ec5dd8b8d08d6110c87e88a101520a9c2aa8baf0f8201344d9427b8da60b041f383fe818f2a6c5bd8ae70ff61e7c0638bbb056e13ca063cb7b171a001420a80c6818711c4143827b01861e3c34b8ff50ff23e3453584d888e309ec061869715ba0d8453242a185fe13ec34b827b097e0a847a28a4e859b0b345828b2309ae12ec57342cd89521a5c1508b211432135c75a8b44854316fc1c9909e80cb01942388497059a13945df8c4f1a2a17ac672813706fe134424487990f3a40d415082e513f91396278841a859b0b3411a84e5059b) (ReplayFast.packedGroup 6 0x9dc15b802719aa00fc04f81391c42442c0d1916322122fbc4f081231ac500fe17b9011055e1fea013c5950cd2009c16e8a6100ca2782007c1bb0012001404c80a9001e12b401f80ab19422cdc564895d229e1fbc17b854114ae009c64e400f837600140708099015202ac256800f009a2b6c1228ad6809b06ec2f484ad0b7e00240c684e112ba1fc43d3808b0a260f6c30d82dd049a3884026408b895a0bec27082dd015e0136045804c815f0634270876b032a458a054c1bb000a038405f82d3037600142df80af0f8a1f0c37e8583095a02a205fc1bb000a038414781bb000a16fc05787c50f861bf42c19175015325745439011213e442c0d180a8815f17a400482fb03760014270818d21e202bc1ed83f507e2186c10680de815f06ec8528004801f001400481bb004e003a04cc4ad013102ae34b819281170fdc0d380bf0fe21e9c04580ab015e12fc63340af8aba09140b789d2815712fc634408b817e1fc439d8cd519ae277c2df81f1049e084c057808b07da089204fca61009a295a032c2f70bee173404f403f8cd219d4566402785f613840c690f1027202ac0dc9125037e04ec01383470165003e0dd800500120b7401f84ad0cd216fc37087ef0e9e003c5098a070f5e2922007c5bf0cd21b843f48583001e404404c400f8bda16fc33486e10fe21cec54389a121122a240328b43001e022c2ed9026807f12b42df8ce314c62b6c2f486751eb2027a002c005037632240dd8009000a0b6c01f40af8cd22d5c12987f10aba1cec5f689df1512297a01fc4e306120b2c0c584e3031a143c0ca89cf2292329c196400580120b6c01f806d007e0bbc002803f001206ec19082dd11de063417d837f0832386c3fc87950932124409a81991c1e37141da408d8bee0bdc13b8fe911d100fe2568005801206ec04682db15ba3394651869711de30ec3dc82fb015e04e416e89e5169209dc0618433007e31ac83280f901de03dc66880050cfe0cbc66c8353067a074474f40f78cf6097a061cbf3097a31aa057c2fb15ba3394651869718761ee45328b4905ee09dc1aa8ae719b21fec3fc8c6b20ca03bc1808dc119a23524002812919c20adc6dd40a387fa17541d5408d80120b6c04c800903760c8405785f505f6063416e80c31592274c52b8dad040204e43f880a308660994300873305f22f8c12180f7100e02340ec80b91a66387c1058266814702bc16e80c31592274c6d687ef0e9e1fc43d385cd14ae247c01f8c9f166e31441e482b501461cb4365824d0aaa445a061ce1b0ff21bf405480c30866281c6d6898a8187386c3fc86fd097e2ae405fcdad12ba2782057c2dd017e2b244e98dad0fd2160c05740bf85f60b740c68e1b0ff21bf40a782f7134236b454340afa0222cda054c4c1154236b44db409f8d2e41e2036cce7192d00fe01f8ac91946328464f895d0fde1d3c59b87af18a100fe01f806d0133339c636406d8642135c70d87fb0ff21d3c37e806d19c22b745a48277056e08ec635406d8bd216fc4ae894d15b500fe2ca89e119ba337c61b86910cd217341ce400f97e62fd45508a37161a16fc34b83e88013002400781bb05ce004401f84e1031a3ca4174850f012a00da01fc06d1ef100de78b80f31c1d00260dd8009006e138c64486f3170e00fc04c849f16f22e4c5158b010be20cf41bf84d10d3610640db87c70f6a1df43c583bf017e110204cc03f09c6127c5cf403f89c61bcc5c38125065200fc2538b7f16ea2e2c268837f015e070a01fc4e30de62e1c5bb8b91174225ec5c04037801202640dd800f001200dc008803f094e00fc5c48b7f16ea2e2c2698419026e3c045c28f0105320ff40c682e90a2a119c03686851f763edc5c38385027d00fe5c88b770db2135c5c08415173e174c01f8f0114e22e8414c8b9b08d61a145c385fb02e100de004803701332e3c2538ba4806f003c00480c30152052404f819f06fe129c5c580370bd2253c3fe87a708f21fec20c86d30132136c4d682eb1525067e2538b748153002400780c317222ddc5c08ba108d602a42b640c39a5604dc0614149894e2dfa09bc4ab094e2d9a061cd2b007e2e0204cc5c30cd61584294841280cb170c12781f1042500ce6e28f168013003c0dd80091ef632042ce82b88013003c0dd82e700220024019805198be129c65240338016129c82c8ce2801300440048065094e09ea004c011001200cc2538adb00a22a1a004c0990012004413c80c30cf6129c07782e91e0212f409b81ef086615545f58305136d04de13c89e1199a07cc2e481a10472052414840c384f21a5c17481a901e204dc061848f0f3a27340f98ab281e33f6c634403395860144542400980120044217800b05d200cc0fb81b50d2209fc2478b4a80172b1c64a8c6d04ba3092004c0990022067c0c682ff05d2002c00484a7159232844e98f010496326a004c5e918a22adc4e1813709aa0dfc13c85c304aa002431f400b847a129c780841509ae1a5c36b82511e36199c005827904e62704078400b95b6002c56a427393c6333c12fc517034214f2128c4150f0a12f413c8251136e0ab45f542519eae0a5211ec4d70bd23c0411e813706fe030c38080090ffe45dc4e6423d98d2271455c824b18c5067e04c8011047a063417f82e9033d08f660b84a7184d067e3088f01033e08f42538aae847b)))) (q (q (ReplayFast.packedGroup 6 0x1174262813318ae012418e8265139e0d041bd407580ea008401f815902230d6c78b403f804200140ab82fb02da059c2628139007e09bc138813508f611fc22a403f807e174c17f802105f61ddc088803f0042055c174816d02722b4c86a8167098a05a400284310c2213bc058809d000e02e40a5818303ae1c94394871b0e8e131c1158258827300840ab816d007e0044174800513d60bec1e78137098a3c5a09bcc7b21f22d34117413588ba04cc2898049072100fe187803e80eb1314010403f85fe00840b4816705f6055c30882ed041200fc38484ef00ea131404e80b1000e02e40c181d704b501d60b6815700e9041e23e870e80eb2b4c21c8510807f175c3bb81108043008418c8021007e09ac14f403f80420c6401f846902e900fe1878021800a00fc0c6818500ea174c010816102b6038609b86e48137133c2648ffe8043001401f807505be00440c689eb00420ea41e7402581c209d2010c03f00ea0c4417485d30312061404d80211e02044409a8025003a0fec4898543066a33043c6402183de00841fd8542813700fc03a8501000a0c4417486d9031a06240c28241216a29c47808231020e0e5c04d819a820f3edc4898365003e00740d88107035e18748834137818e0dbc114411182220702083c62f03da1002062c18d063501d662b803f800a27ac18e82fb018a01d400890b505d2191c01f8f17100e05dc083810506de124c5698ddf0a2104162878411079d01d6062831d05fe0bec1768075020a11a409d4075863a0bec17685d7000a03144f5813702720dbc09f8045020e371478b8221019a01d40f68e59133203ba09fc139063a0bec17680c5006e04ee0bb8acb22e623f209cc137063a0bec00280c513d6143c2088139008a041c6e28f17019a04ec1b3838f01dd04ee28787d501dd04e638783ce826f0c7417d82ed018a429c2ff8e0f08d22b2a09ac1350c5904162eb8104826b18bc2fd81c6818b031482b834a82470c6c18e82fb024327ac0774105820a0484088c2110391031600284dd018a0ac438440c5863a05cc00284e709ba0bec4f580ef0db242d41748a710c8e193423083cf082e383c1b380cd08763eec2fd80c4820b065c89940f981f603e4034847481ef1a9401f40ef86ee09b2070c2b703f5037e36e82d68113044404440d788ba01241c640c78c8e193422f40c5803e0d32061c0c3165212b459940c3897e129c5a44089854a022205fc36b0966128463340b58212114422482d52229018e03184c9040502be0be817b02124452016c2fb02fa0b74403402b8d5e44b2000c02d005600040808e0080d7085c2a2806a81570d04062406388060f840318b7c81530ebc16240a1878a00e204fc483090201d204bc1c10aa2183a045d0e3048101b602e805b058d01960f281aa80ab090406489131f6e091a020ca09140e126c502403f81f603e482b810480730d9c20740239d363b540a28e2a80170d9c69e400580aa001425084b318a10016002806d00a90016002805500160044033400b800a002c01c805500ca122c16f80230966319c12e8b88804719bc23684b31f22319412e8b8680170014008806500aa008c0338011007e0b7c02084b3001500fe23685050ff61e7c259803f09422ca2033c4a1096631a2032c0550942015401184b318310156013800480a308fc5c64005804601540024023842a008a01fc66f0845008e01f806700ca014401182df0116128411a8b9081171284650406580460194033c02300da008c01f808b012e019c25984b70942027c780828d17a5027e01184b3094231a416f809f0cde11b426687fb0f3e12cc2118b28813f07d45cf40998972128467040978046023625984a118d9022e174806680db12842598ab880cf0154011404189422e9201fc041007e019c036801105d901b636e85d5176a17fc1c0829b04fa16e413882051f7644f2033c04122e600fe01184ef007e00440b1406589de058a01fc03f004600441f7801100ca13343fc86fd0022257436640658972128456e405589de1c22026cf431e663d4473480b51d95010600882fd004500fe0088ac50047008c013c2df0011008e0dd80051c46003e00482db000a00240dd800f01c20bec0c684e1018e01b417d87b909c20634013803f05ba008a01fcacf151a282c56e84d305ee3d72011c0ab0f72008c52c8a1d14ca29dc53d841909a609dc8ba866f1bea3e22011c0ab0bee0154011859516b632dc337827705ee106426986f11b923e22011c0ab004619bc020824f009a2cf403282f7007d0136127841909a645d46fa8f430ffa1fec18a873b12c201347a840238bee02ac65d8b5f13f2134c17b81f1049e1bc479c87fd00463f741418097046d015666e8ce11692279415b82f7049e00fe79d83151e8d009e17d84e1031a43c416e8027090a121c07d82830142201c1068387063a076c0f4849d007e2b3c5468a0b15ba2bac269848c807f00fc53284a714a500fe01f83b900aa3fc201fcca3169233646359065007d019665d82b71679015617b81f8808317dc4ec89f9134e1064269894f05ee3724020404d8512019a013c4e1031a43c4013404180821fea01fc67b036e0bdc2f7851904ee1a5c04687d100aa1d5c21f82b2804f0eec06b400f8376002400280e1013202a400782d30b2a19a417d818d0da213842568ad9168a) (q (ReplayFast.packedGroup 6 0x1ddc353820701160c7200ece0f00023c5c2d685b50b4a0b6c0d9401b85ca0002008cd7902863642006c249082d002e06983c70526101a003cd351b1e05046bb400582ba3102001c0d1024900060008317001600dc00182e90016006c0008005100e001c011400580220082001c0050006002c23e831a8007002c01b8001004a04a400181650695000e00280010036002c0f3801d004a201c28888fd07da1af41138129026200340ee830d0412072c2778431029e02ac0618003017a3ae41558ee48007095c3a287490e3a1cac001810f0305009600580370002002c098800500360b1c0f1801d124201b4288802321f210e41cf911d057a0c3405a817c803b007401b800a803b00144f5801d100e0b74077401d803a00140848001194e006c011911505ba31ea00ec00b006e0074403800505ba048200ec00100360c340be400b800200746fc800b1e2d0076707800b8036143c00d8001000a007402180c1001605940638025092a0832012c9eb082231d463c802d06150076000801d004a006c0118000803b0b7400e800500360004011807d015e1a940b3877701ad008e186817a803b001400d841113d60b741e7401b803a000400d81590045006e00e80050002006c26e802598f60c6c65340239bf23c5a010cfe104c1007600083170015006e174803280170d2c0948000800f43e4288400180020c64002800700163c5c0028001000e0a2c005c9eb1b8a131482b80f702f20412003c03305be000418c830f0022001426e89eb079e001c088800a800f000418c800509ce13740109057000e105a005c34b1c1e087c07c40039d72131c73f400180020634001800501a20152001c001031a00144f5803f0022015c16f83cf00820ba40158021086201ac01c83b1003600740a981550eee031c22e804906820d241e581cb0006008c78d800a804719140e480bb018a074c17880650075000e0018f5d1d6239a47a18ecb1ea238dc7b88117045a0224239803c803b00140108001007e015c0208039003601ac0c689eb00220b7c1e782e90056062486c83990a8e066c011801d176600bc084815b004a012c0538093037a0d1422c80b2804b00d4178824f004900be22e80a102fd007627b8edb1c6a0514757401b85d20b7c00886d9031231fc168880720a2244c7db844f21b2177c00e801b1f9a072402683eb1e0200bc1e5404d8bbe1b641e883a3009e1a0c1409022807301ac000818d000a27ac01f801100ae0b7c1e7804100560624010843100e2019c0a981550eee117401c804d00c63d5403b8f3f045a3992026c04d122e0ce2033c3cf00ce151a031c3e100c501c6000818d000a27ac01f801105be0f3c02082e9005631fc038806780ce026c04640719d62051c76e406b8002063402ac021017d0106000818d0042001402080d1017d01060008005007e0b7c008818d13d60f3c1d48001031a001402b816102b2139c0158189030a00840208055017e01ac1ec8fc121020dd44f4829303fd01ae120832306e202a202ac03f00ae0ba40008161048207640a885df031a001427386d90042015448980732102077c00f807f1fe60cd488340418002063400289eb007e004402b82df079e0564174802b004202fc03583990336008c1788035049e010415b8a130936283a035c00102be0014273803f05d21b640c4818d004227ac4898fb7003a01ac1ec8fc1210201ec1d08375012d01ae01f82e90002244c04085df02be001403586470c9a1a0c661846080d73c6c01f40578622000201fcc57000100ee5ef84f70c2a3dca017c1b10b0207b2015c501000300ac78b802f005600041748011063a0bec010800513d600ec01f851121f20d2a01fc0d10b2a0f9409b834a8077143c1748011000a27ac1a590f9045e0f3a017c31d02da0d2c015c00105d203e42628e0e800f01c407d4001863a00840028431006600fc277805702ce05a40838075013a00bc058809f08ba02e400381830e4a1c6c00080030296131c0818e9b1d5e0a9c0ea802b1d2201ac7594007800a10c4010803f09de0c7402b816702d200cc0838075005e027c22e80b90162027407e803b1dea001c774806b03aa00ac77c409f806e00be18e805702ce00140108033007e01d40b484ef05f60bb417f89eb086201f410c8223013e10e406683ed07360fe4030911501aa10740178465069a027405580df017a060c392871b0202053473840df800e36447e840ab9d2a0534773402f8d5600ba04fc0330a2200fa03ac0f30a1d015e2348033007e015c82b81771e2e144456583ed11f9015e019850f007f048c0024033800a1374384402f8c1e0d3a010c03f004200bc0a9835b02a600ca017c0df0632037c135826504de027c03a803f004200140be8791139e0b7c26280ab01c217fc00885d30db21134223836900ae0f341a483e307ae00bc2c386830cc9038604f800500ea174c1ea40ab88ba04cc05540df807e027c2e98005084a01d418e818501c103161208343021a02ec08a8477054609d204fc075007e00840028135025e0124226844706d20314137826504d609c41bd8383013e2a5c0be85ff078a0f3417683e301be0b542e882bc825f0314010827104ca04d40798075007e04e40aa89cf025e0d5a09cc03f00ea315c0be40c5826a00fc18e80c5084a06141b78492826b01d401f8021000a) (ReplayFast.packedGroup 5 0x1c0128c750c7231c460d8ddd063e00c419e805301ce361a017c02d14e2107c15d402d94e200bc3aa802c805f00bc2d3859f0c4e00b6002802d18ed00be00280370b4e146c2cf851d21de00ba016c0050a36147408c84bf005900ae03c802b000a00ca01bc50f09c6143c01ac4ef09ba003a012c0251b3a07546cf4033805a31da017c62d0b0100b6002851b0a3a13e4002851b0a3a1c9a015c4291be100960e781cd1b5d001e003835f1b0d0016002831a800f047408d8d7e800b001403c83250b5e167c1d6864b0dca0c4a002c007000a11f427785a70b3e098c767800e80430edc6c34007800a13bc32985a70cbe192c13186c30d8e07ac01580c9025a00b41ac845b001d00160108025000a001a012c079064a167c01285031d9e0b0c1894025804a16c401186610c96194c363830d05b100960108024805b34ac17480948057167c76786530b4e146c28e864b0d8614543638375016e3ddc2c88312804b194c2d3851b0a3a192c36185150d8e0dd405b84390b223dda011c4ef09ba0022002c0050ca6192c809884b0d8d008603c83250a0e0b0c00eca710625004e63a86390665002e00b805b01e9000e005815f0016000400981270006032417287de8007000c005800100260a74010851b0a3a160403c832505ca0c644b890c10855004e001851b0a3a00842c0800b062219840008287003a0c5c067821b044238642b38d611b86354c0098dcc803b194c32f86610cb21a0400e8079064a0b9418b80fe803b01740ac801c8043002c18880030ca616c4330800102b20b643a98020803b0584076400d80be01745ea400b8006000400582e70a36147463b811309720462005c0030ca6002c3bc80228017002c18184ed0006169c2cf800105ca0c3c13e915702da001a001c003001713a4011400380160c44011831706320004173815902be06ec0018001050e0074250800d0ed9000e001844b07dd007676d8ec91eb63d3c06c8f40801b11b404c400b801a002c012801b1c1e201c08f8174801b0c3c0008025052e0b6c173832d01dd002e0008025052e007416d801b02d6008c01580dd027a021c27481bb0eee0034275816d065a40e436d80dd005a04ac20b80d3001642040e2907e805b175409e91710c3e43d2015c00105ce12d2012c0231e2e006c1a5800d89d231ec87c800c8047000416d802185ce03ba006c00d037500760008021052e006c00e8fb700d216d44038681113a008c012817501b6115c085402580020b6c173830301dd008e0b6835a80430d2c2d285ad0b6a006c00e843b1f6e28b400082db00422d3420b83ce80430c0c2d685b50b4a1a04042816b050a))) (q (q (ReplayFast.packedGroup 4 0x8e3f4806f1651005600a8394802f0e2400ac0130466005400b818d21e1005e2718034802b008c00b801505f604f2011c31100020b9402c80151f76383a003c007222900661fe80190afe15f4013847d032213740118186804f34ac0024019804e063c2a783fd0656028c2ea83a500be00640148da9066900a602d805d00be0872013c54f07fa0cac05185d5074a14542438485004e017400c9105043a00a2013c54f07fa1454243848504d20cac05185d5074a032c1c381e11b520cd400f90de804b11f40924023808a1eca010c2db0001003e013800e803b0a1c000401385ce0002006c00109c6008c170803480172d24670827f174500260788b808007000c0564007800603aa002c4ef001e0b2c0044003814a00740018079064a0b0c28483fd0055000e0028079064a146c28e8521005a000c02e80470092003400389d51b1a251c4ab8453035a0ba425c896c800f000c005800300b6017c01680050926023c01084fd120d000e6c7800500f20c9401782c3005a1474003851b002613d404180cd0e12118c001852c800f001c01680051fc20094072402f805a29c425a4025800a434a001c0050005001e01680050a3a146c003841f0025001e19b802d000a01e4192851b0a3a147c2c0802f07160b0c1fd820f016e43a40d2834d083e) (ReplayFast.packedGroup 3 0xd2c008800280130dcc8098f1701d20022002c01f0d520012004c0cd06ba033a002c01d001a143c00280210011001623e80048017088487c4009801612fc25680088017004c253800a8027004c00d400b8026002a002c0130009007e0098c56803b004c384401b80a2109a00cc36d073e024400f83308013002400e8708801300040048c6d1652006401290088033006c4e2800918da00746358181004d00260108b8100460074635800918ce257455c800918ce17a40108b8105ca27144c68b28801300646f7800918d9006600c8313003b00740fe402780422e041d987e91f3e2624013400980420022013cc891491)) (q (ReplayFast.packedGroup 1 0x74006801f0a1e0dcc000868108fe001400190131e2e002c03e90f9087203a400c800900420674295801500c2001c88a8017081216a407183508007) (ReplayFast.packedGroup 0 0xe800d00022ab400e4001803a13bc006801f0a1e0004092800e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25076 : (runProg 6 (evenMask 217) (s25076,get4 s25076 0) p25076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h94 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25076 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),Z5194,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2072,Z5693,Z2072,Z2072⟩,⟨(R u117 Z2836 117),Z6731,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4330 u91 91) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R Z5313 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2276,(R Z5777 u106 106),Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z7082,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4560 u106 106) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1588 96),(R Z5427 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2472,Z5859,Z2472,Z2472⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨(R u117 Z1900 117),(R (R Z5543 u106 106) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2713,Z6318,Z2713,Z2713⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1119 94),Z5223,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u46 Z2137 46),(R Z5714 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2897,Z6809,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z316 79),(R Z4364 u91 91),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1338,(R Z5355 u109 109),Z1338,Z1338⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5793 u109 109),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z3026 121),(R (R Z7144 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4595,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),(R Z5460 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5970,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,Z7580,Z3428,Z3428⟩⟩,⟨⟨Z882,(R (R Z5094 u91 91) u109 109),Z882,Z882⟩,⟨Z1966,(R Z5563 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2739 117),Z6414,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4230,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1176,Z5261,Z1176,Z1176⟩,⟨Z2210,Z5733,Z2210,Z2210⟩,⟨(R u57 Z2927 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4411,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1433 96),(R Z5378 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5817 u109 109),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3098,(R (R Z7237 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z654 14),(R Z4644 u109 109),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1796,(R (R Z5481 u91 91) u109 109),Z1796,Z1796⟩,⟨Z2635,Z6106,Z2635,Z2635⟩,⟨Z3539,(R (R Z7681 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R Z964 u91 91),Z5141,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2003,(R Z5653 u106 106),Z2003,Z2003⟩,⟨(R u53 Z2756 53),(R (R Z6529 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4275 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1213 96),(R Z5288 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,(R (R Z5761 u106 106) u109 109),Z2239,Z2239⟩,⟨(R u121 Z2943 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4520,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1533 94),Z5397,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u79 Z2436 79),(R Z5835 u109 109),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7398,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4688,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1837 4),(R Z5507 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,(R (R Z6230 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3586,Z7806,Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5168 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R Z5671 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2788 117),Z6654,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3967,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5201,Z1076,Z1076⟩,⟨Z2078,Z5698,Z2078,Z2078⟩,⟨(R u117 Z2846 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R (R Z4340 u91 91) u109 109),Z225,Z225⟩,⟨Z1290,(R Z5320 u91 91),Z1290,Z1290⟩,⟨(R Z2289 u106 106),(R Z5781 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z2998 u106 106),(R (R Z7094 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4566 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u79 Z1595 79),(R Z5443 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,Z5864,Z2498,Z2498⟩,⟨Z3355,(R (R Z7511 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5063 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 Z1913 117),(R Z5547 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2717,Z6338,Z2717,Z2717⟩,Z3721⟩⟩,⟨⟨⟨Z35,(R Z4193 u91 91),Z35,Z35⟩,⟨Z1134,Z5229,Z1134,Z1134⟩,⟨(R u46 Z2147 46),Z5718,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z2907 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z323,(R Z4368 u91 91),Z323,Z323⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨(R u46 Z2356 46),Z5800,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 Z3037 121),Z7156,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4611,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1729,(R (R (R Z5465 u91 91) u106 106) u109 109),Z1729,Z1729⟩,⟨Z2582,Z6002,Z2582,Z2582⟩,⟨Z3472,Z7602,Z3472,Z3472⟩⟩,⟨⟨Z908,(R Z5101 u91 91),Z908,Z908⟩,⟨Z1973,Z5570,Z1973,Z1973⟩,⟨(R u117 Z2743 117),Z6442,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4242,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,(R (R Z5269 u106 106) u109 109),Z1180,Z1180⟩,⟨Z2219,Z5746,Z2219,Z2219⟩,⟨(R u121 Z2931 121),Z6946,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4470,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1447,(R Z5382 u109 109),Z1447,Z1447⟩,⟨Z2404,(R Z5821 u109 109),Z2404,Z2404⟩,⟨Z3102,(R (R Z7286 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4658,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1808,(R (R Z5486 u91 91) u109 109),Z1808,Z1808⟩,⟨Z2659,Z6133,Z2659,Z2659⟩,⟨Z3550,Z7707,Z3550,Z3550⟩⟩,⟨⟨(R Z969 u91 91),(R Z5151 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2012,Z5657,Z2012,Z2012⟩,⟨(R u53 Z2760 53),Z6589,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4290,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1221,Z5292,Z1221,Z1221⟩,⟨Z2243,(R (R Z5765 u106 106) u109 109),Z2243,Z2243⟩,⟨(R u57 Z2947 57),(R (R Z7035 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4527,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5407,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u79 Z2446 79),Z5839,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3232 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4698,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1853 68),(R Z5524 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,Z6250,Z2693,Z2693⟩,⟨Z3594,(R (R Z7822 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1015 68),Z5172,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2055,(R Z5680 u109 109),Z2055,Z2055⟩,⟨(R u53 Z2808 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R Z5213 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2082,Z5705,Z2082,Z2082⟩,⟨Z2859,Z6781,Z2859,Z2859⟩⟩,⟨⟨(R Z276 u78 78),(R Z4344 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1313 u30 30),Z5328,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2293,(R Z5785 u106 106),Z2293,Z2293⟩,⟨(R u57 Z3002 57),(R (R Z7106 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4578 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5448 u91 91),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5868,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3385,Z7544,Z3385,Z3385⟩⟩,⟨⟨(R u96 Z804 96),Z5072,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1931,(R Z5551 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4198,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1143,Z5234,Z1143,Z1143⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R Z2911 u128 128),Z6867,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4386,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1365,Z5366,Z1365,Z1365⟩,⟨(R u46 Z2360 46),Z5806,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3073 u64 64),(R (R Z7171 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4620,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1760 u106 106),(R (R Z5469 u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,Z6022,Z2607,Z2607⟩,⟨Z3503,(R (R Z7622 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z915,Z5111,Z915,Z915⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨(R u117 Z2748 117),Z6470,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4250,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1189,(R Z5274 u106 106),Z1189,Z1189⟩,⟨Z2225,(R (R Z5753 u106 106) u109 109),Z2225,Z2225⟩,⟨(R u121 Z2935 121),Z6969,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4490,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1472 u30 30),Z5389,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,(R Z5826 u109 109),Z2412,Z2412⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7319 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4668,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1816,(R Z5492 u91 91),Z1816,Z1816⟩,⟨Z2663,Z6162,Z2663,Z2663⟩,⟨Z3568,(R (R Z7731 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z980 4),(R Z5156 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2025,Z5662,Z2025,Z2025⟩,⟨(R u117 Z2780 117),Z6623,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4302,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1228 96),Z5302,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2256,(R Z5769 u106 106),Z2256,Z2256⟩,⟨(R u57 Z2951 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z464,Z4538,Z464,Z464⟩,⟨Z1564,Z5414,Z1564,Z1564⟩,⟨(R u46 Z2455 46),Z5845,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3237,(R (R Z7478 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z749 79),Z4708,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1860 68),Z5530,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,Z6282,Z2699,Z2699⟩,⟨Z3620,(R (R Z7847 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u53 Z1027 53),Z5179,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2061,(R Z5684 u109 109),Z2061,Z2061⟩,⟨(R u53 Z2818 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 Z1110 94),(R Z5218 u91 91),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u57 Z2095 57),(R (R Z5709 u106 106) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),Z6793,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4354 u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1329,Z5336,Z1329,Z1329⟩,⟨Z2321,(R Z5789 u109 109),Z2321,Z2321⟩,⟨(R u57 Z3012 57),Z7123,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4584 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5453 u91 91),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5954,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,(R (R Z7566 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),Z5081,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u46 Z1942 46),(R Z5559 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2735 53),Z6379,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,Z5252,Z1155,Z1155⟩,⟨Z2196,(R Z5729 u109 109),Z2196,Z2196⟩,⟨(R u57 Z2920 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4400,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1410,(R (R Z5374 u106 106) u109 109),Z1410,Z1410⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5813,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3087,(R (R Z7201 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z637 79),(R Z4630 u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1764 u106 106),(R Z5476 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,Z6078,Z2611,Z2611⟩,⟨Z3530,Z7657,Z3530,Z3530⟩⟩,⟨⟨Z938,Z5131,Z938,Z938⟩,⟨Z1988,Z5583,Z1988,Z1988⟩,⟨(R u117 Z2752 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4258,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1207 u32 32),Z5283,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,(R Z5757 u106 106),Z2235,Z2235⟩,⟨(R u121 Z2939 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,(R Z5393 u109 109),Z1499,Z1499⟩,⟨Z2432,(R Z5830 u109 109),Z2432,Z2432⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7387 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4678,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1831 4),(R Z5502 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6182,Z2668,Z2668⟩,⟨Z3575,Z7789,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z999 68),Z5163,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,(R Z5667 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2784 117),Z6634,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4314 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),Z5309,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2268,(R Z5773 u106 106),Z2268,Z2268⟩,⟨(R u57 Z2955 57),Z7071,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4548,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1581 96),(R (R Z5421 u91 91) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2461,Z5855,Z2461,Z2461⟩,⟨(R Z3261 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u79 Z754 79),Z4726,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨Z2704,(R (R Z6292 u64 64) u128 128),Z2704,Z2704⟩,Z3683⟩,⟨⟨(R u117 Z1053 117),Z5190,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2067,Z5688,Z2067,Z2067⟩,⟨(R u53 Z2822 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3915 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1065 117),Z5196,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2073,Z5694,Z2073,Z2073⟩,⟨(R u117 Z2843 117),Z6733,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4334 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R Z5315 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,(R Z5778 u106 106),Z2278,Z2278⟩,⟨(R u121 Z2977 121),Z7086,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4562 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5428 u91 91),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2485,Z5860,Z2485,Z2485⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5058 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1903 117),(R Z5544 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2714,Z6322,Z2714,Z2714⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4182,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1122 94),(R Z5225 u106 106),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2140,(R Z5715 u106 106),Z2140,Z2140⟩,⟨Z2901,Z6816,Z2901,Z2901⟩⟩,⟨⟨Z317,(R Z4365 u91 91),Z317,Z317⟩,⟨Z1346,Z5356,Z1346,Z1346⟩,⟨(R u46 Z2353 46),(R Z5794 u109 109),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z3027 121),Z7147,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4599,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1698 65),(R Z5462 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z5974,Z2560,Z2560⟩,⟨Z3430,Z7586,Z3430,Z3430⟩⟩,⟨⟨Z887,(R Z5095 u91 91),Z887,Z887⟩,⟨Z1969,(R Z5564 u109 109),Z1969,Z1969⟩,⟨(R u117 Z2740 117),Z6416,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4232,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨Z2212,Z5736,Z2212,Z2212⟩,⟨(R u57 Z2928 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4414,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1438 96),(R Z5379 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,(R Z5818 u109 109),Z2401,Z2401⟩,⟨(R Z3099 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4646 u109 109),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1799,(R (R Z5482 u91 91) u109 109),Z1799,Z1799⟩,⟨Z2639,Z6110,Z2639,Z2639⟩,⟨Z3540,(R (R Z7686 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z966,(R Z5148 u106 106),Z966,Z966⟩,⟨Z2008,Z5654,Z2008,Z2008⟩,⟨(R u53 Z2757 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4278,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1216 96),(R Z5289 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2240,(R (R Z5762 u106 106) u109 109),Z2240,Z2240⟩,⟨(R u121 Z2944 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4522 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1535 94),Z5398,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u79 Z2437 79),(R Z5836 u109 109),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u94 Z3202 94),(R (R Z7410 u64 64) u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u79 Z741 79),Z4690,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1838 4),(R Z5508 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2680,(R (R Z6232 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3589,(R (R Z7807 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5169 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2040,(R Z5672 u109 109),Z2040,Z2040⟩,⟨(R u117 Z2789 117),Z6662,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1077,Z5206,Z1077,Z1077⟩,⟨Z2079,Z5701,Z2079,Z2079⟩,⟨(R u117 Z2847 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,(R Z4341 u91 91),Z228,Z228⟩,⟨Z1302,(R Z5323 u91 91),Z1302,Z1302⟩,⟨(R Z2290 u106 106),(R Z5782 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2999,Z7098,Z2999,Z2999⟩⟩,⟨⟨(R Z543 u91 91),(R Z4567 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u79 Z1599 79),(R (R Z5444 u91 91) u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5865,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z793 79),(R Z5065 u109 109),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1924,(R Z5548 u106 106),Z1924,Z1924⟩,⟨Z2718,Z6340,Z2718,Z2718⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,Z5231,Z1135,Z1135⟩,⟨(R u46 Z2149 46),Z5719,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2908,(R (R Z6838 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z327 79),Z4374,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1358,(R Z5363 u106 106),Z1358,Z1358⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5801,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u121 Z3039 121),(R (R Z7162 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4613,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1734,(R (R Z5466 u91 91) u106 106),Z1734,Z1734⟩,⟨Z2585,Z6006,Z2585,Z2585⟩,⟨Z3473,Z7603,Z3473,Z3473⟩⟩,⟨⟨Z911,Z5103,Z911,Z911⟩,⟨(R Z1974 u110 110),Z5571,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2744 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4243,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1181,(R Z5270 u106 106),Z1181,Z1181⟩,⟨Z2220,Z5748,Z2220,Z2220⟩,⟨(R u121 Z2932 121),Z6953,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4474 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1469 u30 30),Z5383,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2406,(R Z5822 u109 109),Z2406,Z2406⟩,⟨(R Z3103 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4662,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1813,(R (R Z5487 u91 91) u109 109),Z1813,Z1813⟩,⟨Z2660,Z6142,Z2660,Z2660⟩,⟨Z3563,(R (R Z7711 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z970,(R Z5153 u106 106),Z970,Z970⟩,⟨Z2014,Z5658,Z2014,Z2014⟩,⟨(R u53 Z2761 53),Z6594,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4291,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1223 96),Z5296,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2245,(R (R Z5766 u106 106) u109 109),Z2245,Z2245⟩,⟨(R u57 Z2948 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4528,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1544 94),Z5410,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u79 Z2447 79),Z5841,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3233 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4702,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1854 68),Z5525,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z6266,Z2694,Z2694⟩,⟨Z3595,(R (R Z7826 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1016 68),Z5173,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2057,(R Z5681 u109 109),Z2057,Z2057⟩,⟨(R u53 Z2809 53),Z6678,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u30 30),(R (R Z5214 u91 91) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,Z5706,Z2083,Z2083⟩,⟨Z2871,Z6784,Z2871,Z2871⟩⟩,⟨⟨(R Z279 u78 78),(R Z4346 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u94 Z1315 94),(R Z5330 u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2294 u106 106),(R Z5786 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3003 57),Z7116,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4579 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1637 96),(R Z5449 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2505 u128 128),Z5869,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3388,(R (R Z7545 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),Z5076,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u46 Z1933 46),Z5555,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2728 53),Z6350,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4199,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,Z5247,Z1146,Z1146⟩,⟨Z2190,(R Z5725 u109 109),Z2190,Z2190⟩,⟨(R u57 Z2914 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4390 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1367,Z5367,Z1367,Z1367⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5807,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R Z3074 u64 64),(R (R Z7172 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z595,(R Z4624 u109 109),Z595,Z595⟩,⟨Z1761,(R (R Z5471 u91 91) u106 106),Z1761,Z1761⟩,⟨Z2608,(R (R Z6025 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3505,(R (R Z7631 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z916,Z5113,Z916,Z916⟩,⟨Z1982,Z5579,Z1982,Z1982⟩,⟨(R u117 Z2749 117),Z6486,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4251,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1192,(R Z5275 u106 106),Z1192,Z1192⟩,⟨Z2230,(R Z5754 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2936 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4494,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1473,(R Z5390 u109 109),Z1473,Z1473⟩,⟨Z2413,(R Z5827 u109 109),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7342 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4670,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1817,(R Z5493 u91 91),Z1817,Z1817⟩,⟨Z2665,(R (R Z6166 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3570,(R (R Z7775 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z984 4),(R Z5157 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2026,(R (R Z5664 u106 106) u109 109),Z2026,Z2026⟩,⟨(R u117 Z2781 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4303,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1231,Z5303,Z1231,Z1231⟩,⟨Z2259,(R Z5770 u106 106),Z2259,Z2259⟩,⟨(R u57 Z2952 57),Z7065,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4540,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1566,Z5416,Z1566,Z1566⟩,⟨(R u46 Z2456 46),Z5846,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R Z3258 u128 128),Z7480,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u79 Z750 79),Z4714,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1862 68),Z5531,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2700,Z6284,Z2700,Z2700⟩,⟨Z3637,(R (R Z7848 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R u53 Z1032 53),Z5186,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2064,(R Z5685 u109 109),Z2064,Z2064⟩,⟨(R u53 Z2819 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4166,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z1113 94),(R Z5219 u91 91),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2123 121),(R Z5710 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),Z6797,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4358 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1330,Z5338,Z1330,Z1330⟩,⟨(R u46 Z2349 46),(R Z5790 u109 109),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3013 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4586 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),(R (R Z5454 u91 91) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5958,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z7569,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),(R Z5088 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R Z5560 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2736 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4220,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,Z5257,Z1156,Z1156⟩,⟨Z2198,(R Z5730 u109 109),Z2198,Z2198⟩,⟨(R u57 Z2921 57),Z6899,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4402,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1415 u32 32),(R Z5375 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2365 46),Z5814,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3088,Z7202,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z639 79),(R Z4634 u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1765,(R Z5478 u91 91),Z1765,Z1765⟩,⟨Z2613,(R (R Z6098 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3531,(R (R Z7659 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z940,Z5137,Z940,Z940⟩,⟨Z1990,Z5584,Z1990,Z1990⟩,⟨Z2753,Z6497,Z2753,Z2753⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4266,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1208 u32 32),(R Z5285 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,(R Z5758 u106 106),Z2236,Z2236⟩,⟨(R u121 Z2940 121),Z7007,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5394 u109 109),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2433,(R Z5832 u109 109),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7391 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4682,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1833 4),(R Z5504 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,Z6206,Z2670,Z2670⟩,⟨Z3577,(R (R Z7790 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5165 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R Z5668 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z6642,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4322 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),Z5310,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2273,(R Z5774 u106 106),Z2273,Z2273⟩,⟨(R u57 Z2956 57),Z7073,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4554 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5423 u91 91) u109 109),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u46 Z2465 46),Z5856,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3263,Z7490,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z755 79),Z4727,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u53 Z1874 53),Z5540,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2705,Z6294,Z2705,Z2705⟩,Z3684⟩,⟨⟨(R u117 Z1056 117),Z5191,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2068,Z5689,Z2068,Z2068⟩,⟨(R u117 Z2833 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3935 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),(R Z5198 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2076,Z5696,Z2076,Z2076⟩,⟨(R u117 Z2844 117),Z6736,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4336 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),(R (R Z5317 u91 91) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2285,(R Z5779 u106 106),Z2285,Z2285⟩,⟨(R u121 Z2979 121),Z7090,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z523,(R Z4563 u106 106),Z523,Z523⟩,⟨(R u79 Z1593 79),(R Z5429 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2487,Z5861,Z2487,Z2487⟩,⟨Z3351,Z7499,Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5059,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u117 Z1907 117),(R Z5545 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,Z6326,Z2715,Z2715⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4186,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z5227 u109 109),Z1125,Z1125⟩,⟨(R u46 Z2141 46),(R Z5716 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2904,Z6821,Z2904,Z2904⟩⟩,⟨⟨(R u79 Z321 79),(R Z4366 u91 91),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1347,Z5357,Z1347,Z1347⟩,⟨(R u46 Z2354 46),(R Z5795 u109 109),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z3028 121),Z7150,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4600,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R Z5463 u91 91),Z1712,Z1712⟩,⟨Z2576,Z5978,Z2576,Z2576⟩,⟨Z3469,(R (R Z7587 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z895,(R Z5098 u91 91),Z895,Z895⟩,⟨(R Z1971 u110 110),(R Z5565 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2741 117),Z6422,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4234,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,Z5267,Z1178,Z1178⟩,⟨Z2215,Z5737,Z2215,Z2215⟩,⟨(R u57 Z2929 57),Z6934,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4416,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1439 96),(R Z5380 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2402,(R Z5819 u109 109),Z2402,Z2402⟩,⟨(R Z3100 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4651,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1802,(R (R Z5484 u91 91) u109 109),Z1802,Z1802⟩,⟨Z2649,Z6118,Z2649,Z2649⟩,⟨Z3547,(R (R Z7687 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5149 u106 106) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2010,(R Z5655 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2758 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4282 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1217 96),(R Z5290 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2241,(R (R Z5763 u106 106) u109 109),Z2241,Z2241⟩,⟨(R u121 Z2945 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4524 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5402,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2444,(R Z5837 u109 109),Z2444,Z2444⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1848 68),Z5521,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,Z6234,Z2681,Z2681⟩,⟨Z3591,(R (R Z7817 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5170 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,Z5674,Z2044,Z2044⟩,⟨Z2806,Z6666,Z2806,Z2806⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z5207,Z1088,Z1088⟩,⟨Z2080,Z5702,Z2080,Z2080⟩,⟨(R u117 Z2848 117),Z6776,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4342 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1310 u30 30),(R Z5325 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2291 u106 106),(R Z5783 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3000 57),Z7099,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4570 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5446 u91 91) u109 109),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R Z2502 u110 110),Z5866,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5066,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1928,(R Z5549 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2721 53),Z6342,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4195 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,Z5232,Z1137,Z1137⟩,⟨Z2151,Z5722,Z2151,Z2151⟩,⟨(R Z2909 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z330,Z4378,Z330,Z330⟩,⟨Z1363,Z5364,Z1363,Z1363⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5803,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3052,Z7165,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),Z4614,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1736,(R (R Z5467 u91 91) u106 106),Z1736,Z1736⟩,⟨Z2600,Z6010,Z2600,Z2600⟩,⟨Z3495,(R (R Z7604 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z913,(R Z5105 u106 106),Z913,Z913⟩,⟨(R Z1975 u110 110),Z5573,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2745 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4246,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1182,(R Z5271 u106 106),Z1182,Z1182⟩,⟨Z2223,Z5751,Z2223,Z2223⟩,⟨(R u121 Z2933 121),Z6957,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4478,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1470 u30 30),Z5387,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,(R Z5824 u109 109),Z2407,Z2407⟩,⟨(R Z3104 u128 128),(R (R Z7306 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4663,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1814,(R Z5488 u91 91),Z1814,Z1814⟩,⟨Z2661,Z6150,Z2661,Z2661⟩,⟨Z3564,(R (R Z7722 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z976 4),(R Z5154 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2016,Z5659,Z2016,Z2016⟩,⟨(R u53 Z2762 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4294,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1224,Z5297,Z1224,Z1224⟩,⟨Z2248,(R (R Z5767 u106 106) u109 109),Z2248,Z2248⟩,⟨(R u57 Z2949 57),Z7038,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z436,Z4530,Z436,Z436⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5411,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R Z2448 u109 109),Z5842,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3234 u64 64),Z7474,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4704,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1857 68),Z5526,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2697,Z6270,Z2697,Z2697⟩,⟨Z3596,(R (R Z7836 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z1018,Z5176,Z1018,Z1018⟩,⟨Z2058,(R Z5682 u109 109),Z2058,Z2058⟩,⟨(R u53 Z2810 53),Z6682,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4150 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1101 u30 30),(R Z5215 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),Z5707,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6790,Z2878,Z2878⟩⟩,⟨⟨(R Z280 u78 78),(R Z4350 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u94 Z1325 94),(R Z5332 u109 109),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u46 Z2299 46),(R Z5787 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3010 57),(R (R Z7117 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4582 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5450 u91 91),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5871,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3390,Z7555,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R Z5078 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z5556,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6366,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4206,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1151,(R Z5248 u106 106),Z1151,Z1151⟩,⟨Z2193,(R Z5726 u109 109),Z2193,Z2193⟩,⟨(R u57 Z2917 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4394,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1394,Z5371,Z1394,Z1394⟩,⟨(R u46 Z2362 46),Z5809,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3075 u64 64),Z7174,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z599,(R Z4626 u109 109),Z599,Z599⟩,⟨(R Z1762 u106 106),(R (R Z5472 u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,(R (R Z6026 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3527,(R (R Z7632 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z917,Z5114,Z917,Z917⟩,⟨Z1984,Z5581,Z1984,Z1984⟩,⟨(R u117 Z2750 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4252,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1198,(R Z5276 u106 106),Z1198,Z1198⟩,⟨Z2233,(R Z5755 u106 106),Z2233,Z2233⟩,⟨(R u121 Z2937 121),Z6980,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨(R u94 Z1479 94),(R Z5391 u109 109),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2415,(R Z5828 u109 109),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4674,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1822 4),(R Z5498 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R (R Z6168 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3572,(R (R Z7786 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u4 Z987 4),Z5158,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2027,(R Z5665 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2782 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4306,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,Z5306,Z1235,Z1235⟩,⟨Z2264,(R Z5771 u106 106),Z2264,Z2264⟩,⟨(R u57 Z2953 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4543,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1568,Z5417,Z1568,Z1568⟩,⟨(R u46 Z2458 46),Z5849,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3259 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u79 Z752 79),Z4718,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1863 68),(R Z5532 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2701,Z6286,Z2701,Z2701⟩,⟨Z3641,(R (R Z7852 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u53 Z1038 53),Z5187,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2065,(R Z5686 u109 109),Z2065,Z2065⟩,⟨(R u53 Z2820 53),(R (R Z6705 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z5220 u91 91),Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5711 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,Z6804,Z2891,Z2891⟩⟩,⟨⟨Z304,(R Z4359 u91 91),Z304,Z304⟩,⟨(R u94 Z1331 94),Z5339,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u46 Z2350 46),(R Z5791 u109 109),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3014 57),Z7137,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4590 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5456 u91 91) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5962,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,Z7576,Z3425,Z3425⟩⟩,⟨⟨Z859,(R Z5090 u91 91),Z859,Z859⟩,⟨Z1957,(R Z5561 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2737 117),Z6402,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4222 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R Z5258 u106 106),Z1161,Z1161⟩,⟨Z2204,(R Z5731 u109 109),Z2204,Z2204⟩,⟨(R u57 Z2922 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4406,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1419 u32 32),(R Z5376 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z5815,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3093,Z7225,Z3093,Z3093⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4638 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1782,(R Z5479 u91 91),Z1782,Z1782⟩,⟨Z2623,(R (R Z6100 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3534,(R (R Z7666 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z944,(R Z5138 u106 106),Z944,Z944⟩,⟨Z1995,Z5585,Z1995,Z1995⟩,⟨(R u53 Z2754 53),Z6501,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4270,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1210 96),(R Z5286 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2237,(R Z5759 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2941 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4510,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5395 u109 109),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u79 Z2434 79),(R Z5833 u109 109),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7396 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4683,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1834 4),(R Z5505 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,Z6214,Z2671,Z2671⟩,⟨Z3579,(R (R Z7795 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5166 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,(R Z5669 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2786 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4326 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z5311,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,(R Z5775 u106 106),Z2274,Z2274⟩,⟨(R u121 Z2973 121),Z7079,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z493,(R Z4555 u106 106),Z493,Z493⟩,⟨(R u96 Z1583 96),(R Z5424 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 Z2467 46),Z5857,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3331,Z7492,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z756 79),Z4729,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u53 Z1879 53),Z5541,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2709,Z6298,Z2709,Z2709⟩,Z3686⟩,⟨⟨(R u117 Z1058 117),Z5192,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2070,Z5691,Z2070,Z2070⟩,⟨(R u117 Z2834 117),Z6716,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3963,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,(R Z5200 u109 109),Z1070,Z1070⟩,⟨Z2077,Z5697,Z2077,Z2077⟩,⟨(R u117 Z2845 117),Z6745,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4338 u91 91) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R (R Z5319 u91 91) u109 109),Z1288,Z1288⟩,⟨Z2287,(R Z5780 u106 106),Z2287,Z2287⟩,⟨(R u121 Z2981 121),Z7093,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4564 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1594,(R Z5430 u91 91),Z1594,Z1594⟩,⟨Z2489,Z5862,Z2489,Z2489⟩,⟨Z3353,(R (R Z7500 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z791 79),Z5061,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u117 Z1909 117),(R Z5546 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,Z6330,Z2716,Z2716⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z5228,Z1129,Z1129⟩,⟨Z2145,(R Z5717 u109 109),Z2145,Z2145⟩,⟨(R Z2906 u128 128),Z6827,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4367 u91 91),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1349,Z5359,Z1349,Z1349⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5796,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u121 Z3036 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4606,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1726,(R (R Z5464 u91 91) u106 106),Z1726,Z1726⟩,⟨Z2581,Z5994,Z2581,Z2581⟩,⟨Z3471,Z7597,Z3471,Z3471⟩⟩,⟨⟨Z899,(R Z5100 u91 91),Z899,Z899⟩,⟨(R Z1972 u110 110),Z5568,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2742 117),Z6430,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4238,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,(R Z5268 u106 106),Z1179,Z1179⟩,⟨Z2217,Z5741,Z2217,Z2217⟩,⟨(R u121 Z2930 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4418,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1444 u91 91),(R Z5381 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2403,(R Z5820 u109 109),Z2403,Z2403⟩,⟨(R Z3101 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4656,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1803,(R (R Z5485 u91 91) u109 109),Z1803,Z1803⟩,⟨Z2658,Z6121,Z2658,Z2658⟩,⟨Z3548,(R (R Z7704 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R Z968 u91 91),(R Z5150 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2011,Z5656,Z2011,Z2011⟩,⟨(R u53 Z2759 53),Z6581,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4286,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1218,(R Z5291 u109 109),Z1218,Z1218⟩,⟨Z2242,(R (R Z5764 u106 106) u109 109),Z2242,Z2242⟩,⟨Z2946,(R (R Z7030 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4525,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5403,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u79 Z2445 79),Z5838,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3211,(R (R Z7433 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z743 79),Z4694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1851 68),(R Z5522 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,Z6246,Z2690,Z2690⟩,⟨Z3593,Z7821,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5171 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2052,Z5679,Z2052,Z2052⟩,⟨(R u53 Z2807 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1097 u30 30),(R (R Z5212 u91 91) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2081,Z5704,Z2081,Z2081⟩,⟨Z2857,(R (R Z6778 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z275 u78 78),(R Z4343 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1311 u30 30),(R Z5326 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2292 u106 106),(R Z5784 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3001 57),Z7105,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4574 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5447 u91 91),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5867,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3382,(R (R Z7538 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u96 Z803 96),Z5069,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u46 Z1929 46),(R Z5550 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2725 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1141,Z5233,Z1141,Z1141⟩,⟨(R u46 Z2154 46),Z5723,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z2910 u128 128),Z6861,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z334,(R Z4382 u106 106),Z334,Z334⟩,⟨Z1364,(R Z5365 u109 109),Z1364,Z1364⟩,⟨(R u46 Z2359 46),Z5805,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3072,(R (R Z7166 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),Z4616,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1744,(R (R Z5468 u91 91) u106 106),Z1744,Z1744⟩,⟨Z2606,Z6018,Z2606,Z2606⟩,⟨Z3501,Z7610,Z3501,Z3501⟩⟩,⟨⟨Z914,(R Z5107 u109 109),Z914,Z914⟩,⟨(R Z1976 u110 110),Z5575,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4248,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1186,(R Z5273 u106 106),Z1186,Z1186⟩,⟨Z2224,Z5752,Z2224,Z2224⟩,⟨(R u121 Z2934 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4482 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1471 u30 30),Z5388,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2409,(R Z5825 u109 109),Z2409,Z2409⟩,⟨Z3105,Z7307,Z3105,Z3105⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4666,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1815,(R Z5490 u91 91),Z1815,Z1815⟩,⟨Z2662,Z6160,Z2662,Z2662⟩,⟨Z3566,(R (R Z7726 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z978 4),(R Z5155 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2024,Z5661,Z2024,Z2024⟩,⟨(R u53 Z2763 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4298,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1226 96),Z5298,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2254,(R Z5768 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2950 57),Z7042,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4532,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1553,Z5412,Z1553,Z1553⟩,⟨Z2454,Z5843,Z2454,Z2454⟩,⟨(R Z3235 u64 64),Z7476,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4706,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1859 68),Z5528,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,Z6274,Z2698,Z2698⟩,⟨Z3613,(R (R Z7841 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1023,Z5177,Z1023,Z1023⟩,⟨Z2059,(R Z5683 u109 109),Z2059,Z2059⟩,⟨(R u53 Z2817 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4158 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1102 u30 30),(R Z5216 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5708 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2880 u64 64),(R (R Z6792 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,(R Z4352 u91 91),Z281,Z281⟩,⟨(R u94 Z1326 94),Z5333,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u46 Z2302 46),(R Z5788 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z3011 57),Z7120,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4583 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5452 u91 91),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5872,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R (R Z7556 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),(R Z5080 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u46 Z1939 46),Z5557,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2732 53),Z6377,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4210,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,(R Z5250 u109 109),Z1153,Z1153⟩,⟨Z2194,(R Z5728 u109 109),Z2194,Z2194⟩,⟨(R u57 Z2918 57),(R (R Z6882 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4398,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1398,(R Z5373 u106 106),Z1398,Z1398⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5812,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3076,Z7191,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z609 14),(R Z4628 u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1763 u106 106),(R (R Z5473 u91 91) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,(R (R Z6028 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3528,(R (R Z7642 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z935,(R Z5130 u109 109),Z935,Z935⟩,⟨Z1986,Z5582,Z1986,Z1986⟩,⟨(R u117 Z2751 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4254 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1203 u32 32),(R Z5277 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2234,(R Z5756 u106 106),Z2234,Z2234⟩,⟨(R u121 Z2938 121),Z6990,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4502,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1481 94),(R Z5392 u109 109),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2418,(R Z5829 u109 109),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7369 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4676,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1825 4),(R Z5501 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z6170,Z2667,Z2667⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z989 4),Z5161,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2028,(R Z5666 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2783 117),Z6630,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4310,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2267,(R Z5772 u106 106),Z2267,Z2267⟩,⟨(R u57 Z2954 57),Z7070,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4546,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1571,(R Z5419 u91 91),Z1571,Z1571⟩,⟨Z2459,Z5852,Z2459,Z2459⟩,⟨(R Z3260 u128 128),(R (R Z7487 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4722,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1864 68),(R Z5534 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2703,(R (R Z6290 u64 64) u128 128),Z2703,Z2703⟩,Z3651⟩,⟨⟨(R u53 Z1043 53),Z5189,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2066,Z5687,Z2066,Z2066⟩,⟨(R u53 Z2821 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z1116 94),(R Z5221 u91 91),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5713 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z2895,(R (R Z6805 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z315 79),(R Z4362 u91 91),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1334,(R Z5353 u106 106),Z1334,Z1334⟩,⟨(R u46 Z2351 46),(R Z5792 u109 109),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3015 57),Z7138,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4592 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),(R Z5457 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5966,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7579,Z3427,Z3427⟩⟩,⟨⟨Z864,(R (R Z5092 u91 91) u106 106),Z864,Z864⟩,⟨Z1963,(R Z5562 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z6406,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4226,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1163,(R Z5260 u109 109),Z1163,Z1163⟩,⟨Z2207,Z5732,Z2207,Z2207⟩,⟨(R u57 Z2926 57),Z6902,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4410,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1432 96),(R Z5377 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5816,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨Z3094,(R (R Z7226 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z653 14),(R Z4642 u109 109),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1789,(R Z5480 u91 91),Z1789,Z1789⟩,⟨Z2634,Z6102,Z2634,Z2634⟩,⟨Z3538,(R (R Z7677 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z956,(R Z5140 u109 109),Z956,Z956⟩,⟨Z1998,Z5586,Z1998,Z1998⟩,⟨(R u53 Z2755 53),Z6514,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4274 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1212,(R Z5287 u109 109),Z1212,Z1212⟩,⟨Z2238,(R Z5760 u106 106),Z2238,Z2238⟩,⟨(R u121 Z2942 121),Z7014,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4514 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5396 u109 109),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2435,(R Z5834 u109 109),Z2435,Z2435⟩,⟨Z3158,(R (R Z7397 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z738 79),Z4686,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1836 4),(R Z5506 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2673,Z6222,Z2673,Z2673⟩,⟨Z3585,(R (R Z7796 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5167 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2036,(R Z5670 u106 106),Z2036,Z2036⟩,⟨(R u117 Z2787 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4328 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),Z5312,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2275,(R Z5776 u106 106),Z2275,Z2275⟩,⟨(R u121 Z2974 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4558 u106 106) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5425 u91 91),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u46 Z2469 46),Z5858,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3335,Z7493,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z757 79),Z4730,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u53 Z1885 53),(R Z5542 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2710,Z6306,Z2710,Z2710⟩,Z3689⟩,⟨⟨(R u117 Z1062 117),(R Z5193 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2071,Z5692,Z2071,Z2071⟩,⟨(R u117 Z2835 117),Z6719,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25076 ok25076)
