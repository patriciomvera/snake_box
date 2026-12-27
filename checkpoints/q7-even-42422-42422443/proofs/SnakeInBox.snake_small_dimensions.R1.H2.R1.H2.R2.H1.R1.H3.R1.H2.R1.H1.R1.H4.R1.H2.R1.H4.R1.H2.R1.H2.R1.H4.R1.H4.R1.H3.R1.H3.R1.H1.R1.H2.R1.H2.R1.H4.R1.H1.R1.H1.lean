import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36935 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 120956346138646) (lf 90117)) (node (lf 8338730055520019054755) (lf 1080966174076698682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 963869282075770932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 1022425977802244128) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187973) (lf 3211601) (lf 7305793446681575456800) (lf 1187973)) (node (lf 12550774955) (lf 1080990363332509798) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114897932) (lf 139651802185806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986468854513834) (lf 6789041407241773760524) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10805715085) (lf 3383707) (lf 855780692532379696) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 1117018059967332380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832672917) (lf 1117010363385823308) (lf 14832672917) (lf 14832672917)) (node (lf 974899) (lf 127552744914956) (lf 974899) (lf 974899))) (node (node (lf 1270046982634954770) (lf 1008901982968873006) (lf 127556503011396) (lf 1270046982634954770)) (node (lf 1531963) (lf 102266258800686) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 9298194966416557129828) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020088513050675347548) (lf 6493974571253223391252) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335429) (lf 3457325) (lf 828747000140202010) (lf 1335429)) (node (lf 6641602578041397330052) (lf 138546787221511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 8855401024664405458996) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 15235055652) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3342687) (lf 91270471270436) (lf 10403029131)) (node (lf 103915728511147) (lf 1135001672419213340) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 136354743648356) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 81373255860236) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 1089564) (lf 936852088934760504) (lf 12013707411)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1135039055815114828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566565) (lf 6789122473134578204686) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888187405) (lf 1026919677798285317) (lf 14496284760) (lf 18143888187405)) (node (lf 16980091067) (lf 9297996778346138517550) (lf 16980091067) (lf 16980091067)) (node (lf 53332690018385) (lf 1022405085738827788) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114775742) (lf 8117360107336654782484) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 565253) (lf 3309881) (lf 10335535130) (lf 565253)) (node (lf 1035923583082487942) (lf 1144027563976278094) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159881) (lf 9371981916323250487348) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803301) (lf 15235153968) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 7674728330355460833316) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 15301640220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434513) (lf 1080966172667117626) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 7674584201973245181964) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777027746147745798) (lf 139646903238684) (lf 104466221875262) (lf 10256777027746147745798)) (node (lf 11363716797751741415444) (lf 9297996777246626889772) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66526963769369) (lf 9371954909019137376334) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 96766553096206) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819062927) (lf 13825064967) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 9150548926545760272430) (lf 17114325179) (lf 17114325179)) (node (lf 123709823844560) (lf 1022431474152505358) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195149) (lf 891794096388620308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598023) (lf 3211591) (lf 7231952427191074488352) (lf 598023)) (node (lf 15637749927) (lf 1026943869403299936) (lf 15637749927) (lf 15637749927)) (node (lf 1695947) (lf 139650460008506) (lf 1695947) (lf 1695947)) (node (lf 892971) (lf 1022435876628267088) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 936852087726800934) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 1080977167783411740) (lf 131403519221927) (lf 131403519221927)) (node (lf 132506252353737) (lf 9371954898024021098554) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 990895281510514700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893333) (lf 1026915279751708677) (lf 114361960628286) (lf 10268893333)) (node (lf 1515577) (lf 9371954890327439704108) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 9298194958719975735382) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456473) (lf 8560181040999756775438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625756950164750401552) (lf 16912523388) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 104465954111648) (lf 9298276001523035996206) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076773038304280612) (lf 1022425977131155478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 7305658333195195957270) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 6789122479731647971354) (lf 155655)) (node (lf 55528894341157) (lf 113258623778892) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 1135006070465986612) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 1022438072430329888) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1253521) (lf 3424599) (lf 891800693458386976) (lf 1253521)) (node (lf 12550758563) (lf 1135039056419192944) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 131955757547606) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 639588119208902668) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 3506559) (lf 107763951239216) (lf 14027071633)) (node (lf 132503030849709) (lf 1135033558256893980) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960776175764) (lf 1035951066443415628) (lf 120960776175764) (lf 120960776175764)) (node (lf 111830139851395718072385586) (lf 7010429358823966933006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269907) (lf 1116988373152940037) (lf 118760544075846) (lf 1269907)) (node (lf 11585104751532957843482) (lf 123156980039726) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2072797) (lf 9372063007504822370404) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 7231844334202947633172) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335431) (lf 3244337) (lf 103364428546074) (lf 1335431)) (node (lf 8412526040113757855876) (lf 963883579015348302) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093574) (lf 8412724202890844700724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642281) (lf 1022435873809694758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3490145) (lf 8117360116132747804708) (lf 11476787339)) (node (lf 103915728511141) (lf 1008901980485435420) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 136354877866086) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523751535) (lf 7674539165976971395084) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 102263507337244) (lf 107764488110136) (lf 1220629)) (node (lf 12148170915) (lf 11543347244) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1144052852273938508) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 8560027918612425900046) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478164982626875818004) (lf 1080962874132037637) (lf 15570108510) (lf 10478164982626875818004)) (node (lf 1135011022429913260) (lf 1008901980485681198) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555800609) (lf 124807187365900) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195139) (lf 7969822183543728963604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3473723) (lf 738678306127511584) (lf 1613957)) (node (lf 3288670247) (lf 1026938371710943318) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 9298276004821570879540) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899561) (lf 124807724630084) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 94567463469188) (lf 3391851) (lf 118758262374436) (lf 94567463469188)) (node (lf 26941189349415) (lf 16912449564) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395921) (lf 8855364999165921312826) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 7674593209172499939340) (lf 17114718415) (lf 17114718415))) (node (node (lf 963853893275631750) (lf 11543085061) (lf 108864268386374) (lf 963853893275631750)) (node (lf 103915996995749) (lf 1008900880974053420) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900407449987383320) (lf 9298194954321929224270) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114800375) (lf 936852086116188174) (lf 17114800375) (lf 17114800375))) (node (node (lf 104464343318678) (lf 15033475168) (lf 104464343318678) (lf 104464343318678)) (node (lf 12819341473) (lf 8486511175887282241582) (lf 12819341473) (lf 12819341473)) (node (lf 123709555343520) (lf 1022405086275698708) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162383) (lf 120956211920916) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3342663) (lf 828750298675085344) (lf 204817)) (node (lf 12416589993) (lf 1080987063388209159) (lf 12416589993) (lf 12416589993)) (node (lf 51132458688581) (lf 15301640268) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 15235416144) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3424633) (lf 891803991993270310) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 1035945568885194780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080978823360086160) (lf 9372026955618059157562) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506789224625) (lf 8117423153333391573004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780629) (lf 1080958477495304236) (lf 127556100358206) (lf 10805780629)) (node (lf 1405189058262892568) (lf 9298276000423524368428) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 136904298930329) (lf 9298276023513268551766) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 120955809267726) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813457) (lf 17046683655) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 117659824472116) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 15234940950) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 7969822184643240591382) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 87971265249306) (lf 286731)) (node (lf 95119098552483) (lf 123154228576332) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 8486430114392524308532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 1022413883442593828) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646745) (lf 3227993) (lf 936836689732173856) (lf 1646745)) (node (lf 24741897609229) (lf 1144050653720461432) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 125359358771296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 94560953008133) (lf 936845485825196080) (lf 1543675923)) (node (lf 11879686313) (lf 1144046255204073500) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 1035953265466703948) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 6124994650483552600078) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 12080685108) (lf 972891875030270032) (lf 12550627475)) (node (lf 103916399583387) (lf 136351119769646) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701903) (lf 9372063008604333998182) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 87970862596116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3391797) (lf 882790195668746266) (lf 1335443)) (node (lf 10847144904496058220550) (lf 1026933973664432206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 9371954894725486215220) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 1022425978875985968) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3424613) (lf 8560118002699601379364) (lf 1155085)) (node (lf 130304812916909) (lf 1008905279020367900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071970524325265550) (lf 138554572243056) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 6789122472035066576908) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182728842672787832836) (lf 123151744991237) (lf 972878680890736696) (lf 10182728842672787832836)) (node (lf 837768498751226002) (lf 125355869110316) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270018969750) (lf 8855401038958056620110) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072821) (lf 7674593210272011567118) (lf 2072821) (lf 2072821))) (node (node (lf 10805797015) (lf 1144013270325116980) (lf 10805797015) (lf 10805797015)) (node (lf 174830805049390) (lf 1144009971320061998) (lf 174830805049390) (lf 174830805049390)) (node (lf 106389051217826615441096736) (lf 124803965763596) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3383707) (lf 990895282047385620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3350935) (lf 91270202834976) (lf 581639)) (node (lf 3825541157) (lf 1117010364392734806) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 113262180548666) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579048063144) (lf 1859772) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961593089371192508422) (lf 3285391) (lf 6789194543922755797030) (lf 9961593089371192508422)) (node (lf 26941189316623) (lf 1116994970222805020) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 8265105217603160948794) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 792710506539778060) (lf 1974385) (lf 1974385))) (node (node (lf 3825410071) (lf 837764097751072812) (lf 14497054808) (lf 3825410071)) (node (lf 101716973625493) (lf 8265069181109560524844) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 9298276019115222040654) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 855762000834707470) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 8486529190285791756334) (lf 12685090993) (lf 12685090993)) (node (lf 811075) (lf 124804502634516) (lf 811075) (lf 811075)) (node (lf 3293455) (lf 6125039690877872898070) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598041) (lf 3457357) (lf 972880884343177248) (lf 598041)) (node (lf 1400875) (lf 1035953267547095140) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 17046683724) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 15235481688) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 3375485) (lf 127554489745446) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1144031961552699420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151171) (lf 1008919572671742028) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919390896) (lf 882782499087351820) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563942553) (lf 1144008872278605868) (lf 7969930296323065118788) (lf 14563942553)) (node (lf 12416622761) (lf 810743595539005486) (lf 12416622761) (lf 12416622761)) (node (lf 1802394) (lf 8855464099248444571744) (lf 1802394) (lf 1802394)) (node (lf 1121531563521933496) (lf 6789077440436839301140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1335331) (lf 963872583764852794) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 138550545711156) (lf 55530505150531) (lf 55530505150531)) (node (lf 8707908163813707907236) (lf 1022438072027676698) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244315) (lf 936852086653059094) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 792718203121172506) (lf 548899)) (node (lf 125906229436579) (lf 131950321729612) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 9371873829932193398836) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 936838889090973732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1006739467) (lf 3162463) (lf 120957017227296) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 94563100622876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912858300615) (lf 138553498501216) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 7010429357724455305228) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 98959536390149) (lf 120958090969136) (lf 1812127763)) (node (lf 132503030833297) (lf 7895990184446622285868) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1080990361923141708) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 7010456380421731205134) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521691) (lf 927840484519739397) (lf 13959413840) (lf 51129505521691)) (node (lf 855787295844155546) (lf 7896044228741662457902) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 9372081032898448162936) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 7010510426915794632724) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3178809) (lf 972862188216320026) (lf 1089541)) (node (lf 127005338427555) (lf 1117005966212005966) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 9371972909123995729972) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 1022435874480783408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217707533) (lf 3359079) (lf 12617809956) (lf 42334217707533)) (node (lf 130304812884109) (lf 622620) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412361) (lf 139654889193596) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 720652912501719052) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147957909) (lf 126452897726492) (lf 127555697705016) (lf 12147957909)) (node (lf 11363446580124630417428) (lf 138550008840236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526963769431) (lf 8412724217184495861838) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007221) (lf 846773496498749454) (lf 2007221) (lf 2007221))) (node (node (lf 12819112087) (lf 12482723847) (lf 12819112087) (lf 12819112087)) (node (lf 1564847) (lf 9371873826633658515502) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 1022413881966198798) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 8117423157731438084116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3227973) (lf 8117360113933724549152) (lf 1630343)) (node (lf 7046897705) (lf 1144031961552699399) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 126456320278586) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 1022438074980466758) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13892722831) (lf 3457393) (lf 96768163708966) (lf 13892722831)) (node (lf 97318524510375) (lf 131948912148508) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595529) (lf 9371909862027747311674) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992432) (lf 828739303558807564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 927836090164428844) (lf 882809986878046270) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 9298122878036193493036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043081) (lf 9298167937122211463254) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 7674728318260832927758) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10625756950164750401552) (lf 16643981317) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 855787295642878112) (lf 9298194936729743179822) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1859747) (lf 1022405086409916438) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 7969714098252183502870) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3408207) (lf 7674701306558673305632) (lf 1187975)) (node (lf 3959775267) (lf 1135032458745249797) (lf 3959775267) (lf 3959775267)) (node (lf 100344237589254090412032012) (lf 126457662455886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958059) (lf 15571116136) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3473789) (lf 101166881374256) (lf 9731956877)) (node (lf 62125695688745) (lf 1135030259721961500) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832836757) (lf 1144027563506122828) (lf 14832836757) (lf 14832836757)) (node (lf 958563) (lf 114358605185036) (lf 958563) (lf 958563))) (node (node (lf 32437539397651) (lf 11678048302) (lf 8560262135479863541828) (lf 32437539397651)) (node (lf 136901614280857) (lf 8855247898978539700270) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810525) (lf 9371981940512506298464) (lf 1810525) (lf 1810525)) (node (lf 1121530463204868280) (lf 7674539170375017906196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013838499) (lf 1026922978548154426) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 9150422829054728552500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1022408385615937568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522845) (lf 107762206408726) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 10067099670) (lf 155653)) (node (lf 1351717) (lf 1116994971095728186) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1008905279020564532) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 936836690067718176) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1253509) (lf 3244369) (lf 882793494203629600) (lf 1253509)) (node (lf 11611234443) (lf 1144040758115811430) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 7010402336126691033100) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 3408255) (lf 104465416306736) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 1144039658134208540) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443482261) (lf 1135024762163740748) (lf 16443482261) (lf 16443482261)) (node (lf 811091) (lf 5903624714399380570126) (lf 811091) (lf 811091))) (node (node (lf 1270046982634954762) (lf 1008901983103090734) (lf 936857580453101638) (lf 1270046982634954762)) (node (lf 34638576050203) (lf 11677564974) (lf 34638576050203) (lf 34638576050203)) (node (lf 12839492374438441746460) (lf 9371981942711529554020) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1711436586065756268) (lf 6789122476433113088020) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597573) (lf 3506477) (lf 101165404979226) (lf 1597573)) (node (lf 8412490009117514285188) (lf 139646903238732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 9150548929844295155764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 124807187578918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3375457) (lf 6789194542823244169252) (lf 11476770955)) (node (lf 97318390292621) (lf 1144008871808172060) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 138553766936676) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 82472767504396) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 229383) (lf 12617973816) (lf 10403111059)) (node (lf 3959857203) (lf 9297969755648862617644) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 1144046255204073548) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 7674566188674247294990) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521685) (lf 1026919680013271092) (lf 127557845188696) (lf 51129505521685)) (node (lf 12685058221) (lf 9371783754641110941742) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018337) (lf 1022407284762116108) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114710206) (lf 792714904586289172) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1155205) (lf 3359035) (lf 127553684439066) (lf 1155205)) (node (lf 1035923583015338118) (lf 1144027563506122759) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 9150666023434607001652) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 11812167728) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95117487743115) (lf 3260777) (lf 107763145932836) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 15435874332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1135009369000869946) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 7969732107153134878732) (lf 17114718439) (lf 17114718439))) (node (node (lf 1252047977019793414) (lf 783720902088310828) (lf 1044939579771912254) (lf 1252047977019793414)) (node (lf 103916265447603) (lf 9371783753541599313964) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210438467608) (lf 8855464089352839921742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800679) (lf 8560117990604973473806) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819030159) (lf 13825531982) (lf 12819030159) (lf 12819030159)) (node (lf 17114325167) (lf 9298122879135705120814) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 1022435872199081998) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 139269) (lf 3227975) (lf 7305739403486046912544) (lf 139269)) (node (lf 11879653541) (lf 1035951068658057312) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 13825065036) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 124808529166416) (lf 909411) (lf 909411))) (node (node (lf 1187857) (lf 3252619) (lf 12617826342) (lf 1187857)) (node (lf 105015240155279) (lf 1135020364117164060) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 9150611983537613340730) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 103363489021964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805780631) (lf 1026915281966759980) (lf 118760007204926) (lf 10805780631)) (node (lf 66524279119913) (lf 8855464070661142249516) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885001) (lf 9371981935014948159574) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 108861181181966) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319065) (lf 16912539772) (lf 1319065) (lf 1319065)) (node (lf 103366442483872) (lf 9372062977818008420398) (lf 103366442483872) (lf 103366442483872)) (node (lf 107598382910851810972958756) (lf 1022431474689376278) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211543) (lf 7010555464011580047382) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 846764701210902554) (lf 286727)) (node (lf 88253503491431971867082756) (lf 113258757996620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 1144013269854945332) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 124805307940896) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1384593) (lf 3473751) (lf 8560181050895361425440) (lf 1384593)) (node (lf 12550758539) (lf 1144046255673950320) (lf 12550758539) (lf 12550758539)) (node (lf 61029271347279) (lf 136353804124246) (lf 61029271347279) (lf 61029271347279)) (node (lf 7584194605) (lf 78074720927756) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 3539327) (lf 891809489551409200) (lf 14027202705)) (node (lf 11879702697) (lf 1144040757645852700) (lf 11879702697) (lf 11879702697)) (node (lf 134155184308372) (lf 1080987063388209228) (lf 134155184308372) (lf 134155184308372)) (node (lf 2023669) (lf 8559955861018387841038) (lf 2023669) (lf 2023669))) (node (node (lf 12550627467) (lf 1144009971790233646) (lf 120959567364166) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 125356003328046) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980386013) (lf 9298240003512342544486) (lf 16980386013) (lf 16980386013)) (node (lf 139104597410012) (lf 7674566191972782178324) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1204363) (lf 3260721) (lf 12617728026) (lf 1204363)) (node (lf 1368103) (lf 1008919572671741957) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8486511179185817124916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 15235072038) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3514795) (lf 8560081973902582349860) (lf 13624270987)) (node (lf 97318390243469) (lf 12080021532) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 138553901154406) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 693631314737446924) (lf 7584211023) (lf 7584211023))) (node (node (lf 29139004465171) (lf 9060319260) (lf 7969885253729721565240) (lf 29139004465171)) (node (lf 12148170899) (lf 113261241024556) (lf 12148170899) (lf 12148170899)) (node (lf 135254427492550) (lf 8265105228598277226574) (lf 135254427492550) (lf 135254427492550)) (node (lf 2040053) (lf 90169483231246) (lf 2040053) (lf 2040053))) (node (node (lf 10478164982626875817996) (lf 1116991671687872519) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 1035923578652557358) (lf 1564735) (lf 1564735)) (node (lf 53332555735073) (lf 1022425976460066828) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293443) (lf 8117396136133673811988) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3522875) (lf 90170691190816) (lf 122887)) (node (lf 3825541159) (lf 1026938371845161046) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 9372062981116543303732) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803273) (lf 124807858847814) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 94567664820356) (lf 3457387) (lf 120957285662756) (lf 94567664820356)) (node (lf 34637904994347) (lf 17046683676) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843418129) (lf 9150512904345811009594) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 7010555458514021908492) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 11543814188) (lf 13289095238) (lf 1253401)) (node (lf 103915996995733) (lf 1116987273641558060) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 9371981930616901648462) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 1044938477173276686) (lf 16712130791) (lf 16712130791))) (node (node (lf 104464343318670) (lf 15033491552) (lf 104464343318670) (lf 104464343318670)) (node (lf 12819308721) (lf 8855446057362144362542) (lf 12819308721) (lf 12819308721)) (node (lf 1013430876934635680) (lf 1022413882368851988) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211535) (lf 9932881940) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3375437) (lf 8560118000500578123808) (lf 335889)) (node (lf 15637815465) (lf 1135030259721961477) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 16107044940) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 1022438076188426328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3449251) (lf 114360350015526) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 1080981565829988380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670224) (lf 9298276008120105762874) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587536) (lf 855760901323079692) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416393365) (lf 1116987274514333740) (lf 7674737355146901635140) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 9372062976718496792620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843141784) (lf 9372062999808240975958) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641107641) (lf 9530228750) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843361) (lf 17046757502) (lf 1843361) (lf 1843361)) (node (lf 13624729795) (lf 123157382692916) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1022405086678351898) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326231) (lf 828744801116946454) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 738675007592628250) (lf 548875)) (node (lf 99517145063587) (lf 123154362794060) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768226848774) (lf 8855364995867386429492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1022418281489170468) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646761) (lf 3277145) (lf 114359947362336) (lf 1646761)) (node (lf 26941055082509) (lf 1144050653250650119) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364581849158054887438) (lf 126458870415456) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 94560953008135) (lf 114361021104176) (lf 1812111379)) (node (lf 132503030833321) (lf 1135043453861691420) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106587207) (lf 1117018059967332428) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 7305586271203111387150) (lf 2023603) (lf 2023603))) (node (node (lf 12550627467) (lf 837768495663366196) (lf 8560262142076933308496) (lf 12550627467)) (node (lf 105015911211163) (lf 138550143057966) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 9372081023002843512934) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 6789140490831622602772) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3424565) (lf 891797394923503642) (lf 1597587)) (node (lf 96218610196643) (lf 1035941172919189582) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 8486529193584326639668) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 936845486160740400) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42333143932939) (lf 3457381) (lf 101166076067876) (lf 42333143932939)) (node (lf 130304007577741) (lf 1135006070465789980) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 846764700271378444) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836929063844724740) (lf 123151744991239) (lf 118759604551736) (lf 10182836929063844724740)) (node (lf 1482805) (lf 126455380754476) (lf 1482805) (lf 1482805)) (node (lf 135254360244374) (lf 9150548944137946316878) (lf 135254360244374) (lf 135254360244374)) (node (lf 16980549813) (lf 747675609777618958) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805797007) (lf 1144013270459334708) (lf 10805797007) (lf 10805797007)) (node (lf 12819325103) (lf 7896134300734210031662) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600517664) (lf 1044959917515800588) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 103364025892884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3547567) (lf 6789194540624220913696) (lf 1171591)) (node (lf 7046766629) (lf 1135024762163740677) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 117660227125306) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 15235268670) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370723237347941498886) (lf 3375473) (lf 846773498109362214) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 113254932774940) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 8855401027962940342330) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129722499121) (lf 96766418878476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972893719) (lf 94563100622853) (lf 14765490268) (lf 5972893719)) (node (lf 103915996881045) (lf 8855364991469339918380) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 9372062995410194464846) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 8560145012202737745934) (lf 16577781975) (lf 16577781975))) (node (node (lf 53328528777241) (lf 15435874309) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685090977) (lf 9150611976940543574062) (lf 12685090977) (lf 12685090977)) (node (lf 1876195) (lf 1044959918052671508) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 6493974572352735019030) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598057) (lf 3490125) (lf 990895282852692000) (lf 598057)) (node (lf 3154485291) (lf 1080989263820882020) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 117661569302606) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 1044959922884509788) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 3391869) (lf 7010591507102250238000) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 1026943867054456860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 1026933971449659468) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367650955440) (lf 107761535320076) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14564139161) (lf 810743599364210734) (lf 936856480941473860) (lf 14564139161)) (node (lf 12416622745) (lf 7896017207143898185774) (lf 12416622745) (lf 12416622745)) (node (lf 14765605018) (lf 9371972933313251541088) (lf 14765605018) (lf 14765605018)) (node (lf 1121531563521802424) (lf 82473304375316) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2617548835) (lf 1008908577555300357) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 139650057355316) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 1044959918455324698) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277083) (lf 12617695254) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 96767358402586) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 136348368306252) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151171) (lf 8265105214304626065460) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498665) (lf 1022431475628900388) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812045835) (lf 3244383) (lf 1044923081460269088) (lf 1812045835)) (node (lf 11068532857727317475340) (lf 1008900880973791260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300559) (lf 139653010145376) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 7231790286609372577804) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422740499) (lf 98964972404764) (lf 11811930160) (lf 3422740499)) (node (lf 16174686377) (lf 8264925065921484406828) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 1117019159478976588) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 84671925010446) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 927840484519739399) (lf 127557308317776) (lf 15944730714125)) (node (lf 855786745484361882) (lf 8264979110216524578862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690051161) (lf 1022395190134030348) (lf 53332690051161) (lf 53332690051161)) (node (lf 115457101795695841518534718) (lf 91269397528596) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 106501) (lf 3211577) (lf 118757591285786) (lf 106501)) (node (lf 783718705347707014) (lf 1117005966346223694) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 8855473082258443518004) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 1022438073504071728) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3408231) (lf 7674701308757696561188) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 13825064988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434569) (lf 927843783054819386) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 87970325725196) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 131948911755269) (lf 882809993186279486) (lf 810731505810817156)) (node (lf 11363716797751741530148) (lf 139649520484396) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348761) (lf 8486511193479468286030) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 7674638246268285353998) (lf 2023543) (lf 2023543))) (node (node (lf 12819112079) (lf 12483354682) (lf 12819112079) (lf 12819112079)) (node (lf 17114325167) (lf 8265105211006091182126) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961569) (lf 124807187382286) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 104463537258516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 139271) (lf 3260741) (lf 792721501656055840) (lf 139271)) (node (lf 11342766245) (lf 1144031962157006934) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 131953878499386) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 124807858077766) (lf 909421) (lf 909421))) (node (node (lf 11745222795) (lf 3482023) (lf 8560118003799113007142) (lf 11745222795)) (node (lf 97318524510351) (lf 136347495530524) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353743) (lf 8412724206189379584058) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 101164465455116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825475609) (lf 963864887183458348) (lf 891817186132803646) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 9371909854331165917228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 9371954913417183887446) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 882783598598979598) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1297089471455658008) (lf 16644087928) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 104466222612656) (lf 9371981913024715604014) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876069) (lf 1022408384944848918) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 87970996813846) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3440975) (lf 8117423164328507850784) (lf 1253511)) (node (lf 3959775243) (lf 1135032459349426276) (lf 3959775243) (lf 3959775243)) (node (lf 100344827885064449117683724) (lf 131955220676686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 5903597691702104670220) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3506557) (lf 936852088397889584) (lf 10805715087)) (node (lf 62125695672361) (lf 1144037459110920220) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443449541) (lf 1008923970718318668) (lf 16443449541) (lf 16443449541)) (node (lf 958547) (lf 118756651761676) (lf 958547) (lf 958547))) (node (node (lf 32437539397643) (lf 837765197128482862) (lf 118760409858116) (lf 32437539397643)) (node (lf 16711622825) (lf 9150395804158429397038) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057741) (lf 9298240000213807661152) (lf 68725987057741) (lf 68725987057741)) (node (lf 1024123) (lf 693635712783958036) (lf 1024123) (lf 1024123))) (node (node (lf 11476983971) (lf 1026922978682372154) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512800755716) (lf 9297996781644673400884) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 1022413883174158368) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 108861718052886) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 127553416003606) (lf 548869)) (node (lf 55528894275619) (lf 1135009369000722437) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 1080962874132234292) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288167) (lf 1022431475360464928) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1384581) (lf 3260753) (lf 8560172043696106668064) (lf 1384581)) (node (lf 11745452195) (lf 1144040758250029158) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784587) (lf 125358687682646) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584194661) (lf 7305550241306580729868) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 3441023) (lf 7305793455477668479024) (lf 14026940557)) (node (lf 11879702701) (lf 1080990361923141660) (lf 11879702701) (lf 11879702701)) (node (lf 16443285653) (lf 1144031961552699468) (lf 16443285653) (lf 16443285653)) (node (lf 811059) (lf 6124985643284297842702) (lf 811059) (lf 811059))) (node (node (lf 1270046982567772170) (lf 1026916381478387758) (lf 114362497499206) (lf 1270046982567772170)) (node (lf 11585104751532957909034) (lf 113261375242286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843421) (lf 9298240002412830916708) (lf 1843421) (lf 1843421)) (node (lf 1711436586065756252) (lf 846764700808249364) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1138823) (lf 3522861) (lf 972880883940524058) (lf 1138823)) (node (lf 8412526037914533249156) (lf 139646433067015) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 9298122882434240004148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1022425978204897318) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624254603) (lf 3408225) (lf 7010555471708161441828) (lf 13624254603)) (node (lf 95119232770189) (lf 11677319196) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 139653278580836) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1105948) (lf 855785090578890808) (lf 12013723795)) (node (lf 3557187603) (lf 9371756731943835041836) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 1135043453861691468) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 87970459942926) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521677) (lf 1026919677798285319) (lf 14764720220) (lf 51129505521677)) (node (lf 16980091061) (lf 927837185985052718) (lf 16980091061) (lf 16980091061)) (node (lf 53332689952801) (lf 1022408384273760268) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204243271870) (lf 96766955749396) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1220741) (lf 3391803) (lf 6493992592248802672672) (lf 1220741)) (node (lf 1384489) (lf 1144027564110495822) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 9298239976024551850036) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 124807187726392) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 774698310208405636) (lf 3342697) (lf 891802892481642532) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 16107044892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 1144016568389828666) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 8117306059743079727116) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429659287) (lf 810742494416699397) (lf 12752224318) (lf 14429659287)) (node (lf 101716973740197) (lf 927836086473424940) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 9150611994532729618510) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800663) (lf 101164599672846) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771900466610318) (lf 14362386518) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12819341497) (lf 9371909855430677545006) (lf 12819341497) (lf 12819341497)) (node (lf 123709823844512) (lf 1044959917650018318) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260685) (lf 114359142055956) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204805) (lf 3260743) (lf 7969822190140798730272) (lf 204805)) (node (lf 12416524453) (lf 1080987063388209157) (lf 12416524453) (lf 12416524453)) (node (lf 1663171) (lf 14362001484) (lf 1663171) (lf 1663171)) (node (lf 909355) (lf 1044959922079203408) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 3375481) (lf 855775194974240806) (lf 1140973581)) (node (lf 105015105904807) (lf 1144027563506122780) (lf 105015105904807) (lf 105015105904807)) (node (lf 1080987069898670280) (lf 9371972912422530613306) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856689) (lf 12617613324) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393367) (lf 1035922481221517356) (lf 120959030493246) (lf 12416393367)) (node (lf 66524279119897) (lf 9298194935630231552044) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711884953) (lf 9298239994716249522262) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 114358739402766) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813465) (lf 17046683653) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 12080218164) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1022435872735952918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 96767089967126) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 7674566195271317061658) (lf 548871)) (node (lf 88255274378863047984037892) (lf 117656670355532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 7896134304032744914996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 1044959918857977888) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646737) (lf 3178841) (lf 108862389141536) (lf 1646737)) (node (lf 6862972516324592599178) (lf 1144046255808168048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784527) (lf 138552827412566) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 5682263784414951669772) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 95666437472263) (lf 8560181059691454447664) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 1117024657037197340) (lf 11879702673) (lf 11879702673)) (node (lf 134154915709076) (lf 1135030259721961548) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007267) (lf 81373390077966) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 1144009971924451374) (lf 13288325190) (lf 1269899)) (node (lf 94905178124557991190806554) (lf 126455514972206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001999) (lf 9372026979807314968678) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104597409980) (lf 7969714097152671875092) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1335435) (lf 3309873) (lf 855768597904474138) (lf 1335435)) (node (lf 10846892702916925472774) (lf 1008919575154917454) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 8855446060660679245876) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1022418282294476848) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3375461) (lf 96768029491236) (lf 11476885643)) (node (lf 130304007577765) (lf 837768490630152220) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 139653412798566) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584210991) (lf 84671790792716) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004497941) (lf 113258757996572) (lf 891813887597920312) (lf 29139004497941)) (node (lf 12550824099) (lf 117659287601196) (lf 12550824099) (lf 12550824099)) (node (lf 118761685827734) (lf 8412679181188222074958) (lf 118761685827734) (lf 118761685827734)) (node (lf 16712114357) (lf 846767998940528654) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478164980977407000588) (lf 1135006070465789957) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705583) (lf 1116988373153185838) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287299617) (lf 1022431474018287628) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 828743701605318676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3244351) (lf 6789149504627947126816) (lf 188423)) (node (lf 7046766631) (lf 1035945571099918422) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 9372080995515052818484) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803241) (lf 124808529936464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3506539) (lf 11006623780) (lf 1171471)) (node (lf 26941189349391) (lf 102259682131996) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192777) (lf 9298086856935755857978) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040714415) (lf 7674638245168773726220) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 837764092583575557) (lf 114361826525264) (lf 1677910037)) (node (lf 103916265447589) (lf 1135001672419475500) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 9298239990318203011150) (lf 14564384969) (lf 14564384969)) (node (lf 16712130775) (lf 12617629710) (lf 16712130775) (lf 16712130775))) (node (node (lf 104464343285902) (lf 15301640197) (lf 104464343285902) (lf 104464343285902)) (node (lf 12819308705) (lf 9298167915131978907694) (lf 12819308705) (lf 12819308705)) (node (lf 827491) (lf 124807187431444) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 127553281785876) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3391821) (lf 101165807632416) (lf 598033)) (node (lf 15637881001) (lf 1135030260326170720) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688525) (lf 16643981388) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 124809066037336) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3187075) (lf 118758396592166) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 1117010363385823260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906933904) (lf 9372062984415078187066) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919587504) (lf 104463000387596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563877013) (lf 1135001672419213317) (lf 891820484667686980) (lf 14563877013)) (node (lf 1405189058262794264) (lf 9372080991117006307372) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832722075) (lf 9372081014206750490710) (lf 14832722075) (lf 14832722075)) (node (lf 136904835801273) (lf 127552879132686) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 102259682131973) (lf 15100813465) (lf 15100813465)) (node (lf 1017924579749298371) (lf 126455917625396) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 9003074085041039229124) (lf 124807187480602) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 101165136543766) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 7010510430214329516058) (lf 286739)) (node (lf 99517413499043) (lf 125353251864652) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497987) (lf 9150512901047276126260) (lf 118210990497987) (lf 118210990497987)) (node (lf 1908841) (lf 124807187562532) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767374980) (lf 3342681) (lf 972865486751203360) (lf 7379454317793767374980)) (node (lf 11068262641749675245580) (lf 1144052852743716988) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364644900102929465358) (lf 131956428636256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 6789068428839538032652) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422724115) (lf 95666437472284) (lf 972874282844225584) (lf 3422724115)) (node (lf 11879686289) (lf 1144052852273938460) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1135032458745249868) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 82472901722126) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 98961147199493) (lf 118761215164496) (lf 18143888236565)) (node (lf 855787295844221098) (lf 139649654702126) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1576312652513853518) (lf 9298276037806919712880) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 14093884496544902529086) (lf 738671709057744916) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3473717) (lf 108861986488346) (lf 1597603)) (node (lf 127004935774371) (lf 1035941173053407310) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028807) (lf 8855464075059188760628) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 1022431476434206768) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 24740957921293) (lf 3506533) (lf 855787294299766820) (lf 24740957921293)) (node (lf 103915460010125) (lf 1144013269854748700) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 138555109113976) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 7010483400919983849484) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836931263069331460) (lf 123154362794012) (lf 120958627840056) (lf 10182836931263069331460)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 9298122896727891165262) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 8560036925811680657422) (lf 2007269) (lf 2007269))) (node (node (lf 12819112091) (lf 12482723845) (lf 12819112091) (lf 12819112091)) (node (lf 1564859) (lf 8265069182209072152622) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600452128) (lf 15234859020) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 12617678868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3178821) (lf 7674638256163890004000) (lf 1237127)) (node (lf 3825606697) (lf 1144031961552699397) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 123157785346106) (lf 15638143177) (lf 15638143177)) (node (lf 9150634525732254580904) (lf 15235317828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593105863934074886) (lf 3408241) (lf 792724800190939174) (lf 9961593105863934074886)) (node (lf 34637770743823) (lf 123151745384476) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901350691461164236816) (lf 9150548933142830039098) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129454063665) (lf 7674674273965792755724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 94566926090284) (lf 1540190) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 9150512896649229615148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 9372081009808703979598) (lf 136904298930391) (lf 136904298930391)) (node (lf 1144050661371723990) (lf 104463134605326) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 53328528777233) (lf 15436128358) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685025441) (lf 9371972905825460846638) (lf 12685025441) (lf 12685025441)) (node (lf 1892579) (lf 9932922900) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 6789122477532624715798) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3539277) (lf 103364831199264) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 1117018060839911524) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 123159127523406) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 127558583386206) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 3416479) (lf 8117396151526836600880) (lf 5436088337)) (node (lf 1450033) (lf 1035951066443415580) (lf 1450033) (lf 1450033)) (node (lf 14832836805) (lf 1117005965339246668) (lf 14832836805) (lf 14832836805)) (node (lf 1085497268139327664) (lf 891789698342109196) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7969822190145161576596) (lf 11678031918) (lf 8560226106682844512324) (lf 7969822190145161576596)) (node (lf 16711622837) (lf 8412526041208705155118) (lf 16711622837) (lf 16711622837)) (node (lf 14765605018) (lf 8855473106447699329120) (lf 14765605018) (lf 14765605018)) (node (lf 9187586568371679461560) (lf 6493947549655459119124) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 1008908580038639674) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 7896044232040197341236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074083391570215076) (lf 15234973722) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375389) (lf 855766398881218582) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 7010591495007622332442) (lf 1138821)) (node (lf 125906229469349) (lf 138546787221509) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486173379) (lf 8412679166894570913844) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 936838890701586468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812062219) (lf 3277151) (lf 10738188320) (lf 1812062219)) (node (lf 11068532859376786243596) (lf 1035922479140667420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131405666967751) (lf 126459138850916) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 7674512144379207122956) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 98965106622492) (lf 127555160834096) (lf 10134659219)) (node (lf 16174686353) (lf 9297942734051098345516) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 1135033558256894028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 6125039686479826386958) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 963869285229969460) (lf 120960775323736) (lf 51129237069845)) (node (lf 12685107381) (lf 8855274920576303972398) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051153) (lf 1022398488668962828) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114775790) (lf 7010555462912068419604) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 172037) (lf 3227961) (lf 120956614574106) (lf 172037)) (node (lf 8486285992611741450374) (lf 1135020364117164037) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9150620987438333214772) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 124806381682736) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 855774095462613028) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 14362001436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 963872580610654266) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 6789140486433576091660) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 138546786828293) (lf 891817192441036862) (lf 1237015)) (node (lf 11363716797751741530132) (lf 7896044227642150830124) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 66526426882073) (lf 8855446074954330406990) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523817079) (lf 792711606051405838) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111055) (lf 1089612) (lf 10403111055) (lf 10403111055)) (node (lf 2089151) (lf 8486466139891008454702) (lf 2089151) (lf 2089151)) (node (lf 123709890896033) (lf 1022425976594284558) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 882786897133862932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204807) (lf 3342661) (lf 8560081971703559094304) (lf 204807)) (node (lf 11879653543) (lf 1026943867054456837) (lf 11879653543) (lf 11879653543)) (node (lf 5302214667) (lf 136351925076026) (lf 5302214667) (lf 5302214667)) (node (lf 893027) (lf 15235334214) (lf 893027) (lf 893027))) (node (node (lf 13892706443) (lf 3539313) (lf 101166210285606) (lf 13892706443)) (node (lf 105015240155303) (lf 139646433067036) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573265) (lf 8855446063959214129210) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 855787292689154060) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972959257) (lf 1008900880973791237) (lf 108864402407486) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 8855446056262632734764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 9371972927815693402198) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 8560172033800502018062) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297089471455658000) (lf 16643981319) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 104466222612640) (lf 9298239972726016966702) (lf 104466222612640) (lf 104466222612640)) (node (lf 57731139018789) (lf 1022413882503069718) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 6789140491931134230550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3457359) (lf 855771896439357472) (lf 1384583)) (node (lf 11745468587) (lf 1144039658604183652) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 136353267253326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 6124958620587021942796) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3539325) (lf 103365904941104) (lf 11879456911)) (node (lf 62125695672337) (lf 1035953265466703900) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564237461) (lf 1035945568885194828) (lf 14564237461) (lf 14564237461)) (node (lf 958515) (lf 120955675049996) (lf 958515) (lf 958515))) (node (node (lf 10404224881745549475850) (lf 95666437718062) (lf 120959433146436) (lf 10404224881745549475850)) (node (lf 16711622809) (lf 9297969756748374245422) (lf 16711622809) (lf 16711622809)) (node (lf 53332555702301) (lf 9372026976508780085344) (lf 53332555702301) (lf 53332555702301)) (node (lf 1040507) (lf 84672327663636) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 1035930177802911802) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 9371783757939645825076) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1022418281220735008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 114359276273686) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 6493974574551758274586) (lf 90119)) (node (lf 55528894308389) (lf 1144016568860000314) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630151028807) (lf 1116991671688069172) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1022435873407041568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646725) (lf 3342673) (lf 107762877497376) (lf 1646725)) (node (lf 12550791339) (lf 1135039055815114757) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 126458199326806) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 7674485122781442850828) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 3473791) (lf 8560172052492199690288) (lf 11879587985)) (node (lf 97318524526737) (lf 1117019159478976540) (lf 97318524526737) (lf 97318524526737)) (node (lf 134155184308420) (lf 1026943867054456908) (lf 134155184308420) (lf 134155184308420)) (node (lf 679987) (lf 6789068429939049660430) (lf 679987) (lf 679987))) (node (node (lf 12550627475) (lf 1080959577006932014) (lf 972886377472131142) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 117659421818926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 9298276031209849946212) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690716) (lf 7010483405318030360596) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1204359) (lf 3178801) (lf 990895282450038810) (lf 1204359)) (node (lf 8412526040113556504708) (lf 139647037456460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 9371909858729212428340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 936839988602601510) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3473761) (lf 7674638258362913259556) (lf 10403045515)) (node (lf 103915460059277) (lf 95662612267036) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656582) (lf 131956831289446) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211047) (lf 846761401736445964) (lf 7584211047) (lf 7584211047))) (node (node (lf 801725406134829203) (lf 102258473926661) (lf 104465953177656) (lf 801725406134829203)) (node (lf 12550840499) (lf 102266124582956) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 1144050653250650188) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 7674584203072756809742) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237020685) (lf 1035926879268028468) (lf 127558113624156) (lf 51129237020685)) (node (lf 16980091053) (lf 963865983540887598) (lf 16980091053) (lf 16980091053)) (node (lf 53332555800657) (lf 1022418279878557708) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 7010591491709087449108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3440955) (lf 6789140497428692369440) (lf 1351813)) (node (lf 2751782949) (lf 1008923973335646294) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 9372026952319524274228) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 15235219512) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79174300680324) (lf 3359083) (lf 114360215797796) (lf 79174300680324)) (node (lf 1433647) (lf 16643981340) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8265069188806141919290) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 7010510422517748121612) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 810742499852582956) (lf 13154877508) (lf 14429642899)) (node (lf 101716973740181) (lf 963864884029259820) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048137830297584074776) (lf 9150621001731984375886) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 855787292823371790) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971266216078) (lf 15033171973) (lf 87971266216078) (lf 87971266216078)) (node (lf 12819341489) (lf 8412724199592309817390) (lf 12819341489) (lf 12819341489)) (node (lf 123709823778976) (lf 15234875406) (lf 123709823778976) (lf 123709823778976)) (node (lf 3326221) (lf 118757188632596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335877) (lf 3293511) (lf 8117396142730743578656) (lf 335877)) (node (lf 15637749925) (lf 1080987064797626464) (lf 15637749925) (lf 15637749925)) (node (lf 1663115) (lf 15033172044) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 13959454800) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3408249) (lf 104464745218086) (lf 2214731791)) (node (lf 131403384938639) (lf 1008923970718318620) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229322158224) (lf 9298239979323086733370) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507057660081) (lf 7674701295563557027852) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563877015) (lf 1080958476085460997) (lf 12751454270) (lf 14563877015)) (node (lf 1405154423310975000) (lf 9371981911925203976236) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930377) (lf 9372026971011221946454) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 118756785979406) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 113261777895476) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 124804636852246) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 7305739397988488773654) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 720660609083113498) (lf 155659)) (node (lf 88255274414891845003001860) (lf 123151745384453) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 8265069185507607035956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 15235022880) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1384601) (lf 3211609) (lf 8117504229121800667168) (lf 1384601)) (node (lf 1417261) (lf 1135043454465704056) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 139652339056726) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 136348368306183) (lf 108863462883376) (lf 1204243)) (node (lf 16174686383) (lf 1135039055815114780) (lf 16174686383) (lf 16174686383)) (node (lf 134155184144532) (lf 1144037459110920268) (lf 134155184144532) (lf 134155184144532)) (node (lf 2007219) (lf 5903633721598635327502) (lf 2007219) (lf 2007219))) (node (node (lf 1532059) (lf 12080021509) (lf 127556637229126) (lf 1532059)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701911) (lf 9298276032309361573990) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104597278908) (lf 720657310548230164) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1597579) (lf 3326257) (lf 104463939911706) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1008919575289135182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 9298167918430513791028) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487591464) (lf 124807187660848) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624369291) (lf 3391845) (lf 8117396144929766834212) (lf 13624369291)) (node (lf 103915728511117) (lf 98961147199516) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 136355548954736) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 83417800140907063963435012) (lf 117656804573212) (lf 114361557975096) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 123156845821996) (lf 12550824083) (lf 12550824083)) (node (lf 135254427492502) (lf 8486466157483194499150) (lf 135254427492502) (lf 135254427492502)) (node (lf 16980549861) (lf 7305658328797149446158) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164982626875768844) (lf 1135006071070359604) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 174826577149998) (lf 1135002771931103278) (lf 174826577149998) (lf 174826577149998)) (node (lf 12986944728738600517712) (lf 1022438071088152588) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 101165002326036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3309887) (lf 8560036935707285307424) (lf 319495)) (node (lf 3288670245) (lf 1117010364258517078) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 12482871354) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 124809066807384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961448974183116652550) (lf 3539307) (lf 127554355527716) (lf 9961448974183116652550)) (node (lf 34637904994343) (lf 1008908577555300380) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 9371873833230728282170) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372026984762097385646) (lf 8117360102938608271372) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797335) (lf 837764097616855084) (lf 13960183888) (lf 2214797335)) (node (lf 103916265447573) (lf 1144008871808434220) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885015) (lf 9372026966613175435342) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 7231979438893234110478) (lf 17114783975) (lf 17114783975))) (node (node (lf 104463940632718) (lf 15301910628) (lf 104463940632718) (lf 104463940632718)) (node (lf 12819243169) (lf 9371954891426951331886) (lf 12819243169) (lf 12819243169)) (node (lf 843875) (lf 1022438071625023508) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 84672461881366) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335897) (lf 3440973) (lf 855787294031331360) (lf 335897)) (node (lf 8560118009301034123428) (lf 1144037459580928096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140421) (lf 16912449612) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3219847) (lf 11140841510) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1135024762163740700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080987069898621072) (lf 963883575726948428) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8892402629997261095088) (lf 7969876222341210996748) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 108864805060676) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 6862999539014284247086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1802442) (lf 8486529217773582450784) (lf 1802442) (lf 1802442)) (node (lf 1121531563521933528) (lf 5903633724897170210836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813457) (lf 927843786880041018) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 131953475846196) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1022431474957811738) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 855787293360242710) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 7010555466210603302938) (lf 548883)) (node (lf 125905692565667) (lf 126452763508812) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 9298086853637220974644) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 1022424878559035428) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1138699) (lf 3342685) (lf 118757993938976) (lf 1138699)) (node (lf 11068532859376786292772) (lf 11543085084) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929432590) (lf 136354475212896) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315497005) (lf 846758103201513484) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570207763) (lf 95666571690012) (lf 118759067680816) (lf 5570207763)) (node (lf 16174686381) (lf 95669054717996) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 1144039658134208588) (lf 52232775720983) (lf 52232775720983)) (node (lf 135256306630834) (lf 6125012664882062114830) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 18143888236557) (lf 98964972601396) (lf 120960238452816) (lf 18143888236557)) (node (lf 855787295844221082) (lf 7600896323561772761134) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357932668993614) (lf 9372081028500401651824) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 14093884496544902398014) (lf 90169885884436) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 114359544709146) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1080977169192976462) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 9150611980239078457396) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 936845487771353136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143965709) (lf 3539301) (lf 103365099634724) (lf 42333143965709)) (node (lf 130303739076749) (lf 12482723868) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 139654620758136) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 7674566187574735667212) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147925139) (lf 125351036682245) (lf 12348801080) (lf 12147925139)) (node (lf 64324987297813) (lf 136350985551916) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 9371909873022863589454) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 91268994875406) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805764239) (lf 12483338298) (lf 10805764239) (lf 10805764239)) (node (lf 17114325179) (lf 9150512897748741242926) (lf 17114325179) (lf 17114325179)) (node (lf 12986944727638820388896) (lf 1022405085873045518) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3195205) (lf 7969786161343779700768) (lf 1368199)) (node (lf 7046832169) (lf 1144031962022789206) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 125356808634426) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 1022435875957178438) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11745239183) (lf 3441009) (lf 8560081975002093977638) (lf 11745239183)) (node (lf 34637770711055) (lf 125351037075484) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 9298122885732774887482) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 8117396131735627300876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 927836086473162757) (lf 15570796648) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 8855401020266358947884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 8855446079352376918102) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 7305793436785970806798) (lf 2039929) (lf 2039929))) (node (node (lf 1297054836503805968) (lf 16107217008) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12416589985) (lf 9150620984139798331438) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 15234924564) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 7231844335302459260950) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1106053) (lf 3359055) (lf 12617777184) (lf 1106053)) (node (lf 3959808043) (lf 1117018059967332359) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 125358150811726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 1859678) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3441021) (lf 8560118009296671146032) (lf 5436219409)) (node (lf 62125695688749) (lf 1080987063388209180) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482329) (lf 1135020364117164108) (lf 16443482329) (lf 16443482329)) (node (lf 974965) (lf 108861046964236) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 11677319175) (lf 114362363281476) (lf 1269787)) (node (lf 136901614280873) (lf 8486313017503677579310) (lf 136901614280873) (lf 136901614280873)) (node (lf 1654938) (lf 9298194964217533874272) (lf 1654938) (lf 1654938)) (node (lf 1121531562716496056) (lf 846761402273316884) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 1026922976333217797) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 8855274923874838855732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1022407286104293408) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 104463671476246) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 7969822186842263846938) (lf 1204357)) (node (lf 125906229502117) (lf 138547391594572) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 8486466143189543338036) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 1022435873675477028) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3318163) (lf 127554087092256) (lf 9597722763)) (node (lf 97318390292645) (lf 1080958476085461020) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 131956697071716) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 666609716973174796) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 229381) (lf 855787295641944120) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 9371729710346070769708) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151126) (lf 1144040757645852748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 6493974567954688507918) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 1008905279020367877) (lf 1044953867785846872) (lf 51129237069837)) (node (lf 12685107373) (lf 9150422825756193669166) (lf 12685107373) (lf 12685107373)) (node (lf 53332690051105) (lf 1022401787203895308) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204243271870) (lf 7674638249566820237332) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 303109) (lf 3277113) (lf 1044919782925385754) (lf 303109)) (node (lf 1035920284480454790) (lf 1144027563506122757) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 9298194940028278063156) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 11811971120) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 104464611000356) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 15033171996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412305) (lf 1008908577555447866) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 7231862344203410636812) (lf 16175194319) (lf 16175194319))) (node (node (lf 1252013892092182534) (lf 138547391594524) (lf 936853188714823742) (lf 1252013892092182534)) (node (lf 11363716796102272647188) (lf 8264979109117012951084) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 9298167932724164952142) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 8560081961807954444302) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819062935) (lf 13825515598) (lf 12819062935) (lf 12819062935)) (node (lf 12819325103) (lf 8855401021365870575662) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 936826794463068174) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 107762072190996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335879) (lf 3162439) (lf 96767761055776) (lf 335879)) (node (lf 12416524455) (lf 1026943869269082208) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 138550948364346) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 972891875365814352) (lf 893003) (lf 893003))) (node (node (lf 13892968591) (lf 3359091) (lf 855787294433984550) (lf 13892968591)) (node (lf 97318524477583) (lf 1008919572671741980) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595473) (lf 9298167921729048674362) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 972880883000999948) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5973155865) (lf 1008900883457245228) (lf 7969930293024530235454) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711950553) (lf 9150621006130030886998) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466033208) (lf 107761669537806) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1297089471455625232) (lf 16912449541) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104466222547104) (lf 9372026949020989390894) (lf 104466222547104) (lf 104466222547104)) (node (lf 107598678076773038304280644) (lf 1022418280549646358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 90170020102166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3178833) (lf 104464342564896) (lf 1646727)) (node (lf 11611234467) (lf 1144039658738401380) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939107644646129676) (lf 138552290541646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 6493893502061884063756) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 3359103) (lf 12617908272) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 1080989262411497500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449493) (lf 1080981565829988428) (lf 16443449493) (lf 16443449493)) (node (lf 974947) (lf 9396011020) (lf 974947) (lf 974947))) (node (node (lf 1270030489893355530) (lf 963865986829303854) (lf 13154107460) (lf 1270030489893355530)) (node (lf 1116994424494424216) (lf 9371756733043346669614) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057693) (lf 9372081019704308629600) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007675) (lf 6125039689778361270292) (lf 1007675) (lf 1007675))) (node (node (lf 12013887651) (lf 1080966172666970117) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 927840484519936052) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 124807187529760) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 118757322850326) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p36935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a342e687230ef6281c924898b04ee0c8c1c28843120222b447885df0f1211a4511524fa49e210a924ca07131609dc19183850d66492298bc045008e4c5a994c3310e2d22ce485927c906b22cc46d8834a64f010c023830904fa0afa992c297116223ac40f53238cf21bc2990c2091c294bf697e80748d7b1af43cf531f8086011c3768679057d4c7635d860ca6370114024850d0a1e14d42bc85aea6331b0418786ec917b174c98c487b917a23ac43d53198e5219042f6531786ea0d6a98ac54f0a554c4e46d88b2a623157c286530f9002077a986c6af0bf51ede47187b700e94b5626992d500e94c2e0b28094a61314940e65307a5ca4b8c3b95305911a1f8647687e08ad315a404a52e382de4b8a981c1d925d34ba43f25301911e1f5e47787d6a5ff10e42a452fda5ce1ed297dc7ff03c11f46416889f0fa14be608881408f8320f4414418383061f0297bc56925eb138c04a52f398be4b869708cb897e30c8c5f852f18e4a238647588e10e1120c647a8830a5df1f34448c8e311214bb63fd87c991da1f22975c89125d3238c3ff488b8e8e147444585fa91032204973c8ef0f814b960b892e3820e0252970c3ad17254b7e228876ea5bb042404a52db8f8223bc3f14a6194be298404a52d98a921ee603a87b911254b5696a87b6a5af224496ac8e311054b4e1e886ec9013238c4044a7f94fa29fc04a52d181fe0252967c17301294b3618e831b01294b2e18492c98d820bba963c24f04154b163a786c30f3d22264758888a58719c48d548c98d5612dc33588c909214b060b98269257f042c04a52bd90a6212a95dc30505d522fe46d88bea49319ac924884891ff23fc42187958efa1e543808384a57347c447852b782ee15da95ac8f511494ace2058e5c90ef240443b524b8b9e492a958c7430d5e1e4a957c67b0ae94ab620585faa5571a6c3c652a98afa1a5c05d91eca54f1cc43c752a5889e0252951c7fb0fdb23b43f652a190024a7e3dc8074907b238c41e529d84ce195a94dc4550129232646488f510f1210644f8840a533152c29747b18f62206a94bc6a90f254a5636086f09197232c33552938d7a1e72948c69d08c249fa947c7510f394a36205918ca4db0cb4197926d0aed1eb63d688f2a51712dc36d5289850e1a02943c0df09591e663be8798a50b1afc37552838d6a1e62454c6bd0f4513ae27588768f5f1ebc454523580ea48d41b7527b8d2a49ec3c95281831e15da93fc6bf0d01118e231845f006d1e063be878124a249f63be87430d5e1e522ffc5cf0bfd49ee9288786a4f3098412d85eea4ef17542ec823c918f1ec4463866aa4eb1e24939c66b11e22404463527190e622ac411526f88ce49b62328036a4d7063c934c5850ae1499e9268904a4cb175c2ec8036a4c70ed41cd52618e8a164c3c9487191b621c292fc68b096e116c05d847ca4bb1b6492dc8f311ea235292cd1af11a5495e35492558efa1e52929d07f1f7606847765251a47a23fa927c7b111e21e0a926c8eb117946d68da866aa497102c2ff488b917e236c445524991b6232a923c6610cd21b6c1668494a48b1a1c921c77b0f05490639885890f151e4e3be8792a47f162c398878aa47b2404478523b84761b1c11f523980ae08ec363920ca46f0db403a9235907e1ee646887b8a4670fa4212460380ae180c170823c86bf011c12d81f504490d561aa870f06bd031602182af018948c63eb818391de1ff20c0c183001e0602917c0ed03ad04860908716a45b001c004817ca4570c9c1ca5229888a127427452278e2614aa82ed22720a6096482e522784aa095c8355225808a05ac04a52238c0e112490c508583ea088a840d081211610bc8425081886a10ec84042e585ca0e4c0fd828ca433015c90c522180ae097c04a521f823e04ea90ec25506cd486e08f816b0275486611f8035084d485e02c84490129485684f86d52125484e15a920ea423047c1a8813aa41f010c062480791de201a905c0572415483612d805703ea08fa16ec2dd2411482e11f80210129482602b825d0481481e0098007000201d420687b310bf23b442f52058e92480e36583bb0f3d48061bd837d0129211e22980948cbb19743c488f10f62210c46f83850cce1c2232ec65d0cc21c241c288e111d6211a8ffc18f076a478a8fec5850abe17128fdc58523a147e6439866b0f5e23328fbc6cd096147d60c4818d006d47ce2328424a3e3240442151efa3a616ba275c90111451396272808d09d547b625a91eb88b611f28f4c6a323bd479e33f8576a27744ec76e8471227d479625a85b4a3c70a041cf8398a38f1a5c8e351e18efa0eb435b82770f3247341c451c38b9a1c9434891c2a3bf0e9c3c651dd864e0d72171c1c905c6071a8edc5d30bd947663f288e30f99475e1ba8358a3ab11343b751d3a35e228a8e8c4610add473e2bc8574a3931c8c34a8782908b1df48e487b111e246fc42287ad12061e5c3cc86f70cb61e0a8dfc3870dfa46fa8e6c903239723d442251c98efa210c47f83870e021e5a8e3c0bb053547161918384a38708242f251c1896a16ba8dfc3890cc21e0a8dec44f0cad46ee3e488ed10fd46e60c791b788c215da8dac8f5119146ce38d86930f0546c61de87a2a35f240447f51ad817606aa1f5c3eb085546ae2c4856e8ca3163422d840b0921193e32780930ca1) (ReplayFast.packedGroup 6 0xfea098c03d0261103e028840e88230144208440d80a21032209c05108251e5e3be87968bfb173c2fe481d91ea2072436c8f510d922be47a88ae8e13240438448b9920222e242dc8d110b5205646888149017234440547c591a21f12455c8d1118520ae468882a8f9f23443e7488591a22212432c8d110c9218e47188c090b3238c42c481391c6204a3f2c8e30fc91f6647187d890a7238c431483790a620da412c85310491fe642987f890e722ac43947f791561fda462c8db119522c646d88d8914323ac474483391d620ca44fc8eb1161214642888a0912f214444b485d90a2217244cc851118922564288894910f2144443486990a221a2427c89f109d20b644f882c902f227c40b480d913e20323d4c8ef0f51215e47788568fdf23bc3f747a791da1e9a408c8ed11311ef647688108e13237c384466b919e19aa3ddc8cd0cd501d63de80748f6b1eec03a47b38f6a01d23d5c7b300e9006e3d5801a8f531ea400d52838efa4a0a1c2c77f07090e363bf838c870f1dfc1c3438b8efe0e2a3c4c77b0f111e1e3bd8786a3671dec8d9479b8efa1e6a2f0c5cd0bc1178e2e685e28bcb17342f251f380b247ca9a2c69d2689482e2eb920aa62f1cb498b52cb84fa4b2a301c25d0c0548e612d9238a477015c91d40c58206031293cc5d324f148ce02c9232a4c31ad4930508584b64212172c0ad05c9486e022921aa4470984911521f808a487a9b9c0a1242508ee02b823a847b015c11e423f80ae08fa121c0570485109e02c842688570164215442580b21092211c059084510a602c842887d701641f5424180ae0902111c0470445032602180c8818f010c06342018bb208021f6c5d707d904ee022813a81c3014c07046138baa184a0a4c0550291032e02180ca8bdf174c2f745f38ba617ca308c5d50c21183e2ea860e8c1b1754306460b8baa182a110c047044108a60238228844b011c1124227808e089a200c049080147263bd91c88be3174c2f845f58ba617d27c3c0471f0d22f634c88bca64f1a74993527780ae49da9b8c4610d011e9e3d3801aa6df1cac3b8536d81561a029b5d11d222e1d6487c5369884e175c38b53678cfa1c5a9b2d077229e16b48a853638d5e17f29b0c27d01fe0414176920d057d47ce24c91f2a6bf1c34388876ea6bb014c02b82eca6b71ca49acc6410edd4d5e3488209052d4d5602c852ca6a7176433e8225057d4d462e685cf1b014d3e22d84b509294d3639585650ee54d1618c86bc9ac31d0c3a28d60a6773d5416890e6a3ab47542c8858f1a69475669f85931ab117b639491d50bd94c4680d81971da5493e7d78195204549263a6872b20f7153c3b94fb98e9a14ba3bcc72b26211dde3bb870b0ef13ba67748fb9034241ea905c447089a0fb22b4c5670ad1473e39587169f0f01f401482249d6b3ad47c381a720f522ce2b385c890971cac2b1876e8d7b1afc26f86f087671afc32584d90dd501de03b93190c6e4c9c4f08049117a1af43968375262e0c844a583b3139d210e425885311650ece34a8081010a020c043920b061e1b0439083b304ea210a4fac77b249d210e3bd89290f1223c44808843070a0e2c1d5817723ce0baa494c045009227d21d9c695010e021404080830766481418786c1140e24a417882eb07c219fc4c9c1b30aed24a6022804907564c4449446bd80ee278402488bd0d7a273c040808501064c6431b808724160c3c36083b30c2a0ee417582710cfe26dc4c887210b9a1a543bd82090646178499d88b1120223ac42188f707161e240bb91ce8d7b01dc993894a87670c3c36082870766482c175407793c2012445e8045008e01dc4c9872d06ea4c5c1aa8321074649241d586bd136e4d0c4ba52498ef6252c34a89b704ea0e14421890111e2273c3bd804500921c843c489f58af2143a4c9c9e100ee012445e89f50d7a49244b989a3132626c4346872104ee4d22924c9f50d7a278403b8049117a1c8c9248695268a26144fc8a7d04e64d261d69348a68b278403b89f5249225d435e9345008e082485f5249809222f44e7924912e94ad62db88f3a56a23ca924c6bd00ee49249a2c9b726870eb44f352498d1a1c8c35e80770086011c92493450d6e0c5c15f82710f0601dc4db49fd83d60f824fad34313c124a64fe89f5125215fc3c0534b862e0b129a4c6b70f071dec3c1534782ae48da99bc04500924cda3d8c7b110854d0e03b9342a68b1c8c3bd8049117a250c4a78963238a1a34927534393220eac3bd8049117a1c8c4db89cf12ea47143468843120223c449087890b0226f2924c049117a29f44b88317263e48f430a9249150501de03b872d064e4c5a03bc049117a0ed403b53418e56143a03bc04700864cf44e7899112ea252c346820904e64d0c14b897500ee0214010823b008e4d0416790a0a6871dec412885311fa47229a0c047217d4cfe390868d24854c762ea931ca67b0c5c14082be8d7b1d2435e533b8b9a22b440d85e1052e185417a86ec9043236c4105339a1723ed419a9122a66f157c28453358816396a803d0071f02066c7575333924215fc4e447858ef61e128e2c27723894cc67c8819b1d754c7631b874b26394cbe7c8932d9d76066c80844db8d7e136c378523d8c6e23fe35d86ec8f071e0c91e88fe90fb236c43e532ba6563acc0cd900aa65706540d08ea6a493)) (q (ReplayFast.packedGroup 6 0x1d94a7cc14929ef049438b54f5881a53ce43487d2a9e30a14a77c23929db1b1c17554eb822204ca3eec8410fb94a6e136929a845f17e411754e98e6a085ca73c6a10bdd539600380bea9c7059412f837e903317e4117841310d22062a70c7e1027d537e2f38400894b18042528424a9bb1f5ca6c54db84da05cc3b694a8a53700a4010817325351b8e22984ef0dbb1b8c36e8680a9b3068409854d78226065409854d58eda115432a94d50be901be42b87d700e601bc0988135002e081c1fc54d58eda52d434c8654a9a71cdc2fa44af90d21faa254c4a9095d53462d691a0a99f0fd442e87c6a99b195ca65c08f0ad55326887848f1e81531e08584eea98b02242b55211a422468aa61c13f002a08b2a60c449085152fe385850aa97b146c7ff54bb82e215aaa5cc6d5235152de049808b09d952d63b68656a4bb1a1c92e54b3886a1edaa58c251007e01340a8929ea95f09b422a876d0cb152b62b5872b0e961c5a27dc4fb0e2d52ae24f80e0a9530ca41bf54a7822204c2a52c13128aa2362a51c1f90449528612d823aa93f14940a4549d8eda0dfaa4dc7c50261526605080c6a92f109431984e8900b1ef440254958132034405f9493a5ce1f2aa48c12f28aa0502a47c7510f3d523604c80d2a91704640bf81410fca1fc2a44c09b017a521e0bf87ed0f7d1e568d791f10f2952163bf9483118a21244838794a9071bfc3829481a4aa51fe8e68384a8fb028ca3dc105018d51e61318224a4bb49743c452a580924a92a3bc7390a1951d632d9254a8e71d04646547181d2039c82a546f813a0342a36c0f501d63c7aa35ce571c5217e473754698e8649f493388d0a8cf1c4c29751bf888646faa32c8a11209518e15582228f031c843c05461a3a616d2a2fc6950f0d517641091c6a8b749443c354598202032aa2bd145079a448aa2ac7d70fc5514e07c80caa8a31adc3cd544f90660cf267fc4b519fd5136129929ea8971c4c1cd54498e361e123e2c7c50fb5510694f9440a88f4c142a254458d6e2f2aa21c73d0f2d51064498544a6cf4d9c1ca488191020302664c6930f0d330666484b5198150fe29a93caa87b1ce438b543b8d8a1d4c210860aa873115432c543784121c942f054358e021e6a9f2c39f27c950ce39f88e0a8631ccc1d2878ca85f1bf4330838aa85b19843c4542b84fa0b02a14c27d05dd509e104833a96c71a3434a8b62a84b1d249e45423843e0d72a10cc05096a304a915c32726ce48aaa0fc38f0e2d50762318680a7131cdc9c4541b8aaa5022a0cc7530e2d505e39b91daa7831ca49e054158e465032a09c6931a1550463a487a0a81f027c01b540d8d2a1e22a05c74b280550263a69402a80f1c8c3c454058e92500e39683750ee5500610f85ee85170a2c1cc53ff8e461e12384c70911e14ff695081d6a7f71edc3e653f98e364dea8ebc72d23ad4fde33f82c0a7eb097c12053f3811213ba9f8c32706b14fbe10f93ed8d4217d29f5c32307154fa613a8388a7cf14d41b0875ea7cb0a041ca53e38d1a1c843c453e185024f629efc21505794f063a593c0a7bb11c447d87f703554f6e45185b2a7b30e7491553d78c6a1dba9ead1ab0ce249029e9c74f0d861e729e8c6150c154f3e1ba87709147229445187ad235e4f363c4865b0f254f2e30a876ea78318d430586110cda1b1c93c93c104754f262af876ea78f494492153c58d8e182a9e1c1f904414f060fa85eea77f0fa421153538af64dec25a935311f54ef692192b9070d4eee7a28f6d0eb23d9a9dcc26104754ede090834702754ed61fa885d00e94ece43e8650a7631a7c397878aa75f111c224876ea75b238c9d5c75b275322e447253a786ea1dda2f6c6470bd94e963d688e6a747116c93a53a189ba17229cfc03308494e760b9856aa73709b432953998e3a18643ae539784da195a9cac2ef05e20a1411f5393905a1ed29c8c16b02754e3e090813aa71b427c84b875920d94e2e3da882d06014e2610f8356a38b47148d4538782821f843d553858e6a476a9c1c7490f394e063a3890727022412186c30d061602529c0c8bf1112234428e86150a6a1dda9bfc3bb26fb1b2c3d1537b8af64de63498788a6ef1d449014651896a19429bac2770f124d8e95c8388a6c31b2494753538f5e16ba9a5c5850add49d63bd827724e94cf60e883e0a61b095491b422984c608a297cc26b0ca54bde18a831101294b8e3da882d06054b1e349857b0f014ab629c875a871b09dc1c6527b84d6195a923c749120112a633b84a8a42343b42fc9188a38b44dc3ac91a0a37f0fa421349018d921e723d3c7a70f55232622d88c891eb1ae492348ef8ef649ea32ec77b0cb90c1e183936091db174c9a9488b8b9e222a475c4e125ed23a63bd91be8bdb174c2f648e38e8e4ab2328c6b10ca1237e2e7936291b71dfc8e248d9809a4be2468c5cf2619233e34e934a919b1a7499e48cb84d24b8a461c03f258d23060b5921087131dfc1c445df8b9a177a097c03d025d17ee2e785fa841b00fc106420f807e083a105c03f04150fde02083f687eb01041fa43f980820fe2060c03b018102f601d80bc817f00ec05f4141809a05020a1c04d028504fe026813e826700f409940cf8096033a069c04b01a5034602580d081ab012c06a422f809e08ba118c04f046108b6027822c826b00f409a43fb8082) (q (ReplayFast.packedGroup 6 0x31c015813aab171c4429755879cf239c43ac8e46960b2c1430c8afeaae30364256556d8baa176411f54fb8ba6176413382249ce70c643784df18102022c082810b11d9246e48d891d0129373e7388e690b5a383a6e4c44b080136be189826d0dd926ae02289aa961b2c045868617160d0fee03a885d07f5367e225940090870eb442188da9b3b36747048daf0342065c6e7955d1be136766e48da10332068c6cf955d1b3937260d2819f034e37acaae8dc89ba739cc0cc8dd2a803041427753af8f6e55ea9c9d39305fd4cd608284e6a5bf1c44386845325bd39b6388870d275d396e0c6818924c9243e38886750cf6175402a805300b2298c29984b1148e243c5174df384ca08926f3ce5b1cda14646f34dd39be639cc0d181a51ba636cc4d5c11f01424992487c593266922ae354873d24a91f7e39b940089f7013427d8f148f731ee42a1462d8cda19cc177450590ca224a27dcdc700a2013c7b18f37121e181c30484fb0a0a1dbc3b8852529f514166e3804f1e6e01447b1890f0c1213eca7b850513ba3d9a282c5050bb61f7c0278f3729c63d146e380511ec6243c30484fb29ee181c7b685f700c2017c3ac862d1156224cac69571029114163ef804f1e6e538c7a28dc700a23d8c487860909f653dc3038f6d06be3cac2828f670eb226acab6957f866a04ec78649a583fa0cc2282c04f1e6e371c0288f63121e182427d94f713b913ee0288f63009e3cdc48786071eda18243ef8dc70e1e1cac39a94e306be3d1479585051ece13ec27f8f5f134a3c32abcc35f2ad6527e35091da921f013c79b80511ec6371c487823f006207f4a4f95812af20522a4fc0511ec6013c79b890f047e00c44ee8f67241a3cac3ef872b0e6a538c7a285051eda112432a45058e6a1cac53b87591ebe26ac28283351e1927760b3949e921f013c79b920d1e5601447b18093011e243c7b38525084e00cc0a4490f809e3cdc12f8f4504c23db404787df0a6a1d643bb89ab066a3c34447c11d02751f7e0278f3700a23d8c6e387390fbe223c29295811ece07f4487823f04c2097c4ee8f6c921f01447b1888f009e3cdc2928f670fbe181c7b6890f04be27767a2875913b951de0bb9268921f01447b1888f0e7251dc292957f1e4a56147a281e7121d51de0278f371b8e01447b18739111e56040fe8525011e058c11f957f1e49223e0278f3700a23d8c447947702ca059cabc8f451ece181c3ac8f6c911f0ccc004805d28ee04e4ab88f0d111e1f5c0995477a8ee1ce40278f3700a23d8c6e39586aae30174030816302ce3c947b395710a911f7ea3b87390666013c79b80511ec6002402e8dc70eae562c78681330fbe2254ac692232b0e05940b38776ab1b01447b1805d00c2144429285451ecd562e08e8161029255ce39c9581068e4922a3bd57300a23d8c223844328ed55ce048873900a23d8c6e3811d2b163d141a39572ab1701447b18447012602440468739121d29de3ac85dd14ed5626006805d00c2150c1fc885b90b6224a4d2c3350bba2692ac3c149006653dc3048426ab0b0f4c7a6558388c212b2487c04f1e6e01447b18dc7121e08fc01881fd2ae756040a4490f9ece013c79b80511ec601546e386070c1255cc7b694f70eb205244878419012956062948716aaff01447b18dc70a521c5c2888f672ae2013c79b86072ae63db4abf87591e8a538c1a18f4caaff016c02e80610a8e55f6448957b8ffe077aabcc091011e4862abbc25f047d55d608e8161029155ce30386090edd55c62d18f6aaadf0224273556d82c2059478683351e8955ae0fa8220aad3040c90750d385ae434aab3c25d04d618425bac7230e422dd21cac32d05120e52ab2c1690275558e30993b90c1555862fa826723b5557e26384bd174955760b6921eaa6b1d24a9a555b8212042c1ef50fd9dc642dc14990fcaab31b9c3708680aaaf015402981ceaaab063c936d26d2501554e1db88a8aaa31bcc1eb8776aa9f480404a864d0eed55360c78570aa97153ca0455498baa1d4ca1e55478f9e1fca37ad2cd0de71bd433686f291c7173c47152418d364902aa2c789274a1d6aaa1c7510f414eb635585cf0c3a4eb2aa0c8b911e154fe47c88b10dad49b62bb846724d94bee3db92faaa7b116c2485281a502063c33f839aaa774f1c3c955398f5a490aa9bc6230eb554d61db879e915f22bc2f053a98eb64ea42fd55339142235a2abc7530c1507960f285570b9154c60bb8574a8cb519492a53a183d24e8245ac873116954be2278400aa5b18d43ba552b881649842c9890710fa1242a94c6990c8217bc1a88776aa4f0fbc23b478f874a1e3aa92c6a90d12131c36b552384ea0e12a90c7ad0f0d547e30a82f50db1547615e82c3062a031a9c0c46508012eae33f856e96e31c4c1ab4aa7954e1a1c3c392430b021bec38d872316e22ea45d691fb0abe0dd45d2941b28162e9c5d592610816164c9c0550faa1e241aa8dc6870f0d546610f86a1057922be45788e6aa2f46bc92a4aa7954e1a1ca8ac57b0f0d544e3ff81d691bb209446e55118afe1e1aa87c8b10db12a9e3438aa6aa1b1c8c9214aa7954e1e1a92cd2590f25542e0c78396954f15fc55354018d425002a84c57923a1541e32680770129541627284ef01fe12c2a81c1252a031d9c3b08716a9ff0b5c11654fd866a082aa7dc1650ed6) (ReplayFast.packedGroup 6 0x54ae2cf95caaa530274af4472d8e5a54a2a6ac6b52a55533613694d4a9071154a6646638cc6520a476c66f11d95a5e0ab9696a5bb015496e566f84d259baaefc1572bbd57ae07595eaabdf03acaf755e78876579aaf0c1532bc1571e07e95c69b5f1a746d754d982aa5362a4ac0e5292908be126822ea9fb0944a7e54b584da52d29ccc73f27315ae60b396b8ad53099cb5454df88a6537a300c4490c01581e0b89606868b09941a2549d84da5272af8c44f2be158e61309638abfb16fcafe4df18cde37c2adbc1972b6d129622484a491c71ac4471548d81ca5232a31c26328c551c60759470a8db03dca364b638d0e2d8a46fc74311bd23660a688d891a31d0c46848c1808a2302b65c0e90602567441340a981fa02a227dc04b09f556ae07c95aaa7df1cdc9f753bf88864efa8f9c44523e548e60fa9238a467110c9195085808e4212b64c6cd01be0bcab3fc32b2cfd50ae184942aad8f4af447e8784ad8b1d2494956c3a3e20e12b60c65b0cc25202967c269259d5afe363860ead7b1004017920ead77098c110485b82a60f9c28c83f910b61512b5cc52702915ade08280caad6b1cd42f945058a0a150ab59c75906d95ac602681530f6d505e110941704455abe12685dd03e60832b56c7290bdd4db607e80e101524db2069c01301a55aae33884acad5317a411256a784b25a960af87b6ad471a7437756a1808221643db800d07e95a7e0819664ad3b039404c848d0b4a57bc8dd84cead3719e433f84b0ad331ba4a635697866a04d2b4ac10529315a4e23a9494ad230ee4174568f8ffa075ab46c66d0cf20af2b45c3032d1320ac40056878e9a14ca423c0ff01c102be1358846815b02bc0568680ad0b1cd4b2d5683821609ac374831ead03042427746018c021274212567f865200dab3ec035044552860fa94a0acf703fc27352dd82c64b72b1dd63b07e959e622d8476acef496c36d56758e9a14aab39c5d70baa1c442959671888a1092abdc0e72af559be13283d3057559b634d923eac8351bc08c9640a98b1f243f080d1001e04fa178c08d29890ba6178867905d159ae13e83050c5a0b02b34c6370eed599e47c93130bc95996050920eacc71a1ca8656618e3654eab2fd1d51afd1f560bf87ed0fa930de0888c36ac1f10dc1f384872c1d529e0a694a6acbb552409d4547a53e224c2a3565b8d3217ba1b5c36b2cb34ebc09f565788e6069c04c80e5017d0a961528680ac4b0f9cb125655890e5892b29c59d0b2959460f9822cac9f010421b929e8307060c05f564d888e0252af5c09d2bd5592eacb8ca6ac930414aca5647888a127c211530182624c042a2562b8da21392162c09b2c550aee15d8673058959161998366ac8705042578410ac83476409f563f82e22202b1ec605047d58ee42d8542a93b05cca4e56398c0e08fab1bc19b2c5158d6110949f04495386a7081d6ac6704040635631825e58be91881d6ac5b0404907562b81e211c405f5629813602faae5c1552b95589e23795e4ac4b10c42065303829e4c0c0a0562384da0252b10c15104b2587e09f836d275f21043f44c37829a4ebc61b561d81320394068561b8c82586634c86ecac2f111c21156158ffa0782ae5c1112b95584e0918148ac23027c07c80c6ac1f146c206560d84ce485ab05c11d13b921fe267888310fe21643e483f500260342b04c6c90f45581e22885bf0ad552ce02894b2ac0b007c0138094ac0707e41985601803a009404a47dd8fba04d2a67c017001e11d4a6780beabff11d405f55fd88a2042427355fb801e02faafcc74d0e96109aafbc05107ce4ed21a2c3450449535e0aa94d6abeb0d3c90d40a38146029434055f3807a07843fe87ff0fae1edc0048130abe317a420055ef891a0342af6c2d7019d55ae12d956aabd7122406855e985a2033aadec03d2b79579e1f385f9081d39ce34e8e728b17162c95348818086040404a44d1886e03ac238809911021342250c49b09421a02af2c42f07ce10341fa885710c1578e38d9242abc314640a055df82260cd409755dd811e02443038656853b092c1b34295852a198414e52eb83b24bac2a155db809e57663da884106cd575e40b8230a89b00fc0a9804d08825132aeac15902624c042a155d384a20d9aae8c02f01c1573e2a7872b0a1957360a68111033a52929d7d45502610016432929f000a103216dc0f3275d02a605482db01c1572e0d195c983b248c409848478216211aae3c2df047a00b407055c5808210e494f51df813a033a73ac6a30e1a477a737ce6f0b4639d2722c15b246d37366e68e44ab87039c6e055c1829a30de088813e986b185c68d4c338ba617546198c370c3a30d2adfc015041556f694f87db026156ee0238043058556e694f8759107e0dbaadbc0ed013602f2a3cc5d30bb251e2adac0f701d23702621cc43187937366e683351c2956ce07f809f018d56c6020803f1c2d36b607680f51b5956be0128079018d56b61a88df2ab57027c07055a98fce0502ad3c6e92735569646288490715568e0a093050a85568630e862315f9310e30b8c42ab3f039494f559b832e566a447c161111d56763e480ceab3703b404d80bd0307060c0ec54e1a9c21fea6f9c5d30bb237caaccd5971ade188c6ba55978c3218746b855958056031aac9c14f02815646028804d1bc1563e07992e2ab1b)))) (q (q (ReplayFast.packedGroup 6 0xaf2c02c2bd28fb51f4b7457ed896a5fb2c01c0df07720c143669428b0030ee48b357ff8a7216babf6c57d2fda47b2bfec30f077227f2bfdc27d0d820c2417551eb81761a5c8f557f98a5e5fde3a99232afeb0ee417557f3a4661432bf8c61d11c55fbe2c48570afdb065c2da41dd87720772bf5c1770ae147062c891c0afd3108429957e78b2212f42d757e58d6a164c3cd57e387720722bf0c1bf0a655f7e33886770dd95f76b0882ecafb71d4c363860cafb3022c044837e855b1d4c20c852a853f0a7c15686808aa71aec30741e583ca17242a992cc8c1718e43a986bb0832182ab66c30f2d995cfe0e381c9077256aa898c67f226156763ad86d70a6a5cfa92fc7530a5d155e22d84b724be4a2c36b847d04ae185405b80b30aae0bfc20188272b3a124abdec75328325ef429557d784e60bdcb8357d5ad824f1abe9c2772f9550662ea94188aaf1b1c2ab57d18966125abe7c7fb03b55f3634e86ecaf970e1495c87888c671aec31957c990660ceabe3c6870f115f16044831e8e13173438493e2af87106c1f657c18d521ad469e544fa89e23dabdfc3052f595ef6194926f083e47d2b7ac3052de95eee132968d1b5d077606f97ba83b7076c03481dcaf771b34a1d84212d3612a41778453061e531aa16d1cb0f5a50b41c257b9a6325ede174826127295ed60b281488c671a6431957b388a6139abd8c2772f195ebe90682eaaf5b09f4a8c57ab8efe09d4b82c45b2e095bce36096f2af53098412057a78c3a17eabd2c73d252d1eee34887baae1709d4345970aaf47473445557a18baa193c73c579f814258cabcec323067d5e6e1b083e0af330824a1b8835906a0cfabcbc3230e7a52061d686b704ee5202bcac0df0d9a4a1c33f82eeaf2747c44565791a91e5e3e33b856e8c6718cc376578d8d72116c463578b862e0f7abc4c30f05d15e1e06f81ccaf0b4ba40a157838cf20b02bc0c69923b55dfe34e82bea8eb51d43c4577dab56072ab70d6df2dc215babbdc69d05815c5e2e79716aef31864a1b45ff8d5e17fa9a4c2750d2a4d229b1d3630f095dde191976184ee0e2a6b7c6231add1cde39b976106b55dd619187092a195dce34288c4ab8f0974ae356d98b9e5b62bb8c25d063d5dbe6868d3f096e35eabb5d76b18054a3e2b78677251d5db68a891570eb2448aaddc67f08ca119cadd8036aed730b425b8c0eaed31d4438b57678b9e1ac4939434986921c5a40dd1af10355d1629781bf2e8a15dabb2c047008a0d72bb1c6b508b65212bb0c21d043208f2bafc0df05d15bce18496f2aebb063c143575b8d6e4952b63c6b72d8d545e3548687278d199e35b951711e1198e3338662adab07340e480a701c15b1e35a8bb4a5135b1c46d52658d824a22060c09901ca03020c9c6c12da906460c9819124c95d6684c8fc903423bf2940c3c125015d5e1c88680aeab18cc37757538d26341a9bbd37716595d46b7e9562a6ef4ddc58b46c38d86182a8fcd1f92cf15d3e45888a6ae9b1a7c2fa574b8092011c2fa574983ea0afaa19c5cf28655d1e30a86ee906f20dc47e5745a4de5d0e33d87168a8f11042a3570bae160e2a937c32924dd5d06b3f8716ae7f12cc2e1573d8aaa3ee2b9dc7292ddd5ce621f87b6ae6f1b3425657358e96182ab99c45b11894e8e34986b927455cc624385faae5f4b14599572d8cfe0afa40ac22d102a1f9ab80c6a72e015cae0fa823cae531a9c30e873f0bf95c9e3a8852aae4b4bb40ec4183813603b40cb8182ae47044c09757218c3a1cfc3ae480390a2200a994c033006a4ca2b8fc4b72cf15c762309286842b119c232967f006e08541ab571b8e7e17eab8cc5cf0d622312b8bc6b1118d5c563559712a6e31b349b848dd91ba1b6ab89c4b70dad5bd613e96f52de648e415e56dd86525b72b88c6c30e9e1832b6ec27f2db95c3e023804305755c3634486851a29508e39b9422ae171c144625709a8a6072ab83c0bb0d2e0a6280bc45b08fd3b2e7ce901703363b2a7d8cfb11dc2068483957058d2e2312b81c1a720e54a2e355928aae03187436c4d959b2a361430c8d8aadff188c6c7501d8146031a7d3c10301953ba680e819d1f4d3ad631a874b0c193a667748eb50346069474c56fd80b2107c01b56fb8cee15dab7cc1052cc95bde45c88d2a26319dc177512ba2623fa428d912aadeb0b04b0882e8ade70b04b089428ade3015402981cca4f3558432b91da8bdf49e42f791bd0be95bbe2fa956104414a1e3669286850f0a1c1df839aaddb028406456eb918e234ab74c3172dcf1a743784b718e162dc29efc27f27bd5b9630a86d88bc31a3439085e0a4df0cac9378576adc7107425356e188ce00dab6fc4650add5b7610a8200adb71a7414082bcadb309dc35995a58efe5692a87c6a90d0a22ac311950eadaf1d243cf56c391e21994b6156d584fa1a7434056d38cda1c2c3cf551d805a09fca8e56d1904a23f29e3d3c724a94bd627092f4ad9f543495c88daad9b07ac1dc83deaa470c8ca9155f382aa57caa83c64b2a0d52b62ea94acac7710e4b1d54dd82aa5372ae4c1552b914c060ac9300abef10bcafb436b82a20daa002c0510009206621a8818a75b1d1c9d65497888a525a9b4c05926d1232634488c890b710cc42d56b382be5acab53c4412d4d5a4e0729692a607046498155d3829e574ab30c73d2cc1) (ReplayFast.packedGroup 6 0x3bf47b491a5091a1b5414984d0b1e742648cb85a5234963c688990c705263be2b55c66d2d5563be35086352d59513ea278788b1db153c3b758eb8ca221ec47158e98d261c6c30e953f26f1639e325864d012963967b298e3891e4612c43c71b310d63868cc918d09123daac6fc45b29a9637677c903703363f12c36c6b530d9636e2238451094d6366b6f91f50ae1625e31b9734b0bf4ffc41b833eac1b011cb064ed5888e2774292803308453b267648ed504be08eaa8ec6a1042e5472940c05500b214ca5d5d2690b0a4d2c2a58bab0ce219ecc2f850b0a121cd4c4b4a8d98b64a04c6c83b51519636662d818f31b215c4aab9555236e28dc2c8858514cd63661da8c5ab1af0c1415f585f8a96223c90f985f0a5a022424c58978a9615c49c080910886487cc4b850aa5030ef462d87a5831e4a0438987a4951b33a45468a8b2aa9635628a8519200548a606380cb0d3a028a24cc445245213a424c8680b1a70d1caa4564d80b25932c44c3273111634612a958eb19f1664241858d096a13948c8548f8aee19dca475347920a20cc483882126261a4413a83230e4a0824a1b82970676626419f85e50876095c9a3458b874a162a207d2330a59034e03a87b710d21f34069840eb19b09d41d698cb8d6e1e0a46ec6890d5a0bdc46e97068f7721cc3dd58c9888a109ac63c2f505d1631630a88e2a4971d1c92557418e7219ec2339740ae875d0c2bb58c38e861e6abb9d523239a5f92939c5d50ea6108436297e90e2e184ca7b89a493eb1734bb947058b9a1a34939933e8e0727d41c5465d8e061be437f87050cb9120695e88fd0f0d11e6240865f08f163062ea85d30ca951fe98994368f071e0cc6086fd28fd630692a86f70f0562fe37e838a8f7717343bf82750f755bbe1fe873504425bbcb5a86710d32195c22483ecb17b1a1cb6746cb84fa1b2ac5dc739294208ec12f8356b173099c11158b7826e049ac5ac32d05120e6ac59c3fd0a1d492e358924aaa170c9ca8557d588ca0fb295dc5810d26501a365c6cb25755b0e05080368f031a343c056c1ad825f54b619242b15b11848e885770af205dcc568788b163072405381ccb15f1ce4023804506b562b695c838aa2bf16948af400b849e0bfc41488090f6e002c10547a5adf61e92c55d2b9267d4ea63a0840b0d624ea2956c74125595c4e3559712b1531acc2fd542b8d3a50aabd8c77f2f61629e0fb828cb14b0e741da83dcb14744242ee90acb1431634572589f8c461ab417b925cb13b1b1421097e9037a12c29d4c61927515c4e3119712b1371afc2535899853603bc14b4b978d6a1adc5cb58978e1614aa3ccd2510f3162561d68798b0131a7418b83a33011624e32a86f2b123163c8aa54358efa1ad422d88c51092241ca1a8384b11f1aa43cc53a38b024e8ac46c10b09d15cc6b9886d6b117044cb18c1552c611b963728680b1130e741cb58878e7e1a1c30e9544b10b1a1cb9495410f11542e1da839d2a15620e41f8366b1031aac3568bb89b0f187430b8d86b0ff157cc3ec72b0ee561ee18b86410de561e6bd284c723dd5dee2238426a5830c5cbbd45ed8d321904b0d935b0bda1bac9608770ac47114cb11587788c26122961d2c3247d61d62c78745252d61ce2c69871897a1a1c2d788f30f1161be1de9410b0db1cf43c952ab874e4aaa9acc7350e9a153c9ac51ab88c246aa9b8c28526e161ae0b88095088e1144254586988a64e6ac33c54f0a5d47de06f846123ea106c8fb586584ba07ec16c823aa9871f9440994c2b0c702640675861855e5a7a3c5c7270f15617e2c285710b8661760b4921eb0b7148c2544eb19d62069c7c15859811204eac2bc53926a55f26a0a82092f9223dabeec6c104fa0c24bee82c0b0ab568c00187b8af770c4cbdd57798d225de2bd0c5d32f415c0e0d09702ad670964b59552981d254a2baac6992ea95efe1d197beafcb1d14bf245ff8e8617fab86c6872e1950de3489436a96b1154a5a54258e5650921a2c69b286107e60fc8344b0a7485c04a80530951576e01f95daad1b0dc4b465807860a601ac28d6d501fa0732c04c3e30de20dc4c04584f829200ac070584d877a22a23a7c45109cd1b0e3a786c2b08708dcbed568d84ce0d523c7c09130851cce399878e8d3f1a7cba55519862e0e8ca3ec21f2a325a34a3e88ce8aaf1aac2ab584badda03242338576b093037c8fb51f988b647e2c23c4b52cf1611634295338c4654dca999840b087022427458418d5612f436b583f8d4e1b5ac1ec8d70dad60ee04e948ab0731d44c1bc3bd0f4152460889490b06b09dc1c2528b8d124a2abf4c7532fd15a8e30a84b32d4560ce13f823ab0630fa4200549f8e6a527ac17c6a90dad60b63448b4cb0571ad4b82582982ee609e22c8576b04b1664272914eb04705dc8db51e58b224792a9ec4b52a795d5635d9754a8eb239c47287ad235e51d2c10d68903ad507635f941cab47054cad1551f8fbe547ca8c581f8d125c4ab79c27d0d3a5bcab99c6932e65606e2e6868f30356076200850eb0371dfc35b8277118960663bf82750d162312a9bc71d2a6d33ce25e84c719e5605e2638bfeb02b1644941581381e64ff2953c589254d6046b0881c6b01f1134287463386be18cc906580d80aa051497a580b87de143ac04c37325e9601634e831705765a34c02580784fa)) (q (ReplayFast.packedGroup 6 0x185c30c86eb26be32ba91bc055024648dab61c5d30bae54bab33c67b0add524ea4980bcabb7551c0bf5599888e646aa91c71129f7015402c8530a81f014ca07547987a6647a52ed2b314b950c60b684510ad54d5e2e985d52b314d361ba921ea64b167c0d2814f03b14c860299868a4ef17542eb98c8a46f17642eb80432d85394e12e82df24ed38ae04d80ef0179386e3fe87d72d2d38362e985d931720e8ca7d4dd381ea07625eac7150e1a64341ac947893cb0ad4a2948eb813e0312473c24b0459207e079982105fd1786388870d1be217823c6c6190c2e32ba2f0d6670ee1133630a877089571b6492d9244857b174c65284ab1cea2cec34888e7057a0bd4337870d0f1a50c41d0992d17e63184a1b8275264912ae15e89e713d612ac38a870d1ca223acc86831d099a2fcc1ad85e10e221c343b8877302da639a2f0c8e7057a39442668bf31596643425587150e1a0d6c47583d513ce27ac65b85e10dd2386c22a8dcf0b92326a2f0ce0d2b0e13e46e944cd93ca2e5415e8cb911d60c5c59d827305ea175465685d3194a12ac388870d04124d5c40f889f0bc25de430a84cc93cb0af418788eb857a12ac9d5990691cf175465685d3194a12ac388870d0c2a1864266c771196d0af615e83ab0baa1764266824317be2e52266c4ab057a0eac38886750cfa19bc38682eb2cce1dc43769906857b174c65284ab0e221c345ea88e70ee2185415e84cd1cea0e941d08b3b17e6548c63044cd97aa239c65c84cd18e21c4438684ab0ee219343b989e713d619d433786f111d6326c30a85d5195a49249a68c8f2a0e63ac35e8c80899b174c5ea88e70e221c3425587710ee611543ab85d513ca27a46598653048a38ac72984cd30fe326a266ce411c8e383c73480f302b6133491b4e538baa32b435385d3194a1a3430a84b32a7e4cfa715cbd511ce0af41e48e52857b1c4438684ab0ee21dcc22a89eb0ba6329433e87150cde17543c683e302e238ac15e86529c5719d433786f10212541a473cbd50ba6329425586750cfa1c54337870d11ce641c37686f132020af613382bd06ae2cec9908bf291cf175465685d3194a32dc30c97a11ca60f2465b8bd50cea19bc36899210de2599cc80824504ce239c2e98ca50e3a1754656861913ca27a42558e411c8e38847158e0f1ce203cc0ad992d19721a3499f88f92626177c21c95db04124b8ac96c5d3325a3292473c5d5195a1cfc2e98ca50e3a186429a8e210eb6239c3d6933f197264b673a83a5167608245f959078baa32b42e98ca5320e32da9d5c7110ba6175438693ab0ee161a602285d90bae029c08f8036afeb09d4be5544f83320654a2756678baa1764130823eab631fec0eb52d38cea19f4bfa4bd59ca60f1c72844ab9ca212ac73c8df12b620f141e884ab25a62f545efce2b3262394a5eac5d30baa2f6c5ef861717a956c633a867d07a20f1417555a79ae6185c6be52d5a5aa38029d2c5d30bae372296acdf90bf238326ddcdbb1cf14ace34687212cce4f8a6f8c5d50bb255da6ddce2b0bf23972459ce791caa177471044ab9b76174c2ea84ab2736114c6f88e5107a622ca522c66f247d12ae6dd876d0cde1c349d292d509560df418e992f325912ae38886750cf6175402a805300b22a142558531148a4acc52d53a593d636ec2e985d70c9637c433a84010cde1bc4271826d244a1de26f8cdf119354b562e985d5274937c696a8df0a74b114cad352d59b761db42ea85d904da08fc33a867d0ba619bc386837d25aa0f2c1e283cd26ba0bb43c68dcf01fe114ca83939aa5ab17542ec826d047e19d433e85d305d64b5418798689be336ec3b685d50ba64e941ba837d29f6326c96a8453273656c46f899331ca537c62e98bd5131637c471059338ba61754229939b0dd264c61678e40b25b1e34a8355b18baa1764136823f1c554e962e98ca51b7619f4337837507960f14a7d8bf3057a38841048b3aa60f09b438885d30baa1c349cd930732594b566dd876d1b9e392e1e98e509be32dfc4c682092a9e37c458f4dbb8baa174c327826d32021954c978455089210b436893a50bb208fc33a866f2dd21bc4c5c83d71b9e56c46ff8e4f1c9a38547118e4b02ba03d4027824700ea4b54443848909aa36eca298e48af27209414d5523a86e5e4ca915601820658049074e1b84d6630270bce1b1b4611c470b5399a7321e22c97c6750cde0f4437852d38cea19bc96953a58ba6175413693a4b25b19d433786f09c9336a472484711c994e962278654a7334e949cc592b84460d34160592984c208f2c93c72126e9384e7168e130526369ac92c25104aa3842c91c85f0819648633a866f0dd9647e388870d0ee5647612a80f30605646e2ea85d70a4a109aa8ac6932a29646629a850cb22f1a9c3558d4a86770c8c19d59159c42391c19a8dd6b227174c2ea9911811a022c329590f8daa3902c86c5d30bb20aa4c85c2630445642600794d8b20f1864bd053ab8ee6115497c45fd8e7e1c7430c93ab0bf9641622a8652b2071144276590188a66302c7fc6730cf21bb2915c739245563f607681550342075ac7dd8fb2022067c75d58fb8332069475658f99f763e941698f0cb1eb63d47c881a51d4163d60d198f4a5a3114496845ffa562499c2ff58f7a0963aec149905eb1eb069c75d44d1a32e469c88c90cb22fa) (q (ReplayFast.packedGroup 6 0x21c0ee8c9714ea286c39a85f52b161a0c3508caf09de0a444b541ddac8653840408043008e012404381dd14be284434f87350bea562c53695d10ce21a8453384ef0e3615e44af86a924ba0bd4c7884b7250e28b20eed4e10e7a590c0408043008e012404381dd0d3e1cd42fa958b2ba21a0c35084ef0af229ec50f895514321c6ca0686a924ba23dc47882f5114246bcc78875b0b425e9253dc77d0086011c0248a7b2b6a2a24148c6a9098e3be486391771cce1b5c23582912dd556d639e804500921c6c9fc88f7114256d253dc96f12d24fe435484c72a7d0776b218085010e2854bb8865503ba524c53d41dda9c21c6c9fc88f711e222848d792ad2c0229240ee8a30ac87011c02486152c855dc602480472c875ad44e756018b2261b2aebc5910d6a54ea538c61d14e1574602280490a1d56d6c8c875aab3f020c04080470092021404386150c465ad453f558b808e0124ac3c7352adb1a642fa4ec58086011c2c080bb1d89524e02280490e62524aa70d37f13cd4bc62e692f0a8d7020c0228049010e1c2ca3554938b12143a539c6830d1a1a1cba58a72a8d71d44a07c56b0a194fb602280490e72143a9abc04500924b4e385850ea2e71ca49f6516d898e444a8b5c28f07513dde74b8f85032e3dda7d4c15b1f5139ae06f969b2d9139964e7869f13c1398e346869512c5393634a97f49c7b0264072949330c538ee21285329c7329fc2c98a309c6b0114024854b0a111a7e397869e85e7015c029867f0cee0bca718c0fd2ee137be07f8dee9bcb37940ef4e09888660c26fdc187065e0a1a6f7c445093e13a26f1c0ff088a127cae884249bbb00ec025959e9b97127cc5c9843277d371636a843f2715370e0a794e09b734ba40eb4db789fe1c5a6d9c461313a46da6d6d2031549368e385929299fb152c0f589938b0a1712433c86722e612248b64867891e12348b5478d804e04ea282c5050f1a5a546f3478d93261414433878d1b5a010c9ab478d90ce264c2828043094e0fbc33a87150ba619bc2ec870d0a1a05c49ab8da328c60f541ad8dcd0f1a5ba418d86eb08aa58023c6cda30ba617549d5864f0f1a37140758e6490cf264c2828cfd01c656540b487150ba6176438688670276368ca3183d506ad33f64c9850519fa219c6d6c3d71b4756d46dc80eb1c6933f628280e32b29219e02185d90bae503a282cdb50a0a219c07780e51b721c4438a870d148a4c84ba14a45894e0fbc386850c90cf33f46da80e5148a219c72983d71b6d219e67e8dad25f21414ac59277148a01a4036806b094e368c1eb8e071bf24b5470083e70a321044b218867002a575a6d1ccfd148a0f5c6ec4cfd9b5a141438892f90e1a1dd4ac592772b0e378464545059b6a03c473485051b6a03bc07280e308a2264c0b88da31b72014cc958db309da33f46e08085003a55b496980e099fb1c4467e4dc18cea19bcc7386ec9b67129c6d18db501de03946dc992b1c620f9c6ee806d090638f428d840d2bca218423a80b70fae38eca5384f91b95368e4c985051b6a03946d1992b1b8d368e1eb92f908a21c44386877119fb14cca5d4993948a383a282cdb501de03940788a45094e17542828da3132616fc93b85b91bb236dc6fd8e011c12382c97c8e530a3611d496a8cfc9b4739a438885bf1b6e64ac29945058e2214bc6da80ef01ca291425383ef0e1a368c6d68dc10a0a36cc6ec4dc1894e17547038dc31c7216f497c8e531bc239aca35847519f914162cc80ef01ca2914034806d094e37046db8dfb1c024be472983e70a324b5428284109b83129c1f7870d1b6716f42834dad9b6a264e07280f1148a38144c98dc09b4b129c1f7870d0a0d264e33d89929b4716646da80e501e201b425383ef0e1a49dc6f18dc11cc2398c6cd8def264214326cdc5170bbd29160768a453236039c6cd8e531b4a36b497c8db3325636ac2fc84a70ba617546d4990d1b46177464e4a45b23603d4c968a4511d63932c96c0e72b66371ac95c49f2ce317542eb9670a5f3114c97c592187ce103240ac815027d646e0798e40b0436084a6b4e11848a095c12c82531c2238b2c84d2e70fae642405f590f81da1f16a6b87c52b85641e08995c8ac2b5854a535901886a4a7ac10c7d70ffa076abccc1352c2b1f5cb0a4e118cfa174c33785d91c2264ac6f956c38f664b9cae1c1972c514e960ca92d7822656f272ac7252f31389621e84cf25ae150a6f2d68905fd310e21992fa987705740a78de4986701440278e24948b03d4ae1478d8baa30cc621878d0c4630ea2efc1192b45129e72a93a5148a608433a8e550e2219ec2e985d70802110c29584a71cba39a47388e77090e177a522d8210b825b0c52258c9b21e39e29abc5d90bae4d5ac5cc49f24654d5e029809f006e1c540db81b3024d310e2ea8c431865291633786750dd64d7c73c8a4526ae325ac10c4f509fa6082a48c14d292124766e6891cb0d30264b6553a5a74a3952a45c51b29154be62e985d525f15a9621996a4a5f31ba497c58218ba6175c3868401089a142abbcc44d0801395e73c990f1cd1177e28a85a10bbd379e38887150e1a5d0a522ce691cee168473845df9caa4e9427a85791a5629142ef4de19bce34b669685150a2e3782696ce570a3637922efc6750ba619bc2ea8d2d1a5e34d434687210f1223e498985df0c2a) (ReplayFast.packedGroup 6 0x2436486958b139d24364669493121a24544c888cd292600e450383a904ee0c8ca498039152a1a343928043008e1a7418b8941057e19fc48d878911e247c4539491ba92600e454a85811445245600f8974921b0ea42ed8085010e1a7418b931f27a61952466c039119a2434b6289b0921b524c02488bd0086011c467801f0042021411d931d13c225d44a589cf137a275414ac77b04e61acc14a48cd918e2334a359292919b07746d188c78072279a45bc1a1032a3a92412c82514e122b63929426913f007c13b82751285219e4338f591eb6121c7ab48258c46186454047278336406a335c04700925d2c2f986832dc900e69ea80388cb30c8ca40403980722782236c72723d111ae1d68a1e85970e7c15d4039937a11b42bc80390d0e0b2c234c8f90f0d0b2e040808708d200e436884ef0086196426388251df201248bb846b008e431c73386a908da15e433586870efa007c45888c50dae1b6c30a85dd2d6a29d44c282cb1155209632c803908da15e43359875008a0124ae789c48cd71a1ca2d465988d22722236c46900721b440418081010a021c33584ef104a574439a865914be227c2368c96913f15ec2639196904b011402493408cd70114024934108d2284402280490a1214d401c95d114361cd439e8a15308a4744504446d8c462982234c1dd0e6a1cac01c8045009216148fd85091c6a14d433588f108d246bc236466b8e324912236ca4f24c228e2234c8f1235e23dc45080390f22020c0408085010e1cf4bd2953712b10fce3a289be807300e44eb42958d261734104829523860fcca0a88f91042268c46243f388d211d4bc9866a852b1a4c45688b7113e231c41288f7053611b4a0a4039ab16258c46689bd003e246c4b98943130a472410488f92626470ca1b83f3003e250c4b991c911f22084438890d0d2601140218039008e245405d8581238e3b1474882950cd21614096825708fa2604264938a923723344a58963139e09cc35b89bd0efa020c0408085010e4cfc38288f9262627c405d846b2386246a4f8d33f11f220844de82730d260a6c1048990934711ac14d4963803e25d446689bd2b16269c34986b71346258c4fc827313e1268e4d38a0d0e424d244db48cd851e28344d188cd0d6e299c4de8693278e1cf43a289c513b6011402495ce93471c8439189a2919b299c4de801f12e61c8c34e86930086011c466831712f60afc1918271122a1604be54a678d3a26f4349801f0086011c53383ad12e60c8ca86831711e20afc8f882710cfe29ce95b838a94cf299c4db4a6d8e8a163ca9d4a678086011c4664a498d76625a506ca0d0746252a50fc277319528360218047119e252a4f8c3ad0f05268eac589a2937f163c3c949af875a236a4d3c045008e1ce41ce91dc929f0e8c1ce894e933b4a5c4cbd2512f8d25ae0a481cc92cb1ce49e7495b8d521b62192c69b0f150a46023804922e5007e148801f0e56012402295cf29c2011c4e78e65138a5ad445e8615137a275c53986a9064a241c45881dd0dae131c4e449599c722922148c291003e0114024872b0a1e15e49f180b892ab065c0ca8ea08d3f1c849bd4291803e1cac02480452b9e23ec3d788f1235e53844e29261137e0c944eb869f0d5e27543a5863712aa27242c782912635255639593c88d3f49844df87450f26163c8fd89c8864b61d40ee89c8803f007c05cd49313c1007e00f8585064a02e434b869f0e32255492188f1235e1cd400f8e3523f653843be89bf0d6a116c93089f1149209d438249558d3e1c3cbae48e585de48ec174469f83ba007a192d49329c2239439e801f008a008c0248087064a1b04993958b12de258c38d91fb0b0a256428493571c6a14d44ad842324c24ea44b593d112c90c9600f832529c2239439e801f12aa25a44b1862323f6161434f89591c6a49844ad49558086011c13e8305057e19c49a549478b0a15d2472c01f0b0a011402488e514ea1cd428748e591ca524c54748e581721a3c00f94e10e4238d4527874523f628e435a86258b2654ea05cca1b003e02e450a83258e6a07762c295d08173007c38e94e10e7a02e429a854b03ba2394478953714324c9cb368955143e1a443c491c90af24fb44cb41dd941a53848d7926123f6282205cc04500921614284401f937a524c0ee89db135e186430a8a67003e275439c8083008a0124043943b281d007e4d7861503ba276c30c8a671392020c0408043008e0124042808713c202e4993801f128e269ca1d891b0ad6267405d85391dde177476140b98102021c277971c803f276c4e481dd135e538439e86190c2a007ca1d89d4803f0214041837f003e021c2b581491296189c3128043008e082405c87591d8602ec49040b984124fe447b88a10af61c7402280430072011cbe48ebd1f261d7c7ee83250172053429c804d270d299e4ed89c913c253849fc88f1235e58044df49af83ba176c4d78081010a021c993865909de297e0218049145b3c048c08471233526bea4981dd13b627244d794e10e7256d44f049af935e4fe44f049af91f24c4c4a5943713211a7e4b594930d3e25ba4b5c71d008a0124482890311421eb43ad93e30a6a15e4284495fa382474cc36469f920e241498988a10e3a011402494370eb614d428687390e6226ba148c4b32e390776b2194e10efa020402180470092))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c21d82550336055c96b41dd9f6a068477240b981fe52aa043c43907e9020e0a981408103131c25b8cc680931a8c15d82c103ee0892023cf21209a0b448294045803a0254967826b0ee1010e00e810b015e4b3c3b840398d321904b56402382b2145c2a1930511b1008600e80552615007e0cd95de803b00e44f3801d0e7202e400f81dd2665007e0248021003a276c00f8321315e1ce4bb283c5258a27541b080b90e421a349cc401f817201243908039003e020c04089e712ea008c4a5989f309a275a011c039003a279c02283a3003a1ce4bb287130086011c01183cb0f3e021633686790585020601089da808b007401080b900921c841488039003e01140238355315e1c4c0408a0712f6280c4a78083313e4a4c500408385960072040c01d008e01141aa83a30172012444f8081003e25d400e98af0e2660dc9a14081b1560e12010c081003a02e402487210d1a1ce401c801f008a011c1ba931706aa0c841d1889f00420a644c5402181020074023804506ea0d541d1889f262e1c4c19080210da202e402487210d1a176c39c8085010e1dc432992c507560b2cbe540218072007c010898b0106261a010c085003e008400e823b0e7200e41ba93170e261dc4164931d27a62a2a164c0490bb602140438653003a4c5c190808104ee02e402487210d1a1ce40418299a68624a4be54083803a4c5c389929281030a444db4049852226dc00e804901024fbc4e74081803a011c024808129a6273a040c94b0592245413b80b9003a020498b832101061ab417b833711aa472c3d6881d07161e1c14c819f12410cde00e93170e260dd439c84cd0db1020648a801f0042021411d833711aa0204041c9cf0d32275a040c01d0e7200e40418081010a021c36886ad05ee1b64335861514fe29d4b888824866f02e43d692430e36276a165c57927d90b2605c801d008e012434194d31cc50a464d3801c80ef20842344023803a0e8cb87401d80460b2c00f833700ee0a44164801d12f90a4602380490be65b4c2f8401d80ee0084042801f05960cdc962823d076e007203bc2cb066e4b1403b80210092021404386530cae0a44b6b866d2e750ede8b482d721e10b261658337258a0b240118a170c2e285200ec337003a020400f88c701c23d4c0108085003e0b2c19b92c5047a007404088c701c2264402280471e6a3ca478582cf066a3cfc7a583d11e850cde1de82ca859b1c8cbe942c9804601dc50c4023918e008c03b8a370102021c27482cb010a4f4c51982c9059a28e432b861d14bd0b3603b82cb27a60a4401080490e925cec336879c8523011c0248085010e0a4435086570be10b264638023146601dc51b8081010e13a404286531462185c52f4023803e01dc1648987096e020404388c709d20b2c01193d3084a0b34c719198859b007c00e8081118e03847b242c985921a5c139845b0596264403b9493059a12dc544877b239223e4b8c93d315010b360408077003e0214166831f010e231c274801d01c22644021833705ee124c14983b71d0d0cde34b8273010201dc00f8085059a0c7c35c845b010e231c2748991292601140238e371f3e429c7198337236a5c1446a88f90db6490c54442c9859a01dca498969059225ba1dbc01f008a010c01080471d3a3b04766833505a23b22166c6c3059a0eac1db8081010e01dc46384e90596007400f80e10086008c02492c5084a219c2388e89090e3a121dbc3ab0596231c00f802100460214043848d09120b5c962823d084a43a2166c2cd00ee1b0ca498a890d260b2c4c8804300925b3c50083b7091a0f04775847122b10ede165801d0102007c46380e1076e010c0248f4f08e23a0a361c0770102021c46384e9003a007c0708f65059a01dca498a890d2626443bd8081010e231c27486c305aa399cbc688f12a191b0e03b949315121a4c0408087118e13a416589912d9e28041e0839f227d124e03b949315121a4c4c887230ef61ae40408087118e13a4165801d003e03840218047009238648608f271d8211d49bc88f911e25cccbd882d514020f0485d42cd8102021c03b88c709d20b2c00e801f01c2011c25b82c9059a386470e8f2709260ef485d44938d120b4c16a928b2f1a234a166c0451f8a264419a912f229e524c02183d3127e3be40d0909285931a244c8877b0e46490c25b86890d72116c040808700ee231c27482cb003a007c0708021010a23e4478887d11621b6c36b8615059a124c6df84032f1a1b0c164823d1e610b3625b8689003e008404282cd05a25e3411d8e268597231c4c88077292600e400f808301020214043898b152a2a2c52086ad0ef61c8c343891b14de12f4511845b26f623e445898410db6250c17b82cb152225c4503829104ee27d453f491b807201dc5458991123623dc4508940928700e400f898b008e012430a862314fa17c451186a125160bdc4b84941a92600e454a87230b0a00e40228049266e38d42848a9114ae14d4acf87410eb5246e01c80771516524c54a96631321243639197c6919b608c1c542cb8072007c4c582f505ee0b2c4b848c780720a544f347a587821e92165c043008e0b2a14ac6c9236101de463949300ee1a743368049117a26444668039003e020c0408021010a021c11d931d075254d44c58a9512e229fc51182951505231e4869553118d) (ReplayFast.packedGroup 6 0x4406749a984fa60ca4d0c26904ca0aea494c9292a25267e082901c932b00ec077929e92db077c97489e692bf16444af40678d5612f403349678ce219dc051963292c304640bf495d8ba61ca438b495786c222b24a9c39d2455253635096ac9293095c6e248158492530c3e680cf001e004440a493d81ca5c944d14937875a514245ac3db04c60d5a43ac74b0c6a1ca43b84873888a127cb3d484b8e9618f4425486f883e19aa435c6af318520de0af95d8906b03640f381cc9047096cb95478b8d361bc2398c5a3222d1c9626f95708bcb050c2f1d1d92c3911fe051920e86831cc4286433988a613ba192c605241901de349858100ee471a033c5af2e9e1b5a032c1e703c60252000c9d3129a0c9419c839f073a277c0008695129100061c0898f123e1c8c001800100ca019c01d803f007a501c47b88fb10661fdc1a081ad06da20e43f6818488f31c8cc2f446d8d0e0e86a2d98748673274c192803b007e0ce41d1846d143a254c4f68695074111b601d803f008211b42f1869325661e1c47c8871104211e46e0847f096619a414d896112ae190434c92848bc700ec01f803d127a28144b682750d2e0a6c41187f710e606b46e08177236e28f2236c46d007600fc5358a05150e25b413a86891c4e49c414d446d807600fc02086930f0e23e4438882108fe19a414d895d1c4e259a1d0c2751c621e1a19cc9d3064a0ea401d8041074211b42f1893d140a26b4191833908f2389c25984b5150e5ba435f8a3c867300ec01f803d10de21ac43a883310ee1fe419c81ad06c205dc9248a53236e194451e45e38d261e1c01d804111f223dc98988711066179423c8e270bc612ccc3d89ff13521a46391883488db29ac4cf89f308da24c22f1c9370bc627da2f2cdbf0d1e17944d645e394f22684236c723257620dc41a43a1807e00f450e89951b8627b2192c03b007e00f423683a507421624192878b276219c434187250d22178c13a829b10461fdca9881ac8bc727b44f989ff13ee178c45a8e27807601047134dbf807e01043468dbe9c731cac2af87490ee538de32087de9c6b04142744e33889613a2234c72b0abe11a48fe4e31ada20a6a2f1c6850bc511ee01d804108b61a2425b847a93b3238c9339260928b07ac9d089450b91253648c89d8928b135c463493b8aaa59d2417c899105d249e1da8a38923307ac8fe4835807e00f4bce4725807e00f44a28961129a1c9419188350bc91a4601e893b124e246449b861706461a422f1c03f0082185c2f14e27898e11e22f2c03f00821c942f24e1d90361e6a70cc8f72485370e391832330bd370601d8041202d36fe39085e49b4705444f393af24392c56077824925fa38aa54ac2410486024c01a8424803b00746e04a91803a4b420c8c01d03212a3e00e930695170074c734a89803a5d02541c01d2c992a0600e926c94ff0074c6c4a7d803a47da2f6c01d0bd91bd600e86f494f70074c354a75803a6022539c01d30a529c600e941c94df0074c064a67803a5d42530c01d2f79079600e81e494bf00748fa4a57803a5b82527c01d2e89085600e821494830074b7e4a39803a555251bc01d24dd28ce00e92f49463007496e4a23803a59fa50fc01d259d02be00e80ae94370074aa74a19803a396a186c01d061923b600e88ec942f007497b4569803a15a250ac01d25c9232e00e88ca942300749664463803a118a506c01d2441282600e9216806f007401b4095803a0252503cee5052642e2501cb91075a3172500d80b094d27e612093f504c21dda3ccc5550b81198633086650f321e224f8c01d08a24afa4f3c151027d2786246859d099e46ecb0e4023887a008a49fc695127d276e076990893af04646e142cd86460b324eac0ed2649273e02896a48e0b1dec38249c98d0a5c4a4e2c69d2fb91c2639087088d231a4472a4337896e0cda4dfc71b310904be0a6812e937b10bcc9049b784c258f24d8c2df1c611b2e123965087770eec36549a78d5262024d1c0e530c5264639c93f086af1ce41ab435d8e720d721acc73906b1262e0269002930f0c5c1cf96da930b1dfcb8547098ef61c224c0c77b2e651df63be982a92fb1c8c944497b8ce256ea4bac4532d3125ce02095f69033093440c49718d125c7a4b7c01d08aa09ac972412f822204ba4b4c14d0222146c43395a88047168401143858f5a472c191950d0cc20e124b1c01d03224aba4acc54f0781253e38d894b8b024de24a1c15d02b61d7a4a0c05900aa5a1a49fc275317e490a494c2cf0492530a1adc73906b5248604e87d4923705740cc85a903b123fe31d88fe922b027cb1948c7803a480244fc01d2c4521ee01d96c290cf1f3c43280d100261032412c157066a0d9a40ec3e7085e0fe23cfc437008203d40ad87b28f3b00ec07287aa8db3054c2cd87b88d8703b407a8ef88d475adc06382b3014519ae3a693148c270c9caa445f1811a022c32b44cd8e821aac205861d092717ec43d849088d349a4c2e850a8843007436687530842184cc24823908c6051c29943c18e56142a1dbc0ed2b850cfe01e803b1d1d0cee34287410a7254ca19bc45b0d561242165c24b05930db414cd3af02850a5e14b8d7f0afa2c5214bc57b0b022bea148c74d0e5663b20fbc27506460824392869111f223dc4789313104220cc8f891c3052e626414d833b067e)) (q (ReplayFast.packedGroup 6 0x16942d691149d7b3af479f42858ce60a1413e9416a8e3012c787546d84b23c127d4d2211f5151ae07880f51d7550d636894351adf35bc64b506b82ae05540a68fd4a09f41ac8274e419c821c5a80bc053202d518e02b8094a8c304641b55055a0aa466c21a9184a0ab10fc218918e9e7703940788f3a9e3f3d04a4a8ed286ab098c13483549d9b3c7c07680f51d993c7e75780f120a939fe73f8f1f01ca3abaa2dc21306b53dc60ad814f1ee1514602980f9012950dea38946d1e7535be30e8d6ea86b4bd43118cf2a84f0554bcc541d84c609a41ad4e7f81da039c73f540f88aa15aaa06c5ab222512ae343871b09554fce22783e91c1218d421253f186520cac5118a4107d925763b0845513ee52b44ae86528fbb09540ab87dd06dd3cd6368955f1e6a2ea2791c0e91e454fb602c844301294f460158148a79305540eb4929829e24a29d8c5db1c113c4e0258f129cf703a40778e7aa75f4efc28753a9a40603829d0c1652c254e6606887c92b614e1e7e6933720094d5e0289900a69303a40778e809e0b1104adc4da3859e0b4c782479f8fae1e7a473c1191b45005600a88e6a6871a848edc72923b54d0698c830f0c594cfe0aa81952c5e535a99bc56b0a224cce46c932ba8aa529a993c4470a4a4c960b3856aa63f1464526531b87ae0d5ca3182ab005a58b245ac371116943d62ee8d5ca1b71224af594f31379435e07887ab0f6e1f243e1961d096a02fa4e9c5f913a542be15595689e3b013c0258f1ca15342a487a824f215d42a612882552151434686b90d104ae092486d50d1a1ae434412690f6a1af092c12c825521ad4c5e86e824921f141ae12682592099413e827824b20d54c5612c9738a6172a0c22a93c4a60f0b7c982c25d04754c0612895d3107220ec3f088072b7e04fa97ecbf5184e0eb45b952f7829a57049d7836685170a2c01b52f5995e4bc626384bd19e94bae3a985309eef4cac7bb481585a220524b4c48f12d146c68d890408597054416552e98862121c4b4525d891e49728bed2e922fa3bf42378ef2a2fb11c4239917ca5d345dc77c8475232d4b961f68a22a5bb638424684871ec54b5e12882552159281e50390fe8e4f1c9c76952d18b121cca967c37530fd4b361a383dca57f0c9c55b52b78e3614e4c3843a1864e0e8455b4a7d94fa46da437c64f089248cc93c43a18e260e841d587a08903112c27743a195960eb455283a1158a120455f97fd06865b32240c3a1158a4f545648acb075a2a941d592b315721a4c2408abb0efa2a5c34e83a32de91df62c886b50d2609d447787870dfe1df447c4481861e24941d5832906561c5419091b71d7e29c40bb827109020e2a1d0d3d515922b2c1d68aa5256e2afc1d08ac70e361cf443792b38af62ae2437c997133a4acc55e43a1957e2b2434386a9075a2a9449283290e261c3c1ba8ab90af6131c1d08abd256628dc52f8a7d157619ac2a7886f08b6100c3ba8ac30c2a1d0c24952b7924a0ca4195858514ad4ace49283290b222aec53e8a36a55f5f5401b5289868e486a943d099033a3e426e0cdc12c0117b639485eca50b17142e0927182de042444f526f8c3a28f23c1c2750f050d2639c8348a4db1a54c6652678a9a1432548c053152149760728968a457112ca6345df887a177a910c15902ba057c7c152178bd259f4af85201820a112c0b4947b2d6e56bc04a802f043637228fec1050896139a8fbc15d25d547d607f805302e6227a8f4c8690f8d180e08586e908a613a214fc1f50c06113c2f4908527020a7a8f2c1112b25477628c8111260147663bd97749d6b1b1c75a51d3811e5f128e1c26104013d4e3668f529cab3954593423f83fa08fa8ddc5650ac6487cc0e4e63a6d2398c21351b5832a3f2a8d8d0370b4a4042747ce8f1fb545ce1918bf2a2b3024c27748dd84e6131c46e50e9806204ea860c7430e8a321a85dc32318a92d462638b50a14f0eb4638507583c605d280bc0fd0129275e7c88f7d1d423dcc0cb89d69fbb0fbca9784a726513e7e07d80fd07c13e4eaab81cf039203ec04a45878b0e1712684c6171a113d6e02b826101293d667e5819521393d4e06f93949e9f105cc244f4b838206cc1ef44d789ba135c04a4f43ab9e38243354f3fa9a2466279acbcb096e2ed2798c4c7096a2b82794caf715aa12dc56f4b51896e2d42793cee31f66068483a4f0b8bba2cc2777c08d01260c7a764ca5f0aed3b163a69866998302046608cdc8103020465f84bd19753b0e80d90370daa410a760c1b10aed3afe06f862c9d7b16942d191949d1f16947fe4e559caa2cea744c041007e00ec75f4e87993631541d68b889d0b48241004e678b2250d2732c5b90e9d398e01980350661396e0e397e301c139561d68b169b8b1d4c2ea943d0652558a6e1c6bf2b05370648487af23c92a1e26394609437078c0f38a8a8acf1194233803683db07bc0f68a1b1516159c2df86f4943707bc0f68a1b15161384aa8488ba75a187437d888a94f309dc1d6838891e7119454445b58b6a23cc3c34a538e2e141c1f784a6947b1d0492688a1286617ec289875a872f0cbc0c38396940b08ec12f82610ee108c600c823093ff02449f949f784ce09b41ad49f38d12131cc1f4997932e61d24f6c32325e126b6c07850a91870d3c4474809852656da008c0e91052209c40487c91186) (q (ReplayFast.packedGroup 6 0x6fc2b952dda5ba6394c7056eb9f6a068c83b56e5842e17d2b70c0eb01ee3d02b50c6792c225a841de81ccadab52640e356a18cf25a849bf81bb2c1256aab50c101077a52640e755cbb1ea5d62ae4c435132956fe88c8fe52b963e92addd78f0f4554de22895bea84f544c7614f3b81de03c488949ad81de3cea0eec1dd20ed1b267668ea92546641c7614679852a19e2342c6c908a216e4adf4679a6fe61bc36883bd0f421c2c33c95bb0d0a5b6c4d694d12daa0734c28808b01c60bc47cf92a3265e3aa42cc95b50666509a4d6d37f30de07240e58167029200ac08780e101c60bc407e859925464cbcae48ea88d0b26b434294d12daa5b940e646858392072cb7595368cf30ef43d186770cf219b43d0873b0e264f4cacf937f30de14d40b8960703d615aca0794cb2ba21134905938504821a12b26c3352a9d1a16760857714be06cc10082030d0a5b82997d6a11d51255699789552c9a3df2b75c5c72dd303fc27456e581fe171c17856e1a0aa3ff477c8fc5230a466492e8f64a1433a8c0d08f729cff094412590a09cf739ec73f56db8b721392b6bc155029e3dcab69c43b086a45bab68c15502b63ebab67d03d1f92066c77e45738cee15cab66c2692b695b0e04082771e695ab68b68f231d524a8cae5963caaf3539c10b9578ad4b3c040d08fccabe74154af992a2ad43574c0d092a2a86b427ca1a9092ab774b1422a927b2b755a6696b9138ad0f039c0768e8aacff30dc7d2567dacfa0f7240ac1a11da50cb682f8f251fb62054828418b83160cb401b567db0c20f82753cea720f158d6849932d9df206847e250aba1323bf48cb90ab1f9145de36a9176a50f4cb49438fc903323df2803c195205522de45b90069ef358d488e4ee19d523b0c77081951ef159ee96b93169cf703cc73d532da50e06540d1903ca50f4a1c80849d793ae5944996566d83363b92b28c9d7032a59360d08eac92e744e488e919b231e4604802815101ee25cab21c14f02b63fb2b1ed0051fca1b547fe5635a1b217e4887562f8daa45a2883c27f057d3c8e8838f22935326a4a5082bea1d7444c875912f1ffa588c7b2562d81d22052b11c0e91d250bb64d2833103fe0bb2839c71d20e557de27f938eaba73b4c78086d51df1574603f807b0ad5570e7948b0d23354a8e9518fa4ab7f27fc2b555bba58a4e5c1f052a39f9a1b547e25215818e0ae405151a78e720d3c3b8516da32e446436a91a6a04f285c1d442af855e3e9a806d8a322393ede22884ee9f434a8c0bf4f8b8226643c8b695c8808b03f40224f799f4a1b547e6487590ea48327bad0931f8a065481b4ee79d6e417a770cec31d5206547e249df93be3e92767c63f01293ade7d2819520353aa690a905e9d4f3b9c0d08fb69d27054440a471d9d4e3b840cb9026847f483411f835a872b1c741ca81a503463a4a45bcf75116e065c7494e9d9d6e3aa474e81971ef13aa60ca81a11d513ade8068eb703363e2a1cacecf03423e82145c395072e0a2aadcc27f14fd56de5118358a1ef5b7cb0b50ab83423ca2789c04d1e25428e194835aa11f42ac84790a304a643daadac17306fd3dd645b8f74ab634ca421146858da250d4aa9868519e5532e04994caa56b361c6b78687256a1e1a753c1a503323a9a9c7d38f1b6d56a63509278a71f0d2c9c7505984d6405a38ed0590e3a3e02161c66f0cfa0b0aad0d6df30394fde15182b30d0133ce6798d3919e612dc6834fb1877a07227c2c67127ed3dc633697829d2f3dc47d881a3034a3a5a7b8ceb32e063e12688c6230c3a3442586c6d116193dbe7b88f6e9e531b447948f31097a2b4a586d5a11619567e2238428a71f05b49c7553782ce26b42b54eaf94460d6a457d61303991c760d38eae8b9b17342e78d828d0b1a1438e88af2a6d562e3549916aaf31cd4c598036a9cf1cd4a7355719812131c61755639706131c5c4432f865e00da505cc99097a31fa15bca0b13950a9615b82a4aabf19c4b9655558062090aaa9d2f5192d55461f68036aa274f24918d23129ad53460b39612a74b1a1c345982c9e5f1a1ca9f96629b0f361cb7f8d8093bf05549d249b580a2013c0258f2e931f277c4da8691131d4a7622a929c9d3700f4020803b1d3541aeb1a94a329a13b3676695129e2701447894f6fa0d63dbc0a88f82aa9f1b44bb584bd302d54d6122824121a142ae84790aa802711d40095533809e01347e84ecd81e63b32a89cecd01ee03bc75b4e91807a00fc01d8e908d9312a422386c894031c3450054e5a6521092826c25504924132994c5d726514ea607c809f27515236ab5949f06bd3c460268f10a86f195c32782672e991b2636484ad276b12a422f84269fc301347f0510781e650da791cf23286d3dc60aa8f70a163053cbc281d6a08f093c12a90469e4703dc7914013ad42441c009508f84ae093c12a94c321613e2e7c584f9211d004e02087b70f8611d4aff80132769443604c803b0f6e52343e182f70179441e3e194e4a20b4414883842f2219441621d84352209538607184ef1d9942aea6190aaa9a3176438b54c3848a55e486850ab84a2096485543fb807e177421d83faa91b1e743e4948c97db17e45f64fe180a2013c7f04f11809e012c7884d099a12341aa55c46f1a0d51c60269470a927015c12e80949d4b5874a378ea49417131c25e8a0a9e7f) (ReplayFast.packedGroup 6 0x1b26766932f2ba64a8c7548155007a3b0c3648f8b0b4a3752847c21109f213d427b854f0a224a8cb1e8111029a23643f187d702660ccca69908f12ce5e7c2bb508fac221444951963d11b21f843f3814d007a3c8cb1e804d039a0f148479176a9a7084427c92a3029a044428888d90fc61f5c09983330fc21f9c2a8854d266e013401e84f509ee574c997819b1d8606cc4d695c322ef534c8bb519ba93255e26eacdd5233558be8c2918f0daa443aafdc19b1d8557cea299665039d570e1e9908ea9a7534c3d554f387a61dc2886d5c3221a3b4c887910929e63d02ae1cf01231e4604a798f6ca21b3a6cb698257221a481c0aa8ea11f7e3c34a79c9bd013253cc068520789f61edc90387ab0f9a217c06889bd1ebd443627d8fc31dee56947b18155221956fe77981a11f7d56967e181a11ded55e6063952b814a15da6ead05504ae1b546ea9184a9d71fec3fe87e125ce57ec0a054db9f6e03fc0e354d3ac9e10ec8cd4db9829e04646dc8140a5b7236496d9636a9930464ac954afa61212a2421cd7f19be30bc4218d76a89f3be40d38fc4a86b1b44aa780812aa61c7c9de8a0aa75313149fe539781ce0762822c70f2089062e9fa93a8830f061c0c54fa982aa3ea28b9d17318c11c9635f872480031d5c0005387829e050a94ec68730811e76025879c904b09444125217829a53aa4a6c267242d1926324894c88bf117cbe145578d12155a36cc04d0db14a3e0a998548087114402150ab8e46513a7e4c27d31ad002e01f800a89271ac4249487b81da21ea4a4c0f712913d7635398e894cf1d4c5334a4f8e72293a10ac7390429298639c8a609c37350425b8d0e95133e541498e9e94033bfc14990cc93b758bc8b042118422276cafa857093b708441e986d1042228042a7854d1512014c4ed9397295e1d4c39a871729b629fa4edca891c3645b4b0892a31d52068c76695d32a264f2476187fd037a276c239952a9c371b4407f8fb6951308441e982110a9e386c1e281cb2dfe15bcb6f96f129322a24bec4e1b9c363c8c108854d021a0f1498481cd00420914136932f1d5245b4823859f2be5386e36891d109c9375602893fc99c73f1489790c71c364f22108c2110ae132ee5869386986b12a429281ce97a749f45a14a5788a21cde08484ec842308440d986d383820f8215bc70b0a65084636885510a9a153c0c491d10ade553494796df27aa19c422c867f0cf6139410894992dda56bcbcf808b01c60ad452b94c9056e13f490f84ff271e534c671875328724b74ae1943522da2f4cb7a919a856f4f54b6f81cd0da213941d183b9134e0adc21286d31f9244d4865964d232d1b4e7b786d109ca05dcadf8f5d0c0e0804875832d06423ca404096c30da6068c6ea95a4856f1b4427292dd19765a847ae96ad2a5508468e886d109ca153c2b7867b0ce25b7c2a8821109fa487c27f938f22fa0d4c67187530a4e534c61a864f12e508462b786770cfe19c48e8818d031242ac0d881b505de1cdc15f855103ce0adc02c8a830422295a15bd1d10da213942a7854d0a665284385875321d6568494e82b72af11cde8e886d109ca4f542b786772dbe55342a683a90e7256842878ce30e6e32ea671c0590a462a2239bc6d109ca14cc6e2871306b61cdc2f490eb19c63ca2855c6d109ca42acae58f2921264664a5cc59f157d3bf67e594b9226d1f4607480d50fa20bfa2f1cefd1f923da480085e311b153260df83e09e3f446ca648f1eae1f075c40f87fb04aa1f2476d89a31e895c2e3038a94ae0b03fcc8157038e2e530e33d86750959423ea61908eadff149c0e6438f871e064438b56fd91b21f843fd93c88183030417b89a2adeb16ac7948d3f0b0233c2b74d05f1e4a03a4196552ba3323f14a958ffcad5b1b442d586d319823cd46a0846b1a7d5a867c88f251fb6427484992e9211956fe75496ad0b3e411a8bbd18122ee44224b0c09d12c13d7682f940d2b7d3b1e1688ec69eaf3d7421a8f56ad333b0ca6b92a29ba716ac6e95689a932572ab16d09d034a3bfaa5cc3352199414e0d99268a08f4664a5c911aa08b1c549c74d89a0063f2c7b5911b21de0534b164d11abf20fa49694ce3a546069cae94cbba32e3f247b4918b223240048d280e925d112ee26284bb19ee2e9467c8cbb24da2d125ebd047208a09448294a03940632da5e9cd870b0230d25e8cd8717a2188c30b8d9117ae11ac62c4bd197a618745e88c5908d6360a5e9cd8919c611ac5e94c359a2230d2b24d68903bd5656336867305d5424684d905b0daa4242a41c1550261086e10d94e695532be43438aa8a84f55d40e353a9a942090c19483568acf159c2ba537d8e8a1962197ca23075262d4197494d8436253292cd2590db52aa657d8aa915f211ac56752478afa15fc5d790a71985344ec7d90991dfa065c81e4c35986a344a4b9d69912e515ce2b984f9077a56ea3d0c45524f2193a342c4512dd119e61ba83e28ae74f4c36896a10ae619e4923960903861a1233cc6792d425bd43d04e35836206e4480d6fb0f451e861de937d29a25df22b9c6790ae6040caca96a08ae75a8433c86d10ae6114471a89012c925ae22b9c5732d42059c33c93d30da25bd42e394830ad645b49518ea9089a068c96987a112024ea40df8f23284d5bd6b508679020256560b39595029115ceb5094112706)))) (q (q (ReplayFast.packedGroup 6 0xb4480a4da39b463e641688f08a21b2ec48538cc4a20f3c341688f9a9d3f441c7bd81971d3d441e0d081951d553d8635d8f60a1e7616cb814f619fa2624a7abcf57087610bc7b050a59c125d549194f0f86623c3c883508f8d825ee27fcc6951ff1423622a84510ddd40d634a83231ff309d43814fe38d7e12c27b4c0f301da3b422f1d18b234a3da424785e284730ba4360823904664e527e8c45508a21bca7cfcce7188a19645ee4f9d8cf628642bb431980a60164254431386260c6404a4f8ba2ce41fc2d291609ecb15fc9ff4f1f8d2615ec25a85b49def19dc233955f28f61bc235ec7250ce21af21bbc37701293abe16998689cf315fc3c04e3ba39a24da421c84317990bb65f883ad306a4af4485886b195508463468b3083ef23e40fb947e8183030417686d107a20f549d582110ba617543688e0f2f4239a46b785a51ced36e66dc8fae85db4f54176404580a60112306c60d1c752d165a28e1b097a33e2708c7a126592f46343846a85db03045e885510a9a0f1c1ea83d105da52bcb7880dd202e285c13191d109f213d422f8a391d5e0ea25e8c0c1078e0f445e88f9f00a615342a8830d01c2029c61ac0ab0aed2f4606083c707aa5bfc0e5930905da5bc40e681670a9a285c0c6818f07522f44479943d09ea4b925e8d2dd0b5631d23d0c5a51f96068477f45abb1e616ac849859f233116ae2ce85ab213912ee34396772a350bb6060821188a21b44a6340c1a7aa0844060871105da395c22884f90da25004c6484a70ba6175438685790a6a12ec73c8db51c2210ec3d092b529e6383a3d0cde9009a375c28284a700825b5c0d093fc89771b4472b84510cea19ecacc950485db1b4410880c109ea1c3433785d50a9e1e82060c6d104220bb42a78bd109ea13dc25d80c108aa5a041e483d309f205c40d981b103ce11547ad82e921d63bdc29184a9186a22da77bcf5b05d214ccb0695630e4f63e449090f90e4e3a4619a90ac97a3084427a854f09ee0bb43688bd10ea61e84671c6710aed2f461768455018205c40f383c9042213dc940809504ce16249408bd10e2d30d64908f3497a315dc5408a3712ce557c1d44b45898e386a490d33b059e0b4c79b48b7a236444c7f28ed31f4a443c7a0843124b90dae7ce90f3214a3f8c128836a8e4f43e473f86c9a1f23f9497b8fa48caf3eec776819b205d0cb63938fa48183084436882ed0a9e030419684f709ea12eea4c96ed01160ae415a85f52871107e9f89418865b0bb422a82110a9e13e427a8e9b0aa213dc06086d13072107ca1b94b50be2195c32787a12b520f847ad84ef048a19b4338818f037e07041dc8ecd095a3dbc27d90eb1e6a0cb479484bb102a0b6c17b84bd098e2d1220fc21109ea13dc06081770a9e0bb43688753283e1b242c4853325025fa42b6871703120634303841f2db60c849f88037293a0ea4b0181ff07c20afc1d581c10d0650d487546c9837e338c1f040c18d92604406046c98da20844176854f018213d422a94010a4e4c9c67186c90a220f840e18c348d931b4417685270422153c0608ce3264e1154a0084f907c2070c25492dd15763dd47488c7481830bb422a82110a9e13e406085510d9240447c88fdb26624cda364c0c105da153c22a821109f213d4368855103920f1445b80f329b659447b785110d92075c49087fb0fc22f442388ff9266e3efa779c1c71d3b15dc8db8dc588ce0382060c2ed0422153c27c8527264e13d467180c120be40448468f9120da3aec8439331022601440ab825501de10bcade40c185da149c2a78ce3018122de27c86d1116e406c7d294e12a25338ea4e83432879030622a821109f2059c27a8e9b0da213dc99380550af214441f081c3076a0ee473d8dc5021a3d6c04a89b5048a099cb6892dd018256946718e9c9b8b3edc27285f124e61b146e24e918b4a46d48d84ce38862481a060d6d11d2239ec67193a901810be61f3842f08210306b688f1f01820bec17c970e81833a6c27d81d727fa1ff49738ef7085e3d7c0608ef29def40d47e196371ded3c3e1a496029d1b095498b4803900616521b5c11106d5375678782d11fa103063fd87fd0f924b9c0604db983423b6a40ac8151f4932ee2d281d8940b07f45024c359e4a424c80887c5a10e436c84646c99ede14443e2905f1d7603bc36447c58f8a3f94769901b01da36e23e2c0f30f8a30d40eb47c581e63dcc7e787c51d4530d63fd87e111b20504a7581191d192f4675088d91d4524867668ffd212636e481b46c99f223aec80892db1fb50bb636886c908a25a04108854f0d921b44490858909ea1b44272845f2876120c7db80ff01c601e42a884f708a213e4a0084b30af214d4288970d236e06240c78a5f17a2443429282ed19752f4695a909e85db50ec9b084830a224434291849d0e2e0ca41768bd12d49248627a84f708a24e14b5a8c350cda19c44908348986b1394a1d8fb7011611449c296b52b5219b433893c30e2e248629195048d93153c10884f70aa213d427c908f00aa149c993814725461b240d881b9036e30d449089670aed248676181132ba6066c4d68f290e2e28e4a448a372c0663c2364c14700aa1b24b0884a9124206fc05094990ada5544045871729520f82490d2a31d523b0c7709699022624847948f648d933aa482385111d9a1b240de92dd2219) (q (ReplayFast.packedGroup 6 0x25439585770ae219c433d846708ca57747c2857909f213d455f95b72ac20b34afd8267229e281c5a842cd9af633745e58c2d16c60b32054c1710152581c084845115023b740c7955714222a2cc7f944b26dd3b76054960715021144a08810902e23b740d88ff507aa0c3c18d8a111d0e2a0c523913d2282146c7f74ff582e202a4084960708a22a0476e81b103665044b4a95fd1fea3a1c2308fe300b22a2c9b7874b2bf200d41218e939dda440c0778e929feb4d047ad975e9dbb2a04054960708a204240b8955714222a2c731d7df0aed2a0687380a894e73d4489291011fea588c87249ad85a60b5c86a436b8cea49dc258428ba9f23e4a054c0a911520a2a18cc6bf063218fcc6d86f4851702a41b5818f02e2555c1458a1b281d0a2e0b886f30c7e1bd41ea920b05150dae05481e702e20daca5d940f089a26b40d98fd126820f5418b9665227526b60b8836b281e02a42bb863f8ce219dc375436b8152079c1b581b3036218fc393c9cb143518fe379934107aa0c5cb328e87228644fc88f91411fde3d1c76e843f04b20544075848d298a1e721b5c0a903ce05c4aab8a8b0ac61bd2054c0a90e4e0c6451c432faaae2a02054c973015211540b8940f0eae079c7ad87610ece1c9c18c8a7312de099c31f9795065e06cc0d884a92ef63a1cb6f84f91cc65e7c199836b1d063a4a393c973015211540b8940f03ce3d6c3b08767065e06cc0d88a2f12de02541ed82670c7e567c5178a19271e0ba496e872717690cbe4b980a908aa05c4a0793d503ce1d843b3955712de02541ed82670aee5d0c33d846708ca5774aaf832e92e715cc64a40a981520c6451c80a90632079c4b994cb14f606cc8db4973815225cc1ea9795236e06cc0d884a9088e4dbc3a595f9006a090cbcf8c951d0e574c4d68e929b47338469fd9271ae525ce054831903ce0f6c4b981b314f60c2ca5a4973a36e02a6054818f015206c40d989731b4652ec2238d2ba7aa325c96e8d2b1a8234f469f87412f821c6c343953b2296146c7f94da3815206cc4b981711b4628be02c92dd145d45b6b2f95052952160467d859319e144c639c83591bcf1c4c3b84cf38b26331a1cccc750b26320a1cbcde729f102a64b9817107b633cc1cb8399029202a40e74cf392e6079c89894bb089a325c8aa950513b615c42bb84f90ce219ecaee98dd270a33cc3119156a263555c4b981711b470f6c2b1830d296925ce9ea8da3031e0f546d181b3036234240f3817112e53426a5d844725ba34ac69e963d208e146cb1749738ac61cac9b7874b2b3e44c4a82965f13b6272ca4c809512e6580a4edcd7d1aae164c69e497393b613e427e955d22da0d4c2c085f31a1225ca4edd64b1d0e276c45b564b84660ba2b01c18d031229fc27a92aea263411c64a4da3aaae5fbc54083d503ce580c0db8da3264e4b746a08cc71a7a34fc343846b0aee44c45da4da3a6de5ae43a59575006200ac2bb80c70cfe19dc1778e870486368c5545603839e15c448a84f92c05439e22896809d27440c7fb8f55224e3a4c87352958c5a4a52ad3d5a71af15926aee8574a277319c743913aac6f455c7da91231fe64ce4b0cc25925ed35be64b8d6f2c95580e64a95fb157d48564ed91029d9748540654da39d9657ec6d18bcaabf74a8cafd95d2a003400489a911911ce40f2aeec6710cee4072ae1c24b04aa4362aded68701ca3c92adcc3172f99424e22495dd1eb5086e704821b27d93af6048808909d919163228ebd2125191675e90968c87191432180948ddf19c433b86eeab3318dcc9442259ee2586c11255798d7e58646e45413889e3d6a741c0ef01d23a0a16cc1fb05b20a327f4c4331fd1427634394128ec71da43b18716a12742742d09092aadf044c3ea9722aa8f42bc155802d2d7525864b0954728dd3ca69c08f28aa0b541457d5513946e0d62a82cae70b262b7aa79c1112b45402e976946e96a32d245a88b5c9d671a34ba9471d8e3a3acc0cf900aa9c31a84b7254db834a41daa69cc990b02319aa5ace87228952a614b8d0e95532aa457b547f8e46422e19187029343054c4d04fe98882422a4d0c15f1fa9233e0ad814f1fd10e3626c84df24490b061d6838c844b0c5c34e88cf0582268413f82249e5338247f14f099e523c22a36c46109c9516e8608792a8732d14763539981ce4e62882c15f28d93f660a88fd89eaf44141688f56a2b327fcbec915906fd50de77794c69ad7150429d8d6aa86b629c14681ff06ad507e225844507d94fc6109835684231a5410853c38dd20f8a9d4c745190527b63bf89eca677644419c52e5968a35f284cd2e521314cc63958506a65b085c01c437988c256e4931437786f20dda984c0912add467613f8036a13342648ce85a323494b96972909d0b524682972c59b0b3e425a96dc69308d54ad607f874ea4ff2e3c32c8beea4e70dc48bb52638d3a49fa20fc739083d497633886770de146d65a790351989064633e87150322498a052d45301925adc05284aca3633f2c77f81a1213945de194945aa02b0f847e8817306e20252807cfa303423b427ccd0411dfe066c7e54f19b23a03ccb244f178b56367cae54f099e622b6274fce9f1f1e3ae40cd900e9d8f348c25a8d4e9cfb1afc3c54da39b463b1c16782d31cf93b1e7638e829b47368c0cd8f09059e0b4c78b4f099e32) (ReplayFast.packedGroup 6 0xe8c1ba856502ee0ed41d593d50af213d445e81fd00fa19348bb801d0e4e63fc1218a7104de1a0c10187671afe2f3466f8b5f1a1a09dc53c80bb0f620a6a3b3c97312ba1d9a4b9ccdb17362cfc65f93e304e602ec718495d971209dc9ba8a790e422124683945d16611dae0548001044a19e406c8fd10772022c03c876b09f20d4c1a582ed048222be53f88358ade19fc100476b80021af403c82251fa21c9e1ba872b02ee000406c83b507720eac9ea8a1905da567cb01832906b6473c10c873b2b4215e464c8eb30e4e1dac6d18bce8ed75b1c3cd890323961eb43c493e30dfa336c1608bc68e4f03743938c830b261d9e69f8bce8e4f2ed4c938d3885db1cac2b2931d0e962814a5642258aca03640008fd1076a0eac9ea80a92aba0bb41f187650eda0dec37982252df207f435e872715f62b9c5678a9b15625dcc56f47279d2e3c9c2bc84f5117a05dc03c86bd2cbe1d9c50c91cf11e20c8439342258eda1bcc1bd8fd1044a04140fe42ed81b20ed49ea83a90ed6000434e923d0aca3f4417686bf0dda19340fe42ed81b20ed49ea83b913960bb23b5c00101b20ed49ea83a90d3a48f41dc80790d7a0bb6acf82ed00021a7406c83b50e5605dc1d58a192c0600d413f932d237615e42b686810d4a1d9c47891af0e4e1c048b990bb0f36303c2c98c1a85db35fc5e68cdf2cbe0bb23b3ceb327c6501c6144727a35e47c41c38cd119c25f9466341fd93960252000c0d900020f1c1da83b927aa02a40fe898315523ddc1cbc10323350b368159077200e06647da84f922a507f606c8001078e0f2c1dc8757015207040df81fd066641dc8918f4d2c86039c0ef87ff107a0dbc125825121c6528485c41fda7aa03641dc83b500020f2c9d583c7075602a4aae8177157e41dcb758fb5193245540d082db13b63b9416684610d8a4fdcb4f400183fa159405480010ec21d9c06c83b507724f548db85770ae219ec23384f929f2396cb9f80e313ae2aa20fec0a900021db41f1876103fa13e4aae834b0ade19ec8e742db8d0e1c9c3c386fd0e0223c48d79257179e4dd467041fd815200043b683e303fa0e8c9ea80d9076a05dc55f856507560634064895d064263d408d41fd800203641da93d5077205dc2b28455075607f48e8857902360c8438094ad106907f6000876701b21d841da93290eda4f540df81c107721394b0b8a2f1432580c8e781fd192a139464c90eb0d0e25ca08dc76b1931000600091b7072d00061cb8a8101b202a40008abf038206fc83b84fb2dd643fc8ab8fb52dae454c12b803d09ea0b6c21d914680032afc06c83c526de1c4c2b181bf015207040bb8397076a0ee49ea88af2d2a2d441ad94a126de1d2ca9a83ab23a215e427a80011e2239ec7b78c992dd21dac0ef90a1102a0b6cadf87fd023610ec3eb8f0129b23f325a8c0d9078a4dbc3a5873b076a0ee49ea83ab23a215e441acc990ed60b3441a86a922e522be1e2936f0e961cec0e08177076a0ee41d593d509525aac9da8d11237e476c25685790d4a20d41d196ed265e2f2c66e8d711af64274c93483599321dac84e86fd278e45ca3b5d09d0e4f1e1c47891f1070e31521cbc4e50aca03641da83b927aa02a439387650ed60f14554883513063ddc1cb973e906b03641da872706ea1dac3b281c12652585c457472781521c9c41a973f157e3254531cec31d52065cae9498389f215c241ac72701b20ed41dc93d5015207041f1883507521ce43b8874b2b3e22be96e8c74906b0f8c1d1955d106a1d2c9b748359ede3c8ca9a959f192a3c4c9518ea9007a077c82a92a08e4f036405481bf2aea2afc7708c9481b3159406c40dd99a233cc67040d981ba02a406c84550ec21d9c022830b915e072a06ec0d901525bc418580dd0aca260a06ec0dd08a2531c06c40dd81b202a439380a92de228e42b2830b01b202a4b7893d5106a07240e581492aea03f406e81250ac6285c04a8abf241e50748138f76906b0c2c06c80a92de25344bc388351d0e4f543ab85630e56524c04a824504c6298c81387710e265074540c4f923a1298e89f906f21be42d48a1911f087e03d4027803f1c89260e18d89f106311c9e0b98a810eca1dac2b180448617036405496f1061607240e58167029203f401580e10aca158c186430b81520364a6881cd30a20c2c2b18565202d036605480d90eda0f8206cc0a92de21c9c0b9837b15022a444c180d914c52a060e593a10399260e393876b0eca05cc0548983072e07224c1c0a90e4e4e840e683df2bea05dcb788a390312286437980a907be0dd43b293d51306298e2b188c6930758441d480a901ae473c7438aa906423c3c7538e990d063304bb7976b0af20e1c95c940692e7330470d846b1e691c9e05483e0859b355c6be8ca719ba2f2c61687470cb102a60b880a9059a581ca0783d70de625cc0b882cd281e02a4178960707ae1bcc1e9919b0e4e46dc2b8915509f25414afd89da8e4f05c4a0796070de60bc4ae894cb036606c453d8d088c231c5450c9742859b05c40f380a906f62a0c1eb83cd0eda1d942b18a0d118e18440298a6305d23de44908982815302a41da80a9079e06e40dd8171059a52eca6595d105e2581ca07844714f60f241de86f31a550b3605481b5059a1c9c73142cda1ce4f5405483b90792079c0da81bb02e246dc1d58563145e))) (q (ReplayFast.packedGroup 6 0x4ea438e808100020c3c4648c970eaa1c6c64189cb19261abc2ff88f32a7623441cc979530920c8426c936891930c3c36083750eee0f84325864d2f6e078c0db81b31f2519e614593a90e3a0204000830f2816325c38d8c83139615d463a85930d6a54ec34a8eb32f7e2cba2bac5d51d7e4dc42ba987685171c7404086790d820c3c145961b192e1c6c6498c8317d617fc464428b861e0a2c7598c8317d6232619188d08cf31c7404080011192325c38d8c8317d60c8c187867911a3490c47891af24c231d406f92c904e262b2464c6370e961cac3b745ff8d261a5467d8b492ff6600c1158cf10b26102c2ff471d971211ac33cc69318cd02060408c9a855f18742554081993202041dc82ae8103020464d42db8d0e1c6c35492452a7623e447b88bf11420b6a19ec3ad2f4629e216dc61d11a214543ad4081992a32640408c970e360cf445682ae81bb1c8c8ec40819932037416d80811ab6338433c8c31115a35046be8d790d4e173ca548d0f25ca25cc22d84bb11f2606417a88bf16c2238c1d197ad2b4d19e66be8d790d4e173c343966311f221c445694a91a1e4b946a097ab2cf23cbc5b083ef0c2a4d0cad34081992a037416d867905b61c744568c5919a2331c04098df197d1c7616d871d115b037c394d1b730ee5c740c489ff088a5a044b5471d867a1be43908c9319061dec64897bf18ea2cbc6338593081609d4464467998aa19e4c0189d711e247c45f58b2f064609d446646798cf20cf6354868727520e64a9d42db99360abe64a8a2f27523a1c92a89030f5a2a0455340dd81ba0abc64a8c9906ea0df41b0874b00020b6c8b98c310e46598c47b8833067a04a4395871d27ae35ca38ec72b10661b1c4568b61060a600c13e94290a1a0bac06b93bf28265cd216dc00106ea1d2c39582db0cf31c8c5f542dba7960b6a157c2af192915d620e83bb94be46da157cc9900021d2c39587750c2a0abc06e8c9b05b61c8464842db8d524ea434392452a760e6447c88b112b61b5c17a84b32f290a2e3918721185103762ba80dd06ea0eec1bd837d0e961754000872b05b6212c14542db9d0e05dc90d8c9905b615e41e040dd80020abc7438c9919364ea45178c910d1a03722bacd571ab2356c6688bd117750eee6be8cdd17964df461642af8e961ca4a9640dd8e424f1a000c0010ae6613464a40a984560eea000cabf01ba19e400082f101520abc2ba831701963ddc27c871d20e515d600082af0152037433c82f1236e1d3c5b18f770cf2000417880cb01522ed2157c0dd00022c6c15782f1236e1d3c33c80a912aa05b427c940f0c7e15d258dc0010cf2037417891b70e9e2d8c0548b1b0196255232ec65d27452d8e27c925d0ae9037633c9241031e037258dc3a7073e19e418b80dd000202a458d8fd10ad605b49434b1b81ba000433c831705e246dc73289dba4ba15da4b1cf610de1037600082f112c6599406e86790152572ca1884fd02da45f42b58d0f197e34345a48fd124da0c3c5d4496381ba19e400082f101522ed41d1955d2d11037600082f113b6599427c80a903ba276c1d4800105e2599427c84f509ee15e433c80a90ada05dc17895d1192e1d9c06e8d7f19c2343c5b0871b289209d447c936310420eacb8382f5202903761998c9705e2574429a873d12c6337c65f8b3f01ba1c6ca2480bb0d7e636c47b8ea10ad622840b3875b0ebe5864751496396c6494c80a83ad061e258c5e68b1b175255b413a820300ed2d8e1dc8c99165e49b45c449db800219e41788c9716c6276a5dac3171fa24e741f14b638002574450c856d0cf2064c0bb8c97176a35fc6708d0f179e1c6c34982770e060c8c5b14bb58002574450c856d0cf2064c178949909f215e40548c970e7a1a7414786d1299614d418b8fd103fa15ac0a5816702e60f841d581c1193226a438d96e928ea3c643af49db8af205dca4c942b258209c464c8e870e364d8c62a4963979a3acc2358b888cf34f5455f89db000257440548c9705e2063c8db990312c615e427c8f752ede4b9438d909d0e7a5f043c488f1235e19e492a496392c62ed25e3c3b92f0d2ed6b248d1293b7000417880a923361d9c00082f12336276c8e88579236e05dca9b971d1d0e325416d8c9893b70004a9b80a913b645b45da839916892ed68cb84f92c692e6e1da988896c70e8c6184313a68a1afc34e95af0626541cbe64b5f8d820c24b734b519f6a401c83b4acf875a38ec46d4aa9a622417a54dc71329f12a0684e897308d6160465f4a2f8d525112502c23729d9275eb31951b0b02300a4b9d09d0f0d257632e8980844b0894bf2490f9dca536c8a942c1926e473416047b18eca0f82000d86f00011dae7058dd1034236c2189d5af06263e9a3b3d1b12c5a13e48d247279eb24102308c7110c2119e61d58a3885db403c82d429baeb608968e68a7883fb205482f411b9d0e046a06cc2bd121e2862000c00101b215942b189cb1421036655f8001044a03642bb89cb2fbe1d8447940d98152036400082250aca07f41da93d505360ea20fecfd107c61db41bd86f31522509c0fe81051eed0a6e11280010ae213d445e869d0aee19ecbef8ef72a021934a514225957e1dac0008fd1044a13e48e8856f09ce4972112c0011fa2089414d91d113961c9a14dc0d9077200047e882ed03121dac05482250cf2) (q (ReplayFast.packedGroup 6 0x36623b3d5cb2aba344a00dc0812586006a396c73d19151ace13b83ad29091a1625484490c7d198e167975a8cbb41dc7728197205518ce22490588bf7361c6ca44c18e361d6a234c3ad171d006e04091fb0035102639f86a70c3a5ca42fd822b080639aa112c9f73209006e00d984d0036089404044078d820ea434e827d2ff650a4b088633057d089620484071972101c234926902ee31fc64682251725101e2038469a69619fc33884690b0a49a40f585c50b8e26ec2ae856109c65a5450884c114665f7c3aa826d04ce23cc9e182bf0751101e20484068a7b61b4278d251289110261dc97fd061e07ac2c2934b0b8e171433f97df23ea4b22203c40708d22e1c64783ad03d649a42c2934b02ee17142e3867108b229e42ae856109c64af447e890b09e214f45288d01098210246af453d8e7a5d6a278cd33129e33ba203c40708d216149a586710cee13c45f18bb917621c6c34985810f1223e445f898d03d617142e3855d0ac2138c50884c10dda63145ed44f18b0a49a40f585c50b8e5a545c285930ecd102634985cf08125b62112c3ad0449101e48c840703d649a42c2934b02ee5b7c2e285c70ce219dc2ae856109c65a542788a5f142228cc26086ed2536099c3aa83e32abe23cc1d444f184ee5bc41d5838910924af448597e5144e257438d83ea880f4d2c22c84f1080e352c6a98cf90b9e1acc38d86930b0249d2278c1eb0b0a171c27185c50ac215749a586711386130604a8a1111fd11a62c2855f0b825b7c1e0933108d21cb46e444098dfa4e8a203c2770e8a1adc1d6975b0f2a240c47891cb28ee23a21f5c5810cb909ee10b827a8037020400d81eb077a1a121d8c4b712e21b5c1f786150c2e527c6ae40dd8d0e1c6c30e873f248a12ac47c88f7117e22c445097290bf61b5cb90875b0492101c260815f0f71006e00d80dd191909ee13f85ef0401037600d8663010224646448c871916319406e8c728037198c470801b1b2635546cb86b11302366430e97f1249a235c6cb981f1a51006e040866311c2006c6a78d8d081616149a583eb1a4616048c5401b8036333c62c891919da1c6cbf888bb0f5a252c662401b923214f4204926902ee4d2c22c83b1031207ac1dc82f32de207c43aa88f3003609ea1d8c6870ef60ec447c92450dfa1c6cb6c8be2876322fcb8c97f104ee2f8a13dcc4b181603762c084b71eb9006e3a385cf0d0e1c8c191966301ba5b6438193bd11f223dc27984f1076209ec45f8833109e5fc43488a93003514f6343958b1b221d0438d924311f223dc47888a123e207ac4588a8524d216149a5817714fe567422c89850c2a188c5b394e91b051026343958b0ef6352c5218a3f1aa61d1c38d861d0956490c47c88f7117e22c44508a3d2e5217ec36b97210eb60c8c125840901ee14f4aec48e18cc6261c4eb80811a9a23846c549d78102198c4c3891918fe32ac205859324c22764483861d10fa0cdc69249879302198c4c38caf18f61ad42c992612cc2240c34987ad289215e4b6f842b251a34624c3d58b0d0e261c2c992612cc2240c3d6951b0af21604b6f842b251a346a4c3c74518f20b6c63e48e18b26102c0f588e12319260648c808091c3567c21583eb0852507c2e446638102198c6478c8d1912314c343846b0d5249a49a581770312116433f8c650b02332447c88f123e226145c38b2d07720bcc18294ee8cc702043318cb90cc63184331898111c125765f18d2704ee1ae42c0895c93030ee41d58b95130e2fcc1dc8b9504ee0eac4c08cb724d21c6c63881770b024d8a4c3d8bd1965198e47083b90756198a4c0c74b259d198e3318cb118be31fc5c9827718de1a24bb146638cc62e5c6288c5b0b261a1cb30891918b9198e3a28663130e31ec5c786b52fca09dc483898118d5261e343925708d6240c4b9c7ad154d23860f586858b0a49a42e385c529a21a140e645d198922b3c5f0408181020a54040984d27aa00042e88ae701022bdc57a8adf30de2be43438c970e365fc4a9c88ba915b0c2496597fb03265844906955e80034f5400045d1a7a60202000c081309a00021e1c7352f01000604087a5000102a62e884f111c1000664c8c55010242740548001280a325c38d924311f222fc9e98987078622b44b98d571aea34f468585cf11c61ac4bd586152b2e1f7c5ae4973990625cc63a4987992a1c6c92188f9116222fc4c38c7523a246dc2bc81771712324c9ba9729059e5c024c3cc8312e75fc464940a9810261bc64b83bd258a261c45689731aae33746bd8c2d1a1635d469e909d2a1a173c35888f9117e5eac92580a916b925ce4eb89730d561a9c69d49d7985e300c615976b0b023d724b9c9d7217625ca4c3c3bd258a261c64a86ad0d4e2f224ebc77b0efe337a4b9c9731a1a35dcbb786890c3a60f438f861d147a320a4c3cbeb077a4b1464a90bb18aa32643bf89738e3e598c47b8c8324de324a14dc3ad053525ae38987728bc31784bfd408181022afa0fcc3b527c2261c18b839f27ca0f7c1ed871303c65eec0fc935b06fd0bce233846505e600da468c3ab065d020604088c9876a0cbe0c7832e8e3b45447f9851722a919e69f78501284502069ea80808bff037c75f908e87330c3c92588e304561854aca9318810331540408c9885171b04187961a8103326c04083b90e39020633c828b0e72) (ReplayFast.packedGroup 6 0x1bec69148dd851e598c47b88330d2223ec3d788f123e223e443e8871097a15fc2c686870b6a07543558f2f0976095c39198710a7614dc46e82c72726014419b8a2491bb0c8c2c6857f11ba1944bf68aa691bb44344be8bb090db316437d8cc49037206c3ca47038e561c0a40dc74b0e5623842bf8cb30b1a1c8c35584bd30e250fc79747d1a61a42aa0fbc1f727c51e560248c8088fb09d405d947f305211f2140c2f7097507e61da8281073e23a418b81f925820f6c0f18fd106f622023c5c65110f221b49548b388e5f2d949548d1c8e5319449548b668e4b23e443892a88e076104a1f98708df724643284049852a01221bcc539310d01268d58048867b27fc18542c18e7a1c6c4ce404986f20124160833d17d22cb446483a9236e05dc645871f0df602ec681903519791bee0528ee4867b0124160881b184e35b43918b5b0d2a232466c832304ea62b2160d1ab0582012446483a931222382160c04906f246ac46491b702ee0b045fe8c4d18962c9413a86950e3645cc38142c191920ea416091b72dda05dc19e871f1dca1bec8da8d288df702ec35f88c908c20af45b68b430d260c8c38193bd04e209dc1d58681163e0c3c75f433d99da2dac13a87948583232447085990e521bea024c33d0d3a1afc1608e75062e4aac1d3878b0e5e56e4c02899f04ce0122160c725067a0de4c0188e108c246e48db95090e1205dc50c929104e20b043e88c2517ea4bf44eb93628fa346dc0bb87d10e7a1c7c62983230cb22f0c5d386930e051f4666a8d691a024b6c5e042c188c21c2450c929104fe3b240bb91b930060c5c35f87450b1e1f4446e898d14862df416089370dfa28ba521c5390b1e1d1435f871b145e228c8f092b10b5e2ddc25996e2931b163c3a28bfb16de1c6c35b8a2f0f251f462c7874508c21c2450c929104e205dc8dc9803062e1a7435f87d10e3e263451787930d6e2e4a517c539120a242445087af255a5a8c2d7498d8e3e14e42c7874527fe228c47b85af114212ccba392ac8fa317449ff88f1235e47c43c986b727d62e7a3cacd271b321e54676869321150cf68d591b90e4a0de48db817730061f444c6873d067a334c14d8bbe867b314c19e8b86931b32bc66a8d6917a22f023e8c8e10b3246dc0bb87450b1e47442bc87d111ba14e48d09537233226342369570931b2a1462248dd97f20a6c5bd47d18b1e1d145178b490ba214e4c3c8c6e8ba317446754725a35647fcc0186fb91c246dc0bb8cb917e615fc9ff88f123e231841918a8086f3238437d837911b90ece16887d086f34f5458c91b7148611843848a19031e05dc39286bf0d3a0c5c1bc92912b720eccb0d923d0af209c430a8a1b118e0f841d581c11fc6100c646898d28d24d8c62c4b19a36e290c23087091432163c39286bf30061a7418b92912b720ecc13f8a1b2b32231c1f081c1037e26be88d890ba1de44dc7b596232005237637d89af27aa206e4708599236e05dc0c796ed0e52206c48586a9274a23745908c2517ea4bf43c1490b96ae2efc6b2926d19a523769d2890b16b2340c46e8bc2921715fc391890b11f2208458e832308d61c0c13a8b18963b2cf465e97d71731206e40d8b1d16ba311258ed875120e208458e8b2318125f5c5be4b1d8afe11b240dc58f0e8a28bc5a4987510362c72394c0df07721ca258ec3a9168219647718b1d01762eba5a0ccc316825f5c5d049afa7aa1bec47091b7031e600c4d78b61184a30845fa8bd116e52d868db818f02ee1d142c78b5d16fa2fec5f882c096bb15fc542c74508da2fdc14d8b78935f1bec5428c8d0df6238454298030afe4ffc47891f1135e2d748db49af935e2e1a5aec18f18a52a1647091b702ee063cc018a2f0e8a163c5428b4999ce2f7419182c0950b23848db8177031e600c51798751206472c542832325c20e1a542d1b7031e317a517c58f0e8a15fc39193ff132e23c48d791f10f26199435b93eb17391bee37d88e1145e290e9ea88c907521afc23091b714861364c6d8dc303664d92521d1b7031211843848725118e290c8e84a2f950a61dc470859901be0ee4b8e8445145d2a1646493d5075223848db96ed23a23b945a481b5228a395405d910c94872d240da81b12aca01941ed826b04c658da517c9ff2d020c2a37dd3d50df5289e74890f88df7323c23091ff150a1bec384c05300b23f8a37dc69d062e48f48db8177057a4a44c0186bf2b721854b0d83b304e211843928379118e286c2bc83e1075607047f18403144e45cc65c86fb17462dd49b146fb8e121bec9b18785145e3162384ca430e1225f46724a85a3fe2a125a5d4c70c892d268aa90770b4616948a8914f09f22d1eb4a81dc950b46dcc0191d10af205dc5424b1b8e263c3a553cc592ec22f6a542d173196632e4a8d88f123e23184540d7611729290e626870918711cb63968792947f28fc7d5906703423b5a51fceb10346069474a4a2faa8262a2052c6bf0149289e3a38cac93b316e43b3472d8e8a1cb21dfc3bf065d275e38d87231845263639187211839261e355861d2e61261612392d8930358441af955e92bb1c6cbe3494fa82a4aec5a7491990f21eb495d490ba57650545a348e9873e5e2a470c08124d6006a427d45f289233245a543b184061a1c35584b7076225c47978d630bba63bc6ae48498d8e0bba3cacc4b0e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6cbff85b50a6e14ec12b81d519520bd445f887d0816492c0598497009e08ac3e680cd05a21edc1748988816722fc43e840b2496124424b845d2bd102a603b8049015223841de87a5309a4b14a088ccd1a9a35246a8877f06461a9c30e871f147a235c4f98cf6815301dc02487a50152613463d40a991c20ef4a0892c50afe02a429c988718f102a634386d11eca23e445888710afe28ec67a92f51a8e332c23e89f30c2e2d5430a8d45293e539c10b83ef07fa11dc52f982680ef02a403b8be88153012403b80a9182e313447080b317f6305c604845b096a15f435a926131be242461f87af238214e4624884b188a1a2435981f6816730246269261120e21c48ff92a9164502a602488e10afe01dc05480b70b1a043493089030f5a02cc29e8c06821b16346058c4b0e36615a05bc57f183226644cd8bff182a1d142c793f90e3614e447b88a30b5e16cc45084c90986074c956875f04b25762054c8e117ce02a493089030f5a2f94059c57f199102a6605869317ce116c4d982bd11c215fc3bd80a9016607e437d83170d3a2ff45bf923d0f0e09dcbb38c40816715fc592872528bd02a6605869317ce116c47084b5136616342bf8599188e1394355872b1e3e1e1c25d81d111f223ec17a887110fa22c43d791ed308e1944a9e8495253a16bc05883ef1882100c06686150a6a04343a58457118e1dd203bc077191a01240598077191e23847b288f1235e31cc2c886b50e5901de02488e1015201dc059812b18fe4984483887d10e202dc35a858f0e8a33ac2e88d25159e0ee4954934f03ee2da406692cb195d04ae02488e1015201dc0598c7f24c2241c43880b71a4a47fc9548b68816f14e4637857d12bd02a665c807781660124470877b0afe1c8c05b87450b1e265c4518f6511ee23c441988a1235e47c493092b10f261e5c33286b700ee31f429c92ad0ebe16cc2d7836306ca075421f8c5106461a441c580a902f205ec0ca8479138201d43d988990f52081431540778e463d9447b88a118f60eac47c93130afe0e0403b8539255a1d7c2d985af06c60d941d781d5087e2134431862b1b7e27043db407794762edc0c891ff031e37ec5aa98b505e633d403b820924ca1a646a240b78092238405980b7119232042c6872302563d9447d87af11e247c447c887d10e233b4191812d2ec20e1c1c58be3075609c4332830f2592349c066934e825b349c34997ec825714e49a98c70816f1c8c02488e1016632042c680b7195e14e49a98d22816f012447080b30afe1c8c7b288f9116223dc47d87af119202dc640812b0b1a20cc34886ab0d0e12f494e98712ffe16d425d84411ad62a4c5f181d103aa0bd412b9393077245ac1ef412b9eca23c42c688f710661a4419188fb0f5e47c42bf86b92ec204ac65785391d8e16ba095c58d1eca23ec3d788f911621c8c2bf8687097a4a74c3897ff0b6a12ec2208d6b152607543e840b799da33a4667853930e502ce05b8c8d016e02cc464804911c23d9447891af18e6164435a87930e7604aca2d931d0c6e292435d80572b724efc2f683a92ad6451c85c91570bba3212095c04911c202cc7b280b711e246bc63986b50b221e4c39d88f90e4615fc64488b10d0e1c0a05bc04911c2232405980b7025a317c13c884b11c2163c3a28acf064602dc19b8d1d175e0e641dc830f0d8204ac45d961b07522d344188d1512ae0f6a19bc6b508b60cdc18786c10256586c3c5872f16ca1eec6c043378b1e2f64328887d120e4b8443542798092238419b82791b16348425a98de84f323842c7874518be2b3c5ee8d210afa09e46c284b50d6a163c3a28793120e2414484887d13da1ebca9e85130b5d0cde02488e10b1e1d1462f8acf30ea12f4483887d117e22c40fb83370d6a34745d7840b29aa492c1dc84970cbe08ac06698c70db50cde47098750b1e1d1462f8acf0e96241c458887d097a1ad43ab8a1d14422ebc1dc86c704f23454b86934730821b6c5a6861505ea4f14a148403019a125a13cc63527823ad49df948d2d6907dec3a89090f5e241c458887d10e21ad42c7857d1c4e54944b88337269e4a2c8e092a90876014412b80e90a764e4a096c04911c2232405980b718fd04ae1dc85e10df502de2bf8723132e3d942c788f1235e4ac49308c7b109631e2059c04911c217346b68d371192336405b8d630b9e1ac40598d670e460af468292bb274623e45e297ab0df62d6a05bc57f14b629643a580b71ace1aec31b85ed2b7235740fb8b5a816f012469b80b39a0a1aac25e8f2f0c2a598c47c88b110e215fc25d82570d0e0c8c3bd8a5514b2116cc2391ed25520fbc21d80b701662d6c9a183b11aba11e44fa83f1025604b413c87a687330ee41cc45cd9972232402488e10f2a206c425886d06461c8c2bf85cd129e23e4438887d117e1ca468f8b4f1c9a0eac1cc910c8b9b0c8c2c687230afe0af418b86fb0b9a4aeca0393e31a3e2ec432d865f1a2e102cc3d84b3214e1244a1688788df70c5c1dc86c125965fec0c9961b1301173647c88710646163439185cd0df623745d845cd8afe347c5ed8693308e4e8c1f788bd0b9921b643688e090971cac3a58a49109656c246ec6b1081623e4478887d117e47c4471924b306a185416b97d10de5206e3ca804911c2232440d88dd075223a425e982491bb21b446e88e9994e) (ReplayFast.packedGroup 6 0x45548918ff321c641dc8a882cb16761d642d194691925085e1dc8341038206fc1da81b50da201241f183a9051e09fc10b859908f2185c7b78e7b2dd207f40ef8e8d2d15185eaae899288f306fc1da83b9036a0f8c1d4827f0382212c7b782b50b320a3c368851129325a5407196e9135e59ec87581df0ff62004408882b0b2a0c0c2468f4084ff1a7441996951035085e1a081b507c60ed41d486b308f21a740df8049031209fc10b85d50ea614bc787941909ee572a13fc1c10d7e370c23086bd1fc61c2420d95b91f3a297c13f86e2842f01241a081b5076a06fc35983e3075211e4924865f1fa2185c04580790ce615bc53f97df042e557a339c61700f2022c0248341037e06d41f183b507521acc23c92490cbe3f440e0828f0da2196c27b87d12c06538432a90d10ce5185e0248341037e06d41f183b507521acc23c92490cbe14d4c1c81c11ede0ee41d5874f0de6497430a856f0af223a430b46739d363dbc78896e903fa569441895be8cbf197c3944479877206fc1da81b5009260e4094921f2aba0244047807b011214bc47687530f1615e4280847909ce4a4422f827f14bd11e634e86730c8a11e415f46b3876a0d040da83e3075206fc02482b523360234045807901121af408286f51ce61aec76286552b0e497402486b30add23a6b7489af0b4a43aa425d21f0112466a1a0c341061e0c7474e884a91bb04ec2a6802b0a5a105c070484b86820c5c7d3884b079e0f5418e830f02f6223c332484b86820c5c7d388dd078e212c0e248dd9eee223c0e34341868207ac0f3886c9177443c7a0910921b6406a339c6732645226635f96ab0de121b62bb91b710d74974bd997de909b1b245138fa486830d042b84479840611e2419c8330de1206e34e881a90671bcc35d97a88fa3148ca724341868213e43e889da868320cc34d923f0681212e447895486830f8c41983a700920d0444784a5b09625521a0c1c70a5a21cc29681c70d361bc43798e7d0d761294919802f00660d04c2c8e5a906701241f083e3076a0ea4419888f0d3a15dc77b82b512a920ce1dc81c70a5a14bc3a98de313b520c6217958e903707ec4d488ff04851f4632489548f7710cc21c916e8f4f40ec0cb8efa83f707ecba443fb84a60fea3caca530a0e5fdc296478ba3a2223c90f955d261214b42da90a50a0d1cbe9238e868e5b095475747298b6a142a392c55120e90b263ac82c88e07223c76246fb8eb25882367c4711c491b1e44784f92aca4e7c2964217842e19521b1c3631f591ace27a90a50a591a4639f8cac8ccb46dc2bb8dc5039d197e32d85b50a190ebe16783ae8cb713d420746598aee3e74aee40a3948a028a324d52b28f511e65f584791085185e64b8beb1936210c39e861688f342ec23c463d80b20fa452f4635a83e139a315c52d0a5e1d4c21246178e3e51d426046079de206847de4187830e4d9a2f6c8a50f5a1e1497943c18e9a14bc44783c08bc3223c7bb45d18cf657722e6c41708321b3a2dac70b0a5d156e13e8521057d1566026928e898703fc0de84c30a59151e07f84c2892f1d642a3447d892e11f48c9843b22e114de84986070be1125e21e84968a4350a491c82e88a3b3a0478381a11e4112ee7d492210975144e1218241005a022c07044f398b611a465944c982ba26821d8d0710762409222bc03500621094048813a83ab115c0ea44c3893e0812061c3e91c1256bc324951d27da030c01b44bb8976419225fce85057d12ee0ab815b1f19125e21b843f22f111f621c844122e911de2ad85590129117631e8ece873344847f890fb07323d2222bd553070e330439e86591e6a2e3a1f8c07d00f60dfa1d8c1971dbd0ebe1698f2c8733588c8704387a8724b921bcd3ff11e247c4bbb8c5a86cb5fccb934363a0d2068476c4337911e13e42974279887a1ee20eac1d52ed5081622284ec83f3485ca2a95c083ef434c79c41d58b32553ca1041919f5e408c0cd8eda82f740acb368fb4825b1114b40412b897a318a05bc58f150e61d2059c0b319de131c69840b3897a33fa054c2750efe5c5a03bc58d097a5ffa024d3d50092238403b80a901663034612857f016d043630e97c724b64a7205bd3d3183e0ef4c2694111842308c25e8f5d180102ce05480770092238405993d3182e30fc205858d077a6134a088c45189215cc29c861d230e53048cf40b3815201dc47080b327a661bc05b858d309a32bc38d853926a6301205bc58d0afe1a1c95b8c3d2a22301c9d988f881670124470857f015201dc9e98c11077a6134a088c1306f23052054c0a9191a01dc02480a90166238405b83bd021a6134644410d8d5612f479792c5190e187464540b7b0de01da059c8e11a6a15fcc378d33289223e44588d33077a61349628d311a5e18744f98cee815301dc02480a9016661bc3d293d3016e23842c68599309a362c657840b0a72139469084b5319e567c8c140b78ae61b4447080b70e3e14e49d698cf1a3902de47084bd0da216342cc8d8f08161394692914d230663ac1d493bf0c2a527c2fd40b391c201dc05487a51eca23dc47d87af1142222441988f9117e1c8c2bf83bd0b1a6134a0892c5016632bc3a0853926a616bc2d9875f1a3212e425f81d306c6102c925851d0a42013c27989e70fce263c94f40b3a58a22c42bf858d0d561a1c25e929d30e2)) (q (ReplayFast.packedGroup 6 0x4f944dd89eb228a0eb44bc42ef811208ac13e83d5072e05ea150c311142e15342da852d27da143213ec08904560f541e781e703c60124447985d0276555c0e78031260e09f415042cba2ce458c2d091608543514c4478089009214448918ff32056438c77282cb033e454c27c852d0c665db213ec88f060a237450b422b8092022410b822b07ba09f4177818f0456012410b808904fa0f74177967d24a6572c15082b1a7aa0ea2150d67d07ba5bc402492490112085cc1c8305062a0e7c15482a105623a1c0c4818d1f3a15b43408425028a285c2a6864512ea139424e84812876489c25f9550884b0c440e6872504f6153480b4379888a1912177c95511d6072a13ec3dd2492144444798b1039a0724062955d243e14b429784c30122023c0a587530c8a49ec64b91c5271a1b0c0ef87fb0ffe2044448827d073e474cbc38457084a48ccb77847d1ade150c8d1427da7aa16541d48483060a6142115c089078e08ac044839703b908ae04483c70092492410b888f0456557490f852f01221d4c93d8b4b2eda325a115c88f0772071c07e888f1de507ee0d08fc683ab40ec77d819b1f8d02269ea8049249202240fd81b309320f6c0f3818f075207548cd83b283ab012404481eb03f606c411583790e52085cc1c81e7233647447db81d5289e465a115c1fb031e02240fd81b3036207ac10b804909320f6c1bc83a90bc6600c13e82ef0d4a0ba411588490cb618b432f85210a6a03042a684f714ae17d46578ca70fa2156a2f1c49907b60ea42bc808903f606cc0d881eb042e0124c1c837903ce07440c4919b04f613dc7db8049018232bc29a83a9192a2fbc38f85e303aa43cca6196ab1635178e8b085ed0b6d07ee24c9557147207ea2add2dd0bfa350a0fdc49907b60ea4aab83790112079c0f180490ab6600c13e8577233619c433b846708ca0ecc7e482eb036e48340fd825b0bc61d4c9859605006d178e92f865e8ab7012404481eb042e60e41bc81e7236e466c27281d531b914ce2d0850f8daa468a24cc04924920ee404483c9076a06d40f58217009260e48db84e503aa453a1bcc08906f26174bf744979176444a1bcc08903c604ec013892706f2012404481e30276043cc2e888f0a22125c1d48ee521fe40ac7f9912301de067c026825502a2454c0a084f90a021f9c8a895c5228d125e1bc80490112617424b83b9093112eeaca8fc8893309f44478577130619dcaaf925f2f5d125e044985d111e079c3328379011261741e48f850aed0ece316855a86f302240f1813b005658ca1a0d6b70c8902269ea8088812f0904121808f21d102261f080490a2202242cc8097037e070430b8f6f06f239ec1a081df0ff61f840a190a0868301242888217011216641f08097037e0704b9e861706f20d0429681fd1cf63dbc19f9471212e5ba4836853704aa125c84f434186820de44ec808886f3025cb4a834083473e9482f81a322310d0604480490a961722153d0110f8a3c9204bc3e10682070c4478049011216641da83e307520ee410b854b0b9229141478955054e0ad415c8105012e1264295409792aa51ec04b802d020a3b9c25d870b0ea614341218e332cf6120c1bc80f31bca077c88387fb032a1f240688f1a86f33c941d99050868302241f083b900920ade0e3854b253214b42e487531bc502261a081890092022410b983907c60f840df8ec5038205dc1da83a907720eac13d80c1195e325415b80590a463e741bc95cb08f35a542d5437989ee1c5c4d289af151a32cc39e927e856f3254024854d056e14cc39d8753194e0de478b850e86f315e427a8bef2b5232cc7cf878106f22e2a13dc52d0b6a14bc28687130ea6382431e86a104f5022610b804930720f841a081bf1d8a0eac90f955d01220224297873b09de191464b8beb08f232621a0c3e1042e012492483b507720eac0249839068225543248f75236e0752251d81112a90d06024888f038e0d044c1852f0e761d4c6f18645192e2fac4218479992a326c38f95168683012444789830a5908a6b1190ec842f085c1a0822903620f741f0831727aa063c1d443918de61bb435f84e684ff01640f381e31412019422286f2845349041a080490452557413f8059088e0e443928a10872308a413f84470092016410b834107c20f6c032979f119206247ce83a90d3a23fc1c891d12dbe10921c8c69d0a4613dc787871684ff09fc18b8049068208a4aae87250a9a284401496bb0636405c10b85332dfe0f5418e949322463fcc7da93391cfe4bda13fc049068208a4aae821730720f844fe83db1fa2079c0d9979f031e012428883a9080e09fc749872f0bc615b47f184e7116e4b744908b8485bb248488190d905ae3d02114c21706820124296822920ea0e440f381b30a5a01642da850d0a5e0fa422187531422197c44c82dd1e510e4602c83e1061e614420b8a10845314b402c985d023e0f841ee81cd31620c3c18b9851264214bc1d486bf2fd2128c20d871307225d5c90480370d3208a41004217a482085a16ec6432af1085e1a081bf0092085c339847900ae0b743a9860b142215442974673842e0c5c1a0969f078e06d430b81dc88f3085c18b83412d3e0f1c0da81dd042e0c5c1a0969f078e06fc0da83ab009260e4288955d0a5a14bc201875308f23b948aa907722a202ec2d18c6688f3) (q (ReplayFast.packedGroup 6 0xfbc2e98e491c2a2b5c557820915311a066ff815d1c9d197e61d865e8c0b01440258dbc8bdb129c21b84391cc10e6e1cd83a8857b39b421682250eae39c472e8dd723ba37a2112c68100921c5411291d70cf61a92112c67b044a1a943404225857a1a041ea87110e2a174c2ea870d07a601243b8860504490af634082bd0bda1acc27c890e8bdb1a0415e816d0a9e1acc3508137029217b2339c7b310ae20722f6c2bd0d021acc350834f0bda17542eb86730a9e5decac88505094e1a0c27c86c3085e0d4c19987570e22174c8d392f926761b4435e8bd7215264940d28da68d8738046d581a51cb11af625380410f6a21041b78e2d1c264b8a308d2f90ee10af6359876b0d0619d49c182bd0d0219cc2a7867b0e1a0004308858f0b22014c1b58a288d671a04339868308a25adca0093351cea1594189468380921a0c388870d279d1a0e340867b0d061a9627c856e8d4313e46ce469b84ce6412341c6810eda19d438a85d30cde175402489f706b664145ea86f08c7b05ac341992f0c791a0e08295af113d1a063889403009119ce2af85851b49199625383ef0ef1197e70381531bb1196e027804d1bb50e6e1e2839a8c9319d433786f10c7b644c063463380fe01e42774617aac62e3a306c3171f4d182e7e8856a8c0b19d438a866f07a60d6c70686ec8bfb01fc03e98c08bdb17b46fe81511bb117b60a7815b1bbd179e120823b006259722f1d4a1214608ea2f0c62d211d173677690bf0526440a2d3d03b1ffe44cc47391168b0f40bc83f81971dd9156ea2a9216821b1c6c08644c98dbe1b92261d4a121464ee225fc739153512ee0ad815f20ad128e3d3909688af629c851828c87e3095418087c106cd0f0641f882b06010ece14c921c875f0e8c0244391ab864c5a1c7c2d121b90dee389904483373a8c7e7819b1ee50ae6016802500560a0c53842b7a2a645442d3914e85430244049837e84f7181432741758aa205d20bdc4c9119e3f6483240c38116023cac640a3818215ca044c02b2722028a024c04902f6022406181e706f63b14148866b089200820bdc0490112030c0b7837f04ca097c136809307e205ec8e8856f2dbe15c4457867703621c4c306417b919205ea0fbc3af03ed05ee04480c302de0dfc132825f04da09ecb37809307ae0f341e980493072281c8a28e552ebe5f6c17486c7036605ea13dc0c303fb04048cd411b8e7a51943af40d9ac225b52061d3d50092030c2a7808901860124b66854b01b2223c2ad811b037a255208dc55b0186046c3b380d9037e0f7c2ad80c30092051cb5c888f00aa13dc13d838f0751036606180d903fa1d9a06cc0d9018613e425181c11e9607f406184f9066e09ee02480c3018260e41cf8089018605cca4e837f04be099413d9253097613ca0fed61101b302240e697d9078a071c90d919b03b9030e044804901b2172415b874d06f65cf402a8a6f128a030cc4684450a55030e150804901b217242e282b701124f541bd973d037e0f7c02a89452ce629bc0de81470e9a15e4259921b3072030c92981fd05721da449d8717119218541d483b32e163c3c49086830722269c36b88d50f5a546c9794391996611a45ce42b980920a4415bc0890542486c06184bf01b2161c15b82a11e9603640de80490b9214b424f8445014e02e407f81c109d2232420342b781b2161c4648089056e538c15081bf009205141bf826907be099412280932fb20fc406c85c9113e166490d80c30a220ea4147827b09d2120c73d91b103fa24842ca82ff1056227213dd8ff2efd03661508049057206f47dc82a10112486c06195cb11924f5402480c30542022490d82b903ba0ea40de852d038260e492988730c8a03642b6827b03263a1a15cc2a1031e02241c883d10092030c150921b05723ee40a3837b27aa1d341d488ed239e0a4439595cf1fba179c78743918542022406184568573022402497d90542486c06182b7028a06fc1bf809304da09a41ef82b922b20e4434d869d066f23241d442b98c8a4cbc3798c94856f0224150921b018607341e281dc8543012406182a112aa223cbf182b68543030c02482a10e9a0cda150c0c312aa030c08d80490112223c9c8816b039214b4015837f07960ee413680b914c61bcc3228c94823702240e581c7078a1782061c0c30a421722061d6113096130c04480490ab6232408d96950185046e2ad80490782156c044837d00921d34c1c84c30af2030c7dc8055246e06fc2b6852b05420ae408d450f8a1e465208dc74d0a5605dc32293d530720a4439595cf239e4ca431e952f27e60c849b8935902350a86bc583df05424fda061c37d0396071c1e281472b9e030c335455b81125f648cd4521ad2a1922261c089111e486c9c881c7004e03e432c44bf87a2077224cc24d26ad115e90d81dc884b10fc21b9180872f56fc84343378092344c19b8954862b16848974311807a01047df42ef85de0c44c309122862336e483642b7911e0ada177d24f20d90a8618285cd142d09f683b91550b4a453a115d6872b7a3aea10bc445089614ac385926681130224024821717550226044822b07aa0f3c024851104fa0bbc0d881b305425a7c8a291231e9a3fcc7728fb501ca026446c87e90fce21043e788252bda42e4ab590e2854306c404483d5079e079c0f1804930720c1415092810e26) (ReplayFast.packedGroup 6 0x23a608c813e8737026402580ed00760e6c97d48dd8dca0afa467c4552d1a02522b0c54b132515762b0855d142122de27c85aa8ab7156c46c48b380aa4d52456d839010100e610e803890971d3435942af8d4e0aba421c8f30aed20ce38d873d2a2d170e2c285c28f7b1d3435e429d8696223a00ac151053a0b5c41c87e10f7a00544f3436982a259641b448319242440a40dc69524850b6e39f82da8fbb0a0c8ce47d181d6122443347c582a60444a5247c18a32145c89647a78e3655123cfc4550c7e636a256c6bf09591e3e56586ad956e0eb455242818d5a0a023c6d8390b924dfc14a878f077a0c2c3be884727a23ec23c5c34500911e0e5a38b508efb029c423477988b621c4a93476b8e9a1da639c87730ecf0d0c35946078c0e420a15cc39d07bd007600e82b88dbb007436e44c9803a132225fc01d097d1d8e00e8eca8e8f0074456472f803a1d8a394c01d26e11c9600e92628e2f0074afb4715803a4072388c01d29f10a9600e82a48e1b00749c74349803a0d2214fc01d053d1c2e00e896688ff007423f46a3803a1a8a384c01d2ed11bd600e8db68de3007491440ad803a02b20c9c01d03251bae00e936c8943007425046e5803a5562371c01d2b011b7e00e95728db30074a1e46d5803a53da363c01d2a051b0e00e95008d7b00748e74121803a0482359c01d0e2d1a86343982e8d37051409c837320e91a461b883731465135e1b8837309ad1a0e39f89868d031ce410c956c8cfb1a1c3498ad88cf71cf456346758dee5f1a337c4650aed19961ce899089974f7466442798e365f1c47b88a111f222c43439887137e3d74b809721009e0924265815f04f1197e00e816b276e1d8a32dc59911c1192635397a68c7b05dc14d461188c25cda302c261047d17f635486b515c117b6387896a8bb3430492a45d7aaf21bca2eac1953115174e0a793008aaf053c4b642c588e60b1210bc451042d14160cb949489b702c4ade422581220892253c0f31251124e39e869087eb0b1c2ab439b8096435a069c04b01a50dae0af8f0486af145c36c431387aa4c6a162c0f113c10af621683f483cb07ac0f2422581264c2a104c57b0ef9081e34a8782837712cc747401d803a599a022c3332209007600e87111f3a01fc02281bb0b764a04a5d40459f3a161402241bb9f3a548c00e85fd00b2015c02a85d51ce237a46dd931f1cb9011600e85fd00b2015c02a87110ba6175494095d11bc229445238a4b149a186473792d48087042c2288a1e803b599c02281bb003a13e411287150ba6010c8eb8206808b011400e8057044a19d433e83d526ba0f245ef8916840f3e1c48e41bb8e1a1c443b980439c96011200ec207008a0af42df81710412042416287110cf61c3402183db003a06ecc81924906d50af6c8f8209808a081c084820908a2231a104c04502de081c084889f26bd081eb338209008a1c4438682bd040e25bc3b84207858a082415e82250e2a081c1ab84f91b9a2aaa15ec04507ae1db433a866f0dd6089425383ef0ba6395c57f83751be622ca104c70d0e221dcc02283d70e221c343b78045151e0b1411283751be60824388804506ea1c343b7867b0c9200acab28ec105790b1633d856f06260e6c2498451008a05c408480950e221c341ea877104ce0b12249c7110e1a124c189877089270e6c022876d12de081cb3382c589f20b121cdd47900890c4e1e98044858701ec3c64045808a394215fc4510b72531a103c7110cea174c33785d50e1a1bc434d8770808b0114b3340898ae62b62022c08909f21c4438682c3008a1844388870d05861dc470682c307c24f5438a835b011201142dc820708a219f4337856506260afc1da83a886275adc1899334840f1c4438687710112174c2ea990504ce0b12022c2c30e221c343b88089058611541cd820709b6618404487110e1a1594022849289b7022416182c5073719d42e9866f0baa2f5413386f13209081e11282c301120e6c2ea85d70a9e5dec10384a71c1e39a47108dd71bea391c128879f2bbd124e2538e0f1cd239dc6e38db5086e11c4b4e439b85860b1611287570e221c543868e411bae391cc8a87dc858717542eb80890a9e5dec3b68493044a129c1f785d31be236ec4598afc81130224c8f42078c0a394c6194089948a05ac9a68a45011237c4ad687110e1a1dbc97c8225040e0b0c10395ad0e2219f4337870d0ede4be415f93d5069e19f438a839a8587129c0208e4f1bda1a046d48e151c5e388c21c8293009e2c52103d47b00560dd49c84089948a0224afa82c3044a081c6e784a707de0b0c11282c4840f26ac6e789348113089416180891b9e081c25383ef058b392456a42079b9e129c1f780890bda2914ad682c3044a174c1a788c315622b5457989330a0a197c70b8207058902265228e510e1a1c443b786750cde0d3c044863c8927129c1f787110ba61c34132834d20d50b0ec8f82c306fa12cc11287110ba619bc2ea870d0ede4b7c30a92f904da4e6c26d84e3146659c401089392a4624bc496892b0e8e34b4205845b09250b0e386871105861dca162c4a700821ecc97d92e71c0a37ac1628da0858719942f6859906ea56b43ab84a7008217542ec888f0a0a197cabb865b0586381c6fb89851bf10b0e1128757094e01040f092fb0ffe224497f8e1f048e38a2104c2c3094e)))) (q (q (ReplayFast.packedGroup 6 0x445c884815f036e446c21c8f412212010428190f907b60e8c1a992d72aea1444371910f092e123c90396b701ca3b4a495c1b1125315e42b84927911e24761a790fe83c304bc82f411f8b0a047c82f947703c121fe073900b272d047e2c2811f1fca20d60d88570901b576c06847c588a63d6a0c2c47303091e5612c93568c0303b40738ed328a63d022ddc7f102fd1656541910e86af1404884414da5d2202a08fc11f0b0a203208fc599023e444c0a6901b02320d5c2dd911b222e145c21e95a286af44640a6901b0232047c88985992236135c769859506ae1444b08901b1e825b8447089608b2b444c246880a86af0464b29889b113a1f943e7814100d251bc405414d823e444c0d98f410c0244641ab8fa5029a04442ca818486af18041ab9109023e13f42e0460186ae442408f91130b3216ec280911b222e3e9428b843d29e50d5e0d9811f222618041ab84370b323d04b70887e8c0306cc7a085bf891a446a2cac1a72936595a1abc4710309047e2cc85bf0b7a446c88b911902a6145c08f91090872366c80d95a3002e58ec23a8185af3e3b4a08fd11b0b7e445c28b85bd2232047c7d295cd20365e7c76981a70f89047e48e83e9027a047cc5c96470ea64a6208fd11b0b7e445c28b81530b7a04f42cc8f41023e406c08c809d010660ec3f187eb00921fbc42890ff0e7206142ca834b0702120c3ca801a823f2474084816927da09141f480590b7a44642df91172236047cc2e979f1da600ec072835708824474a6f960d282618040568037144620d248ed11b0b7e445c28b81530b32443c21990531e82568c2a1848f002e648c446491b941a4362406d05f025e15c2036c06d2239202eb088f4089af3cec0cf809b08e6521c05f41e1a03604be88c891d025d076e3b286b2825f068c34c81db101620340e8911b0b8e04bc7d2955d2bea152c0f081c11e82249426b8abb2dbe123cb0b910e83c307441ef412f83a2068c34c81db101620342e3911b15560554094880b0d32076c0d191190e72246c9d08fe5292204bc28d87d7221e1ff40f08f41093e4eba48dc7390a22246a406cab101021ce4288880d1f4a246ea488fe5037e149c88183a10d6520360b9811f11824a24b2e84fd299a5ad48068af29017076c34c81a32232074488b85a910163f9488d85c50a2e2ac404087c50e723e9494491d10f29202e88c91170b52076c0d181d1037e2034881851110161ce41d086e3221e10cc88c91170b52068c0de8f4101ce47da405c5c51561076e34c81a322320744199921b1f4a055440591170b52076c3ff8891101a1444284850b0e6a150c2198e09221d202e48d80e71e8206f4405491b9236144434c833324363e940aa803d0346075c3fd88010fc223647f28525221e153c493824504da4d5c88e4927ab6a1a6248dc6992742202e4058fe490f703d4073911315223d02405c6990666486c7d2880b2b81203e0eb87c18f821ff2406c5c50101202e7d281a326551f063eb94a68d33446499e911b21f2056c0d181c11e8207843fd80e7037e3f943f0911b298a050c241848f0a22145c88790f7222d174eb5c86b28347446487f81992036069476981d1034657d487c86991e82039c27d815b023e012439c834b06a642b496b803f0ba63f940df81612236167c0ef87ff0f6e0c2c37186d9221e5ae421991168ba707440d191190332406c87f95f521f201241a992d7215a0ccc0d28ed30d323d0407390f902b60d9c2e9883d051e1ffcb7c940d03bd1a664f29453009206f4856828f0666174c7f2447f8226575219cc1050de1083e23f86992d790076a3d96b728024cd434e801c841b09b450441e18b3e4e5a036c26b00da442423a820e80db09ac19c806d03c213f4106911686730694107d6111da508362d4826b04da43e40ad8267215a00fc13090d9009e0914b088ed3034a03b4621820d2762443a0f0c26b04da43e40ad8267215a098486c81f303a215e40d18fa500da5a5ca7e87d7051e1ff4a298ed301da24740f0406d84c209ac86c804f04da43e413390ad048a023c045807d0af2202c40687db00da190c10784fd2d2e3e92107c26b04da43e40ad8267215a00fc13090d9009e091404581d1222e171419c9113087a03d43da406d90161f6c407889502b600fc704910f2d2e3e9427e887b222e01b42d485430a2a446a106c26b04da43e40ad8267215a098486c81f3009e0914047808b041a083c1478333066a514c7d28ed3243e1f0480d487b89fa445c2d48c42841706640bb826b04da43e40ad8267215a00fc13090d9009e091404580cd01ce246c10580cb10f5082e0cc826b04da43e40ad8267215a098486c81f3051e249c122959b03b23b4c3fe80c3100e0ccc105492784d624762cf911a92373d0480d809d1f4a0cd4ab7487b9da611d488484fd222e16a448d8c430ff6443c3e483e91c123a9424194968f8303b412280b1007613f488b85a91886443c3e098f1087a11cc43d47c1893e62e431d8e328d0b136434247998f8244aa126c24b049a44e2374ceff1d76168c77d45cb8dd2172a1bec5550e9a1e64a7d877706fa1bcc27084e3118d0df62aa87990eee09a43a694fb06fa1614519891c8f3316142aa864b0c9a1e642e28a311f7124763bb83d70b9524662d6891781ea10f447fd57d0a8523b6239818291d748340fa923b2e69) (q (ReplayFast.packedGroup 6 0x1e74884843d223213d488b44c5803e047c4399113027e0914047808b00fa1314282c5a522351316b0881772622056c08f88731da63cec01d91130306076449984710ffe4bec98a9109098a4474704864315ed07867d2811329b9007e049910f03c2406c00f905f027e01a47f2811904161f9c3e785051da6047c48a801d1e8257ac8894505827e443c00f905f03c2406c0348fe502a2446c2f285052231179604d819f291514160f0901b007604fc887801f20be01a47f2811904161f9c0a8850500263cea282c051048a204c94f420b80d23f940a8814100db146c88d401f848a04fc88781e120361794769931100da03b401d80512236082c88e8267215a204c076803b02b64bec94f85a30fb6445c00f86ca841704fc0ad8051048a10d49fe406d8bca3b4c076803b03c204fc0ad901b221e09140458093023e44640368f410c02444c27384830a0a51bc3e694b304164472036c5e51da603b401d81e1262204fc0ad901b221e0144122911b0b3e4ff40c1843500d9180640792ed2bd517960f0808b00fa19620f0d10f027e1fcc7f281510c0207847f2979f03663b4c7a0911b091e146c2f246018fe6443c04594991da6201c82f8601102710cc217911709ea4422403ced3223603b47f2851b027e3f940a88245270e42c43f48049108259123f9c069027e0d840df933d20bd1fc600991128f3b406c0cf809b124d175e2eb96528c0304fc0348fe502a209140d98f41223603943ce848f2989175e8878487223504fe87c804520be04fc30087f3221e444c07a826d0bae0994856803f0116024c0478a0d21b2013c122811f0fe244640d1940d25f605740aa91171f4a13f427f9109201a17cca5547f1848a022ca4c901b100e05740aa87f0900f03d401f804f0f561f24af5880a8fe743e4022905f0c02444c07a826d027e175c13290ad007e022c049808f141a436402782450fe64a7c3d98801100e203ca4c901b102614044ef4813a23a42b488496af051e032a407d1190346374a3f9c14f02ba05547f291172c163e92300c13f0126047c99a90f9027e0ce4022905f0116024c08f84ef09060994136900d2212175c856803f0116024c0478a0d21b2013c88e8245023e1b4435f8daf2cca1804a29901b1e8251bc3e6885310c61edcaf38631029e057488787571fca4c9c88b4339823e47f46cf86bf0671175e88e811f087e10ec21a91132212443c8fe8d9f07d2175a09fd0f9008a0a7409f911a853b417c40a8aa92bea43fa09fd0f9008a417c76980ed04ca42b401f808b0126023c50690d9009e09b488e82450fe6445c09f843b22120a74364c4f50ae10a76022905f09ea04ba09fc24521f209b40458093011e283486c804f04ca42b401f804520be3b4c076813f27fa417c038814f02ba05547f291171f4a06fc0e1811d09fa446c80d8aa92aea27747a091090a22443c7bc829d091e47a4209413f808a417c76980ed04ca42b401f808b0126023c50690d903e6013c136911d048a440c09f8f410d923f940de911b20362aa404d87f3222e204c40781551f4a13f4884829d0f7e1fb427c9119299e249a409c43f087610d48899109221e127c1f485252c2d203e07690d9009e4ff23f9c15d0882168c97d46c984da0994856804520be3b4c076911d029e1b2488b944d0fce050c28b911a8d93053c76980ed04da44740458093011e283486c8265048a1b247d28815101d1b26856803f009e13f4884843b253e1ecc3f3880711d25abc80d95f5140d0a76769809b01da57fc27c9118827f03b486c80992bda1f3440994fe808b0f4c87f40138126004c769811f0039004e00980691fca0544122808f01260424022911d04ce3d6c86c829d2036046404d813f0fd21f8c42087ef06ce0ccc024817e853b0d840348fe5036606d47a09103109a0054199985c808b00ec1b0824500d23f9414e901b03663d0407280451f4a1b244968c36808b01a47f2804d09fa61740229116853b02c40348fe5023205dc37d89e7222e1f8c27e87d71f4a0cb4a53401386c2091404980691fca442414e911d0876004c02483330fe6406c49b819f28c2446427c936a8fe700ec0348fe502a201340d98f4101ca5762009c43b007601a47f28151048a013400988bb203606cc7a087f301ca30dcaec810f1f4a0cccab248bb80d23f9408c87f39fca1bec61b87f1a22e1b2e27c8fa4802701a47f281512232004c0728f41036615c214ec08f012604247ad90d900d23f9414e81190222406c7d281b3036a61747a091030666005214ec0691fca023c04981091eb6436413390ad03e600ec0a88245009a04fc3f487e3102e2104365882506ce0b1c7d2833330ba04ec87f901b00560f2404d91030f520b5c1f38f410172443a034c163053a22ec8898109036206e40db8f4122363e9480d8113126a24dc04e9103124e1fc43f987d90f9e04c403481572bda246c87c4937823e007419649359f4a10b4228844b088a445c884910f02b20f9c2478515081a21843eb892f826204cc496c333009124ae133911c924f05fc80d48bb853a3e9487f83d321f2055c0d8901b007a058c02a81e7036e446c27d8f412dc21234a3787cd107a4c5488e88bb04ce209485648bb812a4a9450484551176443c28a9116853b24ac14e892703720f6a495c1b9124e43e40d8811d1256446427c95650a02) (ReplayFast.packedGroup 6 0x4bc27c8fa50096039c29284f5221e4424247842f10ce20049e44123a236047c0408069203602fc011905f025e13e47d2804b0b4a444cb4a8ed30246120c247858d0b22443c57893d32b3d048e04c8155273102fe88d802320be445c0ae804b023e168c9cb87ff112202fc21e8122817f008c82f804b222e05742d193970ffe22443fe92e70ff61f24034901b025e15e4073811f1c8638fc88996951da6026405f80bd127a587434b82730d7247e421c81238a861444040404b80d2406c011905f01ce012c08f81a30092446c091911702ba168c0008511027e444cb4a8815053a43e487f850103be0d4c884880125ae571209fc5a302ba10f42a188912af5048e034901b02463f9488d81bf0046417c0d180cd023e13e440a9695222616942468001295e31d2091c0490e72008c82f81a300d2406c073811f024643e414e9695222604fc88b84f91f4a43fc1a1911b25d21694359910f0a46000209fc0692036008c82f812321f20a74b4a9113029e039c08f85ad087a000428888fe8247008c82f814f00920ccc0d180e70096048c27c911721fe0d4c96b98832b8a0d5a091c049066607e47d24069819a008c0bb8069038d032e3f7968e80d301a409f81770046417c0738571223604740b0802320be13e42809117221205242d184390a2247da034c13f0046417c073804b023e068c0348123019613e428090ad21f2000488b84bb221200fc128851108721ee20c2c34b0d6505be3eb87fd279104fe011905f1f4a05dc77380e727923e9401181771dce044c04e8fa08247247402440cb8046417c27c8731223501a60bb802320be012475b835321fd008e011911a808b0124552402380d23f940098023222e05c40228f4100a603ec5488a83012a444c887844d0a364424b07885310d2226c3f585d711b21b2c88c4045808a406c011911702e201a47f28013023e032c288851b221e01642238a832c7e038c0848081222616742c6911912c213e419640cb819a01140119117019611442268447092d032e0098065008a01a406681cf1fca406c08c8059221e123c06587e704160f3487c40cb8f9e2194b0e95eb137a3b4c889833922110116011911702e2004c08f81b31e820114889848d01963e9427c911909fa06142ce9109010210dc288854d058a5794769910f00b22202065c1b31e82011488996e10046445c0348fe500264ba48878059088e0192022c1b5220606cc7a08023222e05c4009810908a2518c04a90d905d20b5c4bc4023808a008a058d5b31da5008e87c802321fd01ce28b85a10bbd008e0348fe50a2e008c0f1901b0232020c3f5889502a6004c08f81e70792048c7c985a10df6444c229911c804701a47f281b31e8202c40358073004605a40b78fa521f20e444b4825925ae443c88e81f52c71008e0da802330ba032c87c92d706a60f6a065c02330ba06d40d9853500d2004c08f88c1251242b41298247223a436402b927122261684040852d1d8a634c2f385e10a6d02c60348fe50a2e02c487c81e702de01a47f2851702a6050c01181b31e8201a47f2851702a6004c08f87e70fd62254091859b0b4244640659112824714d40408543116610b404a40cb80d23f940a9804d0a025a548848ed301ca5712011c1b5220606cc7a080691fca145c29a80131f4a04440119113021224d404a94631166436417482d712fd02c60348fe502a6050c3f4884106ce0ccc024985d2cfd004e122813f06c2004c88b815f019602c40348fe52236145c42682c9125502c6058979b027d02c60658fa5027e004c88b815f0162406c0da81bf0382417c7f2911b1e82145c2d180e70046479488987e12d2a1fec40a81d88197004c88b80b12036091406581b5037e070482f8fe5223604bc7a085170b461404073910908721562065c13f06c20f8409f8013222e057c058901b048a01a4c2e8fe522360ccc28b801f85320d9a009c0b12036007c09f8361023e048c0da83db2236032c7d284f90e2e446400985232226167404040cb811e047c09180691fca04fc122809302224bdc06583330eae012499b41238162406c09f8361011e024c08f905f0d3213e47d281231fca07842b593370a22086e02483330ab507862a7905f0162406c88d81231fca04fc1b0869909f23e940ad811f0102169488996951da620543e0922e824702c480d801f02462772065cfe502a2587a058c177003e04fc0458093023e131427d8f410162417c0ad80cb09ce12742418ed31552587488d887f0f96167c2d19119222e13e40f040cba0be039c0ad8177048a022c04991130bca086c065848328de1f343e487b70ff600f4020880f06ae3e9210dd05f1da62aa41cd40cba226417c0ad809d0196031c01784230a22086c7f285252236445c32295ef25de150a10dc0e70232564c3f394b121fe0ad485640b1898a3d0427d8177003e04fc122808f0116024c08f80691fca054408c80b11da65164063802f093a444cb7085e50b7e108c28881410fce593ca589109215a099c10d45bfa2265b8409f80691fca05447a084832c811276a009335093a1bc2058c13f0fe20394058803b027e01a47f28151048a17943d587c90b7e3a922f2c437087a44243649116898b05dc00f813f048a047cb0888731da6444c01d8f3b098a417c0348fe5009a054408c89e70fc61f9c3f7964f253e))) (q (ReplayFast.packedGroup 6 0xff45b880be830361bc57584bd15da0ef49ea92c515de0604574412380e2223c09145b9839e072407d80e08223044455644eb896a194427585ae8b5b1c6c29c858d26a516562bf93da8b07166400d457583d61e322b4c433106d159e3a587708abb3da482d80ef1d71156e35b9894823f0a4439592490cbe256200fc01f023d02fe00f80be8ab3007c4674557803e1572284c01f1085141600f869089d3007ca894043803e010a26bc01f24e1117600f845c830f007c0c34477803e11da267c01f1d91019600f80648777007c1dd44c5803e15d225dc01f115d129e00f8642871b007c1c6441f803e107a1bbc01f06ed125e00f85668917007cadb4485803e4aba231c01f250907b600f81ec8843007c50d4411803e27c21fbc01f08410f3e00f896e876f007c44f439b803e2a2a1c1c01f11e50d9600f8a7e86af007c53e4339803e29ea196c01f14e90c3600f8a6083cb007c0f242d5803e25ea164c01f14bd0b0e00f8a4e842b007c10a42bd803e28da154c01f144502be00f80ae853b007c9524299803e0c32141c01f142d09ce00f85688443007c50a414d803e232a09fc01f1421025600f846280ff007c9124037803e00da03cc01f0129016600f88c680af3cfc88840558b46457a029c7390d7a0d2c286401f803e014c02c84a925ba270a011d53f2bc5007e00f802303d65bc200fc01f0c65008e00f86330b32007c492807900fe0ed400d88b30b724744274401f827e007c1e4814d07aa015c0298023124225e200fc13f00ae014c02a822107560f3c00f802328ae3fccb1190e28443053402b805312f2007c8a282d721c504fe4928221050604fc2c0857f04e6284a141c05900a6094e35f8461096104fe1298599124a238409f82538506094c4e585911385094e03f807909ce0a0c129822100b2014c14c92dd02ee28ec0c796f10e3627bc1d5866126c50a6603c807f09ce24944a08001053a0a0c02c8a4904a605dc4928a350092063c958829912050a7602c805325b90a6611089250f5a517c9f1829913f638dc4a842998f5a472ca88942f0f090a0ec2689ea84e704fc470425380a601540e342478ada1b92118d50b009108864f1834500922492105c6a924b107868d098d52319068e8f7879283430b440094183a2c212248ae41818af63d720a6c05700a65e2209fc54b116504be34a846b1549048ea5f850b0a1214ac39a8e0882430124562411f8e72288c35940bf8e720a0c05f87dc82234afc36c40bf824256da058c3a30fbe4fbc9c48371237901f634986b50ef615ec2c8937b11f223c4438887d235e47b49a792830f2638f416a86ff2f1901eeacf94c10edd01c629685b52ff2141a036c4350bf208c4208406b8a9e1daa014d3d326c20d92013c54f0ae500960cc9302803f01e401280c700523c94745807b004e01ac09d8f0d03423d3400f8f4500ae3cdc02a8f15078a0f447aa84a7002501ae745802909b63c9400f8f4500aa3c541998f4d069e3c3408881a12c6100a600f95851e89007e014806d00ae015479b824b1e2a054400f4029805201f4199806b1e56088403882b51e9901c603e8333005201ac795822100da015c02a8f3704963c540a880591ec613ec745803b00e23c3446c87e71e9a0aa400980ef132a4d5c2178f6d2d523d7a035c33300d501c619982c280db01647b180551e2a146c7b5406b80f6009cabf4069887a057c3da404b9b3e1afc99a4017a9ea51ba009c11f00963d04035911310e6004c88b80171fca446c28b802320be168c0348ed301da047c887852d086600048fb406b802602fc88b40698096202a009c02320be01a400985052225004e011905f002e3f940258f4100262a440b681731f4a43e4ae087e90fc221043fd882531fa42b487f89e51da501a600b8fe500963d04009811f00d2444c548816d02e63e94035887311b201b4887406b9f4a43e40258f4101fe008c82f87e30fae43fc038806b01da3b4c05894d7203502c600b9373109901c600b8fe50222008c2ab905e80d3008c82f80171fca053c0258f41002603d40348fa50222446c2ab90f902e601c446c87e10ff6076440a80f9029a1652038c0171fca01a47d2802320be03d40a7811f0a220004b0a4069a236008c82f8069203613e4097406982da008c82f80171fca053c0348ed3030611c427e910880d3005c7f2804b1e82008c82f801301f25144541844d221e442428d960f095e532200bc04b1e82008c82f8013223601a47d28161016221ec54891130b4a13e488c801701f25144541842d089a443c884848707ce11bc267888310b20af200bc04b1e82446c0de901b0046070c0348fa50162417c0b080131522444c2d284f9223221ec8818ed3155223b423984d700e20edc00b87c30f7e1f1c27e88590fda221c44b91090302133c2c183f70706122c24287048163445c0589113017f446c011905f0b46047c0ae80810a222462058c0b100963d0488d802320be168c0348fa502c206f4029801301fe02542168445221e14548fb95b3155102c60258f41004602c482f406980963d04011905f00d202c607a80ed0162444a034c06900963d040de901b0046417c0ca93c880d3008c82f804b1e8206f4918901a8097048c288802320be01a480d80bf025e13e47d2804b01ce446c09f96fd1fc904fe05f81230a2201a480d802320be) (q (ReplayFast.packedGroup 6 0xf6c07280af06d6455a00bd151087214448aa914b244e0f9c247801701ca03a477290ff28b219e418940cf81a206c4815810f016245447da821702b2044c0ab81310fb206c481581b7019e3d320abc01d2cd9043e11785bd2fd503460d8902b016206dc7a695751f6a0344b36870b0aed03467da811322a2056404e87d50261033e04e85ba816307ac1288451146206c4815810f0a4e1494288816322aa06dc0dc8f4d228a0a7c05889831f6902c67a6809d021211448a5812901a2004c16980e9019e02c43e684350fb2455c26b855904ce448c02495df217103468a58269079e0d54a4982212ace455c871933917d902c601e8f4d013a091402880d101621f3400c87b702ae448c136826904be455c0fb881921c509460d8902b021e14948a5851122aa453c2188487036e3d3486d87d1228e2274b2984f522a5043e0b18149036240ac1288ee5013604747da966d021e45540db8f4d01ca099214fd1550906123c76a914a84cb2afc55e858d101909463858ec0845f06c481541f3a246094414f90b882831e0c9b2407582a614648a39157086a00ec026814121fe08bc40e885b10aa217442f82f9137a17dc2fc86210906438c0f98074845f01348ab91470a32054c0a090ff0a6a10d401d822f10be22342a2976d0c4e1eac07683d720ed08be0a090ff086a00ec17c89bd0bee17e430c861b0906438ca2081f3ab8e03947a64141886a00ec07782570f661eaca20885710be207430c82f880db042427796111dca127c8a591550a36013408c81410fce07cc8918483093e452c8aa851b023205043f38865137a451c3f48817105a1b44b0880df045e25d48ab8259086a01b4206841321c60f942fb8823095d08be772803b002603bc12a88e70f2a0c0c199915701ba281a0f9c4d7029a455c00982572b9103e60a5815100f2448c1328494813f514c147809f01f242bc15182b321721284ad58603058e0c2416f91571c6637bc8719147229607ccb578805045d1486b088f4c89d7077c07a80e7229e56cc7a644cda2a241dc28884cd22a616a40cc902b0142150ca3d843d229d133628891510b0a13342a1852126c91336216843d003a453a14fd1230496095412c90e321fe0a7c8ab44afad0a372224ac25f21c6024c0a68013079a0dc40249145059e2a94aca82e9300e514c5038a9686ef05cc1bb856a89232b0c5658a970d5e081a23dc5270db1101636894b687431b444ff422184c60882161c6dd2cb5083e22581050096083c6cf42c1abc212bc28c82f88043112c085802083df09ac14e418181ea32ea088c25d04410376b5480352be102c6247801680fb14b46324067a6b250243818f4280ab1d2c31b936e804f4f545648055158e2aec013807d00ce1aac34486d103022afa03ec5910af60b02033c07d004e2aec35580670a2202c4464891f152e2adc35582091586248c06e40b18e720ccc3a994190c2604441d08207152d019e01380670bce240a033cabb00ce61b203ec02700aa2aec2ef807d0e721aac34486d1106646ccb3083a111f2164c35988b1157a1d4c35080b1161901f60138abb0d561a24368807d03032eac033966080fb2aec013871b051e01f455f4027804e2b2a02ac0550b0a0154368855f0b8a17040f7864280cf2aec2c98abc80ab009c9ea8abb0d56177c01480550a6a153c0338081024716442bd81a30dee4d4a033c77b08b61aac3448afb052e2bc42c684eb080a4d4c2d780671616100c37c88a70c2a1d2c9e288c510fa22c4328405580521b44272872b004e4f5455d85df02462bec0c0858d15e21ef43a68ec508f60af416183a10362015483c4181852e1cac202840303022bc43a68531281211ee14b8689156a223c486850d0ef223e2202c45b0d561a24248952110f1060657d840308162c2c0c088f90d3e4f0458141818e961cac355868911624f2c36b412380522aec2ef81230a22020434485930e8a082c930890711621a8412b845b0d5621f424a80e909221014028887108f6240c3d6857b03461a7c4b8853b0ce5048e55e80291576116c2ef81230af2060455f44638e9a1aac23141818e9a1aac2c8818108c721f424884030a55060647c89070cea4a5a091c74d0ade0e0c0914029a7aa2b22013c4cd004e2aec2ef86d108c61394395874930fa1dbc8cc81810cbe00a20c0c0810b1a0602231ce39284a161423144cda7a613349ea85750bbe2aec36884e5158e1d4428885cf0b7e24c457a82790c9215e420185712fc25e422e7c7510d12179429a854d0cb2173c30e873f2e2a235c46988a109821d6c38c871f0e122acc95f97b11b59196635586890da22c242bd93f911f221c445892032cf2272436d8aa507de2bf417b87352b522a722f2c75108b61aac34497270a5e100c3248b0927f223e443e849116124fe4478875124062a942f287a50b46316472f97b08c931cfc32445e596124fe43d285e511e2316470197b0899b1b442ba84e51576116c2ef85730cb24f4c266818115cd1336266858d0101133626691910a722bd232cc6d10aea139455d85df15da325c2c691988aeb1b44c1c85748c931a2430e86492dee5c52328c8f51549190e71993308c6716142724601a7aa2b8a2f3c7ad236515d62b985748bcb06c40dc948e8bbf12dc55d45d791a249522dfd3d515f10ff607a8487000902fe9f7821f2a3e) (ReplayFast.packedGroup 6 0x4542050c5850101027e8a8843d000a3fcc0a9801d205612cc0018169009a454c15b809f1dca00ec0cf847301e258a43e187c711221edc443824509aa01e42a185490a3218a48a5844922ad027e00181692b1a007409b80c700e300b424b401d803a454c8aa859d000612cc00b8081036617040f48f4d09fa451c21b82c523363b9200ec01709f2454400e8081004b16848aa401d800a3fcc00184f922a2054c280914720a6455438e8f4d2f3e01c4772401780060074012801730ba5e7c77280051fe645440a991470a2206d40d991550a5a14bc7a6871300e2453c22288b500c901c607285a1091a1b3a00ec025228e005c8a88439000a3fcc81591551b36144400b9151000a3fcc815811922aa020c3f3852d004a451c21c8153000605a402685990b42453c2228065003a091477289951bba43fc7a6813f0a8d005e00180712056005c0d98f4c802f13e48a98025228e1534038902b002a453c2378437000661748aa8511091a0b14af28ee52296028400b4015800661741998169000a3fcc084807906e206d40d99123228a0f6c7a680150222438a038c4f92fd5009627e8501000a4744038402185563e9a007c65d157d000e83b91550162000c27c800f0092243c2b7919b30960d94338810327bd005e29196df003d003e55f80030a96000c00784f90b8e13f48a380052dbe591cb0b8f4d0906137406c91531dca243cb49400f800613e42e3915309fa451c83b80eb22aa00147f9914b0a360094815969522a600147f99077029e3b9448789d508ea53aa001c993000a1c748a88ff320ee45540a780810a5a16d4001800f229e1114280801d228e3b9421c80ed11fd003e0028ff322a21c740a78916800741dc8a88abf000a3fcc0a7804d22a6243c0cc902b0142141ca3d8443229e03d421e8543111a224c3e487e10106000c007929f2bde09140f98f4d02d65142002c021002e264c0378005010100860378005002e41dc010957529a23ed4c10902a80df005c83b91550b3e454c2d191510b4a453c22880050b32059c27c8fb502aa13d418893250e5603aca6881490e2240ac01986c70eca535cafc915722461f6c3ca914a8043001400b94d1059900160379151002e41dc0ae851122aa168c01091470872150c44887ff000a453c07a81de800b027c087800522961114082849c813f455400b907700de45442d1810f02ba144401091470872150c44687c9000a452c0678ee501da1b3c8a7809f093e2b7c0de865c813f033cb0e8f4c804300148a583e9002e41dc037915102ba45542d18511019e382439a809f229e03d421e8e250a86223444880210ffe584400b907702ba4554772847322a614040ee8180813f00148a583e91c121cd400b907700de45440ae91550b46043c4398f4d00421fec44693970f061334280890e8043043c8aa801720ee01bc8a885a31e9a039c002914b0a52144406787c9102251bc06a859720560b1c3c881bf030e52d2002c01720ee01bc8a891550b46043c20180050cd6325a002c0d1229e144403791510866033c00b907702ba45542d18543111a217c20683e5137a451c20988930042001407980ed01ce027a010c2450c4207cc0109157002657c412790b881a31444067806f22a210cc00b907702ba45542d18543111a217c20985f7137a451c44988850806489c07a83fd09a6091430f86d122ae1ef48de406f8a22033c00b90770a4a452c037914f01a205547da84f909fa454cb13914681a3005c83b915500de453c2d280f502ae14948a5810f0a22033c55f82cd037a3d34433930e80df005c83b80d101d601ba068c5252296149c28880cf002e41dc8aa815b02aa448c7da84f909fe13f48a986b3228e167c1a389bd0092217cbe7406f82ae14948a580510a4e1444067801720ee4554068859f22a613e427a84f71f6a1e0c8a383110d6626f4430885f0fae215c3d58135103a091403783330bb6528c85c40d18a4e144400b80d1059a01243c186f5037e4b320abc5252296043c00b907722aa10c4217914f228e13f427a87832972454a087c0170ac1027e87f8ee5013e3d32068c0cf002e41dc8aa880303b1033e0678599021e005c4c980cf819e034404040cf819e0346241801720ee45542d285a3229e454414f92b51e99033e28880cf002e41dc8aa810f22a2055c8a7848d01a23d340de8b5082af033c00b8783157d043e0678fb5002e41dc14f8f4d037a40ac5a880eb320d033e06784f9053e3d340de8570819f033c44740eb81da039c2908ee481a303d421e91f6819f55d400b91550e72033c8a78487091a452c7a686e303864b32067c017132655d406787390a224544068914b0dc61b7c1a38c972eda25d41f140d1819e2afc00b907702ba4554219848f0a863d3444881bd0ffe13ac32e40cf802e41dc8aa80b18b3e168c8a984f922a1005e8aa8017229e02c424681b71e9902c606781b1205604740589151002e453c21e91550b42034428881b71e9a03aca3787cd0fa6214c44888512ca6454c28195650a02451c2a1962502be452c89183470dc5033e7da80cf036240ac0fe966c819f02c4068851122a2005c8a7843d22aa16847da81b108fe40aa00bc835019e04740d8902b021e042406880b122a2058c28195650a020ccc8a381b70372010427d8f4d002e11143718079003a0d1c1228ee52246))))) (q (q (q (ReplayFast.packedGroup 6 0x4622023c3a9000900e601c837501ce03441f181b50842398a01cc0d102625f7c9a5837501a204c43bb97df0d4a0414068837500720f8416381310de61ce43b8874b2a6a03641d183332d8a1d5c1ad94a12d6e011c56591b7037e07047b7810f0a3a0e3c009410f86de20ec3eb810f0266485c7c08f7f2c463c0a099cdd51fa5043e00990a1242e441a023c10f0746034409886f30eae5b14199873906ea01ac3bb87710e960b1c01c810501b20d6c45e96b729420204a9a8fd108521d3c95a8acb011626d402381d31cf63a6c0998f570f6a21041b781a10a3904ce86e836f107e4a7cb6990f0821f04c406883750eee5f7c087410581a20dd409887772fbe041445e810f89ea15ba082c0d106ea00e41f0839d02621ce43bb806b0ee21d2c7e880d92fbe0e8c9ea86a50756020439d86f306b6080c08781332a120412099c3ab18be1adc13b8c6f1592323459c858f1c3a471a087c73b09ce022c11180351b924b4c2bc810526a2317c13b8c6f194631fc3478e66820b0844333878681c73dbcb744047858e52842b2874b2a6a1d5c0728a910446038c26f81051e3a011c01a803108520cfc6e496b921023dbc91a403986ea0e7406881310e721ddc03580810ee21d2c39d8fd10a6a0364bef83a32d8a4f543ab81d10792019401c810f02661a941ad41338de612cc19983530d6e04f41d6813309222b2209ecc5f18a6315c108872114d904ce1d68133190a321c73c8c8c82670eb435b858f0f36241448189091112472c3d78a79306a16c40bb81790e0e3ba41b4851e821f07440408acb19722cec087857f11f61fdc2bb8177235a31c2087ccb91936043c652413187460e74b6293d502622b2c55b8ac924da2a5a098c3750c6e01ac1d1839d026218dc09e86b700d60dd40688133249a241421083e10756176209ec06b11c104ce35b86370c82185403583a3073a03440998135075a4f5431b8d610c2a32ac6468b390b1e238c3cd8c7f1206472c8db817727d104d69ea8c5e826715fc108801308d61e1c62c88f10e86237c8d786628263190430a80d12d8a4f546308cb9195a3294647842111c215fc10893e30e420f8447c83ab117e4dd44718177236e3202087c57f27c50356872910105a23d42068c31d0636035418b830f01a25a0c08741119cfe093486e40d98e1e379a068c0d1019e0c7418d80d501b203943228080821f03943bb4107827a1e62081c0cf04fd030e39a80c281f3096c47540f18aa21a6a076c159026503ae046822481cf0f6c06783dc81cb158c2b2807881b309cc2c285cb0eed03561e8800481a30c7492480590c960a42067c3d50009030e1ff84a72f0102c610a857681434924aba409f90ea421204dc54d08324baa043d12722c61d648b44083804e2ae203ac73d075a13c4bad4025ac220092036c02d260d009681e96cf1a2600940248333069e06dc1ea900080c71d3483d401d88aa3d6a00ac21b2665001600a8fb5000a3fcc00e8049066607e2017c16f0261007600a8fb5000a30dc7f94015803a453c012902b005e114400a402f802e001438e92a7157a0094815801d229e005c0178003010245548a8859b22a65a547728501021200147f98063309a0a5410284ed2296114c03a4063802e00bc0018025205600748a7808122aa45442cd8063025207440d487f911fa1fd48f896951dca001438e81b3036a319405d8cc916b2335c6b6966b14f22f0a031c003004a40aca85985c805f07ac0014025800a3fcc08c8177004a260c0028ff301064542012c7e9108200948a88003003a453c084816908a201e412280051fe603e400b96070eae01641b69122804b1f9c43287e30fde1fa442080051fe60464001801d229e042400b81690a6a054c0128f4d005e018c8a985bd0e3a020455e8049066601b403c824506e20d9c891406d8e7214d4002871d22aa451c00e914f002e3fcc229844522ae452c37d82c1013e26f489185f721c6120c2c883510a2642e42f9937f21e9018e3f180251e9a1fbc03196111dc9018e0028ff30232026c031402f800a3fcc08c96111dca026c017915300c7067c0bf402f803a453c2258003021200147f985bd00da139a012c0051fe60464001801d229e04240b4809d004a018c07280e91dca43fc0578087228e112ca3d807928b2030c01787df0801021e00e914f000605a405791570fd221043f180051fe6021c871809f229611140a696b32245027e2fc82c0810f000c00e914f021205a40028ff3009a524c12e844522960f9c16087a90bee07c411e82e10d45009604e80051fe6054c3f387cf0fc60464001801d229e04240b4804d23be0b1c01290ff015e455ca2690b904c601e42258445228e452c02083e7058212643d485f721c607c411e4025800a3fcc0a987cf000600748a7810902d20134a9490e30f8a455c2208257289a57146ee90b9228e4804772401d802e0074815802501c6000c083801301f63d340808ee50076027c8a8843d0142120c04684892296108c01a808b010e477ca9482c70476438a043c003004a04047728017003a40ac0718107002603ec7a6803b013e454421e80a1090612248a593bf228e11c4046842307ca1f3442c8086814300147f9811928de1f343f296b12bc2095c124914b22ae488c8714025804a027e27c801d0ae1020e38e8082804b027c00b80a1004a) (ReplayFast.packedGroup 6 0x3b0423081e70ba219c40f581b103720af41d1873907a606dc0678571030e18cc32b83530a0217d4aba80a128321b8c32781310b9a48545a9419d90622a920c3c86b0aed060e5608183030e328a0c1c181193e060cc268ca4830703d46428181193e060c648837d194231a4560871b0e7a16049bc88f71142067462b8075171607acbfe93e7132506760c1926b1921060e0c188c918ad060e0c18b31158201240c5c3a30009060e56080490afe03d46428181193e49b4a2f8b8b11e246bc18783b92a963284b008c7702af0d5c75f872881eb067c651818303163294560857f0b1e1d144e689d1033a328438d853902ae228c2d785951142250c07a875b0ebe10fc12c8049066657620cec19f1946060c0c58ca5158215fc2c787450302327c00280490e7200e41ba83a317162cc41dc88ef02661abc21085671939062e0c0984d193d061e0c0878b193d060e6488511033906060c18c9103023294c1c8c85052a31dc2c68573077a50448d085391941060e0c08575194906060c38183192206044788ac103b2506c650818b19461c6c0f2418b8306162c6484183830223c4560819f0341060656081d90e7246bc45c91f103160eac0c08c91030607a465093d50e9a328cb86895318ae54441d688f911f62e2c42585090f5e0c84194817707160d5c3348c770b2212f4bf3853508c507a60c583ab0d521cf4b008c770bae07a462b83ad171506068d7818b075621dc45c8ac103b2506c65097a5033e49ac651970d18ae31a438d8181075a252c5c588f903d221c44588c770d060fd464e41e987ee102464e41e5929631a20eccc8511c261d448193d50f5a0686651970d2a21067e56092d100910676935801b1581062e35488ab311e49f492a8ca1193a1d146428db318ee16446488555061a061e0248ac0830715f463441818b0231a2061c21d018601e20bfc37306e201e20bcc9ad1e660b3c79e416f81062b120b1c1010e290376174804185ba2a92007cabf236e01242bb85090ea601041e683c50772062c007984b2e7e5b740a382d480830104025c3d30009010655f81c90396584432e88c312a900f61cd86f2804300f401f81631f2e0c4402085e90bd6008401d8ea12a8e05bc37986ed0896012a020c021007a00fc0b18f9700763a84188835f1f36551c06e816f1c123f342a989d31f850086010804102df283c01e803f02c63e5c01d8ea1062229946cf92a31f8a113c2f48267129a12dc9c0865314561b141524041941e2afc010803d007e058c7cb803b1d420c44020834514d605bc2c08a5c82df087c2f4820f0de5008601d803d02c63a8401f80211f2d05ae1a7800482c7058c0248abe82c700fc0208abf02c6430c28090cb0e6629ac2c08a0e82c70d4c002416184ae0924878415d954215ec54c415791ee24149e6414f80922aaa0a6c0cf002504f62ee863081e31ce43ba874b047d034e0cf819d1d4102e68e29047195d02b68998315226d01fe09684b109c900d65868b05195d000e01a8003063601fc0b6813f0822115431f856e80ff183400180cf2b9500d602480030ade0c7439c85070a1604e409f81ef089618fa001c60d0006033c4aa80cf01a22324024860d0b12000cc268579061e0c5c18d831d02ee15b40c6818900fe0f1c1e884570dca1324056813d09ea029c01a80912416111c18c8037055203841ad92532c6a38441cb92dd03ea3aec792905108e20b5c5d240358e725e042cc8079264a052c01a93053216494cb1a8e11072e4bcca35904b2a66427c26583fa815b15b40c6830f019e0344464800300920c5c03f83d108ae1b941e3984d003607940a680a78aa2153409f407f819e18340ee80038006033c187860d00fe072c2bb86710cee1184375407f819e0f1c32e4003819e13e418b80d1061e000c0de81c1014e614445480490d7e1ce42b6807f01ce0d2c35980ad0c8a04f4b4180b930ca14b43078754815b01242c2800101e214b420b813e80ff033c2c2831b063a01fc1c686453136105c0004003819e1614187800300020124c268503015a0f2c1e88347039a063c371856d1d0e3f8c89e8f472282123c63a40ad89f21614001804900020c3c0688c9701e204fc18e80c3068a613418b81770af20bd405683c7073a15b47438087099209c40a740ad89f216140688c9701e20c6c18e80e7037e5db4504852c8007033c05683d1000502b606780d109f2191437386e1015a0c5c18796832d3e058c1ee850100920734c52835302c204f416c8e89027e10b4222815d0dd2136c0888157238a4e342d181d31ece462490890ed091e0b5c0694157862e03440ab4163819e191437386e1015a0c3c18b83c7027a0e4ca1a804882bb021c7768157966e02ec636414f99223a1c64c8c6727c623e4478882123e25c1c1c48b3e829b1ce422b850b027a15b464b84c91d0e021a09ec645048e426201ac32906b607d410c84570e720ccc048814b02ce154404080352ad26144ad084612ef223742648e9b2c6a0bbc708946b084a54cc82795d8826703441f04067aa964f543818aab1192019c1d583b9154a2b24099897d156d019e9ea8ac93072019c56541338af22562033c8c90f7a3b142a780670cfa049419889a503fe2adc2358ab9158a2a94b64802680b307b42e484e309c20162098c1831ea9043e07b80ef1df104163dd917b085e)) (q (ReplayFast.packedGroup 6 0x240c3d6820e80ef4f5459c857f27aa2ce45968b2901ba0a543d28b2b003616b403b8b372d8a2cd206ecb2d041e23c48d78b3b11c2163c93083f325621d142368b2b0d6e2ccc3cb8b35162e03741d5971d0dce1312107d45f19922ca2102cb2b00ef4f5454b820516721a1ca8888fb0f5e083c58b9377240a01dc59b420fa7aa2a5c59c86870f4a2c9ca8888f11652116c3bd82772e2e0ef4b974205a7aa2ce4101c57f152d08060248a9683ff2b4c0138ae083f7168c0fd41fda41a27120fbd16322ce168c83f41f387820dba091c4b50d6a048a0f8c17f01cd07b6b628b3683d30c04417862e8373095c220853b30250086016802102fe05b424541a1876a629415c895306e2405cb7f402180f205fc010419f838e0b8c375410988a6042403c41858a56106c8db8179831a007a0b9c6150c461f7c0c140238d0e008a06ac17901a9055e1a693f50401041e083912b1fd614547f341519f1e0d44824414782e61db4a074143823a174a098c7390309044e39c876680af015c82d40e98682255206ec4610e5261dc20e84ce8143606c0c1409d995e009c56d409984ae1eda020cf09157d008619493f0802300149ea80cf001e3b1400881eb157e0f24aa18021008223245648acb0cf6164455d91b723a205dc2bc8157154a0a6cbad84f115a1010655f954311921e3c020859102ae2aea020d5431595008606783d3001e0044009851103ce400c89b8151012a050c19987e3186e4b9c7e5985d20820cdc1478e2b23363bfa008c011001e400c06780130022012419983d3226e144404a401180920e940088021008201be2be857f18dd0106008802103660f2402483a303ce003c0f5806b2be60ccc1e98511019e078c00984fb00820b1c174803500de02647518f151fda00ec077872d134603043e6852d1ffe5a9c29b900481330ccc04a8f45226a3b6c9a489a300761f343f288d91f5e14041a984f9225242cc8998439049e5ac204ac151076501be27d8f55224e3bb47fb8e830132268c12a803b02a21f34b65883d0f6e03041b7853f22c5010600881b309f6033c0098177079201241d181e7001e01acaf983a5073a0ccc1e9954303c60744020806f224e3bb47fb91651d0600ec04a8fbb026e0d2cb2e84f92f52458c8829168812b144400a406fa9420ccc50192f31caa512447d87f7035206ac09482930bc642cc7ef824525ed010616e8b9117262c5ca2488fb0fee06ac05d8b82806b0ba40f49340804307440f58049074a0e8c0bb806b192e534c64c871b18ce1a4c3c488fb0fee06ac05d8b2e802324a40f5801103ce033c02483a500d6008464b8c990a2221b42848c950ea6319c13c8c9280230f240f5804900d6003c0e783a303ce57cc39c833307a6033c74e82c701be21b428485710aee0af43a984e50ce219fc33b8013021e0bac90685ef06b609ec27c850108fa169c05685a102be63c400590c6801f07ac06781e7036206dc0dc801105d2003c06e804905ba21b48db85090ae218cc5c2852925b9003e0db81b9019e0044174800f03c600d4020817900de2a92020ce35006a06c40f581e3008201be02484bf2aea0d741e9835a808302048db819e807f163c2c88bb2806b06dc0dc80cf00220ba400781b103c6079c01a8179154a05240159575000a484c7cc4035836e06e4067801105d200d40248040806b00140d88b9b040607ac0db81b9019e004400783a50746240404082e90f1e4bcc72a857f0d2a1e1c16e88f91702208413a91b7238e2e142c68c64802306e40db81b1019e078c00283d302260044aba84bf06b65284037920c8023001408981b106660f4c00781b703d6033c035801309f600d40088f6b208244dc86682d301d202748ef8255007e5b2c3e686d10182468488289cf235214dc8c6403584b65284050920c80230014089806b028e0e8c1d281b117361ce419981e3037204c41e9800f036e07ac06781d100260684094834b2a9207c4163862d0bc21b6423d86e30bde09ec0f680351ade17ec0088f53046602520f6c4fb2346433c89c8f6d2086463c219815f007e093c07493fb23bd004627d857f04221e1c47c88fb11621ebc3fb81af007603bc0088caf2b1614cc36b84e5225e44142db401181de07b4127829305fe00449dd41f1802607443c78e8725e6395450197a90e36206c2bf88fb0fee06bc23d829303db42cc8648759219d0686002811303620f4c15e835a81430284032411383c606e4002813107a6003c0db81b103d6033c0f3814f111e07b40f8920d1dfa06840a3811300f208cc0ec41a180922af402481a1157d07c606781b7037206c400781e3026201bc0f6c04911921e3a098d37f258a550c09841e98f8a4a520ecc2f30aed06862c7858d236e2b92089c09301425bec9ca40a18ea60682037d1e71091003e08981d9036202840f5806f001e00020f2c66f0aee119c01b41d9814206e407340959b660254c248242834303ac156419f957a06762c798a0822702840f5806f157d028608980a10092033c0db81b907a6053c44783a7224e3eec19a90bf2ad60ba40ce4131aaaa0522089c0cf036206dc0dc83d301420124447814f065e0ea41478013224e40bc7aa8fbb066a044c07490bf29120ad477640a1837206dc0f580cf03ce3b042e88461014221ac55f846128da459c7aa8eed22c2123479894948143) (q (ReplayFast.packedGroup 6 0xa2c07a402782360dd403883a30e8a010455c80890d262b14354802700d2495c483890311621eb48fd80bf157e1a7c0c0408980e20e8c01c8089300a07f4552411b958e04ec0f5815d00e22adc08f8aa5075a1d1435b9255120600a41c28aab07462414450871b07c60d8408d875d0a6a05cc2e485051589057655b811f154a0eb43a286b724aa240c01483851556241c458807105ea0c5c562868712b618543ef83ad0306543c563413b80e204ec55b811f154a0eb43a286b724aa240c014838515560e8c18b87ad28fa060c0d393e282772afc2c78745156e047c55283ad0d6e495448288a100e204ec0148ac5158e1d1429c8173098104ee55b8acf1555047e08f813b157e163cc00413b80e2600c1dc80f702dd047e014811f157e01c4c018ac7157616b455c411f80e2600c1d5874501ee17f45628029158e2aec343871b0c4903de0f583050d825bcc196825080e32adc0388029152e03dc48191cb0f5a51dc49f40f7813a03dc9308aba81ef47ec038409d80822b2a038c029013a03dc03880411596206c47891af157e61d4562409d80521bf437c8ab701ee09d40388abf0efe1a5404e811f0af215ec56c86a930ea241c48188c523961eb422c9531127d047e2368ac4813b2adc07b827500e2010404e8b1128be23c456e91f1119a009a07bc071157e01041198a9f1226244455186a90d0e61d43a2858f1532241c0ae84c7116202dc0d1820b03721b5a038c07101ee2b1c023811f03061c84014411f80720a2c5524071957e037455b80f7157e0104565858f158e00a40389251103503de55f8041156e00a454b871b0d2a206c4788acb025e0c3c8d7871b0e82163caeb92b128862aec56183ab098902761248adc81131d2c02c4041b0de613407b82950a2202740ff83bd02762afc27280410a7216b4044919481ef0a5430083bd02764b14117984d30de089420586b1157e163411e85391115016601496c5156e016455e80f7154a1e3c01c8aab12fa15e408f40f780b22af4aa586c101ee193431b80470d3a2d7c0c9830723e611dcb3a40f78d8256e40234059ad8a2b2cb628059157e2adc2c780711206472c3d680f701ea0a2c3208aa50f1e259446d8aaa80e349842ad8abb00e22a9207bc69f157101662af805930fd01a6c01878e80331aa448f89231586187403484ab0e362284b90873d0c3a13040af86a9249a5c6c219972904962f4400c939301ee008a034c6870e36386200cc2fb05fa0664350871b0e7a1aa4345924d11425ca4b8d84c12e4210cc0af80690f56205c42f822d2cc20b6c00c965483331c6c39e86a911ae235492688a10f5a5c6c2609721239215a20c5c0490316006c563819905ee2e420ccc005051e080c0f68049073a280c00983d1019e41fc0cc9165034a5c242c341a5acfa494c27c858503ee325a0ccc1a503323bb4c30902e84070f1c00941ed83da0ef409d8c97158e086c2bf8281052a4bc20f6c219077a04ec64b868b052a2edc552951111f221c49548bac833b0a641f0413b8b0a56ea068c0bb0401025e1ef81b305b901c606883b901be17fc31b9340806f0cacc5b402183ce07ac01080370096039a010c4f900425e7c2b8402180422afc1bd80cf006e13f40b4807126fe025c0129795008245f48cc819d18c9025e0678451295a13bc2ff84e680e300841e9837b019e00dc27e8169154a01c4b03845101ca52b43618fb7117a00e4c7f97df0276025c273803104de1c941134071957e13f401287170e7601c48be832f0ae22b3431e8adc80e350442b98295195e089456c8aeb0b5a2b82010c0cf00425e7c063802b09f201c2010c021006f06d44c14025807a182a010c25d0092238427e84f9026e15bc8e886710cee11942338037004242342b18455270a07b4012826483db15fc2be823b18ca080c0f6833b0409099627c84fd04ba23842cc804901ce0d440bf814708a2134212ec1eb09f2012427e80cf04ba0d4c1bd82652f3e09a413886c30ade4744bef84e509a109c6040826d8afa15fc100426984ba0994bcf808109fa05a4067804906a615aca659607281e111c19c917d09a24b742bf820484cb0f2400781cf04bb06cc4c141ef83de504c1744259869e0122069c0d32d9d05769ea815c808f4f540234257a7aa31fa128d3d5080d093e9ea92f2849b4f545054249a7aa0a5a123d3d528e509169ea91d484874f54646423da7aa2c4a11dd3d51a4908ce9ea8aa0845f4f545844225a7aa2c3a110d3d51931087e9ea8b92843b4f5465c421ba7aa32d210cd3d517c1085e9ea8d6c842b4f546584211a7aa3552107d3d51a5108169ea8cf684074f546904201a7aa31ba0f6d3d51a2901be9ea806f29a5069e9ea8abf25662b22083c4d9095901f6083807c804b06cc01240d381a63df40d38eac803703745978cfd24d6006c54b40dd80ee07b43a880dd25262cd206ec20500ef4f5459c820327aa2cec03b8b2d041e03745958b390a7a2cdcaa5820081bb4f5459c91d11b6615e459980dd2561083e1078b2700ee2cb459d8591165611848db8db302ee2ccc54b874300920a6c39c8b1706ae612400883b906521b8cbc3420f9676083c2c891b91655083e9ea8b3b167246e4197954d16560eac2bc80dd250501de2888077152d07b60f68b35040b0a5410241ed83da4f545968b39165216b414a8b2a81bb) (ReplayFast.packedGroup 6 0x420c848830110521f6442c80410eae538c1fc83330bba03b40a8404180b6017c180882910c60184020806d0c5d01de4c581b700fa01448448ed5212a013c00382df20b60b1c0e181bd00b6018402f906900ee0244047809b2432488c2fb909b0eb207a44c581b720d201dc0289089009e070c0de809b000e488c16f86d11bde424203bc98b036e01f402890891daa4254027800705be416c06b82c700b6018402f80770f8a111484d80790eb208dc12d8dcb0852412484185110bba010436885470b325622020c05b00be010203bd05b058e01dc11b826104b648cc84d90912092420c3ac8041860220bc0204077a0b628249f6909b2122420c3ac83011052218c317804100db17dc9069048800f01b403e95ab1316070c0db81bd009e144c96280b51daa001c0248e9f061a55d2003c98b00fa06f40e195ab00da013c28992c5016a3b54a5081b7000e016c02e81d70ffa4b9c0628eab205a404c05e8077052662d49839018818b016c02e81d70ffa4b9c3fd87ed0012001c0be838100ee3bac85e8809228244044c98030816b0144819915b1dea065c057838100ed01b603e804f016a03f403680e0816b262c03e804f036e014484481c320fa56ac75c81bd20b62a54a5092c5209201dc14991e30035013e02790ee815f016c02e80cb2459021ea298ef480fb262c0de91b680ef25dc4dc83ad13d1018e38783e10bda018c02a4069acc22b1a018c3c7019e00c4aa1984d26fe5824062985101a2474c07e984e8063033c1e380310392021c07c8077019e0f1c01881c9010e031407580f507a20f1c06781cd13620724c3080fd00920ccc03e91b105de02bc131806901be5c14b1a8e1103763e44828824b25ed02beae582ef1ede0ccc73f836710721f8415f91b12c6a38440dd95c11f2101f627c837b06a612ea03bc0cf078e00c40e49861039a021c06280eb07a24264322817b01ea000c02489b101aa151c19980af1fc21ba403b803b016a02ec08d810b0a020d4c08281112bb201f2085c6e903f646c2018c08701d60f1c06780310216534432281bd0679047e8d185a32351046e8369097220a427a085c031010e03e600180f5831e009a018c087018a03ac1e380cf039600c40b3864501aa0c3c37086e70dd603ac0678645093615da06ac0d51d7903161cf80f88063033c1e381cb010e03d40a49575006600c40158125018a0e7c08540c5819e0f1c0e58087023e3bbc14380c50235047e07e83d1078e033c0ce83bb01c1042e182810b0505046e4aa802682173bbc07cc3af004d03d607e80eb010e033c187813f309e1afc26c879f0c8903ae043808081ab037c8e9409b828a0722043c3c701aa033c0e48087060a026c07a408781aa0f1c067808723a26142043c0f9019e035404383c709f214b492f86451bc60732043c0eb192e03e406a83d1078e033c55f81cd30a20cbc02480fd23a23a1c1d1806909f209ac04340f9878e033c085986101f20cbc7439253157d042e06a83c7019e072207cc0f9019e03540858283078e035406780f9021603d408d90170399046e1ce83c7019e507418d9467286e03042798f8a81f30f4406780d502e9026e06a83d1019e03e40ba83c701aa033c07c873901360a62085c54d06f214b204dc54d0136499cbc3840e81f303ac18780d530c2033c1a981310ea604e414c854d0a5a110c22484452d6a19146b78a2d18cd03d646482b081ab03d42bb8467236e0f1c06a80cf028a072c07e80e1061e0a64a36854d0c8903d606a83c7019e61840a280f5000601241d180f9213219142b6810b286e18cc7a784ee81f3012439c818d037a1494b7f870d0706007cae584f507d903d61e380f50182029c56240f5865e033c84c81f70ada1e3c18782991e9e05ba075c3d12491035617a8abf0102000c024806b192e088464a80c1055e0c3464940d1b07261348e9830a817f004402ac01d00972324013403f85ba00fc96e8bb8803b02fc02a81eb010246dc0d980210092079c06a80cf001e0074baf8295009607ac0b880d11f6e00e4072cd8901b32e542c78b8681a3009416e861721d502fe02a81e703d6532c8db81b30671015602580210092079c0f5874f01d60154a5d94cb088e03442f180be81a306d41e484e8817f079c06780d125ba02fa02ac1e70092008406a801d00aa039206ac04b02e20f242ac913080ab0124010804b22ee003c02a81b3006e079202ac1eb0096033c0108081001e079c3a780f501d601248bb836509ea15e433281710a6a07440e78189031a1214acf805508ba1d2c06c834901aa0e1c1cc40d581aa163c2c88c7281ab035453985b31702093c452897308d103ae0f3800f00920084067804b077203ac00e82e9036603948bb803703b100760258171003a036407c825b1505036606c835a81d707aca5d844d02e2503ca6583b900920084067804b023608fc07594f10e260d6c1ac828507462394a0b81b319c5046e0f594bb088e05c4a0783b901ea012406782e92d7e06cc3aa850881eb05c406781eb03ce1d3c0128573010261bc6578c7b18d632242d6821481a306cc61a80e0817f0b745c2409d81a2006a044c375009101c62cc8cfd11c1009e0138abc80d3000c18f4041887604f2013c09d0052046c3a2807100822adc0138aab06461c8ca4096c1154a01a455d86b50b2654ec343868d158a)))) (q (q (ReplayFast.packedGroup 6 0x19c5838781160102be00c83ab027e1ab203ec73900fa1d4ca0c850907060cac0c680af14cd020e033871b258e2ae2033c01901962b2a00cc04b0052019c00c9839159500664648ab7010636cc00c8ac681ef03dc0f08ffb0a2e4622038c267238501069348071031e0102047c12b18cd021e8348fd520c6146c0a94079811e021c03c4195a03e40242d1902082df18d46e441539f0600547ea40fb84aa07ca039c571039e072407d91b7019e05d40ad916322ce458481780731fed05460a995e108661464a2340f38156126c42340d187460e7c00440bd80ee000c1d180d1002e02f40b781510b91008e353861d004503be07780f31d75064e1e28004829f3f6c80185a31ffd01b6315842280871d8438b40278aee1c2c7c240098092009c0338049004e0014004814f056260e40218193154a600c1dc8cfd157e0304005806d0c89010e0c98aa530060ee40218059157e2aec0ca88f1235e2b2cb008ac6832b00a43918abf26f62ae20c9cab7058e1e3c46d92bd11fa064c02c8ab7158e5e5c565405980b2009a0c9d663005101b615097d900d901663a68058830f12d425c8a252715060610f82f7003500f61da83b9007a0ef41d5801303021aa400d82f71702081c10f418180360bdc5ca40f788066354a5e81e080671b44019402f8da200ba021c0f700850096012804280b30164021417da8fa010a03fc6d100fd02e636880b88187030c02141338266010a0bac187008500d601a804282e70b0c021417184a6010a01cc03900850146028804282df141402140038006010a0b2c6810085057e1e1804282bb1b74021415b8da218ca0a8c9630085051644c80428207040c021413fade6010a096c6d1025904f6368854682771b4439b40b38da202ca052c0a5008504e63a38042824b129c02141238dde010a090c6d128d904467948042820f49740214105a582010a07ec239008503e6368968081eb1b44a9b40f18da21202076c6d110dd03ae9a0804281c3108402140ddafbe010a06dc6d10be1035ec7f804281ab596c02140d1aa32010a065d84d008503162a98042817b5eec02140b58da249e2057c1930085029eb34804281371b446cf4091917a010a047c63b0085021e31c8042810b18dc021407d8d76010a03bc69d008501b636884ec80c3137c021405d89b2010a02dc6d10c9d015e379804280a72e24c0a8b84808b542c02240518d0a041a027c15b31a1010e021983919fa232410a8cb3192a2b146358c5b024215fc349951508d623e44788b8f10e246bc02384e518f658042c88123096a611c6578535229a0fbc3a68052808f1ce40088bc706ae61dc19486e280870484a8580270b060484a858c5b1912325400283a301ba010c63d8c6b042a16b41048caf30de32ca021cc95024200141d180dd2a16316c6448215236e0a54659804324da06f4b098b8f13fe1842021cc9518b608548db829508c205dc659858f108a13ccb8e80df0d9a01fc5e34017802e0f8a020c1eb0ac2009a001c0cf000600c42ab8992802f00f40734003807a000c18b832f008d000e39c8003063a00f4073950b02fe0104021844b0a1a005c0134041aa16000c02080a7004d010601e80e70082033c0019365157d010606785570a0a172201ec3c7000900ce04286cd063d00be2c2922a801b051c005c0e700620f82004c011004d001e003898b00fa002476a91a0801301448c640078082013c4c58007001a0b1c02d805d00c2017c0288535001255d4288800b0092075c3ff8801112220ac2a283010eae1b44a71918d0a6e4712005c04f000e036c29a898b00120474aba802f00820b1c02d805d00c20ccc019803d001642da01ec03313160024aba804f000e036c29a811d005e0b7c147945321f900ce4c580092aea0ccc0198529026100ce027800701b614d44c58009023a55d40178041058e016c02e806100a243140058293051e021a017d20d03ea1d4c520852a801314d4027898b036e070c00382df01ae036c03e805100123f040178739006648340fa86090daa290401e834900d900ce1998041000e0b1c02d805d00c23e54005828f28a62a22017c98b001206f47bd8041000e0034163805d00be012440f80af051e0e041588fb2801301044c58007001a0b1c0de805b00ba017c0288009206617540ca80af0666207c1c09149051e0ac2004c535009e262c0db81c3000e0b7c00680d701b606f403e805b00ae4efc911803d00660524048808f24321824036800906661ce41a480f10baa17cc81f9031204229dc809400980b6002402e802e806701f4027800701b6015c02d800d00120174019842b0c1201da01ed2231316097c0b28a0d2f6a111401985c30856182400f837f007a19148238a6880af013c4c58007001a035c06d800900b601740a2852900ae283420a8077803e00be024802e80af262c0de800d009e06dc0e1800701ae0b9c02b806d85be0f6202bc00900b601743b18e9f005d0106027898b036e070c00382df001a035c0de807d0012016c02e806100a2442c80c8ed5008201b429483d900ae04c4447406daaea015e99f8fa2808344540b28a0d088a170c02b81df0ffa1ffc3eb88910a861444aba800129063e8a006c98b036e01f402890891daa4254027800705be416c06b82c7001a002402d806100be01dc12f8165141a08349f684452136) (q (ReplayFast.packedGroup 6 0x4c25e805b0892016201fc0bf005500be01581b3036200fc01792dd0a5a016e07b8074807f00ac0da80490067079c0f8402f8042011401581b30362012419983d3015a00bc03696df019e0044032805f04c2019c875402f8042011401581b32d5606c4024873906660084ac180cf0d8a00bc20d83e90eaa02d4089805b00be02b2017c02b0022109a015c231005e0084022802b00661914012800d1ee900ce0178031824215da017c0090e720084022802b0af200bc0de81c1006600fc32281f709665a5409e80ff00621ba429680f7049e280c0058c8f0d0e25740bf86a911f2112c4588c650a1a1b6c05d88c12bea0bd415d8e54806700bc06f803f00420114b158644805f01bc0158021008a00fc322802f0a025a542b68009037e55d4186815b030a117c3898529059261dc258969b00160dc40ab88c107be556c019406f839a00f40c9806381a2005a017c021008a00fc0a0802f039a034401e402f801200fc010802b008a1ce432296950216425c031830d1f22056479286e9007608ac27d962b0a1a120c0c280f1005e587429480db00261f347f48099213d018e010803f008a1914b4a810b212e3e448d88015029e0e84b0940158a2e005201fc02b09f200fc010802b001a0774b1a80c101e900fe010818d018e0bc4060800480630a543be402b8092008401f802b008a00042a8854d034100ae0188479005500fe84c8031009200ac010804523fe5a7c01e82b880630124010890f00620e740224031a132008448780c10102572ca188024805b57d4005402b9a260014068803d2e11008601880490e72212c010803f0ae10086024873900de01f4016802b069e00843b9874b0eee05a4aba8081007e1d5c03194c100e2019c8c28ffd206e465408c815080e310140844063807e46da016c02b00de01241a78062805700ac016803f12a9018e0688062805b02fc044802b019e079c01880490eee27dc032842d03c60424007835b0e721dcc1928333007e583414e8fe11d3605342d383910322043c41b402b80620124037802b017e04041e9835b056a484c016877713ee01c2015c03100921ce4043802b03b60d6a015c03f00de0ad44f2803d038a059c0a4802b0191021e0248739010e026c2864087807e01bc043877707a23b82043c031009201bc397835b056a018e01e800a8063012403783430062034401e806280fb01bc05187a50e921da40044075895231ca01fc06f01a200f4024837500de5044068803100ea552c03183e101020d6c05f81b103ce078c0d9809f0eee58341748d8913ee0424254803e80eb01bc025807500de57d4018807d0af2021c00487390eee0ee41f0816903ce06cc0f78506810f01f403a806f010e1d2c4fc800906a60d2c2bc84ba810f500c004407d801201bc035806f001200c403a8087280a04a40bb81d103521fe447e951b00fa0002043c0d12bea00f41f0407580de153c010955d0062034401e87b10261019e2bc80b300ce2d12037c06f00ea033c0da8027007901f6100821d016e090a03ac08901cd01c6111864700c901be044801680d3112c286405f80ae004c05c963d0a1e145c04a40478aba3ae47688ed903a60fc2022c06f115a088464d8c9718aa512447c88b110fa21c403a80010a22002463389c71712011c63a804504f20fd464940458002002464b8c5500ea2e24a2488f1008e31d41dc8c670d2623e44388003008a53c4186836500fa00348f58b2e808b319c22d8c93027202a45974025916e1912006c0bf1192003427c8025001246dc8cd82bd2e7e11ec178402580322554006c071096613e427a808f05e2466c00694d10049003600c81dd00620344034803d00190096a6588c9001200642598025017a3dbc001800900321e8436985e32dd100960018e9b05e2011425982c72e3a0094057805f0b4a004c00184b304aa02f4043904d2446417205ec003028e015a02fc05f0f42416c4a482552136051c1b140af858e12cc0018ecd1d3602bc303898b086e4e2c17640af9d36169407180ae804b000c178814b004902be16384b300063b3405780bc81c70ccc216843706ee3f5c7c492f720c102f6001938b0025023e464800909ea13dc0c684f90ada01c420f808e815f169402689c11fa616440c340978a4e1494bea8178811f0024259827d003212cc01880d10182015cb7687a10106002c3698605037e038a041c34d299901c602280bf00e2006427c84f5192e14d42bc80490102319c1108693010615dc0c6841f0926324cc43808f0c2a18640af8c90811f325c3d3822081070064024856d07063ddc293981080e312cc05f801909f213d427b80830aee46dc02480810ce219fc33b8383057a153406094190a4e049c0cf81e5024601c40b28654810712cc05f84f50af215b40bb8019192e0124040818d0182319c110841f0d261dec38d878911ee23ec3fb800301a25bb45978ecd017606ac0d6815503be1ff43eb892f022e0454a198c9280d34cbc02b406788da093202cc533208d011614a80cb115a131c0474029819e0efc1d58029064e62249ec839d051262ec04b804480970e74014c049003300a402588c900ce00640048059156e020c67e8a97157e04bc34a804715761ad42c880688107002400c80590022000c033807701a202f49ef8abf06ca15e403e80af02fa04ac0418ac28257) (ReplayFast.packedGroup 6 0x23c87540178022004c0048015001e001400080030e720d0c02b85ab0d66051c27a87530105004e0048011002a0014068800100061ce419980070026005c1e283b903820b9484c8645294215b4b4a815d02e639ec10186e909f600ec08d810b004e047c28085a322f643240178f0a802f0044003800f000a00b400e80110012007c0e680ff0e72005c034817e803f00240098007000a06f400f802b0686005a015c001000603f400487390d6626dc07540178022005a00fc007001200440098189001e002cbda830d27e9007600886450029004e0038011002a00140048013037a000400381c10046000c32286d301fe0dcc089817f076e111401540158022003c0028009008a01ac04040138022001406880010006001c00a96f900260f140df817b1e225ba40a782030216007c013401380120004001969100260ca400a801d0002000c16e401d802200040048023039a001406880072df2000c39c833302ee2e0410f857f1722512438d88f123e200a472a86951ff21c045ca95d7170a05c402e806100621b8c0bf80bb01b2011a009c0110002000c1b28007002a5a5473d856d0af2063400280d100120ccc146815d274e0074374801309f60b7401d83c5037e046c485814f003f168c7b38229226500765c080110002000c73d800f000a0344004821f0dd2004c5c8944902c223c418091f1104e00a43e483ab1caa268c0058293069a3caa00ac645002300040048011003a00540f5801e802b0dd400a4031989e00a48538b828053001c0bb93e90035007e00080cb003e004402a8007036a00240198093006d007e01880070362000400180450196002439c83d3079202fc0c6801103ce078c0d98035006e024c00f96df08ca00f4014850d098604440b78056807b119400080cb06a6140409883ed0eaa182403c826e803f078c0f380110002000c0658009000e0b24109801f0eaa01e411a826e806f001c0d9801103620744022826d00020194081805101ee322c6328c731b82323a018c0090e7200040f381e3024a030c06a402b800214b40628754804f00241a980072bea000410190990dd2468489b8a010a0200ec027843922fd008e1ba8132804303ec51f40178016003e2b0865a800f001c000800f00ee479c06881052df6058a003c00f000e03445a8400f8092003c000954b06ea005c00e8014802f001c252400f804200148f3800707a60f2405f804927b20ccc0118027008a05340c881d503c6003c00b8539012a066a013c0070b0a034a011d4590043000400180270042009c01194530002000c0028007014a071c025804500ae03a43938f75250e169422a93251daa13d428882a6804f5adc011c955000f49a4024816b0002001c0f38003236e05d200bc0491736000400a801103ce003c0658003191600141e481cf00e603dc501810301be024c214807901ae2812003c023000e018ca2940078056009c2b885790252001ca2488fb0fee06bc2b884f9094600ec2b884f9004e01245cd8757008a001c00b83530046000429f854100062f5c005801301de63dc0e192e3009a053a003c0491736009c3ab8045004615c427c8031032e065400383b10b4640a2003c19700020d4c00385a30945001e01d8003000e40e480990190a7e0a4c027403180922e6c01387570ae213e43748044805700ac1dc800a80570124013875700460004001857109f204dc280802b0aee079474e830d01e60594046808b0caa048a015c04917361d5c00080cb043e093c02280cd0056085c29c91b70aee084410780f30b1a12d48c8402b848e01245cd8757008a1adcbad890710fa46dc1228257269e0802013c0490002009c10d803902660ee410f40278ae2140402481370002032c5cd84f90af200c4013802a8063008c00080cb00922e6c00185710af20ee406f83d9026631f40688045196e1ad42c8801b11de1cec284402b80022e445ca80a7026602445c683ab0f02060a013c001007200aa011c001019601245cd85710af2071c0e59427023a0eac1dc954b0046009c10d802b996e3174936801b01a202c2013c5710af2509c0e3811d03960eac1dc80230a02000406580491736009c10e8c610e3646dc64083eb18e1009e000804917361cf4bad890712061eb4a2481350aee0794100845902ca0282011c0490002552c065821f1722512447891af172a46dc0294021820e251a00ac0e10eed000602080210056000400280a307924dfc9e996092a86062c01184b30276111400780f70029008e010800500560f4c00080a30f4a011405683c90f4619b49bf818b2a8658249e980cf00121ce4199800f00be03b407b824318e6321c2bf810c802b090c0118c86800300ac000801503660484013979f00fe033c0688f70804f00040138121002a0204010802b2c0e06cc0da81b10966033c00980f92c5604b403f8093309203dc362818103163194120857f1eba0b745de402f9df60a4c864402985d20b740724027802200aa00ac03100030124010802b0002033c008800f002a00f40e791b7005202ac01385b8805300042bb40278aee0e0c3aa803729e2079200ac0d10056033c0138001805602fc01580150022000200ac015005606d401482ca802b00ac0d981b100920ccc0108045007e00bc0678011002601647fe9199232a005428b8fc5000a025412c80ac80b3))) (q (ReplayFast.packedGroup 3 0x54d410180fb1e8a61a476d400d8026002c2288011001e0024003800d000e004c27c800b000a0344b7c80090666005475081f91d450056008800f002615e40058451000a034400a88f1235e47c400b82f109ce2f1c01880bb0035005e00984f50012004400384f90ada002c0c6800f0aa2107c00b81cd15224ad4939845f0775005e00280d107560ee4014803118b202ec5e94015800a0344427809c801b4c9427a80968017005c0038011031a004c0048015001e00040018739004a015c00585ab0da606fc1dc81450986007400686c30ec20214154807b09ea5f52006c00d21d50076003800b037e000400186d30a9e) (q (ReplayFast.packedGroup 2 0x1ce41a9943102da050cb2e91d109761d3c95a808b039a0ee412040038002000c19980070eae008c1ba8039037e070473d8015008603742b7401580020e547b78020801b0014068800700165be4008818d002600240008003066615b427c800d0eae008c1ba8039037e0ee40e08f6f08ae39ec0ae89650e96) (ReplayFast.packedGroup 1 0x1904620004065800501a200440048007001e004c00596f9001a572c06880072df2000c1b283290312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36935 : (runProg 6 (evenMask 217) (s36935,get4 s36935 0) p36935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h64 h78 h79 h91 h96 h102 h106 h109 h111 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s36935 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R (R Z7289 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z859,Z4406,Z859,Z859⟩,⟨(R Z1761 u102 102),(R Z5354 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2645,Z6322,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z164 68),Z3690,Z7461,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z4694,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1950,(R (R Z5463 u27 27) u91 91),Z1950,Z1950⟩,⟨(R (R u117 Z2752 117) u125 125),Z6720,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R Z7657 u111 111),(R u68 Z371 68)⟩,⟨(R Z1207 u32 32),(R Z4891 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2180 106),(R Z5677 u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2922 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z622 u15 15) u45 45),Z4226,(R (R Z7817 u64 64) u128 128),(R (R Z622 u15 15) u45 45)⟩,⟨Z1447,(R (R Z5208 u27 27) u91 91),Z1447,Z1447⟩,⟨Z2368,Z5855,Z2368,Z2368⟩,⟨(R Z3179 u64 64),Z7070,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3531,(R Z7350 u111 111),(R u65 Z22 65)⟩,⟨Z911,(R Z4507 u102 102),Z911,Z911⟩,⟨Z1808,Z5386,Z1808,Z1808⟩,⟨Z2675,(R (R Z6398 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z206 65),Z3757,(R (R Z7500 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1104,(R Z4766 u78 78),Z1104,Z1104⟩,⟨Z2013,(R (R Z5496 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u117 Z2786 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7691 u30 30),(R u65 Z421 65)⟩,⟨Z1235,Z5079,Z1235,Z1235⟩,⟨Z2214,(R Z5703 u102 102),Z2214,Z2214⟩,⟨(R u57 Z2951 57),Z6935,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z663,Z4289,(R (R (R Z7847 u64 64) u111 111) u128 128),Z663⟩,⟨(R u96 Z1530 96),Z5233,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2459,Z5970,Z2459,Z2459⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7114,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),Z4550,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1838 4),Z5411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2703,(R (R Z6490 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z251,Z3795,Z7540,Z251⟩,⟨Z1126,(R (R (R Z4807 u27 27) u78 78) u91 91),Z1126,Z1126⟩,⟨Z2040,(R Z5528 u102 102),Z2040,Z2040⟩,⟨(R u117 Z2836 117),Z6800,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4046 u78 78),(R (R Z7738 u30 30) u111 111),(R Z515 u15 15)⟩,⟨(R Z1314 u30 30),Z5113,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2261,Z5737,Z2261,Z2261⟩,⟨(R u57 Z3002 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4327 u27 27) u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1595 79),Z5282,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6078,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3373,(R Z7155 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3644,Z7436,(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),Z4652,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5430 u27 27) u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2725 53),Z6654,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,Z3837,(R Z7591 u30 30),Z330⟩,⟨Z1162,(R Z4855 u78 78),Z1162,Z1162⟩,⟨Z2073,Z5571,Z2073,Z2073⟩,⟨Z2895,(R Z6844 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z574 68),Z4165,(R (R Z7786 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z5809,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3086,Z7020,Z3086,Z3086⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4362 u27 27) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5310,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2582,Z6206,Z2582,Z2582⟩,⟨Z3422,Z7220,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7296,(R u1 Z9 1)⟩,⟨Z882,(R Z4470 u102 102),Z882,Z882⟩,⟨Z1773,(R Z5361 u102 102),Z1773,Z1773⟩,⟨Z2659,Z6334,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z168 68),Z3719,(R Z7471 u111 111),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),Z4714,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R (R Z5477 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z6728 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,(R (R Z7666 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1212,(R Z4896 u78 78),Z1212,Z1212⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5688 u102 102),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u57 Z2929 57),Z6892,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4241,(R (R Z7826 u64 64) u128 128),(R u109 (R u79 Z638 79) 109)⟩,⟨(R Z1471 u30 30),(R (R Z5215 u27 27) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5861,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R Z3183 u30 30),Z7074,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R (R Z7359 u30 30) u111 111),(R u65 Z26 65)⟩,⟨Z916,Z4520,Z916,Z916⟩,⟨Z1816,Z5397,Z1816,Z1816⟩,⟨Z2684,Z6430,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z213 65),Z3762,Z7508,(R u65 Z213 65)⟩,⟨Z1113,(R Z4777 u78 78),Z1113,Z1113⟩,⟨(R Z2025 u111 111),(R (R Z5500 u27 27) u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2808 53),Z6773,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,(R Z3994 u78 78),(R (R Z7711 u64 64) u128 128),Z440⟩,⟨(R u121 Z1270 121),(R (R (R Z5090 u27 27) u91 91) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,(R Z5707 u102 102),Z2235,Z2235⟩,⟨(R u121 Z2974 121),Z6957,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z675 u30 30),Z4297,(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z675 u30 30)⟩,⟨(R Z1551 u78 78),(R Z5251 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2467,(R Z5990 u30 30),Z2467,Z2467⟩,⟨Z3319,Z7123,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R Z7408 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z4598,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5415,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2707,(R Z6538 u30 30),Z2707,Z2707⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3803,(R (R Z7560 u64 64) u128 128),(R (R Z279 u78 78) u102 102)⟩,⟨Z1130,(R (R (R Z4811 u27 27) u78 78) u91 91),Z1130,Z1130⟩,⟨Z2045,Z5538,Z2045,Z2045⟩,⟨(R u117 Z2846 117),Z6812,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4129 u27 27) u91 91),(R (R Z7751 u30 30) u111 111),(R Z543 u91 91)⟩,⟨Z1319,(R Z5131 u102 102),Z1319,Z1319⟩,⟨(R Z2268 u42 42),Z5745,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3026 121),(R Z6995 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4342 u27 27) u91 91),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u96 Z1635 96),Z5293,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6110,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3382,(R (R Z7169 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R Z7441 u111 111),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),Z4659,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1929,(R (R (R Z5448 u27 27) u91 91) u102 102),Z1929,Z1929⟩,⟨(R u53 Z2735 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,(R Z7615 u111 111),(R u4 Z340 4)⟩,⟨Z1176,(R Z4871 u78 78),Z1176,Z1176⟩,⟨(R Z2079 u102 102),Z5583,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2904,Z6852,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z583 68),Z4174,(R (R Z7796 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5190,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2287,Z5814,Z2287,Z2287⟩,⟨Z3093,(R (R Z7033 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4367 u27 27) u91 91),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u65 Z1689 65),(R (R Z5318 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R Z6230 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3428,Z7243,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R (R Z7306 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z891,(R Z4486 u102 102),Z891,Z891⟩,⟨Z1789,Z5368,Z1789,Z1789⟩,⟨Z2663,Z6354,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z172 68),Z3727,(R Z7476 u111 111),(R u68 Z172 68)⟩,⟨Z1082,Z4726,Z1082,Z1082⟩,⟨Z1998,(R (R Z5488 u27 27) u91 91),Z1998,Z1998⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3977 u78 78),(R Z7675 u111 111),(R u1 Z389 1)⟩,⟨(R u96 Z1219 96),(R Z4900 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,(R Z5693 u102 102),Z2189,Z2189⟩,⟨(R u121 Z2936 121),Z6904,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4254 u27 27) u91 91),(R Z7834 u111 111),(R u109 Z644 109)⟩,⟨Z1481,(R (R Z5219 u27 27) u91 91),Z1481,Z1481⟩,⟨Z2409,Z5867,Z2409,Z2409⟩,⟨Z3211,(R (R Z7081 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R Z7374 u111 111),(R u65 Z31 65)⟩,⟨(R Z941 u27 27),Z4530,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),Z5402,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z6466,Z2692,Z2692⟩⟩,⟨⟨Z228,Z3778,Z7520,Z228⟩,⟨Z1117,(R Z4792 u78 78),Z1117,Z1117⟩,⟨(R Z2029 u111 111),(R (R Z5504 u27 27) u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2818 53),Z6782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4021 u78 78),(R Z7724 u111 111),(R Z462 u42 42)⟩,⟨(R Z1282 u91 91),(R (R Z5096 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2239 u105 105),Z5721,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6965,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4310,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5257 u102 102),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2476,(R Z6018 u111 111),Z2476,Z2476⟩,⟨Z3341,(R Z7133 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R (R Z7422 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4612,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z5420 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2714,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R Z303 u15 15),Z3823,Z7567,(R Z303 u15 15)⟩,⟨Z1135,(R Z4823 u78 78),Z1135,Z1135⟩,⟨Z2053,Z5552,Z2053,Z2053⟩,⟨Z2859,(R Z6826 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z554 4),Z4136,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1328,Z5141,Z1328,Z1328⟩,⟨(R u106 Z2272 106),Z5750,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3037 121),(R Z7006 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,(R (R Z4347 u27 27) u91 91),Z758,Z758⟩,⟨(R u96 Z1643 96),Z5298,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6158 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3388,Z7189,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,(R Z7448 u30 30),(R u4 Z156 4)⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨Z1937,(R (R (R Z5453 u27 27) u91 91) u102 102),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3873,(R (R Z7632 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1180,(R Z4875 u78 78),Z1180,Z1180⟩,⟨(R u57 Z2097 57),(R Z5656 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2909 u128 128),(R Z6860 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4186,Z7803,(R u68 Z590 68)⟩,⟨(R u96 Z1431 96),(R Z5196 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z5839,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3100 u128 128),Z7042,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z811,Z4386,Z811,Z811⟩,⟨Z1718,(R (R Z5325 u27 27) u91 91),Z1718,Z1718⟩,⟨Z2609,Z6278,Z2609,Z2609⟩,⟨Z3445,(R Z7251 u30 30),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R Z7340 u111 111),(R u1 Z17 1)⟩,⟨Z899,(R Z4498 u102 102),Z899,Z899⟩,⟨Z1799,Z5372,Z1799,Z1799⟩,⟨Z2668,Z6377,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z176 1),Z3750,(R (R Z7485 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1100 u30 30),(R (R Z4756 u78 78) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2004,(R (R Z5492 u27 27) u91 91),Z2004,Z2004⟩,⟨(R u117 Z2780 117),Z6739,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3985 u78 78),(R (R Z7684 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1224,Z5064,Z1224,Z1224⟩,⟨Z2198,(R Z5698 u102 102),Z2198,Z2198⟩,⟨Z2946,Z6923,Z2946,Z2946⟩⟩,⟨⟨Z656,Z4269,(R (R (R Z7841 u64 64) u111 111) u128 128),Z656⟩,⟨(R Z1497 u125 125),Z5226,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,Z5872,Z2454,Z2454⟩,⟨(R Z3235 u64 64),Z7098,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R Z7389 u111 111),Z35⟩,⟨Z956,Z4542,Z956,Z956⟩,⟨(R u4 Z1833 4),Z5407,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,Z6474,Z2698,Z2698⟩⟩,⟨⟨Z244,Z3784,(R (R (R Z7530 u30 30) u64 64) u128 128),Z244⟩,⟨Z1122,(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),Z1122,Z1122⟩,⟨Z2035,(R (R Z5508 u27 27) u91 91),Z2035,Z2035⟩,⟨(R u53 Z2822 53),(R Z6790 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4032 u78 78),(R (R Z7732 u64 64) u128 128),(R u106 Z482 106)⟩,⟨(R Z1309 u30 30),(R (R Z5100 u27 27) u91 91),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2248,Z5732,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6972 u30 30),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4315 u27 27) u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5267,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2491,Z6054,Z2491,Z2491⟩,⟨Z3355,Z7141,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3635,Z7430,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z4619,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,(R (R Z5426 u27 27) u91 91),Z1871,Z1871⟩,⟨Z2718,Z6638,Z2718,Z2718⟩⟩,⟨⟨(R u79 Z316 79),Z3829,(R (R Z7577 u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1156,(R (R Z4845 u78 78) u102 102),Z1156,Z1156⟩,⟨Z2062,Z5558,Z2062,Z2062⟩,⟨(R Z2881 u64 64),(R Z6836 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4146,(R Z7773 u111 111),(R u4 Z561 4)⟩,⟨Z1337,Z5163,Z1337,Z1337⟩,⟨Z2276,Z5800,Z2276,Z2276⟩,⟨Z3072,Z7010,Z3072,Z3072⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4357 u27 27) u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1653 96),Z5305,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,Z7455,(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),Z4685,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1946,(R (R Z5459 u27 27) u91 91),Z1946,Z1946⟩,⟨(R u117 Z2745 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R (R Z7642 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1189,(R Z4887 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2175 106),(R Z5662 u102 102),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2916 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z605,(R (R Z4196 u27 27) u91 91),Z7810,Z605⟩,⟨Z1436,Z5204,Z1436,Z1436⟩,⟨Z2348,Z5846,Z2348,Z2348⟩,⟨(R Z3104 u128 128),Z7062,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4398,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1736 u42 42),Z5337,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z6298,Z2623,Z2623⟩,⟨Z3458,(R (R Z7271 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u1 Z5 1)⟩,⟨Z864,Z4410,Z864,Z864⟩,⟨Z1765,(R Z5356 u102 102),Z1765,Z1765⟩,⟨Z2646,Z6325,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z165 68),Z3691,(R Z7465 u111 111),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z4706,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,(R (R Z5474 u27 27) u91 91),Z1977,Z1977⟩,⟨Z2753,Z6722,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),Z3882,(R (R Z7659 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R Z1208 u32 32),(R Z4893 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2181 106),(R Z5678 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2926 57),Z6886,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z623 u15 15) u45 45),Z4228,(R Z7820 u111 111),(R (R Z623 u15 15) u45 45)⟩,⟨Z1461,(R (R (R Z5210 u27 27) u91 91) u102 102),Z1461,Z1461⟩,⟨(R Z2372 u45 45),Z5856,(R Z2372 u45 45),(R Z2372 u45 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7071,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3533,(R (R Z7352 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z913,(R Z4510 u102 102),Z913,Z913⟩,⟨Z1813,Z5387,Z1813,Z1813⟩,⟨Z2677,(R Z6410 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3758,Z7501,(R u65 Z207 65)⟩,⟨Z1105,(R Z4767 u78 78),Z1105,Z1105⟩,⟨Z2016,(R (R Z5497 u27 27) u91 91),Z2016,Z2016⟩,⟨(R u117 Z2788 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z3991 u27 27) u78 78) u91 91),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5086,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,(R Z5704 u102 102),Z2223,Z2223⟩,⟨(R u57 Z2953 57),Z6940,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z665,Z4290,(R (R Z7848 u64 64) u128 128),Z665⟩,⟨(R u96 Z1537 96),Z5234,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2461,Z5974,Z2461,Z2461⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7115 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R (R Z7397 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),Z4551,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z5412,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R (R Z6491 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨Z257,Z3797,(R (R Z7545 u64 64) u128 128),Z257⟩,⟨Z1127,(R (R (R Z4808 u27 27) u78 78) u91 91),Z1127,Z1127⟩,⟨Z2041,(R Z5530 u102 102),Z2041,Z2041⟩,⟨(R u117 Z2843 117),Z6801,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4122,(R Z7739 u30 30),(R (R Z518 u15 15) u27 27)⟩,⟨Z1315,Z5114,Z1315,Z1315⟩,⟨(R Z2264 u42 42),Z5739,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3010 57),Z6990,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4328 u27 27) u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1599 79),Z5283,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2502 u111 111),Z6082,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3375,(R (R Z7157 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3645,Z7437,(R u4 Z148 4)⟩,⟨(R u68 Z1008 68),Z4656,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R (R (R Z5443 u27 27) u91 91) u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),(R Z6662 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z334,Z3854,(R (R (R Z7596 u30 30) u64 64) u128 128),Z334⟩,⟨Z1163,(R Z4857 u78 78),Z1163,Z1163⟩,⟨Z2076,Z5574,Z2076,Z2076⟩,⟨Z2897,(R (R Z6845 u30 30) u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z577 68),Z4166,(R (R Z7790 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1409,Z5179,Z1409,Z1409⟩,⟨(R u106 Z2282 106),Z5810,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3087,(R (R Z7021 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4364 u27 27) u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5311,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2583,Z6210,Z2583,Z2583⟩,⟨Z3424,Z7229,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R Z7297 u30 30),(R u1 Z10 1)⟩,⟨Z885,(R Z4472 u102 102),Z885,Z885⟩,⟨Z1782,(R Z5362 u102 102),Z1782,Z1782⟩,⟨Z2660,(R Z6338 u111 111),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z169 68),Z3721,Z7472,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),Z4718,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1985,(R (R Z5478 u27 27) u91 91),Z1985,Z1985⟩,⟨(R u53 Z2757 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R Z7670 u111 111),(R u68 Z379 68)⟩,⟨(R u96 Z1213 96),(R Z4897 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5689 u102 102),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z2930 121),Z6899,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4250,(R (R Z7829 u64 64) u128 128),(R u79 Z639 79)⟩,⟨(R Z1472 u30 30),(R (R Z5216 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u106 Z2386 106),Z5864,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7076,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3548,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z917,Z4525,Z917,Z917⟩,⟨Z1817,Z5398,Z1817,Z1817⟩,⟨Z2689,(R (R Z6446 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z214 65),Z3763,Z7510,(R u65 Z214 65)⟩,⟨Z1114,(R (R (R Z4784 u27 27) u78 78) u91 91),Z1114,Z1114⟩,⟨Z2026,(R (R Z5501 u27 27) u91 91),Z2026,Z2026⟩,⟨(R u53 Z2809 53),(R Z6776 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z446,(R (R Z4004 u78 78) u102 102),Z7713,Z446⟩,⟨(R u121 Z1271 121),(R (R Z5091 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2236 u105 105) u111 111),Z5718,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z676 u30 30),Z4303,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1553,(R Z5253 u102 102),Z1553,Z1553⟩,⟨Z2469,Z6002,Z2469,Z2469⟩,⟨Z3325,Z7124,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,(R (R Z7410 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4600,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z5416,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2709,(R Z6542 u30 30),Z2709,Z2709⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3806,(R (R Z7563 u64 64) u128 128),(R (R Z280 u78 78) u102 102)⟩,⟨Z1131,(R (R (R Z4812 u27 27) u78 78) u91 91),Z1131,Z1131⟩,⟨Z2046,Z5539,Z2046,Z2046⟩,⟨(R u117 Z2847 117),Z6820,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,(R (R Z4130 u27 27) u91 91),(R (R (R Z7753 u30 30) u64 64) u128 128),Z546⟩,⟨Z1320,(R Z5135 u102 102),Z1320,Z1320⟩,⟨(R u106 Z2269 106),Z5746,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3027 121),(R Z6999 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4344 u27 27) u91 91),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u96 Z1637 96),Z5294,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2506 u128 128),Z6122,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3384,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,Z7442,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),Z4665,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R (R (R Z5450 u27 27) u91 91) u102 102),Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6674,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R (R Z7622 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1177,(R Z4872 u78 78),Z1177,Z1177⟩,⟨(R Z2080 u102 102),Z5584,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2906 u128 128),(R Z6853 u111 111),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4178,Z7797,(R u68 Z586 68)⟩,⟨(R Z1418 u27 27),Z5191,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2293,Z5815,Z2293,Z2293⟩,⟨Z3094,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4368 u27 27) u91 91),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u65 Z1698 65),(R (R Z5320 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6234,Z2605,Z2605⟩,⟨Z3430,(R Z7245 u111 111),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R Z7317 u111 111),(R u1 Z14 1)⟩,⟨Z892,(R Z4488 u102 102),Z892,Z892⟩,⟨Z1790,Z5369,Z1790,Z1790⟩,⟨Z2665,Z6358,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z173 68),Z3729,(R (R Z7478 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1088,Z4727,Z1088,Z1088⟩,⟨Z2000,(R (R Z5489 u27 27) u91 91),Z2000,Z2000⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3979 u78 78),(R (R Z7677 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1221,(R Z4901 u78 78),Z1221,Z1221⟩,⟨Z2191,(R Z5695 u102 102),Z2191,Z2191⟩,⟨(R u121 Z2938 121),Z6910,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4258,Z7835,(R u109 Z645 109)⟩,⟨Z1487,(R (R Z5220 u27 27) u91 91),Z1487,Z1487⟩,⟨Z2418,Z5868,Z2418,Z2418⟩,⟨(R Z3232 u64 64),Z7084,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R Z7380 u111 111),(R u65 Z32 65)⟩,⟨Z944,Z4534,Z944,Z944⟩,⟨(R u4 Z1827 4),Z5403,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,Z6469,Z2693,Z2693⟩⟩,⟨⟨Z237,Z3780,(R (R Z7521 u64 64) u128 128),Z237⟩,⟨Z1118,(R Z4797 u78 78),Z1118,Z1118⟩,⟨Z2030,(R (R Z5505 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z6783 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4023 u78 78),(R (R Z7726 u64 64) u128 128),(R Z464 u42 42)⟩,⟨Z1288,(R (R Z5097 u27 27) u91 91),Z1288,Z1288⟩,⟨(R (R Z2241 u105 105) u111 111),Z5722,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R u121 Z2979 121),(R Z6968 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4312,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1581 96),Z5259,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2477 u64 64),Z6022,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3351,(R (R Z7134 u30 30) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,Z7423,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4613,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z5422 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,(R (R Z6598 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨Z304,Z3826,(R Z7568 u30 30),Z304⟩,⟨Z1137,(R (R Z4838 u78 78) u102 102),Z1137,Z1137⟩,⟨Z2055,Z5555,Z2055,Z2055⟩,⟨Z2875,(R (R Z6828 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z555 4),(R Z4141 u102 102),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1331,Z5144,Z1331,Z1331⟩,⟨Z2273,Z5751,Z2273,Z2273⟩,⟨(R u121 Z3039 121),Z7007,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z771,(R (R Z4349 u27 27) u91 91),Z771,Z771⟩,⟨(R u96 Z1644 96),Z5300,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6162,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,Z7190,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,(R Z7449 u30 30),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),Z4678,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,(R (R Z5455 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z6694,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,Z7634,(R u4 Z351 4)⟩,⟨Z1181,(R Z4883 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2099 57),(R Z5657 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2910 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4190,(R Z7805 u111 111),(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),Z5199,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5842,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3101 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4393,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R Z5326 u27 27) u91 91),Z1724,Z1724⟩,⟨Z2610,Z6286,Z2610,Z2610⟩,⟨Z3446,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R (R Z7342 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z903,(R Z4502 u102 102),Z903,Z903⟩,⟨Z1802,Z5383,Z1802,Z1802⟩,⟨Z2670,Z6378,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z180 1),Z3753,(R Z7486 u111 111),(R u1 Z180 1)⟩,⟨(R Z1101 u30 30),(R Z4761 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2007,(R (R Z5493 u27 27) u91 91),Z2007,Z2007⟩,⟨(R u117 Z2781 117),Z6740,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3986 u78 78),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u1 Z401 1)⟩,⟨(R u96 Z1226 96),Z5066,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,(R Z5699 u102 102),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4271,(R (R Z7842 u64 64) u128 128),Z657⟩,⟨(R Z1499 u125 125),Z5228,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2455,Z5954,Z2455,Z2455⟩,⟨Z3237,(R (R Z7106 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3582,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),Z4544,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1834 4),Z5408,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,Z6478,Z2699,Z2699⟩⟩,⟨⟨Z248,Z3786,Z7533,Z248⟩,⟨Z1123,(R (R (R Z4802 u27 27) u78 78) u91 91),Z1123,Z1123⟩,⟨Z2036,(R Z5521 u102 102),Z2036,Z2036⟩,⟨(R u117 Z2833 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4033 u78 78),(R Z7733 u30 30),(R Z487 u78 78)⟩,⟨(R Z1310 u30 30),(R (R Z5101 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2249,Z5733,Z2249,Z2249⟩,⟨Z2999,Z6976,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4316 u27 27) u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u96 Z1588 96),Z5278,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2493,(R Z6062 u30 30),Z2493,Z2493⟩,⟨Z3357,(R (R Z7144 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3637,(R Z7431 u111 111),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),Z4620,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R (R Z5427 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z6642 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3830,Z7586,(R u79 Z321 79)⟩,⟨Z1158,(R (R Z4846 u78 78) u102 102),Z1158,Z1158⟩,⟨Z2064,Z5566,Z2064,Z2064⟩,⟨(R Z2883 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4154,(R Z7779 u111 111),(R u4 Z563 4)⟩,⟨Z1338,Z5164,Z1338,Z1338⟩,⟨Z2278,Z5801,Z2278,Z2278⟩,⟨(R Z3073 u64 64),(R Z7013 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4358 u27 27) u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5306,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2560,Z6182,Z2560,Z2560⟩,⟨Z3417,(R (R Z7201 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,Z7457,(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),Z4686,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1947,(R (R Z5460 u27 27) u91 91),Z1947,Z1947⟩,⟨(R u117 Z2747 117),Z6716,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,(R Z7646 u30 30),(R u68 Z365 68)⟩,⟨Z1195,(R Z4888 u78 78),Z1195,Z1195⟩,⟨(R u106 Z2176 106),(R Z5673 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2917 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z607,Z4198,(R (R Z7811 u64 64) u128 128),Z607⟩,⟨(R u96 Z1438 96),Z5205,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2362,Z5848,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7065 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4400,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u42 42),Z5338,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,Z6302,Z2634,Z2634⟩,⟨Z3469,(R (R Z7277 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R (R Z7292 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z873,Z4413,Z873,Z873⟩,⟨Z1770,(R Z5359 u102 102),Z1770,Z1770⟩,⟨Z2648,Z6326,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z166 68),Z3692,Z7466,(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z4708,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1979,(R (R Z5475 u27 27) u91 91),Z1979,Z1979⟩,⟨(R u53 Z2754 53),Z6724,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,Z7660,(R u68 Z373 68)⟩,⟨(R u96 Z1210 96),(R Z4894 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2182 106),(R Z5679 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2927 57),Z6888,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4230,(R (R Z7822 u64 64) u128 128),(R (R Z625 u15 15) u45 45)⟩,⟨(R Z1469 u30 30),(R (R Z5211 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z5858,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7072 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3534,(R Z7357 u30 30),(R u65 Z24 65)⟩,⟨Z914,(R Z4511 u102 102),Z914,Z914⟩,⟨Z1814,Z5388,Z1814,Z1814⟩,⟨Z2680,Z6422,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z208 65),Z3759,Z7503,(R u65 Z208 65)⟩,⟨Z1108,(R (R (R Z4769 u27 27) u78 78) u91 91),Z1108,Z1108⟩,⟨Z2022,(R (R Z5498 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2806,Z6767,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7702 u111 111),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5087,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2224,(R Z5705 u102 102),Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z667,Z4291,(R (R (R Z7850 u64 64) u111 111) u128 128),Z667⟩,⟨(R u96 Z1539 96),(R Z5247 u102 102),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2463,Z5978,Z2463,Z2463⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7117 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,Z7399,(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z4552,Z970,Z970⟩,⟨(R u68 Z1851 68),Z5413,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,(R Z6494 u30 30),Z2705,Z2705⟩⟩,⟨⟨(R Z275 u78 78),Z3800,(R Z7549 u111 111),(R Z275 u78 78)⟩,⟨Z1128,(R (R (R Z4809 u27 27) u78 78) u91 91),Z1128,Z1128⟩,⟨Z2042,(R Z5531 u102 102),Z2042,Z2042⟩,⟨(R u117 Z2844 117),Z6802,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z526 79),Z4125,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u79 Z526 79)⟩,⟨Z1316,(R Z5127 u102 102),Z1316,Z1316⟩,⟨(R Z2266 u42 42),Z5740,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3011 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4334 u27 27) u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u96 Z1633 96),Z5284,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6094,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3376,(R (R Z7162 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3647,Z7439,(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),Z4657,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2729 53),Z6666,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R Z7602 u111 111),(R u4 Z335 4)⟩,⟨Z1166,(R Z4858 u78 78),Z1166,Z1166⟩,⟨(R Z2077 u102 102),Z5576,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2898,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z580 68),Z4170,(R (R Z7793 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1410,Z5185,Z1410,Z1410⟩,⟨(R u106 Z2284 106),Z5812,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3088,(R (R Z7026 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4365 u27 27) u91 91),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1659,(R (R (R Z5315 u27 27) u91 91) u102 102),Z1659,Z1659⟩,⟨Z2585,Z6214,Z2585,Z2585⟩,⟨Z3425,(R (R Z7237 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7301,(R u1 Z11 1)⟩,⟨Z887,(R Z4478 u102 102),Z887,Z887⟩,⟨Z1787,Z5364,Z1787,Z1787⟩,⟨Z2661,Z6342,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z170 68),Z3725,(R (R Z7473 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1070,Z4720,Z1070,Z1070⟩,⟨Z1986,(R (R Z5479 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z6732,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,Z3907,Z7671,Z384⟩,⟨(R u96 Z1216 96),(R Z4898 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z5691 u102 102),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z2932 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z4252,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1473,(R (R Z5217 u27 27) u91 91),Z1473,Z1473⟩,⟨Z2406,Z5865,Z2406,Z2406⟩,⟨(R (R Z3206 u125 125) u128 128),Z7077,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7367 u111 111),(R u65 Z29 65)⟩,⟨(R Z938 u27 27),Z4526,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1818,Z5399,Z1818,Z1818⟩,⟨Z2690,Z6450,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z218 65),Z3775,(R (R Z7511 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1115,(R Z4785 u78 78),Z1115,Z1115⟩,⟨(R Z2027 u111 111),(R (R Z5502 u27 27) u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z452,(R Z4008 u78 78),(R Z7715 u111 111),Z452⟩,⟨(R u121 Z1279 121),(R (R Z5093 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2237 u105 105) u111 111),Z5719,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u121 Z2976 121),(R Z6961 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z677 u30 30),Z4305,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1568,(R Z5255 u102 102),Z1568,Z1568⟩,⟨Z2472,Z6006,Z2472,Z2472⟩,⟨Z3331,(R Z7125 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3609,Z7412,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4604,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5417,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2710,(R Z6546 u30 30),Z2710,Z2710⟩⟩,⟨⟨Z281,Z3808,(R (R (R Z7565 u64 64) u111 111) u128 128),Z281⟩,⟨Z1132,(R (R Z4814 u78 78) u102 102),Z1132,Z1132⟩,⟨Z2047,Z5540,Z2047,Z2047⟩,⟨(R u117 Z2848 117),Z6823,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4133,(R (R Z7756 u30 30) u111 111),(R u4 Z548 4)⟩,⟨Z1325,(R Z5136 u102 102),Z1325,Z1325⟩,⟨(R u106 Z2270 106),Z5748,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3028 121),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4345 u27 27) u91 91),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u96 Z1638 96),Z5296,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6130 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R (R Z7172 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3672,(R (R Z7443 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),Z4666,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1933,(R (R (R Z5451 u27 27) u91 91) u102 102),Z1933,Z1933⟩,⟨(R u117 Z2737 117),(R Z6678 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,(R (R Z7626 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1178,(R Z4873 u78 78),Z1178,Z1178⟩,⟨Z2081,Z5585,Z2081,Z2081⟩,⟨(R Z2907 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4181,(R Z7800 u111 111),(R u68 Z587 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5192,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u109 Z2330 109),Z5816,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3098,(R (R Z7036 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u96 Z803 96),(R Z4373 u102 102),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1706 u105 105),(R (R Z5322 u27 27) u91 91),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2607,(R Z6254 u30 30),Z2607,Z2607⟩,⟨Z3441,(R (R Z7247 u64 64) u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7323,(R u1 Z15 1)⟩,⟨Z895,(R Z4490 u102 102),Z895,Z895⟩,⟨Z1793,Z5370,Z1793,Z1793⟩,⟨Z2666,(R Z6362 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z174 68),Z3732,(R Z7480 u111 111),(R u68 Z174 68)⟩,⟨(R Z1097 u30 30),Z4730,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2001,(R (R Z5490 u27 27) u91 91),Z2001,Z2001⟩,⟨(R u53 Z2762 53),Z6737,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3982 u78 78),(R Z7679 u111 111),(R u1 Z395 1)⟩,⟨(R u96 Z1222 96),(R Z4903 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,(R Z5696 u102 102),Z2194,Z2194⟩,⟨(R u121 Z2943 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z653,(R Z4265 u102 102),(R (R Z7836 u64 64) u128 128),Z653⟩,⟨(R Z1495 u125 125),(R (R Z5221 u27 27) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2423 u15 15) u45 45),Z5869,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨(R Z3233 u64 64),(R Z7092 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R (R Z7382 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z947,Z4536,Z947,Z947⟩,⟨(R u4 Z1828 4),Z5404,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,Z6470,Z2694,Z2694⟩⟩,⟨⟨Z242,Z3782,(R Z7522 u30 30),Z242⟩,⟨Z1119,(R Z4798 u78 78),Z1119,Z1119⟩,⟨Z2032,(R (R Z5506 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u53 Z2820 53),Z6784,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4024 u78 78),(R (R Z7729 u64 64) u128 128),(R Z466 u42 42)⟩,⟨Z1302,(R (R Z5098 u27 27) u91 91),Z1302,Z1302⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6969,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4313 u27 27) u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5261,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R Z2478 u64 64),(R (R Z6026 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3352,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3632,Z7428,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4617,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z5424 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2716,(R (R Z6626 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R Z306 u15 15),Z3827,(R Z7575 u111 111),(R Z306 u15 15)⟩,⟨Z1143,(R (R Z4842 u78 78) u102 102),Z1143,Z1143⟩,⟨Z2056,Z5556,Z2056,Z2056⟩,⟨Z2878,Z6833,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),(R Z4142 u102 102),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u4 Z557 4)⟩,⟨Z1335,Z5145,Z1335,Z1335⟩,⟨Z2274,Z5752,Z2274,Z2274⟩,⟨(R Z3050 u91 91),(R (R Z7008 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z773,(R (R Z4350 u27 27) u91 91),Z773,Z773⟩,⟨(R u96 Z1646 96),Z5302,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6165 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,Z7191,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3679,(R (R Z7450 u30 30) u111 111),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z4682,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,(R (R Z5457 u27 27) u91 91),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R Z6702 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3875,Z7639,(R u4 Z352 4)⟩,⟨Z1182,(R Z4884 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2173 106),(R Z5660 u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2911 u128 128),(R Z6866 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z595,(R (R Z4194 u27 27) u91 91),Z7806,Z595⟩,⟨(R u96 Z1433 96),Z5202,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5843,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3102,Z7056,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),Z4394,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),Z5331,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2611,(R (R Z6290 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3451,(R Z7262 u111 111),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7344,(R u65 Z20 65)⟩,⟨Z905,(R Z4505 u102 102),Z905,Z905⟩,⟨Z1803,Z5384,Z1803,Z1803⟩,⟨Z2671,Z6379,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z186 1),Z3754,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u1 Z186 1)⟩,⟨(R Z1102 u30 30),(R Z4763 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2009,(R (R Z5494 u27 27) u91 91),Z2009,Z2009⟩,⟨(R u117 Z2783 117),Z6742,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3988 u78 78),(R (R Z7687 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),Z5071,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,(R Z5700 u102 102),Z2210,Z2210⟩,⟨(R u57 Z2948 57),Z6933,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z659,Z4278,(R (R Z7845 u64 64) u128 128),Z659⟩,⟨(R u96 Z1527 96),Z5231,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2456,Z5958,Z2456,Z2456⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7109,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,(R (R Z7394 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,Z4545,Z966,Z966⟩,⟨(R u4 Z1836 4),Z5409,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,(R Z6482 u111 111),Z2700,Z2700⟩⟩,⟨⟨Z249,Z3787,(R Z7536 u111 111),Z249⟩,⟨Z1124,(R (R (R Z4804 u27 27) u78 78) u91 91),Z1124,Z1124⟩,⟨Z2038,(R Z5523 u102 102),Z2038,Z2038⟩,⟨(R u117 Z2834 117),Z6795,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,(R Z4041 u78 78),(R Z7734 u30 30),Z493⟩,⟨(R Z1311 u30 30),Z5106,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2252,Z5734,Z2252,Z2252⟩,⟨(R u57 Z3000 57),(R Z6979 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4322 u27 27) u91 91) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5280,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2495,Z6074,Z2495,Z2495⟩,⟨Z3359,(R Z7149 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3641,Z7432,(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),Z4649,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1887 53),(R (R Z5428 u27 27) u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2722 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3832,(R (R Z7587 u64 64) u128 128),(R u79 Z322 79)⟩,⟨Z1160,(R (R Z4848 u78 78) u102 102),Z1160,Z1160⟩,⟨Z2065,Z5568,Z2065,Z2065⟩,⟨Z2891,(R Z6839 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z564 4),Z4161,(R (R Z7781 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1339,Z5174,Z1339,Z1339⟩,⟨(R u106 Z2279 106),Z5806,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3074 u64 64),Z7014,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4359 u27 27) u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5308,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2576,Z6186,Z2576,Z2576⟩,⟨Z3418,Z7204,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R Z7458 u111 111),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),Z4690,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1948,(R (R Z5461 u27 27) u91 91),Z1948,Z1948⟩,⟨(R u117 Z2748 117),Z6718,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R (R Z7649 u30 30) u111 111),(R u68 Z366 68)⟩,⟨Z1198,(R Z4889 u78 78),Z1198,Z1198⟩,⟨(R u106 Z2177 106),(R Z5675 u102 102),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2918 57),(R (R Z6880 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4206 u102 102),(R (R Z7814 u64 64) u128 128),(R Z620 u15 15)⟩,⟨(R u96 Z1439 96),Z5206,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2363,Z5849,Z2363,Z2363⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7067 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4402,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z5339,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,Z6306,Z2635,Z2635⟩,⟨Z3470,(R (R Z7282 u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7295,(R u1 Z8 1)⟩,⟨Z879,Z4418,Z879,Z879⟩,⟨Z1771,(R Z5360 u102 102),Z1771,Z1771⟩,⟨Z2649,Z6330,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z167 68),Z3696,(R (R Z7467 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z4713,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,(R (R Z5476 u27 27) u91 91),Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6725,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,Z7665,(R u68 Z377 68)⟩,⟨Z1211,(R Z4895 u78 78),Z1211,Z1211⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5687 u102 102),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u57 Z2928 57),Z6890,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4238,(R Z7824 u111 111),(R u79 Z637 79)⟩,⟨(R Z1470 u30 30),(R (R Z5213 u27 27) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2377 109),Z5860,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7073,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,(R Z7358 u30 30),(R u65 Z25 65)⟩,⟨Z915,(R Z4512 u102 102),Z915,Z915⟩,⟨Z1815,Z5389,Z1815,Z1815⟩,⟨Z2681,Z6425,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3761,Z7506,(R u65 Z212 65)⟩,⟨Z1110,(R (R Z4772 u78 78) u102 102),Z1110,Z1110⟩,⟨(R Z2024 u111 111),(R (R Z5499 u27 27) u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2807 53),(R Z6769 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z436 u105 105),(R Z3993 u78 78),(R (R Z7704 u64 64) u128 128),(R Z436 u105 105)⟩,⟨(R u121 Z1268 121),(R (R Z5088 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R Z5706 u102 102),Z2225,Z2225⟩,⟨(R u121 Z2973 121),Z6953,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z670,Z4294,(R (R Z7851 u64 64) u128 128),Z670⟩,⟨(R u96 Z1541 96),(R Z5249 u102 102),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2465,Z5986,Z2465,Z2465⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z7400,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z4596,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5414,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2706,(R (R Z6530 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3801,(R (R Z7556 u64 64) u128 128),(R (R Z276 u78 78) u102 102)⟩,⟨Z1129,(R (R (R Z4810 u27 27) u78 78) u91 91),Z1129,Z1129⟩,⟨Z2044,Z5535,Z2044,Z2044⟩,⟨(R u117 Z2845 117),Z6809,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4126,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u79 Z532 79)⟩,⟨Z1317,(R Z5129 u102 102),Z1317,Z1317⟩,⟨Z2267,Z5744,Z2267,Z2267⟩,⟨(R u57 Z3013 57),(R Z6992 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4341 u27 27) u91 91),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u96 Z1634 96),Z5292,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3380,(R (R Z7166 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3649,Z7440,(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),Z4658,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z5447 u27 27) u91 91) u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2732 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3859,(R (R Z7604 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1174,(R Z4869 u78 78),Z1174,Z1174⟩,⟨(R Z2078 u102 102),Z5582,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2901,Z6850,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z581 68),Z4173,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z581 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5186,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2285,Z5813,Z2285,Z2285⟩,⟨Z3092,(R (R Z7030 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4366 u27 27) u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u1 Z1663 1),(R (R Z5316 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z6222 u111 111),Z2598,Z2598⟩,⟨Z3427,Z7241,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z7304 u111 111),(R u1 Z12 1)⟩,⟨Z888,(R Z4485 u102 102),Z888,Z888⟩,⟨Z1788,Z5366,Z1788,Z1788⟩,⟨Z2662,(R (R Z6346 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z171 68),Z3726,Z7475,(R u68 Z171 68)⟩,⟨Z1076,Z4722,Z1076,Z1076⟩,⟨Z1995,(R (R Z5480 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u53 Z2759 53),Z6733,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,Z3963,(R (R Z7672 u64 64) u128 128),Z387⟩,⟨(R u96 Z1217 96),(R Z4899 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z5692 u102 102),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u121 Z2934 121),Z6902,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z4253 u27 27) u91 91),(R (R Z7832 u64 64) u128 128),(R u109 (R u79 Z641 79) 109)⟩,⟨Z1479,(R (R Z5218 u27 27) u91 91),Z1479,Z1479⟩,⟨Z2407,Z5866,Z2407,Z2407⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7079 u111 111),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,(R (R Z7369 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z940,Z4528,Z940,Z940⟩,⟨(R u4 Z1822 4),Z5401,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2691,(R Z6454 u30 30),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z219 65),Z3776,Z7518,(R u65 Z219 65)⟩,⟨Z1116,(R (R Z4787 u78 78) u102 102),Z1116,Z1116⟩,⟨(R Z2028 u111 111),(R (R Z5503 u27 27) u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z461,(R Z4016 u78 78),(R (R Z7722 u64 64) u128 128),Z461⟩,⟨(R u121 Z1280 121),(R (R Z5095 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2238 u105 105) u111 111),Z5720,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨(R u121 Z2977 121),Z6964,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z678 u30 30),Z4306,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5256 u102 102),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R Z2475 u64 64),Z6014,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3337,(R (R Z7127 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3611,Z7421,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4610,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2713,(R Z6550 u30 30),Z2713,Z2713⟩⟩,⟨⟨(R Z302 u15 15),Z3809,(R (R Z7566 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1134,(R Z4819 u78 78),Z1134,Z1134⟩,⟨Z2052,Z5541,Z2052,Z2052⟩,⟨Z2857,Z6825,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z551 4),Z4134,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1326,(R Z5137 u102 102),Z1326,Z1326⟩,⟨(R u106 Z2271 106),Z5749,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3036 121),Z7001,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4346 u27 27) u91 91),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u96 Z1640 96),Z5297,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6154,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R (R Z7187 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3674,(R Z7444 u30 30),(R u4 Z155 4)⟩,⟨Z1018,Z4670,Z1018,Z1018⟩,⟨Z1935,(R (R (R Z5452 u27 27) u91 91) u102 102),Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u4 Z346 4)⟩,⟨Z1179,(R Z4874 u78 78),Z1179,Z1179⟩,⟨(R Z2082 u102 102),(R Z5654 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2908,Z6858,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z589 68),Z4182,(R (R Z7802 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),Z5194,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z5838,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3099 u128 128),Z7038,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4380,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1712,(R (R Z5323 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2608,Z6270,Z2608,Z2608⟩,⟨Z3443,(R Z7248 u30 30),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7334,(R u1 Z16 1)⟩,⟨Z897,(R Z4494 u102 102),Z897,Z897⟩,⟨Z1796,Z5371,Z1796,Z1796⟩,⟨Z2667,Z6370,Z2667,Z2667⟩⟩,⟨⟨Z175,Z3749,(R (R Z7482 u64 64) u128 128),Z175⟩,⟨(R Z1098 u30 30),(R (R (R Z4753 u27 27) u78 78) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2002,(R (R Z5491 u27 27) u91 91),Z2002,Z2002⟩,⟨(R u53 Z2763 53),(R Z6738 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3984 u78 78),(R (R Z7681 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u96 Z1223 96),(R (R Z5058 u27 27) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,(R Z5697 u102 102),Z2196,Z2196⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6919,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z654,(R Z4266 u102 102),(R (R Z7839 u64 64) u128 128),Z654⟩,⟨(R Z1496 u125 125),Z5224,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2426 u15 15),Z5871,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3234 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R (R Z7387 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z950,Z4538,Z950,Z950⟩,⟨(R u4 Z1831 4),Z5405,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,Z6471,Z2697,Z2697⟩⟩,⟨⟨Z243,Z3783,(R (R Z7528 u30 30) u111 111),Z243⟩,⟨Z1121,(R (R (R Z4799 u27 27) u78 78) u91 91),Z1121,Z1121⟩,⟨Z2033,(R (R Z5507 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u53 Z2821 53),Z6787,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4025 u78 78),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u106 Z476 106)⟩,⟨Z1308,(R (R Z5099 u27 27) u91 91),Z1308,Z1308⟩,⟨Z2247,Z5724,Z2247,Z2247⟩,⟨(R u121 Z2981 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4314 u27 27) u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1583 96),Z5265,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2480 u64 64),Z6042,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,Z7429,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z4618,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,(R (R Z5425 u27 27) u91 91),Z1865,Z1865⟩,⟨Z2717,Z6634,Z2717,Z2717⟩⟩,⟨⟨(R u79 Z315 79),Z3828,Z7576,(R u79 Z315 79)⟩,⟨Z1146,(R (R Z4843 u78 78) u102 102),Z1146,Z1146⟩,⟨Z2061,Z5557,Z2061,Z2061⟩,⟨(R Z2880 u64 64),Z6835,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4145,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1336,Z5161,Z1336,Z1336⟩,⟨Z2275,Z5798,Z2275,Z2275⟩,⟨Z3052,Z7009,Z3052,Z3052⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4354 u27 27) u91 91),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5304,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6166 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z7194,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3680,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z4683,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,(R (R Z5458 u27 27) u91 91),Z1945,Z1945⟩,⟨(R u117 Z2744 117),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,Z7641,(R u4 Z353 4)⟩,⟨Z1186,(R Z4885 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2174 106),(R Z5661 u102 102),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2914 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z599,(R (R Z4195 u27 27) u91 91),(R (R Z7807 u64 64) u128 128),Z599⟩,⟨Z1435,Z5203,Z1435,Z1435⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z5845,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3103 u128 128),(R Z7058 u30 30),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4397,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z5336,Z1735,Z1735⟩,⟨Z2613,Z6294,Z2613,Z2613⟩,⟨Z3456,(R (R Z7264 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,Z7348,(R u65 Z21 65)⟩,⟨Z908,(R Z4506 u102 102),Z908,Z908⟩,⟨Z1805,Z5385,Z1805,Z1805⟩,⟨Z2673,Z6382,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R (R Z7488 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1103,(R Z4764 u78 78),Z1103,Z1103⟩,⟨Z2010,(R (R Z5495 u27 27) u91 91),Z2010,Z2010⟩,⟨(R u117 Z2784 117),(R Z6745 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7688 u30 30),(R u65 Z418 65)⟩,⟨Z1231,Z5072,Z1231,Z1231⟩,⟨Z2212,(R Z5701 u102 102),Z2212,Z2212⟩,⟨(R u57 Z2950 57),Z6934,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z661,Z4285,(R Z7846 u111 111),Z661⟩,⟨(R u96 Z1528 96),Z5232,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2458,Z5966,Z2458,Z2458⟩,⟨(R (R Z3259 u125 125) u128 128),Z7112,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,(R Z7395 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),Z4549,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z5410,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,(R (R Z6489 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z250,Z3789,(R (R Z7538 u64 64) u128 128),Z250⟩,⟨Z1125,(R (R (R Z4806 u27 27) u78 78) u91 91),Z1125,Z1125⟩,⟨Z2039,(R Z5525 u102 102),Z2039,Z2039⟩,⟨(R u117 Z2835 117),Z6798,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4042 u78 78),(R Z7735 u30 30),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1313 u30 30),Z5108,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2259,Z5736,Z2259,Z2259⟩,⟨(R u57 Z3001 57),Z6980,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4326 u27 27) u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1593 79),Z5281,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2498,Z6077,Z2498,Z2498⟩,⟨Z3372,(R (R Z7151 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3642,(R (R Z7433 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),Z4650,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),(R (R Z5429 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),Z6653,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3833,(R Z7588 u30 30),(R u79 Z327 79)⟩,⟨Z1161,(R Z4852 u78 78),Z1161,Z1161⟩,⟨Z2066,Z5570,Z2066,Z2066⟩,⟨Z2892,(R Z6843 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z566 4),Z4162,Z7782,(R u4 Z566 4)⟩,⟨Z1340,Z5176,Z1340,Z1340⟩,⟨(R u106 Z2280 106),Z5808,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3075 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4361 u27 27) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5309,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2581,Z6190,Z2581,Z2581⟩,⟨Z3420,(R (R Z7214 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3689,(R (R Z7460 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),Z4692,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1949,(R (R Z5462 u27 27) u91 91),Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6719,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),(R Z4890 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2178 106),(R Z5676 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2920 57),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4220,(R (R (R Z7816 u64 64) u111 111) u128 128),(R (R Z621 u15 15) u45 45)⟩,⟨(R Z1444 u91 91),Z5207,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2364,Z5852,Z2364,Z2364⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7069,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4405,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),(R Z5352 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,(R Z6310 u30 30),Z2639,Z2639⟩,⟨Z3471,(R (R Z7286 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36935 ok36935)
